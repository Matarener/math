import MCSPAudit.Linearize
/-! Backward substitution over the actual register program, including overwrites.
A Link is a terminal and never a second physical gate. -/
namespace Audit.Cut
open Program

structure Link where
  truth : Bits → Bool
  guess : Option Wire

def Link.ok (b : Link) (x : Bits) : Bool :=
  match b.guess with
  | none => false
  | some w => w.read x == b.truth x

def Link.val (b : Link) (x y : Bits) : Bool :=
  match b.guess with
  | none => b.truth x
  | some w => if w.read x == b.truth x then w.read y else b.truth x

@[simp] theorem Link.self (b : Link) (x : Bits) : b.val x x = b.truth x := by
  unfold val
  cases b.guess <;> simp <;> split <;> simp_all

abbrev Tag := Nat × Bool
def tag (i : Nat) (g : Op) : Tag := (i,g.isAnd)
def logic (k : Bool) (a b : Bool) := if k then a && b else a ^^ b
def applyGate (g : Op) (a b : Bool) :=
  logic g.isAnd (a ^^ g.left.sign) (b ^^ g.right.sign) ^^ g.neg

inductive Raw where
  | reg (j : Nat)
  | stop (b : Link)
  | node (i : Nat) (g : Op) (left right : Raw)
namespace Raw
def eval (x y s : Bits) : Raw → Bool
  | reg j => s j
  | stop b => b.val x y
  | node _ g l r => applyGate g (eval x y s l) (eval x y s r)
def tags : Raw → List Tag
  | reg _ | stop _ => []
  | node i g l r => tag i g :: (l.tags ++ r.tags)
def refs (j : Nat) : Raw → Nat
  | reg k => if k = j then 1 else 0
  | stop _ => 0
  | node _ _ l r => refs j l + refs j r
def fill (j : Nat) (v : Raw) : Raw → Raw
  | reg k => if k = j then v else reg k
  | stop b => stop b
  | node i g l r => node i g (fill j v l) (fill j v r)

theorem eval_fill (x y s : Bits) (j : Nat) (v t : Raw) :
    eval x y s (fill j v t) = eval x y (write s j (eval x y s v)) t := by
  induction t with
  | reg k => by_cases e : k = j <;> simp [fill,eval,write,e]
  | stop => rfl
  | node i g l r il ir => simp only [fill, eval, il, ir]

theorem count_fill (j : Nat) (v t : Raw) (a : Tag) :
    (fill j v t).tags.count a = t.tags.count a + refs j t * v.tags.count a := by
  induction t with
  | reg k => by_cases e : k = j <;> simp [tags,fill,refs,e]
  | stop => simp [tags,fill,refs]
  | node i g l r il ir =>
    simp only [fill, tags, List.count_cons,List.count_append, il,ir,refs,Nat.add_mul]
    omega
end Raw

abbrev Piece := Raw × Link
abbrev Grove := List Piece
def inventory (ts : Grove) := ts.flatMap (fun p => p.1.tags)
def uses (j : Nat) (ts : Grove) := (ts.map (fun p => Raw.refs j p.1)).sum
def plug (j : Nat) (v : Raw) (ts : Grove) : Grove :=
  ts.map (fun t => (Raw.fill j v t.1,t.2))
def Sat (x y s : Bits) (ts : Grove) :=
  ∀ t ∈ ts, Raw.eval x y s t.1 = t.2.val x y

theorem plug_sat (x y s : Bits) (j : Nat) (v : Raw) (ts : Grove) :
    Sat x y s (plug j v ts) ↔ Sat x y (write s j (Raw.eval x y s v)) ts := by
  constructor
  · intro h t ht
    rw [← Raw.eval_fill]
    exact h _ (List.mem_map_of_mem (f := fun a : Piece => (Raw.fill j v a.1,a.2)) ht)
  · intro h t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact (Raw.eval_fill x y s j v a.1).trans (h a ha)

theorem plug_count (j : Nat) (v : Raw) (ts : Grove) (a : Tag) :
    (inventory (plug j v ts)).count a =
      (inventory ts).count a + uses j ts * v.tags.count a := by
  induction ts with
  | nil => simp [plug,inventory,uses]
  | cons t ts ih =>
    simp only [plug,inventory,uses,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.count_append,Raw.count_fill,Nat.add_mul] at *
    omega

def single (i : Nat) (g : Op) : Raw := .node i g (.reg g.left.src) (.reg g.right.src)

def insert (i : Nat) (g : Op) (b : Link) (ts : Grove) : Grove :=
  if uses g.dst ts = 1 then plug g.dst (single i g) ts
  else (single i g,b) :: plug g.dst (.stop b) ts

theorem insert_perm (i : Nat) (g : Op) (b : Link) (ts : Grove) :
    (inventory (insert i g b ts)).Perm (tag i g :: inventory ts) := by
  apply List.perm_iff_count.mpr
  intro a
  rw [insert]
  split
  next e => rw [plug_count,e]; simp [single,Raw.tags,List.count_cons]
  next =>
    change (((single i g).tags ++ inventory (plug g.dst (.stop b) ts)).count a) = _
    rw [List.count_append,plug_count]
    simp [single,Raw.tags,List.count_cons,Nat.add_comm]

theorem insert_sound (x y s : Bits) (i : Nat) (g : Op) (b : Link) (ts : Grove)
    (h : Sat x y s (insert i g b ts)) : Sat x y (step g s) ts := by
  unfold insert at h
  split at h
  · exact (plug_sat ..).mp h
  · have e := h (single i g,b) (by simp)
    have h' : Sat x y s (plug g.dst (.stop b) ts) :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [plug_sat] at h'
    change Raw.eval x y s (single i g) = b.val x y at e
    rw [Raw.eval, ← e] at h'
    exact h'

theorem insert_self (x s : Bits) (i : Nat) (g : Op) (b : Link) (ts : Grove)
    (e : b.truth x = Raw.eval x x s (single i g))
    (h : Sat x x (step g s) ts) : Sat x x s (insert i g b ts) := by
  unfold insert
  split
  · exact (plug_sat ..).mpr h
  · have a : Sat x x s (plug g.dst (.stop b) ts) := by
      rw [plug_sat,Raw.eval,Link.self,e]
      exact h
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [e]
    · exact a _ ht

abbrev Advice := Nat → Option Wire
abbrev Env := Bits → Bits
def build (o : Wire) (adv : Advice) : List Op → Nat → Env → Grove
  | [], _, s => [(.reg o.src, ⟨fun x => s x o.src,none⟩)]
  | g :: p, i, s =>
    let b : Link := ⟨fun x => Raw.eval x x (s x) (single i g), adv i⟩
    insert i g b (build o adv p (i+1) (fun x => step g (s x)))

def source : List Op → Nat → List Tag
  | [], _ => []
  | g :: p,i => tag i g :: source p (i+1)

theorem partition (o : Wire) (adv : Advice) (p : List Op) (i : Nat) (s : Env) :
    (inventory (build o adv p i s)).Perm (source p i) := by
  induction p generalizing i s with
  | nil => exact .nil
  | cons g p ih =>
    simp only [build,source]
    exact (insert_perm ..).trans ((ih _ _).cons _)

theorem anchor (o : Wire) (adv : Advice) (p : List Op) (i : Nat) (s : Env) (x : Bits) :
    Sat x x (s x) (build o adv p i s) := by
  induction p generalizing i s with
  | nil => simp [build,Sat,Raw.eval]
  | cons g p ih =>
    rw [build]
    exact insert_self x (s x) i g _ _ rfl (ih (i+1) (fun z => step g (s z)))

theorem sound (o : Wire) (adv : Advice) (p : List Op) (i : Nat) (s : Env) (x y : Bits)
    (h : Sat x y (s y) (build o adv p i s)) :
    run o p (s y) = run o p (s x) := by
  induction p generalizing i s with
  | nil =>
    simp [Sat,build,Raw.eval,Link.val] at h
    simp [run,Wire.read,h]
  | cons g p ih =>
    rw [build] at h
    exact ih (i+1) (fun z => step g (s z)) (insert_sound x y (s y) i g _ _ h)

theorem numbers (p : List Op) (i : Nat) :
    (source p i).map Prod.fst = List.range' i p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons g p ih => simp [source,tag,List.range'_succ,ih]

theorem source_cost (p : List Op) (i : Nat) :
    (source p i).countP (fun a => !a.2) = xors p ∧
    (source p i).countP Prod.snd = ands p := by
  induction p generalizing i with
  | nil => simp [source,xors,ands]
  | cons g p ih =>
    have := ih (i+1)
    simp only [source,List.countP_cons,xors,ands,tag] at *
    simp [this]
end Audit.Cut
