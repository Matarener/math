import MCSPAudit.Integration
/-! Direct wire counts in the suffix, including both pins and the output. -/
namespace Audit.Repair
open Cut Program

def pinCount (g : Op) (j : Nat) :=
  (if g.left.src = j then 1 else 0) + (if g.right.src = j then 1 else 0)

def consumers (o : Wire) (j : Nat) : List Op → Nat
  | [] => if o.src = j then 1 else 0
  | g :: p => pinCount g j + if g.dst = j then 0 else consumers o j p

def Live (o : Wire) : List Op → Prop
  | [] => True
  | g :: p => 0 < consumers o g.dst p ∧ Live o p

abbrev Guesses := Nat → Wire
def advice (w : Guesses) : Advice := fun i => some (w i)

theorem refs_fill (t v : Raw) (j d : Nat) :
    Raw.refs j (Raw.fill d v t) =
      Raw.refs d t * Raw.refs j v + if d = j then 0 else Raw.refs j t := by
  induction t with
  | reg k =>
    by_cases e : k = d
    · subst k; split <;> simp_all [Raw.fill,Raw.refs]
    · simp [Raw.fill,Raw.refs,e]; grind
  | stop => simp [Raw.fill,Raw.refs]
  | node i g l r il ir =>
    simp only [Raw.fill,Raw.refs,il,ir,Nat.add_mul]
    split <;> omega

theorem uses_plug (ts : Grove) (v : Raw) (j d : Nat) :
    uses j (plug d v ts) = uses d ts * v.refs j + if d = j then 0 else uses j ts := by
  induction ts with
  | nil => simp [uses,plug]
  | cons a ts ih =>
    simp only [uses,plug,List.map_cons,List.sum_cons,refs_fill,Nat.add_mul] at *
    by_cases h : d = j <;> simp only [h,if_false,if_true] at * <;> omega

theorem uses_insert (i j : Nat) (g : Op) (b : Link) (ts : Grove) :
    uses j (insert i g b ts) = pinCount g j + if g.dst = j then 0 else uses j ts := by
  rw [Cut.insert]
  split
  next e => rw [uses_plug,e,Nat.one_mul]; rfl
  next =>
    change (single i g).refs j + uses j (plug g.dst (.stop b) ts) = _
    rw [uses_plug,Raw.refs,Nat.mul_zero,Nat.zero_add]
    rfl

theorem uses_build (o : Wire) (p : List Op) (adv : Advice) (j i : Nat) (s : Env) :
    uses j (build o adv p i s) = consumers o j p := by
  induction p generalizing i s with
  | nil => simp [uses,build,Raw.refs,consumers]
  | cons g p ih => rw [build,uses_insert,ih,consumers]

def err (x : Bits) (b : Link) : Nat :=
  match b.guess with
  | none => 0
  | some w => if w.read x = b.truth x then 0 else 1
def pin (b : Link) : Nat := if b.guess.isNone then 1 else 0

def link (w : Guesses) (i : Nat) (g : Op) (s : Env) : Link :=
  ⟨fun z => step g (s z) g.dst, some (w i)⟩

theorem link_true (w : Guesses) (i : Nat) (g : Op) (s : Env) :
    link w i g s = (⟨fun z => Raw.eval z z (s z) (single i g), some (w i)⟩ : Link) := by
  unfold link
  congr 1
  funext z
  simp only [step,write,if_true]
  rfl

/-- The paper's U_X. Inputs come from the running program, never from
the forest. A degree-one signal has weight zero, regardless of the guess. -/
def errors (o : Wire) (w : Guesses) (x : Bits) : List Op → Nat → Env → Nat
  | [], _, _ => 0
  | g :: p,i,s =>
    (consumers o g.dst p - 1) * err x (link w i g s) +
    errors o w x p (i+1) (fun z => step g (s z))

def U (o : Wire) (p : List Op) (w : Guesses) (x : Bits) := errors o w x p 0 id

def lost (g : Op) (a b c d : Bool) :=
  (((a ^^ c) ^^ (b ^^ d)) && (applyGate g a b == applyGate g c d)).toNat

/-- Actual single-argument losses in the physical program, including signs. -/
def L : List Op → Bits → Bits → Nat
  | [], _, _ => 0
  | g :: p,x,y => lost g (x g.left.src) (x g.right.src) (y g.left.src) (y g.right.src) +
    L p (step g x) (step g y)

structure Meter where
  leaf : Link → Nat
  target : Link → Nat
  gate : Op → Bool → Bool → Bool → Bool → Nat

def Meter.tree (m : Meter) (x y a b : Bits) : Raw → Nat
  | .reg _ => 0
  | .stop z => m.leaf z
  | .node _ g l r =>
    m.gate g (l.eval x x a) (r.eval x x a) (l.eval y y b) (r.eval y y b) +
    m.tree x y a b l + m.tree x y a b r

def Meter.sum (m : Meter) (x y a b : Bits) : Grove → Nat
  | [] => 0
  | p :: ts => m.tree x y a b p.1 + m.target p.2 + m.sum x y a b ts

theorem eval_sub (z a : Bits) (j : Nat) (v t : Raw) :
    Raw.eval z z a (Raw.fill j v t) = Raw.eval z z (write a j (v.eval z z a)) t :=
  Raw.eval_fill ..

theorem tree_fill (m : Meter) (x y a b : Bits) (j : Nat) (v t : Raw) :
    m.tree x y a b (Raw.fill j v t) =
    m.tree x y (write a j (v.eval x x a)) (write b j (v.eval y y b)) t +
      t.refs j * m.tree x y a b v := by
  induction t with
  | reg k => by_cases e : k = j <;> simp [Raw.fill,Raw.refs,Meter.tree,e]
  | stop => simp [Raw.fill,Raw.refs,Meter.tree]
  | node i g l r il ir =>
    simp only [Raw.fill,Raw.refs,Meter.tree,eval_sub,il,ir,Nat.add_mul]; omega

theorem sum_plug (m : Meter) (x y a b : Bits) (j : Nat) (v : Raw) (ts : Grove) :
    m.sum x y a b (plug j v ts) =
    m.sum x y (write a j (v.eval x x a)) (write b j (v.eval y y b)) ts +
      uses j ts * m.tree x y a b v := by
  induction ts with
  | nil => simp [plug,Meter.sum,uses]
  | cons p ts ih =>
    simp only [plug,uses,List.map_cons,List.sum_cons,Meter.sum,tree_fill,Nat.add_mul] at *
    omega

def gateFee (m : Meter) (g : Op) (a b : Bits) :=
  m.gate g (a g.left.src) (a g.right.src) (b g.left.src) (b g.right.src)

theorem sum_insert (m : Meter) (x y : Bits) (s : Env) (i : Nat) (g : Op)
    (w : Guesses) (ts : Grove) :
    m.sum x y (s x) (s y) (insert i g (link w i g s) ts) =
    m.sum x y (step g (s x)) (step g (s y)) ts + gateFee m g (s x) (s y) +
    if uses g.dst ts = 1 then 0 else
      uses g.dst ts * m.leaf (link w i g s) + m.target (link w i g s) := by
  have en (z : Bits) :
      write (s z) g.dst (Raw.eval z z (s z) (single i g)) = step g (s z) := rfl
  have ep (z : Bits) :
      write (s z) g.dst (Raw.eval z z (s z) (.stop (link w i g s))) = step g (s z) := by
    rw [Raw.eval,Link.self,link_true]; exact en z
  have one : m.tree x y (s x) (s y) (single i g) = gateFee m g (s x) (s y) := by
    simp [single,Meter.tree,Raw.eval,gateFee]
  rw [Cut.insert]
  split
  next h => rw [sum_plug,en,en,one,h,Nat.one_mul]; simp
  next =>
    rw [Meter.sum,sum_plug,ep,ep]
    simp only [one,Meter.tree]
    omega
end Audit.Repair
