import MCSPAudit.OBasic
namespace Audit.O11
open Program Cut Packing Repair

/-- The very same two-input function is used at every call. -/
def nand2 : List Bool → Bool
  | [x,y] => !(x && y)
  | _ => false
def call (i j b : Nat) : Inst := .ask ⟨b,[i,j],by simp,nand2⟩
def onlyNand (p : Prog) : Prop := ∀ g ∈ p, ∃ i j b, g = call i j b
def execute : Prog → Bits → Bits
  | [],x => x
  | g::p,x => execute p (tick g x)
theorem execute_cat (p q : Prog) (x : Bits) :
    execute (p++q) x = execute q (execute p x) := by
  induction p generalizing x <;> simp_all [execute]
theorem execute_eval (o : Wire) (p : Prog) (x : Bits) :
    eval o p x = o.read (execute p x) := by
  induction p generalizing x <;> simp_all [eval,execute]
theorem nand_cost {p : Prog} (h : onlyNand p) :
    S p = 0 ∧ arity p = 2*queries p ∧ queries p = p.length := by
  induction p with
  | nil => simp [S,ordinary,arity,queries]
  | cons g p ih =>
    obtain ⟨i,j,b,rfl⟩ := h g List.mem_cons_self
    have a := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [S,call,ordinary,arity,queries,List.length_cons,List.length_nil] at *
    omega

def Free (ids : Row) (f : Signal) :=
  ∀ b : Nat, (∀ i ∈ ids, i < b) →
    ∃ p : Prog, ∃ i : Nat, onlyNand p ∧
      (∀ x j, j < b → execute p x j = x j) ∧ ∀ x, execute p x i = f x
variable {ids : Row} {f g : Signal}
theorem wire_free {i} (_hi : i ∈ ids) : Free ids (fun x => x i) :=
  fun _ _ => ⟨[],i,by simp [onlyNand],fun _ _ _ => rfl,fun _ => rfl⟩

/-- A compiler invariant includes locality on the initial input registers. -/
structure Easy (ids : Row) (f : Signal) : Prop where
  free : Free ids f
  dep : ∀ x y, (∀ i ∈ ids, x i = y i) → f x = f y
theorem raw_wire {i} (hi : i ∈ ids) : Easy ids (fun x => x i) :=
  ⟨wire_free hi,fun _ _ e => e i hi⟩

theorem Easy.nand (a : Easy ids f) (d : Easy ids g) :
    Easy ids (fun x => !(f x && g x)) := by
  constructor
  · intro b h
    obtain ⟨p,i,hp,ap,ep⟩ := a.free b h
    obtain ⟨q,j,hq,aq,eq⟩ := d.free (b+i+1) (fun t ht => by have := h t ht; omega)
    refine ⟨p++q++[call i j b],b,?_,?_,?_⟩
    · intro t ht
      simp only [List.mem_append,List.mem_singleton] at ht
      rcases ht with (ht|ht)|rfl
      · exact hp t ht
      · exact hq t ht
      · exact ⟨i,j,b,rfl⟩
    · intro x k hk
      rw [execute_cat,execute_cat,execute,execute]
      simp only [call,tick,Inst.dst,write,if_neg (Nat.ne_of_lt hk)]
      rw [aq _ _ (by omega),ap x k hk]
    · intro x
      rw [execute_cat,execute_cat,execute,execute]
      have e := d.dep (execute p x) x (fun t ht => ap x t (h t ht))
      simp only [call,tick,Inst.dst,write,if_true,val,List.map_cons,List.map_nil,nand2]
      rw [eq,e,aq _ _ (by omega),ep]
  · intro x y e
    rw [a.dep x y e,d.dep x y e]

theorem Easy.inv (a : Easy ids f) : Easy ids (fun x => !(f x)) := by
  simpa using a.nand a
theorem Easy.conj (a : Easy ids f) (d : Easy ids g) :
    Easy ids (fun x => f x && g x) := by simpa using (a.nand d).inv
theorem Easy.disj (a : Easy ids f) (d : Easy ids g) :
    Easy ids (fun x => f x || g x) := by simpa using a.inv.nand d.inv

end Audit.O11
