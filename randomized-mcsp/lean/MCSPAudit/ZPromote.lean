import MCSPAudit.ZBalance
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

/-- This transformation is for arbitrary free truth tables. In the
rank-preserving variant only XOR gates are promoted. -/
def oracleOf (g : Op) : Query :=
  ⟨g.dst,[g.left.src,g.right.src],by simp,fun l =>
    match l with
    | [a,b] => applyGate g a b
    | _ => false⟩

def move (full : Bool) (k : Bits) (g : Op) :=
  (full || !g.isAnd) && both k g

def promote (full : Bool) : Prog → Bits → Prog
  | [],_ => []
  | .ask q::p,k => .ask q::promote full p (updateK k (.ask q))
  | .bin g::p,k =>
    (if move full k g then .ask (oracleOf g) else .bin g) ::
      promote full p (updateK k (.bin g))

def WidthOK (D : Nat) : Prog → Prop
  | [] => True
  | .bin _::p => WidthOK D p
  | .ask q::p => q.args.length ≤ D ∧ WidthOK D p

theorem promotion (full : Bool) (o : Wire) (p : Prog) (k : Bits) (x : Bits) :
    eval o (promote full p k) x = eval o p x ∧
    S (promote full p k) + chargeG (move full) p k = S p := by
  induction p generalizing x k with
  | nil => exact ⟨rfl,rfl⟩
  | cons a p ih =>
    have z := ih (updateK k a) (tick a x)
    cases a with
    | ask q => exact z
    | bin g =>
      have e : tick (.ask (oracleOf g)) x = tick (.bin g) x := rfl
      rw [promote,chargeG]
      cases u : move full k g <;>
        simp [eval,e,S,ordinary] at z ⊢ <;> exact ⟨z.1,by omega⟩

theorem promote_width {D p} (big : 2 ≤ D) (h : WidthOK D p) (full : Bool) (k : Bits) :
    WidthOK D (promote full p k) := by
  induction p generalizing k with
  | nil => trivial
  | cons a p ih =>
    cases a with
    | ask q => exact ⟨h.1,ih h.2 _⟩
    | bin g =>
      rw [promote]
      split
      · exact ⟨big,ih h _⟩
      · exact ih h _

def Stored (s : Env) (k : Bits) (h : List Signal) :=
  ∀ i, k i = true → (fun x => s x i) ∈ h

theorem stored_next {s k h} (a : Stored s k h) (g : Inst) :
    Stored (advance s g) (updateK k g)
      (match g with | .bin _ => h | .ask _ => signal s g :: h) := by
  intro i hi
  cases g with
  | bin g =>
    by_cases e : i = g.dst
    · simp [updateK,write,e] at hi
    · simp [updateK,write,e] at hi
      simpa [advance,tick,Inst.dst,write,e] using a i hi
  | ask q =>
    by_cases e : i = q.dst
    · simp [advance,tick,Inst.dst,write,e]; exact .inl rfl
    · simp [updateK,write,e] at hi
      simpa [advance,tick,Inst.dst,write,e] using
        (List.mem_cons_of_mem (signal s (.ask q)) (a i hi))

end Audit.Comp
