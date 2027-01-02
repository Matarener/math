import MCSPAudit.ZBalance
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

/-- A multi-output circuit. A unary truth table is a literal or a constant.
The list in a freeze instruction is exposed BEFORE overwriting the result. -/
inductive Step where
  | paid (g : Op)
  | unary (dst src : Nat) (fn : Bool → Bool)
  | freeze (dst : Nat) (b : Bool) (ports : Row)

def runF (o : Wire) : List Step → Bits → List Bool
  | [],y => [o.read y]
  | .paid g::p,y => runF o p (step g y)
  | .unary d i f::p,y => runF o p (write y d (f (y i)))
  | .freeze d b l::p,y => l.map y ++ runF o p (write y d b)
def costF : List Step → Nat
  | [] => 0
  | .paid _::p => costF p + 1
  | _::p => costF p

theorem unary_free (f : Bool → Bool) :
    (∃ b, ∀ x, f x = b) ∨ (∃ b, ∀ x, f x = (x ^^ b)) := by
  cases a : f false <;> cases b : f true <;>
    simp [Bool.forall_bool,a,b]

def foldGate (g : Op) (k x : Bits) :=
  if k g.left.src then Step.unary g.dst g.right.src (applyGate g (x g.left.src))
  else if k g.right.src then Step.unary g.dst g.left.src (fun a => applyGate g a (x g.right.src))
  else Step.paid g

def frozen (t : Tap) : Prog → Bits → Bits → List Step
  | [],_,_ => []
  | .bin g::p,k,x => foldGate g k x :: frozen t p (updateK k (.bin g)) (step g x)
  | .ask q::p,k,x => .freeze q.dst (val (.ask q) x) (t p) ::
      frozen t p (updateK k (.ask q)) (tick (.ask q) x)

theorem size (t : Tap) (p : Prog) (k x : Bits) :
    costF (frozen t p k x) + saveX p k + saveA p k = S p := by
  induction p generalizing k x with
  | nil => rfl
  | cons g p ih =>
    cases g with
    | ask q => exact ih (updateK k (.ask q)) (tick (.ask q) x)
    | bin g =>
      have u := ih (updateK k (.bin g)) (step g x)
      have eq : S (.bin g::p) = S p + 1 := rfl
      rw [eq,frozen]
      unfold saveX saveA at *
      simp only [chargeG,foldGate,flagged] at u ⊢
      cases k g.left.src <;> cases k g.right.src <;> cases g.isAnd <;>
        simp [costF] at u ⊢ <;> omega

def agree (k x y : Bits) := ∀ j, k j = true → x j = y j

theorem bin_agree (o : Wire) (g : Op) (p : List Step) {k x y} (a : agree k x y) :
    runF o (foldGate g k x::p) y = runF o p (step g y) ∧
    agree (updateK k (.bin g)) (step g x) (step g y) := by
  constructor
  · unfold foldGate
    split
    next h => rw [a _ h]; rfl
    split
    next h => rw [a _ h]; rfl
    · rfl
  · intro i hi
    by_cases e : i = g.dst
    · simp [updateK,write,e] at hi
    · simp only [updateK,write,if_neg e] at hi
      simp [step,write,e,a i hi]

def actual (t : Tap) (o : Wire) : Prog → Bits → List Bool
  | [],x => [o.read x]
  | .bin g::p,x => actual t o p (step g x)
  | .ask q::p,x => (t p).map x ++ actual t o p (tick (.ask q) x)
theorem anchor (t : Tap) (o : Wire) (p : Prog) (k x : Bits) :
    runF o (frozen t p k x) x = actual t o p x := by
  induction p generalizing k x with
  | nil => rfl
  | cons g p ih =>
    cases g with
    | bin g =>
      rw [frozen,(bin_agree o _ _ (show agree k x x from fun _ _ => rfl)).1]
      exact ih _ _
    | ask q =>
      rw [frozen,runF,actual]
      exact congrArg ((t p).map x ++ ·) (ih _ _)

end Audit.Comp
