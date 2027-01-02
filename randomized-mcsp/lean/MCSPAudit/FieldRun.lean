import MCSPAudit.FieldMasks
namespace Audit.C8.F512
open Inner

def phiN (x : Nine) (k : Fin 45) : Nat :=
  if h : k.val < 9 then x ⟨k.val,h⟩ else
    let p := pairs[k.val-9]'(by have := table_ok.1; omega)
    x p.1 ^^^ x p.2

def start (x y : Nine) : Wide := fun i => phiN x i &&& phiN y i

theorem start_ok (x y : Nine) (k : Nat) :
    atBit k (start x y) = prodV (phi (atBit k x)) (phi (atBit k y)) := by
  funext i
  simp only [start,phiN,prodV,phi,atBit,Nat.testBit_and]
  split
  · rfl
  · simp [Nat.testBit_xor]

def stepN (p : Op) (x : Wide) : Wide :=
  fun i => if i = p.2 ∧ p.1 ≠ p.2 then x i ^^^ x p.1 else x i

def runN : List Op → Wide → Wide
  | [], x => x
  | p::l, x => runN l (stepN p x)

theorem run_ok (l : List Op) (x : Wide) (k : Nat) :
    atBit k (runN l x) = run l (atBit k x) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    have e : atBit k (stepN p x) = step p (atBit k x) := by
      funext i
      simp only [step,stepN,atBit]
      split <;> simp [Nat.testBit_xor]
    rw [runN,run,ih,e]

def cut (x : Wide) (t : Fin 5) : Nine := fun j => x ⟨9*t.val+j.val,by omega⟩

theorem left_ok (l : List Op) (x y : Nine) (t : Fin 5) (k : Nat) :
    atBit k (cut (runN l (start x y)) t) = mix l t (atBit k x) (atBit k y) := by
  change split5 (atBit k (runN l (start x y))) t = _
  rw [run_ok,start_ok]; rfl
end Audit.C8.F512
