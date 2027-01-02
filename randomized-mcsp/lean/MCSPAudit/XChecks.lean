import MCSPAudit.XRandom
namespace Audit.X7.Checks7
open Packing
/-- Numerical consistency only. This does not construct test data. -/
theorem strict_threshold :
    Threshold (2^256) 0 (2^40) (2^29) (2^28) 512 3 (2^231-1)
      (2^231) (2^150) 1 8 ∧ 2^256 < (3:Nat)^256 := by
  constructor
  · apply sufficient <;> decide
  · decide

/-- A two-pin parity with both inputs used still has a two-bit period. -/
theorem short_kernel : ¬ Far [0,1] 2 [plus (raw 0) (raw 1)] := by
  let x := Program.add (unitMask 0) (unitMask 1)
  intro far
  apply far x
  · refine ⟨?_,⟨0,by simp,by unfold x; decide⟩,by unfold x; decide⟩
    intro i hi
    by_cases a : 0 = i
    · simp [a]
    by_cases b : 1 = i
    · simp [b]
    simp only [x,Program.add,unitMask,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b] at hi
    contradiction
  · intro f hf
    simp at hf
    subst f; rfl

/-- The union-bound strict inequality cannot be replaced by equality. -/
theorem strict_union :
    (∀ x : Bool, [false,true].countP (fun s => s == x) ≤ 1) ∧
    [false,true].length * 1 = [false,true].length ∧
    ¬ ∃ s ∈ [false,true], ∀ x ∈ [false,true], (s == x) = false := by
  refine ⟨by decide,rfl,?_⟩
  rintro ⟨s,h,e⟩
  have := e s h
  simp at this
end Audit.X7.Checks7
