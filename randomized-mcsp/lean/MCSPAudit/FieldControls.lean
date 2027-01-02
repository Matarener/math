import MCSPAudit.FieldShift
namespace Audit.C8.F512
open Inner

theorem run_last (l : List Op) (p : Op) (x : Block) :
    run (l ++ [p]) x = step p (run l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact ih (step a x)

set_option maxRecDepth 8000 in
theorem last_row : operations.getLast? = some (0,1) := by decide +kernel

/-- Negative control. Dropping the final row addition leaves bit 1 set
in the product of the two field units. -/
theorem missing_last :
    mix operations.dropLast 0 one one 1 = true ∧ polar mul 0 one one 1 = false := by
  have product : mix operations 0 one one = one := by
    rw [local_map]; exact mul_one one
  obtain ⟨l,eq⟩ := List.getLast?_eq_some_iff.mp last_row
  rw [eq] at product
  rw [eq,List.dropLast_concat]
  let x := run l (prodV (phi one) (phi one))
  unfold mix at product
  rw [run_last] at product
  have a : x 0 = true := congrFun product 0
  have b : (x 1 ^^ x 0) = false := congrFun product 1
  rw [a] at b
  constructor
  · change x 1 = true
    cases h : x 1
    · rw [h] at b; contradiction
    · rfl
  · change mul one one 1 = false; rw [mul_one]; rfl

/-- The top basis vector times T needs the T^4 feedback term. -/
theorem feedback :
    mix operations 0 (bits 256) (bits 2) = bits 17 ∧
    mix operations 0 (bits 256) (bits 2) ≠ bits 1 := by
  rw [local_map]
  have e : mul (bits 256) (bits 2) = bits 17 := by
    rw [← loop_ok 256 2 (by decide) (by decide),loop_two]
    rfl
  change mul (bits 256) (bits 2) = bits 17 ∧ mul (bits 256) (bits 2) ≠ bits 1
  rw [e]
  exact ⟨rfl,fun h => Bool.noConfusion (congrFun h 4)⟩
end Audit.C8.F512
