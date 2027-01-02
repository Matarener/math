import MCSPAudit.FieldMul
import MCSPAudit.FieldOps
import MCSPAudit.FieldFast

namespace Audit.C8.F512
open Inner
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

/-- Compare 45 columns of 262144 truth-table bits by kernel reduction. -/
theorem all_columns :
    ∀ t : Fin 5, ∀ i : Fin 9,
      cut (fold operations (start X Y)) t i = rhs t X Y i := by decide +kernel

theorem local_map : mix operations = polar mul := by
  funext t x y
  obtain ⟨k,_,a,b⟩ := covers x y
  have e := funext (all_columns t)
  rw [fold_eq] at e
  have eq := congrArg (atBit k) e
  rwa [left_ok,right_ok,a,b] at eq
end Audit.C8.F512
