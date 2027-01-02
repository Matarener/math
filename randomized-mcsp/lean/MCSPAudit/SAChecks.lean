import MCSPAudit.SAPeriod
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def Patch (ids P : Row) (A : List Bits) (truth : Signal) :=
  (∀ x ∈ A, truth x = true) ∧ ∀ x ∈ A, ∀ y, (∀ i ∈ P, x i = y i) →
    (∀ i, i ∉ ids → x i = y i) → truth y = true → y ∈ A

def budget (N a R r : Nat) := a*volume N R + 2*volume N r

theorem test_list (nd : ids.Nodup) (ne : ids ≠ []) (patch : Patch ids P A truth)
    (sep : ∀ v, Short ids r v → ∃ x, truth (add x v) ≠ truth x) (R) :
    ∃ tests, Checks A tests truth ids P R r ∧
      tests.length ≤ budget ids.length A.length R r := by
  have near : ShortLocal A ids P R (fun x => truth x = true) :=
    ⟨fun x hx y _ eq fix ok => patch.2 x hx y eq fix ok⟩
  obtain ⟨ts,c,h⟩ := test_cover nd ne patch.1 near sep
  exact ⟨ts,c,by simpa only [budget,volume,budgetTests,Nat.mul_comm 2] using h⟩

end Audit.Sampling
