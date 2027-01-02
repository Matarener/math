import MCSPAudit.FieldCertificate
namespace Audit.C8.F512
open Spec Spec.Test Inner
variable {P g : Nat → Nat} {d₀ : Nat}

/-- Specialization of the Section 8 to Section 4 reduction.
Only the global geometric inputs precede the choice of code constants. -/
theorem tower_to_spectrum (a : Asymptotic P g d₀) (spaces : FilteredTower P g mul) :
    ∃ K : Nat, ∀ m h : Nat, 1 ≤ m → 1 ≤ h →
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K 810 B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(810^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) := by
  obtain ⟨k,t⟩ := tower_tail a
  exact ⟨45*(P (k+0)+20*d₀),fun _ _ pm ph =>
    pipeline t (binary_codes (tail_filter spaces k)) pm ph⟩
end Audit.C8.F512
