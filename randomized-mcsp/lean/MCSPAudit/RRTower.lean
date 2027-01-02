import MCSPAudit.RRGenus
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

open Spec Spec.Test
variable {P g : Nat → Nat} {d₀ : Nat}

/-- The obstruction space may be supplied by a common space of global
principal-part classes. Only its restriction at the marked place is used. -/
def Curves (P g : Nat → Nat) :=
  ∀ i, ∃ (β R : Type) (B : Grid β) (A : Pointed β R),
    B.pts.length = P i-1 ∧ ObstructionBound A (g i)

theorem filtered (c : Curves P g) : FilteredTower P g mul := by
  intro i
  obtain ⟨β,R,B,A,s,h⟩ := c i
  exact ⟨β,B,s,⟨layers A B _ (gap_bound A h _)⟩⟩

theorem binary (c : Curves P g) : Proposition15 P g :=
  F512.binary_codes (filtered c)

theorem tower_to_spectrum (a : Asymptotic P g d₀) (c : Curves P g) :
    ∃ K : Nat, ∀ m h : Nat, 1 ≤ m → 1 ≤ h →
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K 810 B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(810^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) :=
  F512.tower_to_spectrum a (filtered c)

end Audit.C8.RR
