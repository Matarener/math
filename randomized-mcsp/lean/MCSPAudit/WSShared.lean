import Std

namespace Audit.OnePoint

/-- The common interface, compiled from the same file by Lean 4.24 and 4.31. -/
def Many {R : Type u} (L : Nat → R → Prop) (g : Nat) : Prop :=
  ∀ b, ∃ a, b ≤ a ∧ ∃ s : List R, s.Nodup ∧ (∀ f ∈ s, L a f) ∧
    512^(a+1-g) ≤ s.length

end Audit.OnePoint
