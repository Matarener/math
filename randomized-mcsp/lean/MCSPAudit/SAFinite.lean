import MCSPAudit.SAEnd
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}
variable {β F : Type} {inputs tests : List Bits} {s k n w m h J M d u t j H B L : Nat}
  {K : Arithmetic F} {X : Nat → F} {v : Fin m → Column} {E : Code (Fin m) β} {G : Grid β}

theorem finite_gain (src : Source ids inputs v k (2*B+1) K X) (f : Fast m h J M G E d)
    (cost : Cost E n) (limit : innerCost k n G.pts.length ≤ s) (big : 3 ≤ B)
    (bound : countBound inputs.length s < 2^(b+1)) (room : b*r < ids.length)
    (seeds : List Seed) {e S : Nat}
    (small : testBound ids.length inputs.length s R r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => eval c x != mcsp ids inputs s x) ≤ e)
    (size : ∀ c ∈ seeds, c.2.length ≤ S)
    (ok : ∀ c ∈ seeds, ∀ g : Guesses, (∀ i, (g i).src ∈ ids) →
      (prepared c.1 (core c.1 c.2) (advice g) B).flatMap addresses ⊆ ids)
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < L^j) (pos : 1 ≤ L)
    (test : Threshold ids.length 0 b R B r L t H u d (Spec.mass (C8.columns G E v))) :
    2*ids.length+t < S := by
  apply gain src f cost limit big bound room (empirical small) _ size ok rad hr le power pos test
  intro x hx
  unfold atMost
  rw [Nat.one_mul]
  refine Nat.le_trans (Guards.count_le _ _ _ ?_) (err x hx)
  intro c _ h
  simpa using h
end Audit.Sampling
