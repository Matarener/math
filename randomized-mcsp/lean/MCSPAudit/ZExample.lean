import MCSPAudit.ZRare
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

open Sampling (mcsp volume Addresses countBound)
open X7 (supported)
set_option exponentiation.threshold 5000

/-- A finite specialization of the price tail bound. -/
theorem example_32 {ids : Row} {inputs : List Bits} {e : Nat}
    (a : Addresses ids inputs) (n : inputs.length = 32) (N : ids.length = 2^32)
    (seeds : List Coin)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs 32 x) ≤ e)
    (small : 2^4112 * e ≤ seeds.length) :
    250 * seeds.countP (fun c => decide (Low ids (2^27) 0 c)) ≤ seeds.length := by
  have test : Direct (2^32) (2^27) 0 128 2 := by unfold Direct; decide +kernel
  rw [← N] at test
  have z := rare (b := 500) (j := 33) a (by rw [n]; decide +kernel)
    (by rw [N]; decide +kernel) seeds err (by decide) (by decide)
    (by rw [N]; decide +kernel) (by decide) test
  apply Nat.le_trans (Nat.mul_le_mul_left 250 z)
  rw [← Nat.mul_assoc,N]
  apply Nat.le_trans _ small
  exact Nat.mul_le_mul_right e (by decide +kernel)

theorem dichotomy {ids tap} {c : Coin} (tr : Tracks (supported ids) tap c.2 id [])
    (notlow : ¬ Low ids (2^27) 0 c) :
    2*ids.length + 2^26 < S c.2 ∨
    refund tap c.1 c.2 + 2^28 < 14*O11.A c.2 + 9*width tap c.2 := by
  apply byContradiction
  intro h
  exact notlow ⟨tap,tr,by omega⟩

end Audit.Comp
