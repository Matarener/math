import MCSPAudit.ZTests
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

open X7 (Short Bound)
def Direct (N t v r F : Nat) :=
  (5+4*(F:Int))*(((r:Int)+1)*(4*(t:Int)+9*(v+1))+8*N) <
    4*((r:Int)+1)*N

theorem obstruction {N t v r F s k : Nat} (ok : Direct N t v r F)
    (b : Bound N s k r F) : 8*N+4*t+9*(v+1) < 4*s+9*k := by
  apply Nat.lt_of_not_ge
  intro e
  unfold Direct at ok
  unfold Bound at b
  have q := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr e)
    (show 0 ≤ (5+4*(F:Int))*((r:Int)+1) from Int.mul_nonneg (by omega) (by omega))
  simp only [Int.natCast_add,Int.natCast_mul] at q
  grind

variable {U : Domain} {tap : Tap} {p : Prog} {o : Wire} {ids : Row}
  {t r F j v : Nat}

/-- Either the size already exceeds the trial size, or the AND count
has to pay the exact difference between the two XOR prices. -/
theorem direct_gap (tr : Tracks U tap p id []) (nd : ids.Nodup)
    (wit : ∀ d, Short ids r d → ∃ x, U x ∧ U (add x d) ∧ eval o p (add x d) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F)
    (u : width tap p ≤ v) (test : Direct ids.length t v r F) :
    4*(2*ids.length+t) + refund tap o p + 9*(v-width tap p) <
      4*S p + 14*O11.A p := by
  have a := obstruction test (xor_tight o p nd tr wit hr le big pos)
  have h := (price tap o (fun _ => o) p).1
  have e := (split_cost p).1
  unfold refund
  omega

theorem reuse_gain {D B} (d : 2 ≤ D) (m : RankMin U D B o p)
    (tr : Tracks U tap p id []) (nd : ids.Nodup)
    (wit : ∀ x, Short ids r x → ∃ y, U y ∧ U (add y x) ∧ eval o p (add y x) ≠ eval o p y)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F)
    (test : Direct ids.length t (D*B.length) r F)
    (w : Guesses) (reuse : 14*O11.A p ≤ 4*fixedLeaves tap o w p 0 0 id) :
    2*ids.length+t < S p := by
  have u := Nat.le_trans (traffic m.1 tr) (Nat.mul_le_mul_left D (new_le_rank m.1))
  have g := direct_gap tr nd wit hr le big pos u test
  have h := (payment tap o p w).2.1 (no_double_x d m)
  omega

theorem residual (tap : Tap) (o : Wire) (p : Prog) (w : Guesses) :
    let m := fixedLeaves tap o w p 0 0 id
    343*m ≤ 16*(22*m) - refund tap o p ∧
    16*(22*m) - refund tap o p ≤ 350*m := by
  have e := payment tap o p w
  dsimp only at *
  omega

end Audit.Comp
