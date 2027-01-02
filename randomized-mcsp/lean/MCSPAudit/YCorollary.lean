import MCSPAudit.YTests
import MCSPAudit.YFrozen
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR Comp X7 Classical
open Sampling (mcsp volume)
set_option exponentiation.threshold 5000

/-- The ordinary size condition excludes only realizations with a high
surviving nonlinear count relative to gates saved on this branch. -/
theorem rank_gain {ids : Row} {inputs : List Bits} {s b r j G T D ρ M e : Nat}
    (nd : ids.Nodup) (ne : ids ≠ []) (cap : Sampling.countBound inputs.length s < 2^(b+1))
    (seeds : List Coin)
    (small : volume ids.length r * e < seeds.length)
    (err : ∀ y, supported ids y → seeds.countP (fun c => runCoin c y != mcsp ids inputs s y) ≤ e)
    (size : ∀ c ∈ seeds, S c.2 ≤ M)
    (rk : ∀ c ∈ seeds, ∃ L, AllRank (supported ids) D L c.2 id ∧ L.length ≤ ρ)
    (paid : ∀ c ∈ seeds, ∀ x P, Alone ids inputs s x P → P.length ≤ b →
      ∀ tap, Tracks (supported ids) tap c.2 id [] →
      let w := stats ids P tap c.2 x
      9*w.B ≤ 4*(O11.A c.2 + (O11.X c.2 - w.C)))
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < G^j) (pos : 1 ≤ G)
    (trial : Direct ids.length T (b+D*ρ) r G) : 2*ids.length+T < M := by
  obtain ⟨x,P,h,l⟩ := pick nd cap
  have low := rare_low nd ne h seeds err hr le big pos trial
  have good : ∃ c ∈ seeds, ¬ Cheap ids P x T (b+D*ρ) c := by
    apply byContradiction
    intro n
    have a : seeds.countP (fun c => decide (Cheap ids P x T (b+D*ρ) c)) = seeds.length :=
      List.countP_eq_length.mpr (fun c hc => decide_eq_true (by
        apply byContradiction
        exact fun w => n ⟨c,hc,w⟩))
    omega
  obtain ⟨c,hc,u⟩ := good
  obtain ⟨L,m,len⟩ := rk c hc
  obtain ⟨t,tr⟩ := tracking (supported ids) c.2 id []
  have w := Nat.le_trans (traffic m tr) (Nat.mul_le_mul_left D
    (Nat.le_trans (new_le_rank m) len))
  exact Nat.lt_of_lt_of_le ((survivor u tr (Nat.add_le_add l w)).2 (paid c hc x P h l t tr))
    (size c hc)

theorem example_32 {ids : Row} {inputs : List Bits} {e : Nat}
    (nd : ids.Nodup) (n : inputs.length = 32) (N : ids.length = 2^32)
    (seeds : List Coin)
    (err : ∀ y, supported ids y → seeds.countP (fun c => runCoin c y != mcsp ids inputs 32 y) ≤ e)
    (small : 2^4112 * e ≤ seeds.length) :
    ∃ x P, Alone ids inputs 32 x P ∧ P.length ≤ 500 ∧
      500 * seeds.countP (fun c => decide (Cheap ids P x (2^27) (2^20) c)) ≤ seeds.length := by
  have test : Direct (2^32) (2^27) (2^20) 128 2 := by unfold Direct; decide +kernel
  rw [← N] at test
  obtain ⟨x,P,h,l⟩ := pick (s := 32) (inputs := inputs) (b := 500) nd (by rw [n]; decide +kernel)
  refine ⟨x,P,h,l,?_⟩
  have z := rare_low (j := 33) nd (List.ne_nil_of_length_pos (by omega)) h seeds err
    (by decide) (by decide) (by rw [N]; decide +kernel) (by decide) test
  apply Nat.le_trans (Nat.mul_le_mul_left 500 z)
  rw [← Nat.mul_assoc,N]
  exact Nat.le_trans (Nat.mul_le_mul_right e (by decide +kernel)) small

theorem many {ids P x t} {c : Coin} (high : ¬ Cheap ids P x (2^27) (2^20) c)
    (tr : Tracks (supported ids) t c.2 id []) (cap : P.length + width t c.2 ≤ 2^20)
    (small : S c.2 ≤ 2*ids.length + 2^26) :
    let w := stats ids P t c.2 x
    53687092 ≤ w.B ∧ 2^28 + 4*(O11.A c.2 + (O11.X c.2 - w.C)) < 9*w.B := by
  have u := (survivor high tr cap).1
  have m := counts ids P t c.2 x
  dsimp only at *
  omega

/-- Arithmetic comparison only. No existence assertion about code data. -/
theorem stronger_example :
    TrialA (2^256) 0 (2^40) (2^29) (2^28) 512 3 (2^235) (2^230)
      (2^151) (2^230) (2^229) (2^230+2^40) 0 1 8 ∧
    ¬ Comp.Trial (2^256) 0 (2^40) (2^29) (2^28) 512 3 (2^235) (2^230)
      (2^151) (2^230) (2^229) (2^230) 0 1 8 := by
  unfold TrialA Comp.Trial
  decide +kernel

end Audit.Anchor
