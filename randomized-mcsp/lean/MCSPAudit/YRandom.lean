import MCSPAudit.YPick
import MCSPAudit.YNonlinear
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
open Sampling (volume mcsp countBound)
noncomputable section

def Cheap (ids P : Row) (x : Bits) (T V : Nat) (c : Coin) :=
  ∃ t, Tracks (supported ids) t c.2 id [] ∧
    let w := stats ids P t c.2 x
    4*w.C + 9*(P.length + width t c.2 + w.B) ≤ 4*(2*ids.length+T)+9*V

variable {ids P : Row} {inputs : List Bits} {x : Bits} {s r j G T V e : Nat}

theorem separate {o : Wire} {p : Prog} {tests : List Bits}
    (near : ∀ d, Short ids r d → (∀ i ∈ P, d i = false) →
      add x d ∈ tests ∧ mcsp ids inputs s (add x d) ≠ mcsp ids inputs s x)
    (hx : x ∈ tests) (pass : ∀ y ∈ tests, eval o p y = mcsp ids inputs s y) :
    Separates ids P r o p x := by
  intro d hd fixed
  obtain ⟨u,v⟩ := near d hd fixed
  rwa [pass _ u,pass x hx]

theorem rare_low (nd : ids.Nodup) (ne : ids ≠ [])
    (a : Alone ids inputs s x P)
    (seeds : List Coin)
    (err : ∀ y, supported ids y → seeds.countP (fun c => runCoin c y != mcsp ids inputs s y) ≤ e)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < G^j) (pos : 1 ≤ G)
    (trial : Direct ids.length T V r G) :
    seeds.countP (fun c => decide (Cheap ids P x T V c)) ≤ volume ids.length r * e := by
  obtain ⟨tests,len,legal,hx,near⟩ := neighborhood (r := r) nd ne a
  rw [List.countP_eq_length_filter]
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨c,hc,pass⟩ := choose_seed _ tests (fun c y => runCoin c y != mcsp ids inputs s y)
    e (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e len) many)
    (fun y hy => Nat.le_trans List.filter_sublist.countP_le (err y (legal y hy)))
  obtain ⟨t,tr,cheap⟩ := of_decide_eq_true (List.mem_filter.mp hc).2
  have sep := separate (o := c.1) (p := c.2) near hx
    (fun y hy => by simpa [runCoin] using pass y hy)
  exact Nat.not_lt_of_ge cheap (gap nd tr (legal x hx) sep hr le big pos trial)

theorem survivor {t : Tap} {c : Coin} (high : ¬ Cheap ids P x T V c)
    (tr : Tracks (supported ids) t c.2 id []) (cap : P.length + width t c.2 ≤ V) :
    let w := stats ids P t c.2 x
    4*(2*ids.length+T) + 4*(O11.X c.2 - w.C) + 9*(O11.A c.2 - w.B) <
      4*S c.2 + 5*O11.A c.2 ∧
    (9*w.B ≤ 4*(O11.A c.2 + (O11.X c.2 - w.C)) → 2*ids.length+T < S c.2) := by
  have q := Nat.lt_of_not_ge (show ¬ 4*(stats ids P t c.2 x).C +
      9*(P.length + width t c.2 + (stats ids P t c.2 x).B) ≤ 4*(2*ids.length+T) + 9*V
      from fun z => high ⟨t,tr,z⟩)
  have u := counts ids P t c.2 x
  have m := (split_cost c.2).1
  dsimp only at *
  omega

end
end Audit.Anchor
