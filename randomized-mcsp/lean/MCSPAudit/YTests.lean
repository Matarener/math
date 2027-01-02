import MCSPAudit.YGain
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR Comp
open Classical
open X7 (supported Short)
open Spec.Test (Column)
open Sampling (mcsp Plan Draws domain testBound)

theorem on_testsA {Ω Y tests inputs : List Bits} {ids : Row}
    {js : List Column} {d R b B r s e t H u F j M0 : Nat}
    (plan : Plan ids inputs s R 2 b Y tests) (draw : Draws Ω ids inputs js s (2*B+1) d)
    (big : 3 ≤ B) (ne : ids ≠ []) (seeds : List Coin)
    (small : (testBound ids.length inputs.length s R 2 + Sampling.volume ids.length r) * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (size : ∀ c ∈ seeds, S c.2 ≤ M0)
    (legal : ∀ c ∈ seeds, usesIn c.1 (trimmed c) ⊆ ids)
    (validTrial : ∀ c ∈ seeds, (∀ x ∈ tests, runCoin c x = mcsp ids inputs s x) →
      ∀ x ∈ Y, ∀ J : Row, J.length ≤ b →
      ∃ tap, Tracks (supported ids) tap (trimmed c) id [] ∧
        TrialA ids.length 0 b R B r F t H u (arity (trimmed c)) (queries (trimmed c))
          (J.length + width tap (trimmed c)) (creditA ids J tap (trimmed c) x) d (Spec.mass js))
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    : 2*ids.length+t < M0 := by
  have ny : Y ≠ [] := List.ne_nil_of_mem ((plan.exactYes zero).mpr (Sampling.mcsp_zero _ _ _))
  obtain ⟨x,hx,J,l,solo⟩ := teach ny plan.cap
  have a : Alone ids inputs s x J := ⟨(plan.exactYes x).mp hx,fun y hy =>
    solo y ((plan.exactYes y).mpr hy)⟩
  obtain ⟨ball,szBall,legalBall,hb,near⟩ := neighborhood (r := r) draw.space.nd ne a
  have len : (tests ++ ball).length ≤ testBound ids.length inputs.length s R 2 +
      Sampling.volume ids.length r := by
    rw [List.length_append]
    exact Nat.add_le_add plan.size szBall
  obtain ⟨c,hc,h⟩ := X7.choose_seed seeds (tests ++ ball)
    (fun c x => runCoin c x != mcsp ids inputs s x)
    e (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e len) small)
    (fun y hy => err y ((List.mem_append.mp hy).elim (plan.validTests y) (legalBall y)))
  have eq (y) (hy : y ∈ tests) : runCoin c y = mcsp ids inputs s y := by
    simpa using h y (List.mem_append_left ball hy)
  obtain ⟨tap,tr,test⟩ := validTrial c hc eq x hx J l
  obtain ⟨liv,sz,_,ok⟩ := clean_spec c.1 c.2
  have good (x) (hx : x ∈ tests) : eval c.1 (trimmed c) x = mcsp ids inputs s x :=
    (ok x).trans (eq x hx)
  obtain ⟨_,_,valid,_⟩ := O11.freeze plan.checks draw.space.nd
    (fun x hx => (plan.exactYes x).mpr (draw.support x hx)) plan.cap
    (domain draw.coset) draw.data draw.proj (by decide) liv good
  have ad := address_ok (legal c hc) B
  have sep := separate (o := c.1) (p := trimmed c) near hb (by
    intro y hy
    apply (ok y).trans
    simpa [runCoin] using h y (List.mem_append_right tests hy))
  have strong := gainA tr valid draw.data ne big draw.proj rad ad
    (legalBall x hb) sep hr le power pos test
  exact Nat.lt_of_lt_of_le strong (Nat.le_trans sz (size _ hc))

end Audit.Anchor
