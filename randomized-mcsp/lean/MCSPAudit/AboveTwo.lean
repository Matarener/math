import MCSPAudit.XThreshold
namespace Audit.X7
open Program Packing Cut Repair
open Spec (projects)
open Spec.Test (Column Data)

variable {Ω A : List Bits} {ids P : Row} {js : List Column} {D : Int}
    {o : Wire} {p : List Op} {R b B r F j t h u : Nat}

theorem slack_upper {S N P : Nat} (small : S ≤ 2*N+t) (cuts : B*j ≤ S)
    (cl : 2*N+t < B*(h+1)) (sq : 2*(2*N+t)*b < (u+1)*(u+1)) :
    j ≤ h ∧ slack S N (lossK S N P R b) ≤ t+1+2*K N P R b u := by
  have ub : root (2*S*b) ≤ u := by
    have eq := (root_bounds (2*S*b)).1
    have bound := Nat.mul_le_mul_right b (show 2*S ≤ 2*(2*N+t) by omega)
    apply Nat.le_of_not_gt
    intro no
    have := Nat.mul_self_le_mul_self (show u+1 ≤ root (2*S*b) by omega)
    omega
  constructor
  · apply Nat.le_of_not_gt; intro no
    have := Nat.mul_le_mul_left B (show h+1 ≤ j by omega)
    omega
  · unfold slack lossK K; omega

/-- The same fixed program satisfies Sections 3, 4, 5, 6 and the
short-period witnesses. The threshold uses no unknown program cost. -/
theorem above_two (s : Sample Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared o p (advice w) B).flatMap addresses ⊆ ids)
    (witness : ∀ v, Short ids r v → ∃ x, run o p (add x v) ≠ run o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (test : Threshold ids.length P.length b R B r F t h u D (Spec.mass js)) :
    2*ids.length+t < p.length := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨m,hm,price⟩ := and_count s d ne big pr rad ok
  obtain ⟨hc,hs,strict⟩ := test
  obtain ⟨a,v⟩ := slack_upper (P := P.length) (R := R) small hm hc hs
  have col : columnBits A.length b ≤ b+1 := by unfold columnBits; split <;> omega
  have inc := cost_mono (P := P.length) (Int.le_of_lt d.pos)
    (Int.le_trans (Int.le_of_lt d.pos) d.le) col a v
  have high := Int.le_trans price (Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add (Int.le_refl _) inc) (by decide))
  exact Int.not_lt_of_ge (joint d.pos (program_bound o p s.nd witness hr le power pos)
    (costs o p zero).2 high small) strict

/-- Initial arbitrary truth tables, before normalization and pruning. -/
theorem source_above_two {c : List Binary}
    (s : Sample Ω A o (core o c) ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared o (core o c) (advice w) B).flatMap addresses ⊆ ids)
    (witness : ∀ v, Short ids r v → ∃ x, original o c (add x v) ≠ original o c x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (test : Threshold ids.length P.length b R B r F t h u D (Spec.mass js)) :
    2*ids.length+t < c.length := by
  obtain ⟨_,len,same⟩ := preserves o c
  refine Nat.lt_of_lt_of_le (above_two s d ne big pr rad ok ?_ hr le power pos test) len
  intro v hv
  obtain ⟨x,e⟩ := witness v hv
  exact ⟨x,by rwa [same,same]⟩
end Audit.X7
