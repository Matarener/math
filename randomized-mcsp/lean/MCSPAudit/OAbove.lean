import MCSPAudit.OThreshold
namespace Audit.O11
open Program Cut Packing Repair
open X7 (Short cost_mono)
open Spec (projects)
open Spec.Test (Column Data)

variable {Ω A : List Bits} {ids P : Row} {js : List Column} {D : Int}
    {o : Wire} {p : Prog} {R b B r F j t h u : Nat}

theorem slack_upper {S N P k z e : Nat} (ek : e+z=k) (small : S ≤ 2*N+t) (cuts : B*j ≤ S)
    (cl : 2*N+t < B*(h+1)) (sq : 2*(2*N+t+k)*b < (u+1)*(u+1)) :
    j ≤ h ∧ slack (S+e) N (lossK (S+k) N P R b+e) ≤ t+1+2*K N P R b u+3*(k-z) := by
  have ub : root (2*(S+k)*b) ≤ u := by
    have eq := (root_bounds (2*(S+k)*b)).1
    have bound := Nat.mul_le_mul_right b (show 2*(S+k) ≤ 2*(2*N+t+k) by omega)
    apply Nat.le_of_not_gt
    intro no
    have := Nat.mul_self_le_mul_self (show u+1 ≤ root (2*(S+k)*b) by omega)
    omega
  constructor
  · apply Nat.le_of_not_gt; intro no
    have := Nat.mul_le_mul_left B (show h+1 ≤ j by omega)
    omega
  · unfold slack lossK K; omega

/-- The same fixed program satisfies Sections 3, 4, 5, 6 and the
short-period witnesses. The threshold uses no unknown program cost. -/
theorem above_two (s : Good Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared11 o p w B).flatMap addresses ⊆ ids)
    (witness : ∀ v, Short ids r v → ∃ x, eval o p (add x v) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (test : Limit ids.length P.length b R B r F t h u (arity p) (queries p) D (Spec.mass js)) :
    2*ids.length+t < (S p) := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨m,hm,price⟩ := and_count11 s d ne big pr rad ok
  obtain ⟨hc,hs,strict⟩ := test
  obtain ⟨a,v⟩ := slack_upper (P := P.length) (R := R) (split_cost p).2.1 small hm hc hs
  have col : columnBits A.length b ≤ b+1 := by unfold columnBits; split <;> omega
  have inc := cost_mono (P := P.length) (Int.le_of_lt d.pos)
    (Int.le_trans (Int.le_of_lt d.pos) d.le) col (Nat.add_le_add (Nat.add_le_add a (Nat.le_refl (arity p))) (Nat.le_refl (2*queries p))) v
  have high := Int.le_trans price (Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add (Int.le_refl _) inc) (by decide))
  exact Int.not_lt_of_ge (joint11 d.pos (xor_bound o p s.nd witness hr le power pos)
    (split_cost p).1 high small) strict


end Audit.O11
