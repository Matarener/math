import MCSPAudit.YTrial
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR Comp
open Classical
open X7 (Short cost_mono)
open Spec (projects)
open Spec.Test (Column Data)

variable {Ω A : List Bits} {ids P : Row} {js : List Column} {D : Int}
    {o : Wire} {p : Prog} {R b B r F j t h u : Nat}

theorem gainA {J x tap} (tr : Tracks (X7.supported ids) tap p id []) (s : Good Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared11 o p w B).flatMap addresses ⊆ ids)
    (hx : X7.supported ids x) (sep : Separates ids J r o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (test : TrialA ids.length P.length b R B r F t h u (arity p) (queries p)
      (J.length + width tap p) (creditA ids J tap p x) D (Spec.mass js)) :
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
  have bd := bound s.nd tr hx sep hr le power pos
  have paid := Nat.le_of_eq (priceA ids J tap p x)
  exact Int.not_lt_of_ge (poolA d.pos bd paid (split_cost p).1 high small) strict

end Audit.Anchor
