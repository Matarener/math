import MCSPAudit.ZTrial
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical
open X7 (Short cost_mono)
open Spec (projects)
open Spec.Test (Column Data)

variable {Ω A : List Bits} {ids P : Row} {js : List Column} {D : Int}
    {o : Wire} {p : Prog} {R b B r F j t h u : Nat}

theorem gain {U tap} (tr : Tracks U tap p id []) (s : Good Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared11 o p w B).flatMap addresses ⊆ ids)
    (witness : ∀ v, Short ids r v → ∃ x, U x ∧ U (add x v) ∧ eval o p (add x v) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (test : Trial ids.length P.length b R B r F t h u (arity p) (queries p)
      (width tap p) (refund tap o p) D (Spec.mass js)) :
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
  have bd := xor_tight o p s.nd tr witness hr le power pos
  have paid : 4*keepX p zero + 9*portsKept tap o p zero + refund tap o p ≤
      4*X p + 9*(2*O11.A p + width tap p + 1) := by
    have := (Comp.price tap o (fun _ => o) p).1
    unfold refund
    omega
  exact Int.not_lt_of_ge (pool_cost d.pos bd paid (split_cost p).1 high small) strict

end Audit.Comp
