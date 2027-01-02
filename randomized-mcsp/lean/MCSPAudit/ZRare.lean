import MCSPAudit.ZRandom
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

open Sampling (mcsp volume Addresses countBound)
open X7 (supported Short)

theorem net_gap {U tap p o ids r j G t V} (tr : Tracks U tap p id [])
    (nd : ids.Nodup)
    (wit : ∀ d, Short ids r d → ∃ x, U x ∧ U (add x d) ∧ eval o p (add x d) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < G^j) (pos : 1 ≤ G)
    (test : Direct ids.length t V r G) :
    4*(2*ids.length+t) + refund tap o p + 9*V <
      4*S p + 14*O11.A p + 9*width tap p := by
  have a := obstruction test (xor_tight o p nd tr wit hr le big pos)
  have h := (price tap o (fun _ => o) p).1
  have e := (split_cost p).1
  unfold refund
  omega

def Low (ids : Row) (t V : Nat) (c : Coin) :=
  ∃ tap, Tracks (supported ids) tap c.2 id [] ∧
    4*S c.2 + 14*O11.A c.2 + 9*width tap c.2 ≤
      4*(2*ids.length+t) + refund tap c.1 c.2 + 9*V

/-- No common width bound, rank certificate, or per-seed refund condition.
The seed list may contain repeated elements. -/
theorem rare {ids : Row} {inputs : List Bits} {b s r e j G t V : Nat}
    (a : Addresses ids inputs) (bound : countBound inputs.length s < 2^(b+1))
    (room : b*r < ids.length)
    (seeds : List Coin)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < G^j) (pos : 1 ≤ G)
    (test : Direct ids.length t V r G) :
    seeds.countP (fun c => decide (Low ids t V c)) ≤ 2*volume ids.length r * e := by
  rw [List.countP_eq_length_filter]
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨c,hc,wit⟩ := witness_seed a bound room _ many
    (fun x hx => Nat.le_trans List.filter_sublist.countP_le (err x hx))
  obtain ⟨tap,tr,low⟩ := of_decide_eq_true (List.mem_filter.mp hc).2
  exact Nat.not_lt_of_ge low (net_gap (o := c.1) tr a.nd wit hr le big pos test)

end Audit.Comp
