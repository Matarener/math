import MCSPAudit.IAddress
import MCSPAudit.ICost
import MCSPAudit.IRank
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

open Spec.Test (Column)
open Sampling (mcsp Plan Draws domain testBound)

theorem on_tests {Ω Y tests inputs : List Bits} {ids : Row}
    {js : List Column} {d R b B r s e t w H u F j M D M0 : Nat}
    (plan : Plan ids inputs s R r b Y tests) (draw : Draws Ω ids inputs js s (2*B+1) d)
    (big : 3 ≤ B) (ne : ids ≠ []) (seeds : List Coin)
    (small : testBound ids.length inputs.length s R r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (size : ∀ c ∈ seeds, S c.2 ≤ M0)
    (cover : ∀ c ∈ seeds, (∀ x ∈ tests, runCoin c x = mcsp ids inputs s x) →
      ∃ C, List.length C ≤ M ∧ Schedule (fun x => x ∈ tests) D C c.2 id [])
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (test : X7.Threshold ids.length 0 b R B r F (t+w) H u d (Spec.mass js))
    (bill : Budget D M w) : 2*ids.length+t < M0 := by
  obtain ⟨c,hc,h⟩ := X7.choose_seed seeds tests (fun c x => runCoin c x != mcsp ids inputs s x)
    e (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e plan.size) small)
    (fun x hx => err x (plan.validTests x hx))
  have eq (x) (hx : x ∈ tests) : runCoin c x = mcsp ids inputs s x := by simpa using h x hx
  obtain ⟨C,len,cv⟩ := cover c hc eq
  obtain ⟨z,a⟩ := IR.reduce ne plan.validTests c cv
  obtain ⟨liv,sz,_,ok⟩ := clean_spec z.1 z.2
  have good (x) (hx : x ∈ tests) : eval z.1 (trimmed z) x = mcsp ids inputs s x :=
    (ok x).trans ((a.same x hx).trans (eq x hx))
  obtain ⟨_,_,valid,wit⟩ := O11.freeze plan.checks draw.space.nd
    (fun x hx => (plan.exactYes x).mpr (draw.support x hx)) plan.cap
    (domain draw.coset) draw.data draw.proj hr liv good
  have ad := address_ok (List.Subset.trans (clean_uses _ _) a.legal) B
  have limit := pass a len draw.data.pos draw.data.le bill test
  have bound := O11.above_two valid draw.data ne big draw.proj rad ad wit hr le power pos limit
  rw [a.size] at sz
  exact Nat.lt_of_lt_of_le bound (Nat.le_trans sz (size _ hc))

end Audit.IR
