import MCSPAudit.ZGain
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical
open X7 (supported Short)
open Spec.Test (Column)
open Sampling (mcsp Plan Draws domain testBound)

theorem on_tests {Ω Y tests inputs : List Bits} {ids : Row}
    {js : List Column} {d R b B r s e t H u F j M0 : Nat}
    (plan : Plan ids inputs s R r b Y tests) (draw : Draws Ω ids inputs js s (2*B+1) d)
    (big : 3 ≤ B) (ne : ids ≠ []) (seeds : List Coin)
    (small : testBound ids.length inputs.length s R r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (size : ∀ c ∈ seeds, S c.2 ≤ M0)
    (legal : ∀ c ∈ seeds, usesIn c.1 (trimmed c) ⊆ ids)
    (validTrial : ∀ c ∈ seeds, (∀ x ∈ tests, runCoin c x = mcsp ids inputs s x) →
      ∃ tap, Tracks (fun x => x ∈ tests) tap (trimmed c) id [] ∧
        Trial ids.length 0 b R B r F t H u (arity (trimmed c)) (queries (trimmed c))
          (width tap (trimmed c)) (refund tap c.1 (trimmed c)) d (Spec.mass js))
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    : 2*ids.length+t < M0 := by
  obtain ⟨c,hc,h⟩ := X7.choose_seed seeds tests (fun c x => runCoin c x != mcsp ids inputs s x)
    e (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e plan.size) small)
    (fun x hx => err x (plan.validTests x hx))
  have eq (x) (hx : x ∈ tests) : runCoin c x = mcsp ids inputs s x := by simpa using h x hx
  obtain ⟨tap,tr,test⟩ := validTrial c hc eq
  obtain ⟨liv,sz,_,ok⟩ := clean_spec c.1 c.2
  have good (x) (hx : x ∈ tests) : eval c.1 (trimmed c) x = mcsp ids inputs s x :=
    (ok x).trans (eq x hx)
  obtain ⟨_,_,valid,_⟩ := O11.freeze plan.checks draw.space.nd
    (fun x hx => (plan.exactYes x).mpr (draw.support x hx)) plan.cap
    (domain draw.coset) draw.data draw.proj hr liv good
  have ad := address_ok (legal c hc) B
  have wit (v) (hv : Short ids r v) : ∃ x, x ∈ tests ∧ add x v ∈ tests ∧
      eval c.1 (trimmed c) (add x v) ≠ eval c.1 (trimmed c) x := by
    obtain ⟨x,hx,hy,m⟩ := plan.checks.change v hv
    exact ⟨x,hx,hy,by rwa [good _ hy,good _ hx]⟩
  have bound := gain tr valid draw.data ne big draw.proj rad ad wit hr le power pos test
  exact Nat.lt_of_lt_of_le bound (Nat.le_trans sz (size _ hc))

end Audit.Comp
