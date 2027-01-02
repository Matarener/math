import MCSPAudit.ZDirect
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

open Sampling (mcsp volume Addresses countBound all_positive count_mcsp no_period
  symmetric mcsp_zero test_list Patch)
open X7 (supported Short)

theorem witness_seed {ids : Row} {inputs : List Bits} {b s r e : Nat}
    (a : Addresses ids inputs) (bound : countBound inputs.length s < 2^(b+1))
    (room : b*r < ids.length)
    (seeds : List Coin) (small : 2*volume ids.length r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e) :
    ∃ c ∈ seeds, ∀ d, Short ids r d → ∃ x, supported ids x ∧ supported ids (add x d) ∧
      runCoin c (add x d) ≠ runCoin c x := by
  obtain ⟨Y,nd,h⟩ := all_positive a.nd inputs s
  have cap := Nat.lt_of_le_of_lt (count_mcsp (ids := ids) (inputs := inputs) (s := s)
    nd (fun x => (h x).mp)) bound
  have sep := no_period (symmetric a s) (mcsp_zero _ _ _) (fun x => (h x).mpr) cap room
  have ne : ids ≠ [] := List.ne_nil_of_length_pos (by omega)
  have empty : Patch ids [] [] (mcsp ids inputs s) := by simp [Patch]
  obtain ⟨ts,v,le⟩ := test_list a.nd ne empty sep 0
  obtain ⟨tests,checks,len,ok⟩ := Sampling.trim v
  simp only [Sampling.budget,List.length_nil,Nat.zero_mul,Nat.zero_add] at le
  obtain ⟨c,hc,pass⟩ := X7.choose_seed seeds tests (fun c x => runCoin c x != mcsp ids inputs s x)
    e (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e (Nat.le_trans len le)) small)
    (fun x hx => err x (ok x hx))
  have eq (x) (hx : x ∈ tests) : runCoin c x = mcsp ids inputs s x := by simpa using pass x hx
  refine ⟨c,hc,?_⟩
  intro d hd
  obtain ⟨x,hx,hy,q⟩ := checks.change d hd
  exact ⟨x,ok x hx,ok _ hy,by rwa [eq _ hx,eq _ hy]⟩

/-- No spectral code or affine sampling required in this regime. -/
theorem mcsp_gap {ids : Row} {inputs : List Bits} {b s r e j F t v M : Nat}
    (a : Addresses ids inputs) (bound : countBound inputs.length s < 2^(b+1))
    (room : b*r < ids.length)
    (seeds : List Coin) (small : 2*volume ids.length r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (sz : ∀ c ∈ seeds, S c.2 ≤ M)
    (paid : ∀ c ∈ seeds, ∃ tap, Tracks (supported ids) tap c.2 id [] ∧ width tap c.2 ≤ v ∧
      14*O11.A c.2 ≤ refund tap c.1 c.2 + 9*(v-width tap c.2))
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F)
    (test : Direct ids.length t v r F) : 2*ids.length+t < M := by
  obtain ⟨c,hc,wit⟩ := witness_seed a bound room seeds small err
  obtain ⟨tap,tr,u,pay⟩ := paid c hc
  have h := direct_gap (o := c.1) tr a.nd wit hr le big pos u test
  have := sz c hc
  omega

end Audit.Comp
