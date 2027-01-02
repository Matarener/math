import MCSPAudit.Section3
namespace Audit.Packing
open Cut Program Repair Guards

theorem identity (o : Wire) (p : List Op) (ids : List Nat) (live : Live o p)
    (nd : ids.Nodup) (used : ∀ i ∈ ids, 0 < consumers o i p) :
    ∃ fs : List Signal, ids.length + fs.length = p.length + 1 ∧
      ∀ x y, run o p x = run o p y →
        dist ids x y + weighted fs x y = two false p x y + 2*two true p x y + L p x y := by
  obtain ⟨fs,len,h⟩ := wires o p live ids nd used
  refine ⟨fs,len,?_⟩
  intro x y e
  have q := h x y
  rw [e,show diff (run o p y) (run o p y) = 0 by simp [diff],incidence_split] at q
  omega

/-- Sensitivity witnesses concern the supplied truth tables. The counted losses
and gate count refer to their live normalization. -/
theorem source_expectation (o : Wire) (c : List Binary) (Ω A : List Bits) (ids P : List Nat)
    (R b : Nat) (pos : 0 < Ω.length) (nd : ids.Nodup)
    (witness : ∀ i ∈ ids, ∃ a b, (∀ j, j ≠ i → a j = b j) ∧ original o c a ≠ original o c b)
    (dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids)
    (fair : Balanced Ω ids) (sub : Ω ⊆ A) (accept : ∀ x ∈ Ω, original o c x = true)
    (nearby : ShortLocal A ids P R (fun x => original o c x = true)) (cap : A.length < 2^(b+1)) :
    let q := core o c
    let k := lossK q.length ids.length P.length R b
    q.length ≤ c.length ∧ (∀ x, run o q x = original o c x) ∧
    Sample Ω A o q ids P R b ∧
    2*ids.length ≤ q.length + 1 + 2*k ∧
    2*pairSum Ω (L q) ≤ Ω.length*(Ω.length*slack q.length ids.length k) := by
  obtain ⟨live,len,e⟩ := preserves o c
  have used : ∀ i ∈ ids, 0 < consumers o i (core o c) := by
    intro i hi
    obtain ⟨a,b,h,ne⟩ := witness i hi
    apply Nat.pos_of_ne_zero
    intro z
    exact ne ((e a).symm.trans ((unused o _ i a b z h).trans (e b)))
  have h : Sample Ω A o (core o c) ids P R b := by
    refine ⟨pos,live,nd,used,dom,fair,sub,fun x hx => (e x).trans (accept x hx),?_,cap⟩
    constructor
    intro a ha b le eq fixed ok
    exact nearby.step a ha b le eq fixed ((e b).symm.trans ok)
  exact ⟨len,e,h,expectation h⟩
end Audit.Packing
