import MCSPAudit.XTree
namespace Audit.X7
open Packing Col Classical
variable {ids : Row} {vs core : Rows} {r F : Nat}

theorem peel (inside : core ⊆ vs) (es : Row) (nd : es.Nodup)
    (ok : ∀ i ∈ es, ∃ a ∈ core, ∃ b ∈ core, Edge ids vs a b i)
    (many : F*core.length < es.length) :
    ∃ sub : Rows, sub.length ≤ core.length ∧ sub ≠ [] ∧ Thick ids vs sub F := by
  generalize hn : core.length = n
  induction n using Nat.strongRecOn generalizing core es with
  | ind n ih =>
    by_cases yes : ∀ v ∈ core, F < (es.filter (mask v)).length
    · refine ⟨core,by omega,?_,?_⟩
      · intro e; subst core
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil es (by intro h; simp [h] at many)
        obtain ⟨a,ha,_⟩ := ok i hi; contradiction
      intro v hv
      refine ⟨_,nd.filter _,yes v hv,?_⟩
      intro i hi
      obtain ⟨u,q⟩ := List.mem_filter.mp hi
      obtain ⟨a,ha,b,hb,e⟩ := ok i u
      by_cases h : v ∈ vs
      · rw [e.ends v h] at q
        by_cases va : a = v
        · subst v; exact ⟨b,hb,e⟩
        · have vb : b = v := by simpa [beq_eq_false_iff_ne.mpr va] using q
          subst v
          exact ⟨a,ha,e.mem,e.ne.symm,e.right,e.left,fun w hw =>
            (e.ends w hw).trans (Bool.xor_comm ..)⟩
      · exact False.elim (h (inside hv))
    · simp only [not_forall, Nat.not_lt] at yes
      obtain ⟨v,hv,lo⟩ := yes
      let t := es.filter (fun i => !mask v i)
      have l : (es.filter (mask v)).length + t.length = es.length := by
        simpa only [List.length_append] using (List.filter_append_perm (mask v) es).length_eq
      have len : (core.erase v).length+1 = core.length := by
        rw [List.length_erase_of_mem hv]; have := List.length_pos_of_mem hv; omega
      have o : ∀ i ∈ t, ∃ a ∈ core.erase v, ∃ b ∈ core.erase v, Edge ids vs a b i := by
        intro i hi
        obtain ⟨u,p⟩ := List.mem_filter.mp hi
        obtain ⟨a,ha,b,hb,e⟩ := ok i u
        have av : a ≠ v := by intro k; subst v; simp [e.start] at p
        have bv : b ≠ v := by intro k; subst v; simp [e.stop] at p
        exact ⟨a,(List.mem_erase_of_ne av).mpr ha,b,(List.mem_erase_of_ne bv).mpr hb,e⟩
      have h : F*(core.erase v).length < t.length := by
        rw [← len,Nat.mul_succ] at many; omega
      obtain ⟨s,u,w⟩ := ih (core.erase v).length (by omega) (List.Subset.trans List.erase_subset inside)
        t (nd.filter _) o h rfl
      exact ⟨s,by omega,w⟩

theorem graph_bound (nd : ids.Nodup) (far : Dist ids r vs) (vn : vs.Nodup)
    (j : Nat) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    (ids.filter (fun i => (column vs i).length == 2)).length ≤ F*vs.length := by
  let es := ids.filter (fun i => (column vs i).length == 2)
  have small : es.length ≤ ids.length := List.length_filter_le _ _
  by_cases large : ids.length ≤ vs.length
  · exact Nat.le_trans small (Nat.le_trans large (by simpa using Nat.mul_le_mul_right vs.length pos))
  have o : ∀ i ∈ es, ∃ a ∈ vs, ∃ b ∈ vs, Edge ids vs a b i := by
    intro i hi
    obtain ⟨mem,e⟩ := List.mem_filter.mp hi
    have pair : ∃ a b, column vs i = [a,b] := by
      cases h : column vs i with
      | nil => simp [h] at e
      | cons a l =>
        cases l with
        | nil => simp [h] at e
        | cons b t =>
          simp [h] at e
          exact ⟨a,b,by simp [e]⟩
    obtain ⟨a,b,u⟩ := pair
    have sub : [a,b] ⊆ vs := u ▸ (show column vs i ⊆ vs from List.filter_sublist.subset)
    have v : (column vs i).Nodup := vn.filter _
    rw [u] at v
    have ne : a ≠ b := by simpa using v
    have l := sub (show a ∈ [a,b] by simp)
    have m := sub (show b ∈ [a,b] by simp)
    refine ⟨a,l,b,m,mem,ne,l,m,?_⟩
    intro w hw
    have s : mask w i = true ↔ w = a ∨ w = b := by
      have p : w ∈ column vs i ↔ w ∈ [a,b] := by rw [u]
      simpa [column,hw,mask] using p
    apply Bool.eq_iff_iff.mpr
    rw [s]; simp; grind
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨s,l,n,h⟩ := peel (List.Subset.refl vs) es (nd.filter _) o many
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ n
  obtain ⟨zs,nz,su,b,_⟩ := grow nd far h j le a ha 0
  have := incl nz su
  omega
end Audit.X7
