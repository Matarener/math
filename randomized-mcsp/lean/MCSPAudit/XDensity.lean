import MCSPAudit.XGraph
namespace Audit.X7
open Packing Col

theorem unique_rows (vs : Rows) :
    ∃ t : Rows, t.Nodup ∧ t.length ≤ vs.length ∧ load t ≤ load vs ∧ vs ⊆ t := by
  induction vs with
  | nil => exact ⟨[],by simp⟩
  | cons v vs ih =>
    obtain ⟨t,n,l,k,sub⟩ := ih
    rw [List.length_cons,load_cons]
    by_cases m : v ∈ t
    · exact ⟨t,n,by omega,by omega,List.cons_subset.mpr ⟨m,sub⟩⟩
    · exact ⟨v::t,List.nodup_cons.mpr ⟨m,n⟩,by simp; omega,by rw [load_cons]; omega,
        List.cons_subset_cons _ sub⟩

theorem columns {ids vs r} (nd : List.Nodup ids) (far : Dist ids r vs) (hr : 2 ≤ r) :
    (ids.map (column vs)).Nodup ∧ [] ∉ ids.map (column vs) := by
  have closed : Closed vs ids [zero] := by
    have test (es : Row) (sub : es ⊆ ids) (len : es.length ≤ r) (x : Bits)
        (eq : x = mask es) (h : Agree zero x vs) : x ∈ [zero] := by
      simp only [List.mem_singleton]
      subst x
      funext i
      apply force_zero nd far sub len
      intro v hv
      rw [← transpose,← h v hv]
      clear hv
      induction v <;> simp_all [parity,zero]
    constructor
    · intro x hx i hi u
      simp at hx; subst x
      exact test [i] (by simp [hi]) (by simp; omega) _ (by
        funext j; simp [Col.flip,zero,mask,coeff,parity]; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)) u
    · intro x hx i hi j hj u
      simp at hx; subst x
      exact test [i,j] (by simp [hi,hj]) hr _ (by
        funext k
        have e (a b : Nat) : (a == b) = (b == a) := Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
        simp only [Col.flip,zero,mask,coeff,parity,e i k,e j k,Bool.xor_false,Bool.false_xor]) u
  obtain ⟨ys,s,l,a,b⟩ := thin vs ids nd [zero] ⟨_,List.mem_cons_self⟩ closed 0 (by decide)
  have e : ys = ids := s.eq_of_length_le (by omega)
  rw [e] at a b; exact ⟨a,b⟩

theorem volume3 (vs : Rows) (ids : Row) (nz : [] ∉ ids.map (column vs)) :
    3*ids.length ≤ volume vs ids +
      2*(ids.filter (fun i => (column vs i).length == 1)).length +
      (ids.filter (fun i => (column vs i).length == 2)).length := by
  induction ids with
  | nil => simp
  | cons i t ih =>
    simp at nz
    have lo : 0 < (column vs i).length := Nat.pos_of_ne_zero (fun e => nz.1 (List.eq_nil_of_length_eq_zero e))
    have q := ih (by simpa using nz.2)
    unfold volume at *
    simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
    split <;> split <;> simp_all only [beq_iff_eq,List.length_cons] <;> omega

theorem density {ids r vs F} (nd : List.Nodup ids) (far : Dist ids r vs)
    (hr : 2 ≤ r) (j : Nat) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    3*ids.length ≤ load vs + (2+F)*vs.length := by
  obtain ⟨t,n,l,k,sub⟩ := unique_rows vs
  have e : Dist ids r t := by
    intro x h
    obtain ⟨v,hv,q⟩ := far x h
    exact ⟨v,sub hv,q⟩
  obtain ⟨dis,nz⟩ := columns nd e hr
  let u := ids.filter (fun i => (column t i).length == 1)
  have un : (u.map (column t)).Nodup := (List.filter_sublist.map _).nodup dis
  have us : u.map (column t) ⊆ t.map (fun v => [v]) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp (List.mem_filter.mp hi).2)
    have m : v ∈ column t i := by simp [hv]
    exact List.mem_map.mpr ⟨v,(List.mem_filter.mp m).1,hv.symm⟩
  have q := incl un us
  rw [List.length_map,List.length_map] at q
  have := volume3 t ids nz
  have := volume_le t ids nd
  have := graph_bound nd e n j le big pos
  have := Nat.mul_le_mul_left F l
  rw [Nat.add_mul]
  unfold u at q
  omega
end Audit.X7
