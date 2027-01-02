import MCSPAudit.XDensity
namespace Audit.X7
open Classical Packing Program
theorem raw_rows {ids : Row} (M : Matrix) (leaf : ∀ f ∈ M.flatten, Base ids f) :
    ∃ vs : Rows, vs.length = M.length ∧ load vs ≤ M.flatten.length ∧
      ∀ x, (∀ v ∈ vs, parity x v = false) → Null M x := by
  have single (t : Forms) (h : ∀ f ∈ t, Base ids f) :
      ∃ v : Row, v.length ≤ t.length ∧ ∀ x, parity x v = val x t := by
    induction t with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons f t ih =>
      obtain ⟨v,l,e⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      rcases h f List.mem_cons_self with rfl|⟨i,_,rfl⟩
      · exact ⟨v,by simp; omega,fun x => by simp [e,val,blank]⟩
      · exact ⟨i::v,by simpa using l,fun x => by simp [parity,e,val,raw]⟩
  induction M with
  | nil => exact ⟨[],rfl,by simp [load],by simp [Null]⟩
  | cons t M ih =>
    rw [List.flatten_cons] at leaf
    obtain ⟨v,l,e⟩ := single t (fun f hf => leaf f (List.mem_append_left _ hf))
    obtain ⟨vs,len,cost,ok⟩ := ih (fun f hf => leaf f (List.mem_append_right _ hf))
    refine ⟨v::vs,by simp [len],by rw [load_cons,List.flatten_cons,List.length_append]; omega,?_⟩
    intro x hx a ha
    rcases List.mem_cons.mp ha with rfl|m
    · rw [← e]; exact hx _ List.mem_cons_self
    · exact ok x (fun u hu => hx u (List.mem_cons_of_mem _ hu)) a m

variable {ids : Row} {fs ex : Forms} {M : Matrix} {s r : Nat}
theorem raw_density (l : Layout (Heavy ids) (Base ids) s fs M ex) (nd : ids.Nodup)
    (far : Far ids r fs) (hr : 2 ≤ r) {F j : Nat} (le : 2*j ≤ r)
    (big : ids.length < F^j) (pos : 1 ≤ F) :
    3*ids.length ≤ s + (3+F)*fs.length + (1+F)*ex.length := by
  obtain ⟨vs,len,cost,ok⟩ := raw_rows M l.leaves
  have dist : Dist ids r vs := by
    intro x hx
    apply byContradiction
    intro no
    exact far x hx (l.sound x (ok x fun v hv => Bool.eq_false_iff.mpr (fun e => no ⟨v,hv,e⟩)))
  have d := density nd dist hr j le big pos
  have a := Nat.mul_le_mul_left (2+F) l.rows
  have := l.size
  rw [len] at d
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at d a ⊢
  omega

theorem input_moves (nd : ids.Nodup) (x : Bits) :
    ∃ ms, Moves ids x ms ∧ ms.length = weight ids x := by
  let t := ids.filter x
  refine ⟨t.map unitMask,⟨?_,?_⟩,by rw [List.length_map,weight,List.countP_eq_length_filter]⟩
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact ⟨i,(List.mem_filter.mp hi).1,by simp [unitMask]⟩
  · intro i
    rw [List.countP_map]
    change t.countP (fun j => j == i) ≤ _
    cases h : x i
    · rw [List.countP_eq_zero.mpr (by
        intro j hj
        have ne : j ≠ i := by
          intro e; subst j
          have := (List.mem_filter.mp hj).2
          exact Bool.noConfusion (h.symm.trans this)
        exact fun e => ne (beq_iff_eq.mp e))]
      simp
    · exact occ t (nd.filter _) i

theorem point (l : Layout (Heavy ids) (Base ids) s fs M ex) (nd : ids.Nodup)
    (far : Far ids r fs) (x : Bits) (sx : supported ids x) :
    2*weight ids x*(r+1) ≤ 2*weight ids x +
      (act M.flatten x + act ex x + act fs x)*(r+1) := by
  obtain ⟨ms,m,len⟩ := input_moves nd x
  obtain ⟨us,u,z,h⟩ := l.pack ids x ms m (by
    intro f hf
    rcases l.leaves f hf with rfl|⟨i,_,rfl⟩
    · exact ⟨fun _ _ => rfl,by simp [blank]⟩
    · exact ⟨fun _ _ => rfl,m.sep i⟩)
  have long (v : List Bits) (sub : v ⊆ us) :
      v.length*(r+1) ≤ (v.map (weight ids)).sum := by
    induction v with
    | nil => simp
    | cons d v ih =>
      obtain ⟨hd,st⟩ := List.cons_subset.mp sub
      have lo : r < weight ids d := Nat.lt_of_not_ge (fun e => far d
        ⟨by
          intro i di
          apply sx
          have p := u.sep i
          have q : 0 < us.countP (raw i) := List.countP_pos_iff.mpr ⟨d,hd,di⟩
          cases k : x i
          · rw [k] at p; exact False.elim ((Nat.not_lt_of_ge p) q)
          · rfl,
          u.touch d hd,e⟩ (z d hd))
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      have := ih st
      omega
  have hi : (us.map (weight ids)).sum ≤ weight ids x := by
    unfold weight
    rw [exchange us ids (fun d i => d i)]
    have aux (t : Row) : (t.map (fun i => us.countP (raw i))).sum ≤ t.countP x := by
      induction t with
      | nil => simp
      | cons i t ih =>
        rw [List.map_cons,List.sum_cons,List.countP_cons]
        have := u.sep i
        rw [Nat.add_comm]
        exact Nat.add_le_add ih (by cases k : x i <;> rw [k] at this <;> simpa using this)
    exact aux ids
  have t := Nat.le_trans (long us (List.Subset.refl _)) hi
  rw [len] at h
  have y := Nat.mul_le_mul_right (r+1) h
  simp only [Nat.mul_assoc,Nat.add_mul (2*us.length + act M.flatten x + act ex x),Nat.add_mul (2*us.length + act M.flatten x),Nat.add_mul (2*us.length)] at y
  rw [Nat.mul_assoc,Nat.add_mul (act M.flatten x + act ex x),Nat.add_mul (act M.flatten x)]
  omega
end Audit.X7
