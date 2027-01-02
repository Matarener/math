import MCSPAudit.RRCosets
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

variable (A : Pointed β R)

/-- Exact size of the one-point Riemann--Roch space, by pole orders.
No formula for the dimension is part of Pointed. -/
theorem enumerate (n : Nat) : ∃ l, EnumL A n l := by
  induction n with
  | zero =>
    obtain ⟨B,len⟩ := cardinal
    refine ⟨B.pts.map A.con,map_nd B.nd _ ?_,?_,?_⟩
    · intro c d e
      rw [← A.cterm c,e,A.cterm]
    · intro f
      constructor
      · intro h
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
        exact Nat.le_of_eq (A.c0 c)
      · intro h
        exact List.mem_map.mpr ⟨_,B.full _,(constants A h).symm⟩
    · simp [gaps,len]
  | succ n ih =>
    obtain ⟨l,nd,mem,len⟩ := ih
    by_cases hit : occurs A (n+1)
    · obtain ⟨f,hf,m⟩ := monic A hit
      let u := fun c => A.times (A.con c) f
      have e (c) : A.cf (u c) (n+1) = c := by
        unfold u; rw [A.cf_scale,m,mul_one]
      obtain ⟨r,nr,sz,all⟩ := cosets A l nd (fun x => A.cf x (n+1)) u (by
        intro x hx c
        have t : A.pole x ≤ n := (mem x).mp hx
        dsimp only
        rw [A.cf_add,e,A.above _ _ (by omega),field.sum_comm,field.zero])
      refine ⟨r,nr,?_,?_⟩
      · intro x
        rw [all]
        constructor
        · rintro ⟨y,hy,c,rfl⟩
          exact plus_bound A (Nat.le.step ((mem y).mp hy)) (scalar A c hf)
        · intro hx
          let c := A.cf x (n+1)
          refine ⟨A.plus x (u c),(mem _).mpr ?_,c,A.back _ _⟩
          exact lower A (plus_bound A hx (scalar A c hf))
            (by rw [A.cf_add,e]; exact field.char_two _)
      · rw [sz,len,gaps,if_pos hit,Nat.add_zero,← Nat.pow_succ]
        have := gap_le A n
        congr 1; omega
    · refine ⟨l,nd,?_,?_⟩
      · intro f; rw [mem]; unfold InL
        have h : A.pole f ≠ n+1 := fun e => hit ⟨f,e⟩
        omega
      · rw [len,gaps,if_neg hit]
        congr 1; omega

/-- Numerical one-point RR inequality in cardinality form. -/
theorem rr_bound {a g : Nat} (h : gaps A a ≤ g) :
    ∃ l : List R, l.Nodup ∧ (∀ f, f ∈ l ↔ InL A a f) ∧ 2^(9*(a+1-g)) ≤ l.length := by
  obtain ⟨l,d,m,z⟩ := enumerate A a
  refine ⟨l,d,m,?_⟩
  rw [z,Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 512) (by omega : a+1-g ≤ a+1-gaps A a)

/-- The dimension increases by at most the degree increment. -/
theorem upper {n a : Nat} {l r : List R} (u : EnumL A n l) (v : EnumL A (n+a) r) :
    r.length ≤ l.length * 512^a := by
  rw [u.2.2,v.2.2,← Nat.pow_add]
  have := gap_mono A (Nat.le_add_right n a)
  apply Nat.pow_le_pow_right (by decide)
  omega

end Audit.C8.RR
