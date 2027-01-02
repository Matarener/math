import MCSPAudit.CodePad
namespace Audit.C8
variable {α β : Type}

theorem tensor_power (E : Code α β) (A : Grid α) (B : Grid β)
    {d : Nat} (dist : Apart B.pts (image E) d) (le : A.pts.length ≤ B.pts.length)
    (h : Nat) (pos : 1 ≤ h) :
    ∃ (γ δ : Type) (C : Grid γ) (T : Grid δ) (G : Code γ δ),
      C.pts.length = A.pts.length^h ∧ T.pts.length = B.pts.length^h ∧
      Apart T.pts (image G) (d^h) ∧ Cost G (h*A.pts.length*B.pts.length^h) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases z : h = 0
    · subst h
      exact ⟨α,β,A,B,E,by simp,by simp,by simpa using dist,
        by simpa [Nat.mul_comm] using dense E A B⟩
    obtain ⟨γ,δ,C,T,G,x,y,u,v⟩ := ih (by omega)
    refine ⟨γ × α,δ × β,cross C A,cross T B,tensor G E,?_,?_,?_,?_⟩
    · rw [cross_size,x,Nat.pow_succ]
    · rw [cross_size,y,Nat.pow_succ]
    · rw [Nat.pow_succ]; exact tensor_distance C T B u dist
    · apply cost_up (tensor_cost T A v (dense E A B))
      rw [y,Nat.pow_succ,Nat.succ_mul,Nat.add_mul]
      apply Nat.add_le_add
      · have k := Nat.mul_le_mul_right (h*A.pts.length*B.pts.length^h) le
        exact Nat.le_trans k (Nat.le_of_eq (by grind))
      · exact Nat.le_of_eq (by grind)

/-- A code with exactly m information coordinates. Unused array positions
are padded with zero without introducing additional XOR gates. -/
theorem array {n m d h : Nat} (E : Code (Fin n) β) (B : Grid β)
    (dist : Apart B.pts (image E) d) (le : n ≤ B.pts.length)
    (pos : 1 ≤ h) (fit : m ≤ n^h) :
    ∃ (δ : Type) (T : Grid δ) (G : Code (Fin m) δ),
      T.pts.length = B.pts.length^h ∧ Apart T.pts (image G) (d^h) ∧
      Cost G (h*n*B.pts.length^h) := by
  have sz : (finGrid n).pts.length = n := List.length_finRange
  obtain ⟨γ,δ,C,T,G,x,y,u,v⟩ := tensor_power E (finGrid n) B dist (by rwa [sz]) h pos
  rw [sz] at x v
  obtain ⟨e⟩ := fits_grid (m := m) C (by omega)
  exact ⟨δ,T,pad e G,y,pad_dist e u,pad_cost e v⟩

theorem rounding (m h : Nat) (pm : 1 ≤ m) (ph : 1 ≤ h) :
    ∃ n : Nat, 1 ≤ n ∧ m ≤ n^h ∧ (n-1)^h < m ∧ n^h ≤ 2^h*m := by
  have a : ∃ n : Nat, m ≤ n^h :=
    ⟨m,by simpa using Nat.pow_le_pow_right pm ph⟩
  obtain ⟨n,b,c⟩ := Guards.minimum a
  have pn : 1 ≤ n := by
    by_cases z : n = 0
    · rw [z,Nat.zero_pow (by omega)] at b; omega
    · omega
  have k : (n-1)^h < m := Nat.lt_of_not_ge (fun e => by have := c _ e; omega)
  refine ⟨n,pn,b,k,?_⟩
  by_cases e : n = 1
  · rw [e,Nat.one_pow]; exact Nat.le_trans pm (by
      have w : 1 ≤ 2^h := Nat.pow_pos (by decide)
      simpa using Nat.mul_le_mul_right m w)
  have q := Nat.pow_le_pow_left (show n ≤ 2*(n-1) by omega) h
  rw [Nat.mul_pow] at q
  exact Nat.le_trans q (Nat.mul_le_mul_left _ (Nat.le_of_lt k))
end Audit.C8
