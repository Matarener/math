import MCSPAudit.CodeInner
namespace Audit.C8.Inner
open Classical
variable {β : Type} {μ : Twists}
noncomputable def nz (x : Outer β) (i : β) := decide (slice x i ≠ nilV)

/-- A symbol is nonzero only if its binary block is nonzero. -/
theorem count_blocks (l : List β) (r : Change μ) (x : Vec (β × Fin 45)) (t : Fin 5) :
    l.countP (nz (unpack r x t)) ≤
      (l.flatMap (fun i => (finGrid 45).pts.map (fun k => (i,k)))).countP x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.countP_cons,List.flatMap_cons,List.countP_append,List.countP_map,Nat.add_comm]
    apply Nat.add_le_add _ ih
    split
    next h =>
      apply List.countP_pos_iff.mpr
      apply byContradiction
      intro no
      have e : slice x i = nilV := by
        funext j; exact Bool.eq_false_iff.mpr (fun k => no ⟨j,(finGrid 45).full j,k⟩)
      have p : slice (unpack r x t) i = r.read (slice x i) t := rfl
      rw [e,r.zero] at p
      exact (of_decide_eq_true h) p
    · omega

theorem binary_distance {C W : Outer β → Prop} (r : Change μ) (B : Grid β) (d : Nat)
    (sp : Space W) (closed : ∀ x y, C x → C y → ∀ t, W (twist (μ t) x y))
    (dist : ∀ x, W x → x ≠ nilV → d ≤ B.pts.countP (nz x)) :
    Apart (cross B (finGrid 45)).pts (binary C) d := by
  intro x hx h
  obtain ⟨⟨i,j⟩,v⟩ := h
  have a : ∃ t, unpack r x t ≠ nilV := by
    apply byContradiction
    intro no
    have z := r.faithful (slice x i) (by
      intro t
      have e : unpack r x t = nilV := by
        apply byContradiction; exact fun h => no ⟨t,h⟩
      exact funext (fun k => congrFun e (i,k)))
    exact Bool.noConfusion ((congrFun z j).symm.trans v)
  obtain ⟨t,u⟩ := a
  exact Nat.le_trans (dist _ (components r sp closed hx t) u) (count_blocks _ r x t)

/-- External evaluation-space input. C is the evaluation at degree a.
W is a common ambient space at degree 17a. Only its symbol distance
and the inclusion of the five twisted products are required. -/
def Evaluations (P g : Nat → Nat) (μ : Twists) :=
  ∀ i a, g i ≤ a → 17*a < P i - 1 →
    ∃ (β : Type) (B : Grid β) (C W : Outer β → Prop),
      B.pts.length = P i-1 ∧ Space C ∧ Space W ∧ Dim C (9*(a+1-g i)) ∧
      (∀ x y, C x → C y → ∀ t, W (twist (μ t) x y)) ∧
      (∀ x, W x → x ≠ nilV → P i-1-17*a ≤ B.pts.countP (nz x))

theorem concatenate {P g : Nat → Nat} (r : Change μ) (a : Evaluations P g μ) :
    Proposition15 P g := by
  intro i z lo hi
  obtain ⟨β,B,C,W,len,sp,sw,dim,closed,dist⟩ := a i z lo hi
  refine ⟨β × Fin 45,cross B (finGrid 45),binary C,?_,
    binary_space sp,binary_dim dim,binary_distance r B _ sw closed dist⟩
  rw [cross_size,len,show (finGrid 45).pts.length = 45 from List.length_finRange,Nat.mul_comm]
end Audit.C8.Inner
