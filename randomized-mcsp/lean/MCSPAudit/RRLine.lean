import MCSPAudit.RRDegree
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}
namespace Line

def monoP (k : Nat) : Poly :=
  ⟨fun i => if i = k then F512.one else nilV,k,by
    intro i h; simp [show i ≠ k by omega]⟩

theorem degree_mono (k : Nat) : deg (monoP k) = k := by
  apply deg_exact
  · intro i h; simp [monoP,show i ≠ k by omega]
  · simpa [monoP] using field.nontrivial

theorem coordinate (t : Symbol) : evP (monoP 1) t = t := by
  unfold evP; rw [degree_mono]
  change add nilV (mul t F512.one) = t
  rw [mul_one,left_zero]

theorem absorb (f : Poly) :
    timesP f (K nilV) = K nilV ∧ timesP (K nilV) f = K nilV := by
  constructor
  · have e := conv_sum f.val (K nilV).val (K nilV).val
    have z : sum (K nilV).val (K nilV).val = (K nilV).val := by
      funext i; rw [sum,zero_val,field.zero]
    rw [z] at e
    apply Subtype.ext; funext i
    rw [zero_val]
    exact (congrFun e i).trans (field.char_two _)
  · apply Subtype.ext; funext i
    rw [zero_val]
    change conv (constP nilV) _ i = _
    rw [const_conv (constant_bd _),smul,constP,zero_mul]

noncomputable def line : Pointed Symbol Poly where
  plus := plusP
  times := timesP
  con := K
  pole := deg
  cf := fun f => f.val
  ev := evP
  c0 := deg_const
  cterm := fun _ => rfl
  above := valid
  leading := lead
  cf_add := fun _ _ _ => rfl
  cf_scale := by
    intro c x n
    exact congrFun (const_conv (constant_bd c) x.val) n
  cancel := cancelP
  back := by
    intro x y; apply Subtype.ext; funext i
    change add (add (x.val i) (y.val i)) (y.val i) = x.val i
    rw [field.sum_assoc,field.char_two,field.zero]
  principal := fun x y p q =>
    deg_exact (conv_bd (valid x) (valid y)) (nz_product x y p q)
  absorbing := absorb
  domain := domainP
  ev_con := by intro c i; exact value_const (constant_bd c) i _
  ev_add := by
    intro f h t
    rw [evaluate (x := plusP f h) (sum_bd (valid f) (valid h))]
    exact (value_sum f.val h.val t _).trans (by
      rw [stable (valid f) t (Nat.le_max_left _ _),stable (valid h) t (Nat.le_max_right _ _)]
      rfl)
  ev_mul := by
    intro f h t
    rw [evaluate (x := timesP f h) (conv_bd (valid f) (valid h))]
    exact value_conv (valid f) (valid h) t
  distinct := fun i j h => ⟨monoP 1,by rwa [coordinate,coordinate]⟩

theorem no_obstructions : ObstructionBound line 0 := by
  refine ⟨fun _ => ⟨0,by decide⟩,?_⟩
  intro n x y hx hy _
  let f : Poly := ⟨fun i => add (x (i-1)) (y (i-1)),n,by
    intro i h; dsimp only; rw [hx _ (by omega),hy _ (by omega),field.zero]⟩
  exact ⟨f,fun _ => rfl⟩

theorem projective_line : Curves (fun _ => 513) (fun _ => 0) := by
  intro _
  obtain ⟨B,h⟩ := cardinal
  exact ⟨Symbol,Poly,B,line,h,no_obstructions⟩

theorem unconditional : FilteredTower (fun _ => 513) (fun _ => 0) mul :=
  filtered projective_line

end Line
end Audit.C8.RR
