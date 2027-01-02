import MCSPAudit.RRLine
import MCSPAudit.RRSubring
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}
namespace Line

/-- The cusp subalgebra F[T²,T³]. This is a test with a real gap,
not a claim about the geometric genus of the normalization. -/
def cuspMember (x : Poly) := x.val 1 = nilV

theorem square_inj {x y : Symbol} (e : mul x x = mul y y) : x = y := by
  have z : mul (add x y) (add x y) = nilV := by
    rw [add_mul,right_add,right_add,e,comm x y,field.sum_comm (mul y x) (mul y y),field.char_two]
  by_cases h : add x y = nilV
  · exact add_eq h
  · exact (mul_ne h h z).elim

theorem cusp_closed : Closed line cuspMember where
  constants := fun c => rfl
  plus := by
    intro x y p q
    change add (x.val 1) (y.val 1) = nilV
    rw [show x.val 1 = nilV from p,show y.val 1 = nilV from q,field.zero]
  times := by
    intro x y p q
    change add (mul (x.val 0) (y.val 1)) (mul (x.val 1) (y.val 0)) = nilV
    rw [show x.val 1 = nilV from p,show y.val 1 = nilV from q,right_zero,zero_mul,field.zero]
  sep := by
    intro i j h
    refine ⟨line.times (monoP 1) (monoP 1),?_,?_⟩
    · change add (mul nilV F512.one) (mul F512.one nilV) = nilV
      rw [zero_mul,right_zero,field.zero]
    · have u (t) : line.ev (monoP 1) t = t := coordinate t
      rw [line.ev_mul,line.ev_mul,u,u]
      exact fun e => h (square_inj e)

noncomputable def cusp := restrict line cusp_closed

theorem first_gap : ¬ occurs cusp 1 := by
  rintro ⟨f,h⟩
  have t := cusp.leading f (by rw [h]; exact f.property)
  rw [t,cusp.c0] at h; contradiction

theorem only_gap (n : Nat) : gaps cusp (n+1) = 1 := by
  induction n with
  | zero => rw [gaps,if_neg first_gap,gaps]
  | succ n ih =>
    have h : occurs cusp (n+1+1) :=
      ⟨⟨monoP (n+1+1),by simp [cuspMember,monoP]⟩,degree_mono _⟩
    rw [gaps,ih,if_pos h]

theorem cusp_count (n : Nat) :
    ∃ l, EnumL cusp (n+1) l ∧ l.length = 512^(n+1) := by
  obtain ⟨l,h⟩ := enumerate cusp (n+1)
  exact ⟨l,h,by rw [h.2.2,only_gap,Nat.add_sub_cancel]⟩

theorem cusp_tower : FilteredTower (fun _ => 513) (fun _ => 1) mul := by
  intro _
  obtain ⟨B,h⟩ := cardinal
  exact ⟨Symbol,B,h,⟨layers cusp B 1 (by rw [h]; exact Nat.le_of_eq (only_gap 510))⟩⟩

end Line
end Audit.C8.RR
