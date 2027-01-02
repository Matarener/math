import MCSPAudit.RREval
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}
namespace Line

abbrev Poly := {x : Seq // ∃ n, Bound x n}

noncomputable def deg (x : Poly) := choose (Guards.minimum x.property)
theorem valid (x : Poly) : Bound x.val (deg x) := (choose_spec (Guards.minimum x.property)).1
theorem least (x : Poly) {n} (h : Bound x.val n) : deg x ≤ n :=
  (choose_spec (Guards.minimum x.property)).2 n h

def K (c : Symbol) : Poly := ⟨constP c,0,constant_bd c⟩
def plusP (x y : Poly) : Poly := ⟨sum x.val y.val,_,sum_bd (valid x) (valid y)⟩
def timesP (x y : Poly) : Poly := ⟨conv x.val y.val,_,conv_bd (valid x) (valid y)⟩
noncomputable def evP (x : Poly) (t : Symbol) := value x.val t (deg x)

theorem deg_const (c : Symbol) : deg (K c) = 0 :=
  Nat.eq_zero_of_le_zero (least _ (constant_bd c))

theorem lead (x : Poly) (e : x.val (deg x) = nilV) : x = K nilV := by
  have z : deg x = 0 := by
    have h := least x (n := deg x - 1) (by
      intro i hi
      by_cases he : i = deg x
      · rwa [he]
      · exact valid x i (by omega))
    omega
  apply Subtype.ext; funext i
  cases i with
  | zero => rw [z] at e; exact e
  | succ n => exact valid x (n+1) (by omega)

theorem deg_exact {x : Poly} {a : Nat} (b : Bound x.val a) (h : x.val a ≠ nilV) :
    deg x = a := by
  have u := least _ b
  have v : ¬ deg x < a := fun w => h (valid x a w)
  omega

theorem nz_product (x y : Poly) (p : x ≠ K nilV) (q : y ≠ K nilV) :
    (timesP x y).val (deg x+deg y) ≠ nilV := by
  change conv x.val y.val _ ≠ nilV
  rw [conv_top (valid x) (valid y)]
  exact mul_ne (fun e => p (lead x e)) (fun e => q (lead y e))

theorem zero_val (n : Nat) : (K nilV).val n = nilV := by cases n <;> rfl

theorem cancelP (x y : Poly) : plusP x y = K nilV ↔ x = y := by
  constructor
  · intro e
    apply Subtype.ext; funext i; apply add_eq
    change (plusP x y).val i = _
    rw [e,zero_val]
  · rintro rfl
    apply Subtype.ext; funext i; rw [zero_val]; exact field.char_two _

theorem domainP (f x y : Poly) (p : f ≠ K nilV) (e : timesP f x = timesP f y) : x = y := by
  have t : timesP f (plusP x y) = K nilV := by
    rw [show timesP f (plusP x y) = plusP (timesP f x) (timesP f y) from
      Subtype.ext (conv_sum f.val x.val y.val),e]
    exact (cancelP _ _).mpr rfl
  apply (cancelP _ _).mp
  apply byContradiction
  intro q
  have h := nz_product f (plusP x y) p q
  rw [t,zero_val] at h; contradiction

theorem evaluate {x : Poly} {a} (p : Bound x.val a) (t : Symbol) :
    evP x t = value x.val t a := (stable (valid x) t (least x p)).symm

end Line
end Audit.C8.RR
