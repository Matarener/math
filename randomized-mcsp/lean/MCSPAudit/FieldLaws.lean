import MCSPAudit.FieldIdentity
namespace Audit.C8.F512
open Inner

def one : Symbol := fun i => decide (i.val = 0)

theorem comm (x y : Symbol) : mul x y = mul y x := by
  have e : prodV (phi x) (phi y) = prodV (phi y) (phi x) := by
    funext i; simp [prodV,Bool.and_comm]
  change polar mul 0 x y = polar mul 0 y x
  rw [← local_map]
  unfold mix; rw [e]

theorem xt_zero : xt nilV = nilV := by
  funext i; simp [xt,nilV]

theorem xt_add (x y : Symbol) : xt (add x y) = add (xt x) (xt y) := by
  funext i
  simp only [xt,add]
  split
  · rfl
  · split
    · exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
          ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _
    · rfl

theorem xt_scale (b : Bool) (x : Symbol) : xt (scale b x) = scale b (xt x) := by
  cases b
  · simpa [scale,nilV] using xt_zero
  · have e (w : Symbol) : scale true w = w := by funext i; simp [scale]
    rw [e,e]

theorem xt_mul (x y : Symbol) : mul (xt x) y = xt (mul x y) := by
  suffices ∀ n, horner (xt x) y n = xt (horner x y n) from this 9
  intro n
  induction n with
  | zero => exact xt_zero.symm
  | succ n ih => rw [horner,horner,ih,xt_add,xt_scale]

theorem add_mul (x y z : Symbol) : mul (add x y) z = add (mul x z) (mul y z) := by
  suffices ∀ n, horner (add x y) z n = add (horner x z n) (horner y z n) from this 9
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [horner,horner,horner,ih,xt_add]
    funext i
    exact (show ∀ a b c d e : Bool, ((a ^^ b) ^^ (e && (c ^^ d))) =
      ((a ^^ (e && c)) ^^ (b ^^ (e && d))) by decide) _ _ _ _ _

theorem zero_mul (x : Symbol) : mul nilV x = nilV := by
  have t := add_mul nilV nilV x
  funext i
  exact (congrFun t i).trans (Bool.xor_self _)

theorem scale_mul (b : Bool) (x y : Symbol) : mul (scale b x) y = scale b (mul x y) := by
  cases b
  · simpa [scale,nilV] using zero_mul y
  · have e (w : Symbol) : scale true w = w := by funext i; simp [scale]
    rw [e,e]

theorem assoc (x y z : Symbol) : mul (mul x y) z = mul x (mul y z) := by
  rw [comm x y,comm x (mul y z)]
  suffices ∀ n, mul (horner y x n) z = horner (mul y z) x n from this 9
  intro n
  induction n with
  | zero => exact zero_mul _
  | succ n ih => rw [horner,add_mul,xt_mul,scale_mul,ih,horner]

theorem mul_one (x : Symbol) : mul x one = x := by
  have h (n : Nat) (hn : n ≤ 8) : horner x one n = nilV := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [horner,ih (by omega),xt_zero]
      have z : one ⟨8-n,by omega⟩ = false := by simp [one]; omega
      rw [z]; rfl
  unfold mul
  rw [horner,h 8 (by decide),xt_zero]
  funext i; simp [add,scale,one,nilV]
end Audit.C8.F512
