import MCSPAudit.RRTower
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}
namespace Line

abbrev Seq := Nat → Symbol
def Bound (x : Seq) (a : Nat) := ∀ i, a < i → x i = nilV
def tail (x : Seq) : Seq := fun i => x (i+1)
def sum (x y : Seq) : Seq := fun i => add (x i) (y i)
def smul (c : Symbol) (y : Seq) : Seq := fun i => mul c (y i)
def shiftP (x : Seq) : Seq
  | 0 => nilV
  | i+1 => x i
def constP (c : Symbol) : Seq
  | 0 => c
  | _+1 => nilV
def conv (x y : Seq) : Seq
  | 0 => mul (x 0) (y 0)
  | i+1 => add (mul (x 0) (y (i+1))) (conv (tail x) y i)

variable {x y : Seq} {a b : Nat}

theorem tail_bd (h : Bound x (a+1)) : Bound (tail x) a :=
  fun i e => h _ (by omega)
theorem constant_bd (c : Symbol) : Bound (constP c) 0 := by
  intro i h; cases i with
  | zero => omega
  | succ => rfl
theorem sum_bd (u : Bound x a) (v : Bound y b) : Bound (sum x y) (max a b) := by
  intro i h; rw [sum,u _ (by omega),v _ (by omega),field.zero]

theorem right_zero (u : Symbol) : mul u nilV = nilV := by rw [comm,zero_mul]
theorem left_zero (u : Symbol) : add nilV u = u := by rw [field.sum_comm,field.zero]
theorem right_add (u v w : Symbol) : mul u (add v w) = add (mul u v) (mul u w) := by
  rw [comm,add_mul,comm v,comm w]

theorem const_conv (h : Bound x 0) (y : Seq) : conv x y = smul (x 0) y := by
  funext i
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have u : Bound (tail x) 0 := fun j _ => h _ (by omega)
    rw [conv,ih u,smul,show tail x 0 = nilV from h 1 (by decide),zero_mul,field.zero]
    rfl

theorem conv_bd (p : Bound x a) (q : Bound y b) : Bound (conv x y) (a+b) := by
  induction a generalizing x with
  | zero =>
    rw [const_conv p,Nat.zero_add]
    intro i hi; rw [smul,q i hi,right_zero]
  | succ a ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [conv,q _ (by omega),right_zero,ih (tail_bd p) i (by omega),field.zero]

theorem conv_top (p : Bound x a) (q : Bound y b) :
    conv x y (a+b) = mul (x a) (y b) := by
  induction a generalizing x with
  | zero => rw [const_conv p,Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add,conv,q (a+b+1) (by omega),right_zero,left_zero,ih (tail_bd p)]
    rfl

theorem conv_sum (x y z : Seq) : conv x (sum y z) = sum (conv x y) (conv x z) := by
  funext i
  induction i generalizing x with
  | zero => exact right_add _ _ _
  | succ i ih =>
    simp only [sum,conv,ih,right_add]
    funext j
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem mul_ne {u v : Symbol} (h : u ≠ nilV) (k : v ≠ nilV) : mul u v ≠ nilV := by
  obtain ⟨w,hw⟩ := inverse _ h
  intro e
  have t := congrArg (mul w) e
  rw [← assoc,comm w u,hw,comm F512.one,mul_one,right_zero] at t
  exact k t

end Line
end Audit.C8.RR
