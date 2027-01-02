import MCSPAudit.RRPoly
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}
namespace Line

def value (x : Seq) (t : Symbol) : Nat → Symbol
  | 0 => x 0
  | a+1 => add (x 0) (mul t (value (tail x) t a))

variable {x y : Seq} {a b : Nat}

theorem value_const (p : Bound x 0) (t : Symbol) (n : Nat) :
    value x t n = x 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : Bound (tail x) 0 := fun i _ => p _ (by omega)
    rw [value,ih h,show tail x 0 = nilV from p 1 (by decide),right_zero,field.zero]

theorem stable (p : Bound x a) (t : Symbol) (le : a ≤ b) :
    value x t b = value x t a := by
  induction a generalizing x b with
  | zero => exact value_const p t b
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => rw [value,value,ih (tail_bd p) (by omega)]

theorem value_sum (x y : Seq) (t : Symbol) (n : Nat) :
    value (sum x y) t n = add (value x t n) (value y t n) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [value,value,value,show tail (sum x y) = sum (tail x) (tail y) from rfl,
      ih,right_add,sum]
    funext j
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem value_smul (c : Symbol) (x : Seq) (t : Symbol) (n : Nat) :
    value (smul c x) t n = mul c (value x t n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [value,value,show tail (smul c x) = smul c (tail x) from rfl,ih,
      ← assoc,comm t c,assoc,right_add,smul]

theorem conv_step (x y : Seq) :
    conv x y = sum (smul (x 0) y) (shiftP (conv (tail x) y)) := by
  funext i
  cases i with
  | zero => exact (field.zero _).symm
  | succ => rfl

theorem value_conv (p : Bound x a) (q : Bound y b) (t : Symbol) :
    value (conv x y) t (a+b) = mul (value x t a) (value y t b) := by
  induction a generalizing x with
  | zero => rw [const_conv p,Nat.zero_add,value_smul]; rfl
  | succ a ih =>
    rw [conv_step,value_sum,value_smul,stable q t (Nat.le_add_left _ _),
      Nat.succ_add,value.eq_2 (shiftP _) t (a+b),shiftP,left_zero,
      show tail (shiftP (conv (tail x) y)) = conv (tail x) y from rfl,
      ih (tail_bd p),value.eq_2 x t a,add_mul,assoc]

end Line
end Audit.C8.RR
