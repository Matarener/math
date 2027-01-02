import MCSPAudit.FieldMasks
namespace Audit.C8.F512
open Inner

/-- Multiplication by T modulo T^9 + T^4 + 1 in the polynomial basis.
The lost coefficient of T^9 goes to positions 0 and 4. -/
def xt (x : Symbol) (i : Fin 9) : Bool :=
  if h : i.val = 0 then x 8 else
    if i.val = 4 then x 3 ^^ x 8 else x ⟨i.val-1,by omega⟩

/-- Horner evaluation of x times the high coefficients of y. -/
def horner (x y : Symbol) : Nat → Symbol
  | 0 => nilV
  | n+1 => add (xt (horner x y n)) (scale (y ⟨8-n,by omega⟩) x)

def mul (x y : Symbol) := horner x y 9

def xtN (x : Nine) (i : Fin 9) : Nat :=
  if h : i.val = 0 then x 8 else
    if i.val = 4 then x 3 ^^^ x 8 else x ⟨i.val-1,by omega⟩

def hornerN (x y : Nine) : Nat → Nine
  | 0 => fun _ => 0
  | n+1 => fun i => xtN (hornerN x y n) i ^^^ (y ⟨8-n,by omega⟩ &&& x i)

def mulN (x y : Nine) := hornerN x y 9

theorem xt_ok (k : Nat) (x : Nine) : atBit k (xtN x) = xt (atBit k x) := by
  funext i
  simp only [atBit,xtN,xt]
  split
  · rfl
  · split <;> simp [Nat.testBit_xor]

theorem horner_ok (k : Nat) (x y : Nine) (n : Nat) :
    atBit k (hornerN x y n) = horner (atBit k x) (atBit k y) n := by
  induction n with
  | zero => funext i; simp [atBit,hornerN,horner,nilV]
  | succ n ih =>
    rw [hornerN,horner,← ih,← xt_ok]
    funext i
    simp only [atBit,add,scale,Nat.testBit_xor,Nat.testBit_and]

theorem mul_ok (k : Nat) (x y : Nine) :
    atBit k (mulN x y) = mul (atBit k x) (atBit k y) := horner_ok _ _ _ 9

def powN : Nat → Nine → Nine
  | 0, x => x
  | n+1, x => mulN (powN n x) (powN n x)

theorem pow_ok (k n : Nat) (x : Nine) :
    atBit k (powN n x) = frob mul n (atBit k x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powN,mul_ok,ih,frob]

def rhs (t : Fin 5) (x y : Nine) : Nine :=
  if t.val = 0 then mulN x y else
    fun i => mulN x (powN t.val y) i ^^^ mulN y (powN t.val x) i

theorem right_ok (k : Nat) (t : Fin 5) (x y : Nine) :
    atBit k (rhs t x y) = polar mul t (atBit k x) (atBit k y) := by
  unfold rhs polar
  split
  · exact mul_ok _ _ _
  · rw [← pow_ok,← pow_ok,← mul_ok,← mul_ok]
    funext i; simp [atBit,add,Nat.testBit_xor]
end Audit.C8.F512
