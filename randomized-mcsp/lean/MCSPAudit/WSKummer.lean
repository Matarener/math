import MCSPAudit.WSRows
namespace Audit.C8.WS
open RR Inner F512 Classical
variable {β R : Type}

/-- B=Tr4(u)+1 has degree 8, A=Tr5(u) has degree 16.
The exponent of B clears all possible finite poles of x^r. -/
def clearB (r : Nat) := (32*r+510)/511
def weight (r : Nat) := 4088*clearB r - 240*r

theorem clears (r : Nat) : 32*r ≤ 511*clearB r ∧ 240*r ≤ 4088*clearB r := by
  unfold clearB; omega

theorem edge : clearB 16 = 2 ∧ weight 16 = 4336 ∧ 511*1 < 32*16 := by decide

/-- Local data at the places of the first Kummer step. Orders of
polynomials in u are nonnegative off Q. The map from regular
monomials to the affine ring is the only realization requirement. -/
structure Chart (A : Pointed β R) (V : Type) where
  Q : V
  u : V → Int
  x : V → Int
  num : V → Int
  den : V → Int
  ram : 0 < -u Q ∧ -u Q ≤ 511
  leadingA : num Q = 16*u Q
  leadingB : den Q = 8*u Q
  reg : ∀ v, v ≠ Q → 0 ≤ u v ∧ 0 ≤ num v ∧ 0 ≤ den v
  kummer : ∀ v, 511*x v = num v - 32*den v
  realize : ∀ r s k n : Nat,
    (∀ v, v ≠ Q → 0 ≤ r*x v + s*den v + k*u v) →
    r*x Q + s*den Q + k*u Q = -(n:Int) → occurs A n

variable {A : Pointed β R} {V : Type}

theorem infinity (C : Chart A V) : C.u C.Q = -511 ∧ C.x C.Q = 240 ∧ C.den C.Q = -4088 := by
  have q := C.kummer C.Q
  rw [C.leadingA,C.leadingB] at q
  have b := C.ram
  have e : C.u C.Q = 511*(66*C.x C.Q + 31*C.u C.Q) := by omega
  have t : 66*C.x C.Q + 31*C.u C.Q = -1 := by omega
  rw [t] at e
  rw [C.leadingB]; omega

theorem orders (C : Chart A V) (r k : Nat) : occurs A (weight r + 511*k) := by
  apply C.realize r (clearB r) k
  · intro v hv
    obtain ⟨a,b,c⟩ := C.reg v hv
    have z := Int.mul_nonneg (Int.natCast_nonneg r) b
    have t := Int.mul_nonneg (Int.natCast_nonneg k) a
    have d : (32:Int)*r ≤ 511*(clearB r:Int) := by have := (clears r).1; omega
    have m := Int.mul_le_mul_of_nonneg_right d c
    have e := congrArg (fun w : Int => (r:Int)*w) (C.kummer v)
    dsimp only at e
    rw [Int.mul_sub,Int.mul_left_comm _ 511,Int.mul_left_comm _ 32] at e
    rw [Int.mul_assoc,Int.mul_assoc] at m
    omega
  · obtain ⟨a,b,c⟩ := infinity C
    rw [a,b,c]
    have := (clears r).2
    unfold weight
    omega

end Audit.C8.WS
