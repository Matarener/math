import MCSPAudit.YRandom
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR Comp
open Classical
open X7 (Bound cost)
def TrialA (N P b R B r F t h u k z v credit : Nat) (D L : Int) : Prop :=
  2*N+t < B*(h+1) ∧ 2*(2*N+t+k)*b < (u+1)*(u+1) ∧
  let T := t+1+2*K N P R b u + 3*(k-z)
  (5+4*(F:Int))*(((r:Int)+1)*(D*(68*(t:Int)+63+63*v-7*credit) + 40*cost D L P (b+1) (h+k+2*z) T)
        +56*D*N) < 28*D*((r:Int)+1)*N

theorem poolA {N S a s r F t k credit s₁ k₁ : Nat} {D C : Int} (pd : 0 < D)
    (xor : Bound N s₁ k₁ r F)
    (paid : 4*s₁ + 9*k₁ + credit ≤ 4*s + 9*(a+k+1)) (total : s+a = S)
    (ands : D*(7*(a:Int)+16*N) ≤ 8*(D*S+C)) (small : S ≤ 2*N+t) :
    28*D*((r:Int)+1)*N ≤
      (5+4*(F:Int))*(((r:Int)+1)*(D*(68*(t:Int)+63+63*k-7*credit)+40*C)+56*D*N) := by
  have aux (n x y z R G T : Int) (pr : 0 ≤ R) (pg : 0 ≤ G)
      (q : 8*R*n*G+4*R*n ≤ G*(R*(4*x+9*(y+k+1)-credit)+8*n))
      (l : x+y = z) (a1 : D*(7*y+16*n) ≤ 8*(D*z+C)) (p : z ≤ 2*n+T) :
      28*D*R*n ≤ G*(R*(D*(68*T+63+63*k-7*credit)+40*C)+56*D*n) := by
    have j := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt pd)
    have w : 7*D*(4*x+9*(y+k+1)-credit-8*n) ≤ D*(68*T+63+63*k-7*credit)+40*C := by
      rw [show x = z-y by omega]; grind
    have e := Int.mul_le_mul_of_nonneg_left w (Int.mul_nonneg pg pr)
    have qd := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt pd)
    grind
  exact aux N s a S ((r:Int)+1) (5+4*(F:Int)) t (by omega) (by omega)
    (by
      unfold Bound at xor
      apply Int.le_trans xor
      apply Int.mul_le_mul_of_nonneg_left _ (by omega)
      apply Int.add_le_add _ (Int.le_refl _)
      apply Int.mul_le_mul_of_nonneg_left _ (by omega)
      omega) (by omega) ands (by omega)


noncomputable def creditA (ids J : Row) (tap : Tap) (p : Prog) (x : Bits) :=
  let w := stats ids J tap p x
  4*(X p - w.C) + 9*(O11.A p - w.B)

theorem priceA (ids J tap p x) :
    let w := stats ids J tap p x
    4*w.C + 9*(J.length + width tap p + w.B + 1) + creditA ids J tap p x =
    4*X p + 9*(O11.A p + (J.length + width tap p) + 1) := by
  have := counts ids J tap p x
  unfold creditA
  dsimp only at *
  omega
end Audit.Anchor
