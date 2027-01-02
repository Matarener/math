import MCSPAudit.ZTight
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical
open X7 (Bound cost)
def Trial (N P b R B r F t h u k z v credit : Nat) (D L : Int) : Prop :=
  2*N+t < B*(h+1) ∧ 2*(2*N+t+k)*b < (u+1)*(u+1) ∧
  let T := t+1+2*K N P R b u + 3*(k-z)
  (5+4*(F:Int))*(((r:Int)+1)*(D*(20*(t:Int)+9+9*v-credit) + 16*cost D L P (b+1) (h+k+2*z) T)
        +8*D*N) < 4*D*((r:Int)+1)*N

theorem pool_cost {N S a s r F t k credit s₁ k₁ : Nat} {D C : Int} (pd : 0 < D)
    (xor : Bound N s₁ k₁ r F)
    (paid : 4*s₁ + 9*k₁ + credit ≤ 4*s + 9*(2*a+k+1)) (total : s+a = S)
    (ands : D*(7*(a:Int)+16*N) ≤ 8*(D*S+C)) (small : S ≤ 2*N+t) :
    4*D*((r:Int)+1)*N ≤
      (5+4*(F:Int))*(((r:Int)+1)*(D*(20*(t:Int)+9+9*k-credit)+16*C)+8*D*N) := by
  have aux (n x y z R G T : Int) (pr : 0 ≤ R) (pg : 0 ≤ G)
      (q : 8*R*n*G+4*R*n ≤ G*(R*(4*x+9*(2*y+k+1)-credit)+8*n))
      (l : x+y = z) (a1 : D*(7*y+16*n) ≤ 8*(D*z+C)) (p : z ≤ 2*n+T) :
      4*D*R*n ≤ G*(R*(D*(20*T+9+9*k-credit)+16*C)+8*D*n) := by
    have j := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt pd)
    have w : D*(4*x+9*(2*y+k+1)-credit-8*n) ≤ D*(20*T+9+9*k-credit)+16*C := by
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


def refund (tap : Tap) (o : Wire) (p : Prog) :=
  4*X p + 9*(2*O11.A p + width tap p + 1) -
    (4*keepX p zero + 9*portsKept tap o p zero)

theorem payment (tap : Tap) (o : Wire) (p : Prog) (w : Guesses) :
    let m := fixedLeaves tap o w p 0 0 id
    2*m ≤ refund tap o p ∧ (twiceX p zero = 0 → 4*m ≤ refund tap o p) ∧
    refund tap o p + 5*saveX p zero + 9*twiceX p zero = 9*m := by
  have h := price tap o w p
  dsimp only [refund] at *
  omega

end Audit.Comp
