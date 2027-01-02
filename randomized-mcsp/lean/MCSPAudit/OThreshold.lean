import MCSPAudit.OSix
import MCSPAudit.OXor
namespace Audit.O11
open Program Cut Packing Repair
open X7 (Bound cost cost_mono Short)
open Spec (mass projects)
open Spec.Test (Column Data)
/-- Sufficient test using parameters only, evaluated at the trial size 2N+t.
The parameters h and u are upper bounds for the cut count and square root. -/
def Limit (N P b R B r F t h u k z : Nat) (D L : Int) : Prop :=
  2*N+t < B*(h+1) ∧ 2*(2*N+t+k)*b < (u+1)*(u+1) ∧
  let T := t+1+2*K N P R b u + 3*(k-z)
  (5+4*(F:Int))*(((r:Int)+1)*(D*(20*(t:Int)+9+9*k) + 16*cost D L P (b+1) (h+k+2*z) T)
        +8*D*N) < 4*D*((r:Int)+1)*N

theorem joint11 {N S a s r F t k : Nat} {D C : Int} (pd : 0 < D)
    (xor : Bound N s (2*a+k+1) r F) (total : s+a = S)
    (ands : D*(7*(a:Int)+16*N) ≤ 8*(D*S+C)) (small : S ≤ 2*N+t) :
    4*D*((r:Int)+1)*N ≤
      (5+4*(F:Int))*(((r:Int)+1)*(D*(20*(t:Int)+9+9*k)+16*C)+8*D*N) := by
  have aux (n x y z R G T : Int) (pr : 0 ≤ R) (pg : 0 ≤ G)
      (q : 8*R*n*G+4*R*n ≤ G*(R*(4*x+9*(2*y+k+1))+8*n))
      (l : x+y = z) (a1 : D*(7*y+16*n) ≤ 8*(D*z+C)) (p : z ≤ 2*n+T) :
      4*D*R*n ≤ G*(R*(D*(20*T+9+9*k)+16*C)+8*D*n) := by
    have j := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt pd)
    have w : D*(4*x+9*(2*y+k+1)-8*n) ≤ D*(20*T+9+9*k)+16*C := by
      rw [show x = z-y by omega]; grind
    have e := Int.mul_le_mul_of_nonneg_left w (Int.mul_nonneg pg pr)
    have qd := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt pd)
    grind
  exact aux N s a S ((r:Int)+1) (5+4*(F:Int)) t (by omega) (by omega)
    (by simpa [Bound] using xor) (by omega) ands (by omega)

theorem and_count11 {Ω A : List Bits} {ids P : Row} {js : List Column} {D : Int}
    {o : Wire} {p : Prog} {R b B : Nat}
    (s : Good Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ j, (w j).src ∈ ids) →
      (prepared11 o p w B).flatMap addresses ⊆ ids) :
    let k := penalty p ids.length P.length R b
    let τ := slack (S p+excess p) ids.length k
    ∃ h : Nat, B*h ≤ (S p) ∧
      D*(7*(ands (ordinary p) : Int)+16*ids.length) ≤
        8*(D*(S p) + cost D (mass js) P.length (columnBits A.length b) (h+arity p+2*queries p) τ) := by
  obtain ⟨w,_,_,u⟩ := spec_six s d ne big pr rad ok
  refine ⟨H0 o p w B,(size_cuts11 o p w (B := B) (by omega)).2,?_⟩
  apply Int.le_of_mul_le_mul_left _ (Spec.mass_pos s.pos)
  dsimp only
  simp only [Int.natCast_add,Int.natCast_mul] at u
  unfold H11 at u
  unfold cost
  unfold Spec.mass at u ⊢
  grind

end Audit.O11
