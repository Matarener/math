import MCSPAudit.XorLemma
namespace Audit.X7
open Program Packing Cut Repair
open Spec (mass projects)
open Spec.Test (Column Data section_six)

/-- D is the absolute square-code distance, L the number of positions.
The last two arguments bound H and tau. -/
def cost (D L : Int) (P b H T : Nat) : Int :=
  D*(2*((P:Int)+b)+3+25*H+44*T) + 6188*L*T

/-- Sufficient test using parameters only, evaluated at the trial size 2N+t.
The parameters h and u are upper bounds for the cut count and square root. -/
def Threshold (N P b R B r F t h u : Nat) (D L : Int) : Prop :=
  2*N+t < B*(h+1) ∧ 2*(2*N+t)*b < (u+1)*(u+1) ∧
  let T := t+1+2*K N P R b u
  (5+4*(F:Int))*(((r:Int)+1)*(D*(20*(t:Int)+9) + 16*cost D L P (b+1) h T)
        +8*D*N) < 4*D*((r:Int)+1)*N

theorem cost_mono {D L : Int} (d : 0 ≤ D) (l : 0 ≤ L) {P b c h k t w : Nat}
    (bc : b ≤ c) (hk : h ≤ k) (tw : t ≤ w) :
    cost D L P b h t ≤ cost D L P c k w := by
  unfold cost
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (by omega) d)
    (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))

theorem joint {N S a s r F t : Nat} {D C : Int} (pd : 0 < D)
    (xor : Bound N s (2*a+1) r F) (total : s+a = S)
    (ands : D*(7*(a:Int)+16*N) ≤ 8*(D*S+C)) (small : S ≤ 2*N+t) :
    4*D*((r:Int)+1)*N ≤
      (5+4*(F:Int))*(((r:Int)+1)*(D*(20*(t:Int)+9)+16*C)+8*D*N) := by
  have aux (n x y z R G T : Int) (pr : 0 ≤ R) (pg : 0 ≤ G)
      (q : 8*R*n*G+4*R*n ≤ G*(R*(4*x+9*(2*y+1))+8*n))
      (l : x+y = z) (a1 : D*(7*y+16*n) ≤ 8*(D*z+C)) (p : z ≤ 2*n+T) :
      4*D*R*n ≤ G*(R*(D*(20*T+9)+16*C)+8*D*n) := by
    have j := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt pd)
    have w : D*(4*x+9*(2*y+1)-8*n) ≤ D*(20*T+9)+16*C := by
      rw [show x = z-y by omega]; grind
    have e := Int.mul_le_mul_of_nonneg_left w (Int.mul_nonneg pg pr)
    have k := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt pd)
    grind
  exact aux N s a S ((r:Int)+1) (5+4*(F:Int)) t (by omega) (by omega)
    (by simpa [Bound] using xor) (by omega) ands (by omega)

theorem and_count {Ω A : List Bits} {ids P : Row} {js : List Column} {D : Int}
    {o : Wire} {p : List Op} {R b B : Nat}
    (s : Sample Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ j, (w j).src ∈ ids) →
      (prepared o p (advice w) B).flatMap addresses ⊆ ids) :
    let k := lossK p.length ids.length P.length R b
    let τ := slack p.length ids.length k
    ∃ h : Nat, B*h ≤ p.length ∧
      D*(7*(ands p : Int)+16*ids.length) ≤
        8*(D*p.length + cost D (mass js) P.length (columnBits A.length b) h τ) := by
  obtain ⟨w,_,_,u⟩ := section_six s d ne big pr rad ok
  refine ⟨Repair.H o p w B,(size_cuts o p (advice w) (B := B) (by omega)).2,?_⟩
  apply Int.le_of_mul_le_mul_left _ (Spec.mass_pos s.pos)
  dsimp only
  simp only [Int.natCast_add,Int.natCast_mul] at u
  unfold cost
  unfold Spec.mass at u ⊢
  grind
end Audit.X7
