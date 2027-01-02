import MCSPAudit.OAbove
namespace Audit.O11
open Program Cut Packing Repair

open X7 (cost Threshold)

/-- The margin in the ordinary-gate test at a chosen square-root bound u. -/
def margin (N P b R r F t h u : Nat) (D L : Int) : Int :=
  4*D*((r:Int)+1)*N - (5+4*(F:Int))*(((r:Int)+1)*
    (D*(20*(t:Int)+9) + 16*cost D L P (b+1) h (t+1+2*K N P R b u)) + 8*D*N)

/-- Exact change of this certificate, not a lower bound on the actual benefit of oracles.
u may exceed the original bound v, for example after rounding the square root. -/
def debit (r F k z u v : Nat) (D L : Int) : Int :=
  (5+4*(F:Int))*((r:Int)+1)*
    (9*D*k + 400*D*((k:Int)+2*z) +
      16*(44*D+6188*L)*(3*((k:Int)-z)+4*((u:Int)-v)))

theorem exact_debit (N P b R B r F t h u v k z : Nat) (D L : Int) (le : z ≤ k)
    (cuts : 2*N+t < B*(h+1)) (sq : 2*(2*N+t+k)*b < (u+1)*(u+1)) :
    Limit N P b R B r F t h u k z D L ↔
    debit r F k z u v D L < margin N P b R r F t h v D L := by
  unfold Limit
  simp only [cuts,sq,true_and]
  unfold margin debit cost K
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub le]
  grind

theorem baseline (N P b R B r F t h u : Nat) (D L : Int) :
    Limit N P b R B r F t h u 0 0 D L ↔ Threshold N P b R B r F t h u D L := by
  simp [Limit,Threshold]

end Audit.O11
