import MCSPAudit.OBudget
namespace Audit.O11
open Program Cut Packing Repair

/-- Necessary for Limit, NOT necessary for MCSP hardness. Drop all costs
other than the trial target and the oracle debit. -/
theorem cutoff {N P b R B r F t h u k z : Nat} {D L : Int}
    (d : 0 < D) (l : D ≤ L) (zk : z ≤ k)
    (a : Limit N P b R B r F t h u k z D L) :
    (5+4*F)*(20*t+9+1209*k+298336*(k-z)) < 4*N := by
  have lt := (exact_debit N P b R B r F t h u u k z D L zk a.1 a.2.1).mp a
  rw [price] at lt
  let T := t+1+2*K N P R b u
  have nonneg : 0 ≤ X7.cost D L P (b+1) h T := by
    unfold X7.cost
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
  have rem := Int.mul_nonneg (show 0 ≤ L-D by omega) (show 0 ≤ (k:Int)-z by omega)
  have ng := Int.mul_nonneg (show 0 ≤ 8*D by omega) (show 0 ≤ (N:Int) by omega)
  have extra := Int.mul_nonneg (show 0 ≤ (5+4*(F:Int))*((r:Int)+1) from
    Int.mul_nonneg (by omega) (by omega))
    (show 0 ≤ 16*X7.cost D L P (b+1) h T + 297024*((L-D)*((k:Int)-z)) by omega)
  have last := Int.mul_nonneg (show 0 ≤ 5+4*(F:Int) by omega) ng
  apply Int.ofNat_lt.mp
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.mul_pos d (show 0 < (r:Int)+1 by omega)))
  unfold margin at lt
  unfold T at extra
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub zk]
  grind

end Audit.O11
