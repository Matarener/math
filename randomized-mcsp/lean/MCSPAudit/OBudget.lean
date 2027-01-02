import MCSPAudit.OMargin
namespace Audit.O11
open Program Cut Packing Repair

/-- Equivalent expansion. Each additional pin beyond the first on a query
costs more in this test than the first pin. -/
theorem price (r F k z u v : Nat) (D L : Int) :
    debit r F k z u v D L =
     (5+4*(F:Int))*((r:Int)+1)*
      ((2521*D+297024*L)*k - (1312*D+297024*L)*z +
       64*(44*D+6188*L)*((u:Int)-v)) := by
  unfold debit
  grind

theorem budget {N P b R B r F t h u k z m : Nat} {D L : Int}
    (d : 0 < D) (l : D ≤ L) (zk : z ≤ k) (km : k ≤ m)
    (a : Limit N P b R B r F t h u m 0 D L) :
    Limit N P b R B r F t h u k z D L := by
  have c := a.1
  have sq := a.2.1
  have q := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b
    (show 2*(2*N+t+k) ≤ 2*(2*N+t+m) by omega)) sq
  rw [exact_debit N P b R B r F t h u u m 0 D L (by omega) c sq] at a
  rw [exact_debit N P b R B r F t h u u k z D L zk c q]
  apply Int.lt_of_le_of_lt _ a
  rw [price,price]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (by omega) (by omega))
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr km)
    (show 0 ≤ 2521*D+297024*L by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ 1312*D+297024*L by omega) (show 0 ≤ (z:Int) by omega)
  simp only [Int.natCast_zero,Int.mul_zero]
  omega

end Audit.O11
