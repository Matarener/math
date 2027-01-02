import MCSPAudit.OCutoff
namespace Audit.O11
open Program Cut Packing Repair

open X7 (Threshold cost)

/-- Exact trade against a higher no-oracle trial using the same h and u. -/
theorem swap {N P b R B r F t h u k z w : Nat} {D L : Int}
    (zk : z ≤ k) (kw : k ≤ w)
    (paid : (2521*D+297024*L)*k - (1312*D+297024*L)*z ≤ (724*D+99008*L)*w)
    (old : Threshold N P b R B r F (t+w) h u D L) :
    Limit N P b R B r F t h u k z D L := by
  obtain ⟨c,q,a⟩ := old
  have sq := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b
    (show 2*(2*N+t+k) ≤ 2*(2*N+(t+w)) by omega)) q
  rw [exact_debit N P b R B r F t h u u k z D L zk (by omega) sq,price]
  have e := Int.mul_le_mul_of_nonneg_left paid
    (show 0 ≤ (5+4*(F:Int))*((r:Int)+1) from Int.mul_nonneg (by omega) (by omega))
  unfold margin cost
  dsimp only at a
  unfold cost at a
  simp only [Int.natCast_add,Int.natCast_mul] at a ⊢
  grind

/-- Sufficient arithmetic with no code parameters beyond 0 < D ≤ L. -/
theorem shift {N P b R B r F t h u k z w : Nat} {D L : Int}
    (d : 0 < D) (l : D ≤ L) (zk : z ≤ k) (kw : k ≤ w)
    (bill : 299545*k ≤ 99732*w + 298336*z)
    (old : Threshold N P b R B r F (t+w) h u D L) :
    Limit N P b R B r F t h u k z D L := by
  apply swap zk kw _ old
  have u1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr bill) (Int.le_of_lt d)
  have u2 := Int.mul_nonneg (show 0 ≤ L-D by omega)
    (show 0 ≤ (w:Int)-3*((k:Int)-z) by omega)
  simp only [Int.natCast_mul,Int.natCast_add] at u1
  grind

theorem transfer {N P b R B r F t h u k : Nat} {D L : Int}
    (d : 0 < D) (l : D ≤ L)
    (old : Threshold N P b R B r F (t+4*k) h u D L) :
    Limit N P b R B r F t h u k 0 D L :=
  shift d l (by omega) (by omega) (by omega) old

end Audit.O11
