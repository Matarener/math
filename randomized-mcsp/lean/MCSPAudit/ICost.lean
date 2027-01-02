import MCSPAudit.IReduce
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

def Budget (D m w : Nat) :=
  D*m+1 ≤ w ∧ 1209*(D*m+1)+298336*((D-1)*m) ≤ 99732*w

theorem clean_excess (o : Wire) (p : Prog) :
    O11.excess (O11.clean o p) ≤ O11.excess p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons g p ih =>
    rw [O11.clean,(fees g p).1]
    split
    · rw [(fees g _).1]; omega
    · omega

theorem pass {U ids c r D m M w N P b R B j F t h u} {d L : Int}
    (a : Reduction U ids c r D m) (dm : m ≤ M)
    (hd : 0 < d) (hl : d ≤ L) (bill : Budget D M w)
    (old : X7.Threshold N P b R B j F (t+w) h u d L) :
    Limit N P b R B j F t h u (arity (trimmed r)) (queries (trimmed r)) d L := by
  have x := Nat.le_trans (clean_spec r.1 r.2).2.2.1 a.ports
  have y := Nat.le_trans (clean_excess r.1 r.2) a.over
  have m1 := Nat.mul_le_mul_left D dm
  have m2 := Nat.mul_le_mul_left (D-1) dm
  have e := (split_cost (trimmed r)).2.1
  unfold trimmed at *
  unfold Budget at bill
  exact O11.shift hd hl (by omega) (by omega) (by omega) old

end Audit.IR
