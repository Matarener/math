import MCSPAudit.ZRank
import MCSPAudit.ZMinimal
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

/-- Competing circuits keep the same generator list, width and output wire.
The comparison also respects a cap on informative queries. -/
def RankMin (U : Domain) (D : Nat) (B : List Signal) (o : Wire) (p : Prog) :=
  AllRank U D B p id ∧ ∀ z : Prog, AllRank U D B z id →
    countNew U z id [] ≤ countNew U p id [] →
    (∀ x, eval o z x = eval o p x) → S p ≤ S z

theorem no_double_x {U D B o p} (d : 2 ≤ D) (m : RankMin U D B o p) : twiceX p zero = 0 := by
  have z : InSpan U B zero id := by simp [InSpan,zero]
  have a := m.2 (promote false p zero) (rank_safe d m.1 z)
    (count_le false (show Stored id zero [] by simp [Stored,zero]) (fun _ e => e))
    (fun x => (promotion false o p zero x).1)
  have v := (promotion false o p zero zero).2
  have e : move false = fun k g => !g.isAnd && both k g := by funext k g; simp [move]
  rw [e] at v
  unfold twiceX; omega

end Audit.Comp
