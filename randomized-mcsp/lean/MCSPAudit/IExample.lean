import MCSPAudit.ILocks
import MCSPAudit.IWide
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

def useMany : Nat → Prog
  | 0 => []
  | n+1 => .bin ⟨2,⟨0,false⟩,⟨2,false⟩,false,false⟩ :: useMany n

def first : Query := ⟨0,[1,3],by decide,nand2⟩
def exampleProg (n : Nat) := Inst.ask first :: useMany n

theorem fan_many (t : Tap) (w : Guesses) (n i j : Nat) (s : Env) :
    uses 0 (grove t ⟨2,false⟩ w (useMany n) i j s) = n ∧
    fixedLeaves t ⟨2,false⟩ w (useMany n) i j s = 0 := by
  induction n generalizing i j s with
  | zero => simp [useMany,uses,grove,Raw.refs,fixedLeaves]
  | succ n ih =>
    rw [useMany,grove,uses_insert,fixedLeaves]
    simp [pinCount,ih,Nat.add_comm]

/-- A limitation of the construction using constant leaves. The repetitive
program is intentionally not claimed to be minimal. -/
theorem unbounded_marks (n : Nat) (t : Tap) (w : Guesses) :
    AllRank (fun _ => True) 2 [signal id (.ask first)] (exampleProg n) id ∧
    arity (exampleProg n) = 2 ∧ queries (exampleProg n) = 1 ∧
    fixedLeaves t ⟨2,false⟩ w (exampleProg n) 0 0 id = n := by
  have tail (m : Nat) (s : Env) :
      AllRank (fun _ => True) 2 [signal id (.ask first)] (useMany m) s ∧
      arity (useMany m) = 0 ∧ queries (useMany m) = 0 := by
    induction m generalizing s with
    | zero => exact ⟨trivial,rfl,rfl⟩
    | succ m ih => exact ih (advance s (.bin ⟨2,⟨0,false⟩,⟨2,false⟩,false,false⟩))
  have e := tail n (advance id (.ask first))
  refine ⟨⟨⟨⟨_,List.Sublist.refl _,false,?_⟩,by decide⟩,e.1⟩,?_,?_,?_⟩
  · intro x _
    simp [parityOf,combine]
  · rw [exampleProg,arity,e.2.1]; rfl
  · rw [exampleProg,queries,e.2.2]
  · rw [exampleProg,fixedLeaves]
    have a := fan_many t w n 1 0 (advance id (.ask first))
    change uses 0 (grove t ⟨2,false⟩ w (useMany n) 1 0 (advance id (.ask first))) +
      fixedLeaves t ⟨2,false⟩ w (useMany n) 1 0 (advance id (.ask first)) = n
    rw [a.1,a.2,Nat.add_zero]

end Audit.IR
