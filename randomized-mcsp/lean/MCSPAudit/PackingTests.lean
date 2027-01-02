import MCSPAudit.SourceLoss
namespace Audit.Packing.Tests
open Program Repair Guards Cut.Examples

def word (a b c : Bool) : Bits := fun i => match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => false

def x := word false false false
def y := word true true true
def words := [x,word false false true,word false true false,word false true true,
  word true false false,word true false true,word true true false,y]
def gates := [gate 0 0 1 false,gate 4 0 2 true]
def port : Wire := ⟨4,true⟩

theorem padded (a : Bits) (ha : a ∈ words) (i : Nat) : a (i+3) = false := by
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h <;> rw [h] <;> rfl

theorem valid : Sample [x,y] words port gates [0,1,2] [] 2 3 := by
  refine ⟨by decide,⟨by decide,by decide,trivial⟩,by decide,?_,?_,?_,?_,?_,?_,by decide⟩
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> decide
  · intro a ha b hb i ne
    simp at ha hb
    match i with
    | 0 | 1 | 2 => simp
    | k+3 => rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> exact (ne rfl).elim
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> decide
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> simp [words]
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> decide
  · constructor
    intro a ha b _ _ fixed _
    have e : b = word (b 0) (b 1) (b 2) := by
      funext j
      match j with
      | 0 | 1 | 2 => rfl
      | i+3 => exact (fixed _ (by simp)).symm.trans (padded a ha i)
    rw [e]
    cases b 0 <;> cases b 1 <;> cases b 2 <;> simp [words,x,y]

/-- Actual expectation 1/2, including the two diagonal pairs. -/
theorem nonzero :
    L gates x y = 1 ∧ two true gates x y = 1 ∧ pairSum [x,y] (L gates) = 2 := by decide

theorem changed_and : two false [gate 0 0 1 true] x y = 1 := by decide
end Audit.Packing.Tests
