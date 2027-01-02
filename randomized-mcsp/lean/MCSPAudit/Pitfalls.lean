import MCSPAudit.Price
/-! Small falsifications of tempting alternative lemmas. -/
namespace Audit.Pitfalls

def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

def ones (t : List Bool) := t.countP id

/- Once the four positions may be chosen arbitrarily after seeing the
sample, the 1/16 estimate is false even for independent coordinates. -/
set_option maxRecDepth 4096 in
theorem adaptive :
    (cube 5).length = 32 ∧
    (cube 5).countP (fun t => ones (t.take 4) == 4) = 2 ∧
    (cube 5).countP (fun t => decide (4 ≤ ones t)) = 6 := by decide

/-- An invertible basis change keeps the same fibers and raises the price.
The row [0,1,2] replaces [0]. -/
def units : Rows := [[0],[1],[2]]
def dense : Rows := [[0,1,2],[1],[2]]
theorem basis :
    (∀ x y, Agree x y units ↔ Agree x y dense) ∧
    price units = 6 ∧ price dense = 8 ∧ excess units = 0 ∧ excess dense = 1 := by
  refine ⟨?_,by decide⟩
  intro x y
  simp only [units,dense,agree_cons,parity,Bool.xor_false]
  have e : ∀ a b c d p q : Bool, b = p → c = q →
      ((a ^^ (b ^^ c)) = (d ^^ (p ^^ q)) ↔ a = d) := by decide
  constructor
  · rintro ⟨ha,hb,hc,h⟩
    exact ⟨(e _ _ _ _ _ _ hb hc).mpr ha,hb,hc,h⟩
  · rintro ⟨ha,hb,hc,h⟩
    exact ⟨(e _ _ _ _ _ _ hb hc).mp ha,hb,hc,h⟩

def zero : Bits := fun _ => false
def checkEven (x : Bits) := parity x [0,1,2] = false

/-- A single anchor, no patch, b=0. There are no accepted one-bit moves,
yet there is an accepted pair. The column inequality fails without pairs. -/
theorem singles_insufficient :
    checkEven zero ∧
    (∀ i ∈ [0,1,2], ¬ checkEven (Col.flip zero i)) ∧
    checkEven (Col.flip (Col.flip zero 0) 1) ∧
    (∀ y, Agree zero y [[0,1,2]] → checkEven y) ∧
    price [[0,1,2]] < 2*([0,1,2] : List Nat).length := by
  refine ⟨rfl,?_,rfl,?_,by decide⟩
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> unfold checkEven <;> decide
  · intro y hy
    exact (hy _ (by simp)).symm
end Audit.Pitfalls
