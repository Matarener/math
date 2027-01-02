import MCSPAudit.Columns

/-! Composition for a fixed repaired forest. -/
namespace Audit

/-- A nontrivial unmarked comparison with a literal or constant, or a
marked component whose target must be fixed separately. Identity comparisons
may simply be left out. -/
inductive Part where
  | cmp (src : Side) (target : Row) (small : target.length ≤ 1)
  | marked (tree : Marked) (target : Row) (small : target.length ≤ 1)

namespace Part
def rows (R : Reducer) (x : Bits) : Part → Rows
 | cmp s t _ => [s.row ++ t]
 | marked m t _ => t :: m.rows R x

def holds (x y : Bits) : Part → Prop
 | cmp s t _ => (s.eval x ^^ parity x t) = (s.eval y ^^ parity y t)
 | marked m t _ => m.eval x = m.eval y ∧ parity x t = parity y t

def cost : Part → Nat
 | cmp s .. => s.cost
 | marked m .. => m.cost

def comparisons : Part → Nat
 | cmp .. => 1
 | marked .. => 0
def marks : Part → Nat
 | cmp .. => 0
 | marked m .. => m.marks
def extra (R : Reducer) (x : Bits) : Part → Nat
 | cmp .. => 0
 | marked m .. => m.tails R x

theorem valid (R : Reducer) (x y : Bits) (p : Part) :
    Agree x y (rows R x p) → holds x y p := by
  cases p with
  | cmp s t _ =>
    intro h
    have e := h (s.row ++ t) (by simp [rows])
    rw [parity_append, parity_append] at e
    have aux : ∀ a b c d e : Bool, (a ^^ c) = (d ^^ e) →
      ((a ^^ b) ^^ c) = ((d ^^ b) ^^ e) := by decide
    exact aux _ _ _ _ _ e
  | marked m t _ =>
    simp only [rows, agree_cons, holds]
    exact fun h => ⟨m.valid R x y h.2, h.1⟩

theorem payment (R : Reducer) (x : Bits) (p : Part) :
    excess (p.rows R x) ≤ p.cost ∧
    (p.rows R x).length ≤ p.comparisons + 13*p.marks + p.extra R x := by
  cases p with
  | cmp s t st =>
    have := s.size
    simp [rows,excess,cost,comparisons,marks,extra] <;> omega
  | marked m t st =>
    have := m.payment R x
    simp only [rows, excess_cons, cost, List.length_cons, comparisons, marks, extra]
    constructor <;> omega
end Part

abbrev Forest := List Part
namespace Forest
def rows (f : Forest) (R : Reducer) (x : Bits) := f.flatMap (Part.rows R x)
def cost (f : Forest) := (f.map Part.cost).sum
def comparisons (f : Forest) := (f.map Part.comparisons).sum
def marks (f : Forest) := (f.map Part.marks).sum
def extra (f : Forest) (R : Reducer) (x : Bits) := (f.map (Part.extra R x)).sum

theorem payment (f : Forest) (R : Reducer) (x : Bits) :
    excess (rows f R x) ≤ cost f ∧
    (rows f R x).length ≤ comparisons f + 13*marks f + extra f R x := by
  induction f with
  | nil => simp [rows, excess, cost, comparisons, marks, extra]
  | cons a f ih =>
    have h := a.payment R x
    simp only [rows, List.flatMap_cons, List.length_append, excess_append,
      cost, comparisons, marks, extra, List.map_cons, List.sum_cons] at *
    constructor <;> omega

theorem valid (f : Forest) (R : Reducer) (x y : Bits)
    (h : Agree x y (R.keep (rows f R x))) : ∀ p ∈ f, p.holds x y := by
  intro p hp
  apply p.valid R x y
  intro r hr
  exact R.sound _ _ _ h r (List.mem_flatMap.mpr ⟨p,hp,hr⟩)

theorem budget (f : Forest) (R : Reducer) (x : Bits) :
    load (R.keep (rows f R x)) ≤ cost f + 2*(R.keep (rows f R x)).length ∧
    (R.keep (rows f R x)).length ≤ comparisons f + 13*marks f + extra f R x := by
  have := payment f R x
  have := excess_mono (R.part (rows f R x))
  have := (R.part (rows f R x)).length_le
  have := totalPayment (R.keep (rows f R x))
  constructor <;> omega
end Forest

/-- Local correctness only at the anchors in the accepted class,
not global correctness of the sampled circuit. -/
structure Local (A : List Bits) (ids : List Nat) (accept : Bits → Prop) : Prop where
  single : ∀ x ∈ A, ∀ i ∈ ids, accept (Col.flip x i) → Col.flip x i ∈ A
  double : ∀ x ∈ A, ∀ i ∈ ids, ∀ j ∈ ids,
    accept (Col.flip (Col.flip x i) j) → Col.flip (Col.flip x i) j ∈ A

/-- The stored dictionary need not itself be one affine fiber. Only
the slice passing the chosen rows is used by the column proof. -/
theorem fiberBound (A : List Bits) (ids : List Nat) (acc : Bits → Prop) (b : Nat)
    (correct : Local A ids acc) (cap : A.length ≤ 2^b) (nd : ids.Nodup)
    (x : Bits) (hx : x ∈ A) (rs : Rows) (force : ∀ y, Agree x y rs → acc y) :
    2*ids.length ≤ load rs + rs.length + 2*b := by
  classical
  let d := A.filter (fun y => decide (Agree x y rs))
  have mem (y : Bits) : y ∈ d ↔ y ∈ A ∧ Agree x y rs := by simp [d]
  have step (y z : Bits) (hy : y ∈ d) (he : Agree y z rs) :
      Agree x z rs := fun r hr => ((mem y).mp hy).2 r hr |>.trans (he r hr)
  have cl : Col.Closed rs ids d := by
    constructor
    · intro y hy i hi he
      have e := step y _ hy he
      exact (mem _).mpr ⟨correct.single y ((mem _).mp hy).1 i hi (force _ e),e⟩
    · intro y hy i hi j hj he
      have e := step y _ hy he
      exact (mem _).mpr ⟨correct.double y ((mem _).mp hy).1 i hi j hj (force _ e),e⟩
  exact Col.lower rs ids nd d ⟨x,(mem x).mpr ⟨hx,fun _ _ => rfl⟩⟩ cl b
    (Nat.le_trans (List.length_filter_le _ _) cap)

/-- Concrete per-anchor Section 6 inequality. The interface argument
states that agreement at all component boundaries forces acceptance. -/
theorem perAnchor (A : List Bits) (ids : List Nat) (acc : Bits → Prop) (b : Nat)
    (correct : Local A ids acc) (cap : A.length ≤ 2^b) (nd : ids.Nodup)
    (x : Bits) (hx : x ∈ A) (f : Forest) (R : Reducer)
    (glue : ∀ y, (∀ p ∈ f, p.holds x y) → acc y) :
    2*ids.length ≤ Forest.cost f + 2*b +
      3*(Forest.comparisons f + 13*Forest.marks f + Forest.extra f R x) := by
  have lo := fiberBound A ids acc b correct cap nd x hx (R.keep (Forest.rows f R x))
    (fun y h => glue y (Forest.valid f R x y h))
  have up := Forest.budget f R x
  omega
end Audit
