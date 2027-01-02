import Std

/-! Sections 5–6. Tree occurrences, affine sides, signed paths and the XOR budget.
The variables of a row form a list: duplicates really cancel in evaluation.
Their occurrence count is an upper bound on Hamming weight. -/
namespace Audit

abbrev Bits := Nat → Bool
abbrev Row := List Nat
abbrev Rows := List Row

def parity (x : Bits) : Row → Bool
  | [] => false
  | i :: t => x i ^^ parity x t

@[simp] theorem parity_append (x : Bits) (a b : Row) :
    parity x (a ++ b) = (parity x a ^^ parity x b) := by
  induction a with
  | nil => simp [parity]
  | cons i t ih => simp [parity, ih]

def Agree (x y : Bits) (rs : Rows) := ∀ r ∈ rs, parity x r = parity y r

@[simp] theorem agree_append (x y : Bits) (a b : Rows) :
    Agree x y (a ++ b) ↔ Agree x y a ∧ Agree x y b := by
  simp [Agree, or_imp, forall_and]

@[simp] theorem agree_cons (x y : Bits) (r : Row) (rs : Rows) :
    Agree x y (r :: rs) ↔ parity x r = parity y r ∧ Agree x y rs := by
  simp [Agree, or_imp, forall_and]

def load (rs : Rows) := (rs.map List.length).sum

@[simp] theorem load_append (a b : Rows) : load (a ++ b) = load a + load b := by
  simp [load]
@[simp] theorem load_cons (r : Row) (a : Rows) : load (r :: a) = r.length + load a := by
  simp [load]

/-- An affine side after propagation. At a surviving affine AND the product
is constant, a child or its complement. A discarded child is still paid for. -/
inductive Side where
  | var (i : Nat)
  | bit (b : Bool)
  | neg (t : Side)
  | add (l r : Side)
  | keep (used discarded : Side)
  | fixed (b : Bool) (l r : Side)
namespace Side
def row : Side → Row
  | var i => [i]
  | bit _ | fixed .. => []
  | neg t | keep t _ => t.row
  | add l r => l.row ++ r.row
def bias : Side → Bool
  | var _ => false
  | bit b | fixed b .. => b
  | neg t => !t.bias
  | keep t _ => t.bias
  | add l r => l.bias ^^ r.bias
def eval (t : Side) (x : Bits) := parity x t.row ^^ t.bias
def cost : Side → Nat
  | var _ | bit _ => 0
  | neg t => t.cost
  | add l r => l.cost + r.cost + 1
  | keep l r | fixed _ l r => l.cost + r.cost

theorem size (t : Side) : t.row.length ≤ t.cost + 1 := by
  induction t <;> simp_all [row, cost] <;> omega

theorem stable {t : Side} {x y : Bits} (h : parity x t.row = parity y t.row) :
    t.eval x = t.eval y := by simp [eval, h]
end Side

/-- 'inv' is a free complement of the active input. The side carries its own sign. -/
inductive Step where
  | gate (s : Side) (inv : Bool)
  | plus (s : Side) (inv : Bool)
abbrev Path := List Step
namespace Path

def out (x : Bits) (base : Bool) : Path → Bool
  | [] => base
  | .gate s i :: t => (out x base t ^^ i) && s.eval x
  | .plus s i :: t => (out x base t ^^ i) ^^ s.eval x

def cost : Path → Nat
  | [] => 0
  | .gate s _ :: t => s.cost + cost t
  | .plus s _ :: t => s.cost + 1 + cost t

/-- Pay one parity row per path. No bits below a blocking AND enter it. -/
def sumRow (x : Bits) : Path → Row
  | [] => []
  | .gate s _ :: t => if s.eval x then sumRow x t else []
  | .plus s _ :: t => s.row ++ sumRow x t

def locks (x : Bits) : Path → Rows
  | [] => []
  | .gate s _ :: t => s.row :: (if s.eval x then locks x t else [])
  | .plus _ _ :: t => locks x t

def rows (x : Bits) (p : Path) := sumRow x p :: locks x p

/-- Two assignments can disagree on individual XOR sides. Only the total
parity has to agree. The frozen bias is shared across both evaluations. -/
theorem offset (x y : Bits) (b : Bool) (p : Path) (h : Agree x y (locks x p)) :
    (out x b p ^^ out y b p) = (parity x (sumRow x p) ^^ parity y (sumRow x p)) := by
  induction p with
  | nil => simp [out, sumRow, parity]
  | cons z t ih =>
    cases z with
    | gate s i =>
      simp only [locks, agree_cons] at h
      have hs : s.eval x = s.eval y := Side.stable h.1
      cases e : s.eval x with
      | false => simp [out, sumRow, ← hs, e, parity]
      | true =>
        have ht := ih (by simpa [e] using h.2)
        simp only [out, sumRow, ← hs, e, if_true, Bool.and_true]
        rw [← ht]
        cases i <;> cases out x b t <;> cases out y b t <;> decide
    | plus s i =>
      have ht := ih (by simpa [locks] using h)
      simp only [out, sumRow, parity_append, Side.eval]
      have aux : ∀ a c i f g j r u : Bool, (a ^^ c) = (r ^^ u) →
          (((a ^^ i) ^^ (f ^^ j)) ^^ ((c ^^ i) ^^ (g ^^ j))) =
          ((f ^^ r) ^^ (g ^^ u)) := by decide
      exact aux _ _ _ _ _ _ _ _ ht

theorem stable {x y : Bits} {b c : Bool} (p : Path) (hb : b = c)
    (h : Agree x y (rows x p)) : out x b p = out y c p := by
  subst c
  simp only [rows, agree_cons] at h
  have he := offset x y b p h.2
  rw [h.1] at he
  simpa using he

theorem payment (x : Bits) (p : Path) :
    (sumRow x p).length + load (locks x p) ≤ cost p + (locks x p).length := by
  induction p with
  | nil => simp [sumRow, locks, cost, load]
  | cons z t ih =>
    cases z with
    | gate s i =>
      have := s.size
      cases e : s.eval x <;> simp [sumRow, cost, locks, e, show load [] = 0 by rfl] <;> omega
    | plus s i =>
      have := s.size
      simp [sumRow, cost, locks] <;> omega

theorem rowPayment (x : Bits) (p : Path) :
    load (rows x p) ≤ cost p + 2 * (rows x p).length := by
  have := payment x p
  simp [rows] <;> omega
end Path

/-- Selecting rows, not replacing them by arbitrary combinations. -/
structure Reducer where
  keep : Rows → Rows
  part : ∀ rs, (keep rs).Sublist rs
  sound : ∀ rs x y, Agree x y (keep rs) → Agree x y rs

/-- Crucial strengthening: the excess is monotone under row deletion.
A bound on total weight alone would not suffice after discarding short rows. -/
def excess (rs : Rows) := (rs.map fun r => r.length - 2).sum

@[simp] theorem excess_append (a b : Rows) : excess (a ++ b) = excess a + excess b := by
  simp [excess]
@[simp] theorem excess_cons (r : Row) (a : Rows) :
    excess (r :: a) = (r.length - 2) + excess a := by simp [excess]

theorem excess_mono {ss rs : Rows} (h : ss.Sublist rs) :
    excess ss ≤ excess rs := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [excess_cons]; omega
  | cons₂ a _ ih => rw [excess_cons, excess_cons]; omega

theorem totalPayment (rs : Rows) : load rs ≤ excess rs + 2*rs.length := by
  induction rs with
  | nil => simp [load, excess]
  | cons a rs ih => rw [load_cons, excess_cons, List.length_cons]; omega

theorem Path.strong (x : Bits) (p : Path) :
    (sumRow x p).length + excess (locks x p) ≤ cost p := by
  induction p with
  | nil => simp [sumRow, cost, locks, excess]
  | cons z t ih =>
    cases z with
    | gate s i =>
      have := s.size
      cases e : s.eval x <;> simp [sumRow, cost, locks, e, show excess [] = 0 by rfl] <;> omega
    | plus s i =>
      have := s.size
      simp [sumRow, cost, locks] <;> omega

namespace Path
def selected (R : Reducer) (x : Bits) (p : Path) : Rows :=
  sumRow x p :: R.keep (locks x p)
def extra (R : Reducer) (x : Bits) (p : Path) := (R.keep (locks x p)).length - 4
theorem paid (R : Reducer) (x : Bits) (p : Path) :
    excess (selected R x p) ≤ cost p ∧ (selected R x p).length ≤ 5 + extra R x p := by
  have := strong x p
  have := excess_mono (R.part (locks x p))
  simp [selected, extra] <;> omega
theorem valid (R : Reducer) {x y : Bits} (p : Path) {a b : Bool} (he : a = b)
    (h : Agree x y (selected R x p)) : out x a p = out y b p := by
  apply stable p he
  simp only [selected, agree_cons] at h
  exact (agree_cons ..).mpr ⟨h.1, R.sound _ _ _ h.2⟩
end Path

/-- A repaired marked tree compressed into maximal chains. A pin has already
been fixed at the anchor. Each fork is a physical binary gate. -/
inductive Marked where
  | pin (p : Path) (value : Bool)
  | hit (p : Path) (l r : Side)
  | fork (p : Path) (isXor : Bool) (op : Bool → Bool → Bool) (l r : Marked)
namespace Marked
def eval (x : Bits) : Marked → Bool
  | pin p b => Path.out x b p
  | hit p l r => Path.out x (l.eval x && r.eval x) p
  | fork p _ f l r => Path.out x (f (eval x l) (eval x r)) p
def marks : Marked → Nat
  | pin .. | hit .. => 1
  | fork _ _ _ l r => l.marks + r.marks
def cost : Marked → Nat
  | pin p _ => Path.cost p
  | hit p l r => Path.cost p + l.cost + r.cost
  | fork p b _ l r => Path.cost p + l.cost + r.cost + b.toNat
def rows (R : Reducer) (x : Bits) : Marked → Rows
  | pin p _ => Path.selected R x p
  | hit p l r => l.row :: r.row :: Path.selected R x p
  | fork p _ _ l r => Path.selected R x p ++ l.rows R x ++ r.rows R x
def tails (R : Reducer) (x : Bits) : Marked → Nat
  | pin p _ | hit p .. => Path.extra R x p
  | fork p _ _ l r => Path.extra R x p + l.tails R x + r.tails R x

theorem valid (R : Reducer) (x y : Bits) (t : Marked) :
    Agree x y (t.rows R x) → t.eval x = t.eval y := by
  induction t with
  | pin p b => exact Path.valid R p rfl
  | hit p l r =>
    simp only [rows, agree_cons, eval]
    intro h
    exact Path.valid R p (by rw [Side.stable h.1, Side.stable h.2.1]) h.2.2
  | fork p b f l r il ir =>
    simp only [rows, agree_append, eval]
    intro h
    exact Path.valid R p (by rw [il h.1.2, ir h.2]) h.1.1

theorem payment (R : Reducer) (x : Bits) (t : Marked) :
    excess (t.rows R x) ≤ t.cost ∧
    (t.rows R x).length + 5 ≤ 12*t.marks + t.tails R x := by
  induction t with
  | pin p b =>
    have := Path.paid R x p
    simp only [rows, cost, marks, tails]; constructor <;> omega
  | hit p l r =>
    have := Path.paid R x p
    have := l.size
    have := r.size
    simp only [rows, cost, marks, tails, excess_cons, List.length_cons]; constructor <;> omega
  | fork p b f l r il ir =>
    have := Path.paid R x p
    simp only [rows, cost, marks, tails, excess_append, List.length_append]; constructor <;> omega
end Marked
end Audit
