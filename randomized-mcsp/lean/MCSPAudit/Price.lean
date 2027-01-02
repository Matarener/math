import MCSPAudit.Forest
/-! A stronger Section 6 estimate. Add row length and row count BEFORE
bounding them. The XOR-sum row needs only one unit beyond paid XORs. -/
namespace Audit
def price (rs : Rows) := load rs + rs.length
@[simp] theorem price_append (a b : Rows) : price (a ++ b) = price a + price b := by
  simp [price]; omega
@[simp] theorem price_cons (a : Row) (b : Rows) :
    price (a :: b) = a.length + 1 + price b := by simp [price]; omega
theorem load_mono {ss rs : Rows} (h : ss.Sublist rs) : load ss ≤ load rs := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [load_cons]; omega
  | cons₂ _ _ ih => rw [load_cons,load_cons]; omega
theorem price_mono {ss rs : Rows} (h : ss.Sublist rs) : price ss ≤ price rs :=
  Nat.add_le_add (load_mono h) h.length_le

theorem Path.tighter (R : Reducer) (x : Bits) (p : Path) :
    price (selected R x p) ≤ cost p + 9 + 2*extra R x p := by
  have strongBound : (sumRow x p).length + load (R.keep (locks x p)) ≤
      cost p + (R.keep (locks x p)).length := by
    -- Deleting rows of length zero can invalidate the naive monotonicity
    -- of (load - number of rows). Use a truncated excess above ONE instead.
    let unitEx := fun rs : Rows => (rs.map (fun r => r.length - 1)).sum
    have chain (q : Path) : (sumRow x q).length + unitEx (locks x q) ≤ cost q := by
      induction q with
      | nil => simp [sumRow,locks,unitEx,cost]
      | cons z q ih =>
        cases z with
        | gate s i =>
          have := s.size
          cases e : s.eval x <;> simp [sumRow,locks,unitEx,e,cost] at * <;> omega
        | plus s i =>
          have := s.size
          simp [sumRow,locks,cost] at * <;> omega
    have monotone {ss rs : Rows} (sub : ss.Sublist rs) : unitEx ss ≤ unitEx rs := by
      induction sub with
      | slnil => exact Nat.le_refl _
      | cons _ _ ih | cons₂ _ _ ih => simp [unitEx] at * <;> omega
    have pay (rs : Rows) : load rs ≤ unitEx rs + rs.length := by
      induction rs <;> simp_all only [load_cons, List.length_cons,unitEx,List.map_cons,
        List.sum_cons] <;> first | omega | exact Nat.le_refl _
    have := chain p
    have := monotone (R.part (locks x p))
    have := pay (R.keep (locks x p))
    omega
  simp only [selected,price,load_cons,List.length_cons,extra]
  omega

theorem Marked.tighter (R : Reducer) (x : Bits) (m : Marked) :
    price (m.rows R x) + 9 ≤ m.cost + 22*m.marks + 2*m.tails R x := by
  induction m with
  | pin p b =>
    have := Path.tighter R x p
    simp only [rows, cost, marks, tails]; omega
  | hit p l r =>
    have := Path.tighter R x p
    have := l.size
    have := r.size
    simp only [rows,cost,marks,tails,price_cons]; omega
  | fork p b op l r il ir =>
    have := Path.tighter R x p
    simp only [rows,cost,marks,tails,price_append]; omega

theorem Part.tighter (R : Reducer) (x : Bits) (p : Part) :
    price (p.rows R x) ≤ p.cost + 3*p.comparisons + 22*p.marks + 2*p.extra R x := by
  cases p with
  | cmp s t ht =>
    have := s.size
    simp [rows,cost,comparisons,marks,extra,price,load]; omega
  | marked m t ht =>
    have := m.tighter R x
    simp only [rows,cost,comparisons,marks,extra,price_cons]; omega

theorem Forest.tighter (R : Reducer) (x : Bits) (f : Forest) :
    price (rows f R x) ≤ cost f + 3*comparisons f + 22*marks f + 2*extra f R x := by
  induction f with
  | nil => simp [rows,cost,comparisons,marks,extra,price,load]
  | cons p f ih =>
    have := p.tighter R x
    simp only [rows,List.flatMap_cons,price_append,cost,comparisons,marks,extra,
      List.map_cons,List.sum_cons] at *
    omega

theorem sharperAnchor (A : List Bits) (ids : List Nat) (acc : Bits → Prop) (b : Nat)
    (correct : Local A ids acc) (cap : A.length ≤ 2^b) (nd : ids.Nodup)
    (x : Bits) (hx : x ∈ A) (f : Forest) (R : Reducer)
    (glue : ∀ y, (∀ p ∈ f, p.holds x y) → acc y) :
    2*ids.length ≤ Forest.cost f + 2*b +
      3*Forest.comparisons f + 22*Forest.marks f + 2*Forest.extra f R x := by
  have lo := fiberBound A ids acc b correct cap nd x hx (R.keep (Forest.rows f R x))
    (fun y h => glue y (Forest.valid f R x y h))
  have up := Forest.tighter R x f
  have := price_mono (R.part (Forest.rows f R x))
  unfold price at *
  omega
end Audit
