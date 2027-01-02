import MCSPAudit.Lowering
import MCSPAudit.Routing

/-! From an arbitrary normalized program to the Section 6 certificate. -/
namespace Audit.Cut
open Program Classical

def initial (o : Wire) (p : List Op) (adv : Advice) := build o adv p 0 id
def prepared (o : Wire) (p : List Op) (adv : Advice) (B : Nat) :=
  splitAll B (initial o p adv)

noncomputable def compile (o : Wire) (p : List Op) (adv : Advice) (B : Nat) (x : Bits) :=
  forest x (prepared o p adv B)

theorem size_cuts (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B) :
    Bounded B (prepared o p adv B) ∧
    B*((prepared o p adv B).length - (initial o p adv).length) ≤ p.length := by
  have h := split_spec pos (initial o p adv)
  have n : (inventory (initial o p adv)).length = p.length := by
    rw [initial,(partition o adv p 0 id).length_eq]
    have e := congrArg List.length (numbers p 0)
    simpa using e
  have b := h.budget
  rw [n] at b
  refine ⟨h.small,?_⟩
  rw [Nat.mul_sub,prepared]
  omega

/-- Every occurrence is given its own actual label. The trace is in the
same order as the flattened physical positions of the marked forest. -/
structure Exact (p : List Op) (f : Forest) (ts : List Tag) : Prop where
  assignment : ts.map Prod.snd = layout f
  partition : ts.Perm (source p 0)
  unique : (ts.map Prod.fst).Nodup
  complete : (ts.map Prod.fst).Perm (List.range' 0 p.length)
  xor_cost : Forest.cost f = xors p
  and_count : (layout f).countP id = ands p
  total : Forest.cost f + ands p = p.length

theorem exact_of_trace (p : List Op) (f : Forest) (ts : List Tag)
    (h : ts.map Prod.snd = layout f) (q : ts.Perm (source p 0)) : Exact p f ts := by
  have nums := q.map Prod.fst
  rw [numbers] at nums
  have hx : Forest.cost f = xors p := by
    rw [← forest_cost,← h,List.countP_map]
    exact (q.countP_eq _).trans (source_cost p 0).1
  have ha : (layout f).countP id = ands p := by
    rw [← h,List.countP_map]
    exact (q.countP_eq _).trans (source_cost p 0).2
  refine ⟨h,q,nums.nodup_iff.mpr (List.nodup_range' 1),nums,hx,ha,?_⟩
  rw [hx]
  exact (costs ⟨0,false⟩ p (fun _ => false)).2

theorem physical (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B) (x : Bits) :
    Exact p (compile o p adv B x) (traceIds x (prepared o p adv B)) := by
  have h := forest_spec x (prepared o p adv B)
  have q := (split_spec pos (initial o p adv)).perm
  exact exact_of_trace p _ _ h.2 (h.1.trans (q.trans (partition o adv p 0 id)))

theorem preserve (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B)
    (x y : Bits) (h : ∀ part ∈ compile o p adv B x, part.holds x y) :
    run o p y = run o p x := by
  have s := split_spec pos (initial o p adv)
  have a := s.self x (anchor o adv p 0 id x)
  exact sound o adv p 0 id x y (s.recover x y (glue x y _ a h))

theorem affine_preserves (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B)
    (R : Reducer) (x y : Bits)
    (h : Agree x y (R.keep (Forest.rows (compile o p adv B x) R x))) :
    run o p y = run o p x :=
  preserve o p adv pos x y (Forest.valid _ R x y h)

/-- Trivial comparisons are omitted after an exact decomposition.
No marked component is removed. -/
noncomputable def needed (x : Bits) : Part → Bool
  | .marked .. => true
  | p@(.cmp ..) => decide (¬ ∀ y, p.holds x y)
noncomputable def prune (x : Bits) (f : Forest) := f.filter (needed x)

theorem restore (x y : Bits) (f : Forest)
    (h : ∀ a ∈ prune x f, a.holds x y) : ∀ a ∈ f, a.holds x y := by
  intro a ha
  by_cases e : ∀ z, a.holds x z
  · exact e y
  · apply h
    exact List.mem_filter.mpr ⟨ha,by cases a <;> simp [needed,e]⟩

theorem cheaper (x : Bits) (f : Forest) :
    Forest.cost (prune x f) ≤ Forest.cost f := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons a f ih =>
    simp only [prune,List.filter_cons,Forest.cost,List.map_cons,List.sum_cons] at *
    split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega

noncomputable def reduced (o : Wire) (p : List Op) (adv : Advice) (B : Nat) (x : Bits) :=
  prune x (compile o p adv B x)

theorem physical_reduced (o : Wire) (p : List Op) (adv : Advice) {B : Nat}
    (pos : 0 < B) (x : Bits) :
    Forest.cost (reduced o p adv B x) + ands p ≤ p.length := by
  have h := (physical o p adv pos x).total
  have := cheaper x (compile o p adv B x)
  unfold reduced
  omega

theorem glue_reduced (o : Wire) (p : List Op) (adv : Advice) {B : Nat}
    (pos : 0 < B) (x : Bits) (ha : run o p x = true) (y : Bits)
    (h : ∀ a ∈ reduced o p adv B x, a.holds x y) : run o p y = true :=
  (preserve o p adv pos x y (restore x y _ h)).trans ha

/-- The earlier Section 6 per-anchor theorem, specialized to the generated
forest. Neither a physical budget nor a gluing statement is assumed. -/
theorem anchored (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B)
    (A : List Bits) (ids : List Nat) (b : Nat)
    (correct : Local A ids (fun x => run o p x = true))
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (x : Bits) (hx : x ∈ A)
    (ha : run o p x = true) (R : Reducer) :
    2*ids.length + ands p ≤ p.length + 2*b +
      3*Forest.comparisons (reduced o p adv B x) +
      22*Forest.marks (reduced o p adv B x) +
      2*Forest.extra (reduced o p adv B x) R x := by
  have := sharperAnchor A ids _ b correct cap nd x hx (reduced o p adv B x) R
    (glue_reduced o p adv pos x ha)
  have := physical_reduced o p adv pos x
  omega
end Audit.Cut
