import MCSPAudit.Comparisons

namespace Audit.Repair
open Cut Program Classical
open Guards (Uniform Independent tests add_total zero_total)

def Supported (Ω : List Bits) (ts : Grove) := ∀ t ∈ ts, Full Ω (addresses t)

/-- Sufficient finite projection condition on the actual leaves plus targets.
Repeated coordinates are allowed and cause no extra assumption. -/
def Projections (Ω : List Bits) (ts : Grove) (B : Nat) :=
  ∀ js : List Nat, js ⊆ ts.flatMap addresses → js.length ≤ 2*B + 1 → Full Ω js

theorem support_of_width (Ω : List Bits) (ts : Grove) (B : Nat)
    (size : Bounded B ts) (h : Projections Ω ts B) : Supported Ω ts := by
  intro t ht
  apply h _ (fun _ hi => List.mem_flatMap.mpr ⟨t,ht,hi⟩)
  have := leaves t.1
  have := size t ht
  cases e : t.2.guess <;> simp [addresses,e] <;> omega

theorem realizes_of_width (Ω : List Bits) (ts : Grove) (B : Nat)
    (h : Projections Ω ts B) : Realizes Ω ts B := by
  intro js sub le
  apply h js _ (by omega)
  intro i hi
  obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp (sub hi)
  exact List.mem_flatMap.mpr ⟨t,ht,List.mem_append_left _ mem⟩

theorem pair_support (Ω : List Bits) (ts : Grove) (hp : Supported Ω ts) :
    ∀ z ∈ firsts ts, Independent Ω [z.1,z.2] := by
  intro z hz
  obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp hz
  have u := hp t ht
  unfold addresses at u
  exact pairs_independent Ω t.1 (full_left u).1 z mem

noncomputable def originals (ts : Grove) := (ts.map orig).sum
noncomputable def failures (ts : Grove) (x : Bits) := (ts.map (fun a => failAt a x)).sum

theorem all_fails (Ω : List Bits) (ts : Grove) (hu : Uniform Ω) (hp : Supported Ω ts) :
    Ω.length*originals ts ≤ 2*total Ω (failures ts) := by
  induction ts with
  | nil => simp [originals]
  | cons t ts ih =>
    have a := fails_often Ω hu t (hp t (by simp))
    have b := ih (fun p ep => hp p (List.mem_cons_of_mem _ ep))
    have e : failures (t::ts) = fun x => failAt t x + failures ts x := by
      funext x; simp [failures]
    rw [e,add_total]
    change Ω.length*(orig t + originals ts) ≤ _
    rw [Nat.mul_add]
    omega

theorem all_paid (x : Bits) (ts : Grove) (sat : Sat x x x ts) :
    failures ts x ≤ (inputs x).sum x x x x ts + (roots x).sum x x x x ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have a := fails_paid t x (sat t List.mem_cons_self)
    have b := ih (fun p hp => sat p (List.mem_cons_of_mem _ hp))
    change failAt t x + failures ts x ≤ _
    rw [Meter.sum,Meter.sum]
    change _ ≤ bad x t.1 + 0 + _ + (_ + err x t.2 + _)
    omega

theorem add_cmp (x : Bits) (t : Piece) (ts : Grove) :
    Forest.comparisons (prune x (forest x (t::ts))) =
      singleCmp x t + Forest.comparisons (prune x (forest x ts)) := by
  cases e : needed x (emit x t) <;> simp [prune,forest,Forest.comparisons,e,singleCmp]

theorem all_cmp (x : Bits) (ts : Grove) (sat : Sat x x x ts) :
    Forest.comparisons (prune x (forest x ts)) ≤ excepts.sum x x x x ts + originals ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have a := cmp_paid t x (sat t List.mem_cons_self)
    have b := ih (fun p hp => sat p (List.mem_cons_of_mem _ hp))
    rw [add_cmp,Meter.sum]
    change _ ≤ excepts.tree x x x x t.1 + pin t.2 + _ + (orig t + originals ts)
    omega

theorem prune_marks (x : Bits) (f : Forest) :
    Forest.marks (prune x f) = Forest.marks f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    cases a with
    | marked m t s => simp [prune,Forest.marks,needed] at *; exact ih
    | cmp s t h =>
      simp only [prune,Forest.marks,List.filter_cons,List.map_cons,List.sum_cons,Part.marks] at *
      split <;> simp [Part.marks,ih]

theorem emit_marks (x : Bits) (t : Piece) : (emit x t).marks = mass (actual x t.1) := by
  change (finish x t.2 (actual x t.1)).marks = _
  cases actual x t.1 <;> rfl

theorem all_marks (x : Bits) (ts : Grove) :
    Forest.marks (forest x ts) ≤ pins.sum x x x x ts + (firsts ts).length +
      (inputs x).sum x x x x ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have a := mark_budget x t.1
    rw [original_count x] at a
    change (emit x t).marks + Forest.marks (forest x ts) ≤
      _ + (pairs t.1 ++ firsts ts).length + _
    rw [emit_marks,List.length_append,Meter.sum,Meter.sum]
    change _ ≤ pins.tree x x x x t.1 + 0 + _ + _ + (bad x t.1 + 0 + _)
    omega

theorem spoil_all (ts : Grove) (x y : Bits) :
    tests (firsts ts) x y ≤ losses.sum x y x y ts +
      (inputs x).sum x x x x ts + (inputs y).sum y y y y ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have a := spoil_tree t.1 x y
    change tests (pairs t.1 ++ firsts ts) x y ≤ _
    rw [test_append,Meter.sum,Meter.sum,Meter.sum]
    change _ ≤ losses.tree x y x y t.1 + 0 + _ + (bad x t.1 + 0 + _) + (bad y t.1 + 0 + _)
    omega
end Audit.Repair
