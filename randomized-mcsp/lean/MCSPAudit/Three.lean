import MCSPAudit.Conditional
/-! The three Section 5 inequalities for the physical program. -/
namespace Audit.Repair
open Cut Program
open Guards (Uniform Independent tests pairSum add_total add_pairs zero_total)

def measured (ts : Grove) (x y : Bits) := losses.sum x y x y ts
def edits (ts : Grove) (x : Bits) := (inputs x).sum x x x x ts

theorem grove_average {Ω : List Bits} (hu : Uniform Ω) (ts : Grove)
    (hi : ∀ z ∈ firsts ts, Independent Ω [z.1,z.2]) :
    pairSum Ω (tests (firsts ts)) ≤ pairSum Ω (measured ts) + Ω.length * total Ω (edits ts) := by
  induction ts with
  | nil =>
    have e : pairSum Ω (tests []) = 0 := by simp [tests,pairSum,zero_total]
    change pairSum Ω (tests []) ≤ _
    rw [e]; exact Nat.zero_le _
  | cons p ts ih =>
    have a := tree_average hu p.1 (fun z hz => hi z (List.mem_append_left (firsts ts) hz))
    have b := ih (fun z hz => hi z (List.mem_append_right (pairs p.1) hz))
    have e : tests (firsts (p::ts)) =
        fun x y => tests (pairs p.1) x y + tests (firsts ts) x y := by
      funext x y; exact test_append (pairs p.1) (firsts ts) x y
    have m : measured (p::ts) = fun x y => actualL p.1 x y + measured ts x y := by
      funext x y; simp [measured,actualL,Meter.sum,losses]
    have d : edits (p::ts) = fun x => debt p.1 x + edits ts x := by
      funext x; simp [edits,debt,bad,Meter.sum,inputs]
    rw [e,m,d,add_pairs,add_pairs,add_total,Nat.mul_add]
    omega

noncomputable def J (o : Wire) (p : List Op) (w : Guesses) (B : Nat) :=
  (firsts (prepared o p (advice w) B)).length

noncomputable def M (o : Wire) (p : List Op) (w : Guesses) (B : Nat) (x : Bits) :=
  Forest.marks (reduced o p (advice w) B x)
noncomputable def C (o : Wire) (p : List Op) (w : Guesses) (B : Nat) (x : Bits) :=
  Forest.comparisons (reduced o p (advice w) B x)

theorem sat_self (o : Wire) (p : List Op) (w : Guesses) {B : Nat} (pos : 0 < B) (x : Bits) :
    Sat x x x (prepared o p (advice w) B) :=
  (split_spec pos (initial o p (advice w))).self x (anchor o (advice w) p 0 id x)

theorem marks (o : Wire) (p : List Op) (w : Guesses) (live : Live o p)
    {B : Nat} (pos : 0 < B) (x : Bits) :
    M o p w B x ≤ H o p w B + J o p w B + 2*U o p w x := by
  obtain ⟨a,_,b,_,_⟩ := accounts o p w live pos x x
  unfold M reduced compile J
  rw [prune_marks]
  exact Nat.le_trans (all_marks x (prepared o p (advice w) B)) (by rw [b]; omega)

theorem pointwise_cmp (o : Wire) (p : List Op) (w : Guesses) (live : Live o p)
    {B : Nat} (pos : 0 < B) (x : Bits) :
    C o p w B x ≤ H o p w B + 1 + originals (prepared o p (advice w) B) := by
  have h := all_cmp x _ (sat_self o p w pos x)
  rw [(accounts o p w live pos x x).2.2.2.1] at h
  exact h

theorem failure_budget (o : Wire) (p : List Op) (w : Guesses) (live : Live o p)
    {B : Nat} (pos : 0 < B) (x : Bits) :
    failures (prepared o p (advice w) B) x ≤ 3*U o p w x := by
  have h := all_paid x _ (sat_self o p w pos x)
  obtain ⟨a,b,_⟩ := accounts o p w live pos x x
  omega

theorem comparisons {Ω : List Bits} (hu : Uniform Ω) (o : Wire) (p : List Op)
    (w : Guesses) (live : Live o p) {B : Nat} (pos : 0 < B)
    (hp : Supported Ω (prepared o p (advice w) B)) :
    total Ω (C o p w B) ≤ Ω.length*(H o p w B + 1) + 6*total Ω (U o p w) := by
  let ts := prepared o p (advice w) B
  have h := all_fails Ω ts hu hp
  have f := sum_bound Ω (failures ts) (U o p w) 0 3 (by
    intro x _; rw [Nat.zero_add]; exact failure_budget o p w live pos x)
  have c := sum_bound Ω (C o p w B) (U o p w) (H o p w B + 1 + originals ts) 0 (by
    intro x _; rw [Nat.zero_mul,Nat.add_zero]; exact pointwise_cmp o p w live pos x)
  rw [Nat.mul_zero] at f
  rw [Nat.mul_add,Nat.zero_mul] at c
  omega

theorem spoil (o : Wire) (p : List Op) (w : Guesses) (live : Live o p)
    {B : Nat} (pos : 0 < B) (x y : Bits) :
    tests (firsts (prepared o p (advice w) B)) x y ≤ L p x y + 2*U o p w x + 2*U o p w y := by
  have h := spoil_all (prepared o p (advice w) B) x y
  obtain ⟨a,_,_,_,b⟩ := accounts o p w live pos x y
  have c := (accounts o p w live pos y y).1
  omega

/-- No tau hypothesis. Both L and U are computed from the program. -/
theorem raw_hits {Ω : List Bits} (hu : Uniform Ω) (o : Wire) (p : List Op)
    (w : Guesses) (live : Live o p) {B : Nat} (pos : 0 < B)
    (hp : Supported Ω (prepared o p (advice w) B)) :
    Ω.length * Ω.length * J o p w B ≤
      4*pairSum Ω (L p) + 8*(Ω.length*total Ω (U o p w)) := by
  let ts := prepared o p (advice w) B
  have hi := pair_support Ω ts hp
  have h := grove_average hu ts hi
  have a := Guards.many_hits hu _ hi
  have e : measured ts = L p := by
    funext x y
    exact (accounts o p w live pos x y).2.2.2.2
  rw [e] at h
  have u := sum_bound Ω (edits ts) (U o p w) 0 2 (by
    intro x _; rw [Nat.zero_add]; exact (accounts o p w live pos x x).1)
  rw [Nat.mul_zero,Nat.zero_add] at u
  have cap := Nat.mul_le_mul_left Ω.length u
  rw [Nat.mul_left_comm Ω.length 2] at cap
  change Ω.length * Ω.length * (firsts ts).length ≤ _
  omega

theorem hits {Ω : List Bits} (hu : Uniform Ω) (ne : 0 < Ω.length) (o : Wire) (p : List Op)
    (w : Guesses) (live : Live o p) {B : Nat} (pos : 0 < B)
    (hp : Supported Ω (prepared o p (advice w) B)) (τ : Nat)
    (hl : 2*pairSum Ω (L p) ≤ Ω.length*(Ω.length*τ)) :
    Ω.length * J o p w B ≤ 2*(Ω.length*τ) + 8*total Ω (U o p w) := by
  have h := raw_hits hu o p w live pos hp
  apply Nat.le_of_mul_le_mul_left _ ne
  rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm Ω.length 2,Nat.mul_left_comm Ω.length 8]
  omega

/-- The original three inequalities with the sharpened constants. -/
theorem three {Ω : List Bits} (hu : Uniform Ω) (ne : 0 < Ω.length) (o : Wire) (p : List Op)
    (w : Guesses) (live : Live o p) {B : Nat} (pos : 0 < B)
    (proj : Projections Ω (prepared o p (advice w) B) B) (τ : Nat)
    (hl : 2*pairSum Ω (L p) ≤ Ω.length*(Ω.length*τ)) :
    (∀ x, M o p w B x ≤ H o p w B + J o p w B + 2*U o p w x) ∧
    total Ω (C o p w B) ≤ Ω.length*(H o p w B + 1) + 6*total Ω (U o p w) ∧
    Ω.length * J o p w B ≤ 2*(Ω.length*τ) + 8*total Ω (U o p w) := by
  have hp := support_of_width Ω _ B (size_cuts o p (advice w) pos).1 proj
  exact ⟨marks o p w live pos,comparisons hu o p w live pos hp,hits hu ne o p w live pos hp τ hl⟩

theorem repair_data {Ω : List Bits} (hu : Uniform Ω) (o : Wire) (p : List Op)
    (w : Guesses) (live : Live o p) {B : Nat} (pos : 0 < B)
    (hp : Supported Ω (prepared o p (advice w) B)) :
    RepairData Ω (reduced o p (advice w) B) (U o p w) (H o p w B)
      (J o p w B) (originals (prepared o p (advice w) B)) := by
  refine ⟨⟨failures _,all_fails _ _ hu hp,fun x _ => failure_budget o p w live pos x⟩,?_,?_⟩
  · intro x _
    exact Nat.le_trans (pointwise_cmp o p w live pos x) (Nat.le_add_right ..)
  · exact fun x _ => marks o p w live pos x
end Audit.Repair
