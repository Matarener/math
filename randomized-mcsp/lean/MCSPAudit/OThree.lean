import MCSPAudit.OLedger
namespace Audit.O11
open Program Cut Packing Repair
open Guards (Uniform Independent tests pairSum add_total add_pairs zero_total)
noncomputable def J11 (o : Wire) (p : Prog) (w : Guesses) (B : Nat) :=
  (firsts (prepared11 o p w B)).length

noncomputable def M11 (o : Wire) (p : Prog) (w : Guesses) (B : Nat) (x : Bits) :=
  Forest.marks (reduced11 o p w B x)
noncomputable def C11 (o : Wire) (p : Prog) (w : Guesses) (B : Nat) (x : Bits) :=
  Forest.comparisons (reduced11 o p w B x)

theorem sat_self11 (o : Wire) (p : Prog) (w : Guesses) {B : Nat} (pos : 0 < B) (x : Bits) :
    Sat x x x (prepared11 o p w B) :=
  (split_spec pos (initial11 o p w)).self x (O11.self o w p 0 0 id x)

theorem marks11 (o : Wire) (p : Prog) (w : Guesses) (live : O11.live o p)
    {B : Nat} (pos : 0 < B) (x : Bits) :
    M11 o p w B x ≤ H11 o p w B + J11 o p w B + 2*U0 o p w x := by
  obtain ⟨a,_,b,_,_⟩ := accounts11 o p w live pos x x
  unfold M11 reduced11 emitForest J11
  rw [prune_marks]
  exact Nat.le_trans (all_marks x (prepared11 o p w B)) (by omega)

theorem pointwise_cmp11 (o : Wire) (p : Prog) (w : Guesses) (live : O11.live o p)
    {B : Nat} (pos : 0 < B) (x : Bits) :
    C11 o p w B x ≤ H11 o p w B + 1 + originals (prepared11 o p w B) := by
  have h := all_cmp x _ (sat_self11 o p w pos x)
  have := (accounts11 o p w live pos x x).2.2.2.1
  unfold C11 reduced11 emitForest
  omega

theorem failure_budget11 (o : Wire) (p : Prog) (w : Guesses) (live : O11.live o p)
    {B : Nat} (pos : 0 < B) (x : Bits) :
    failures (prepared11 o p w B) x ≤ 3*U0 o p w x := by
  have h := all_paid x _ (sat_self11 o p w pos x)
  obtain ⟨a,b,_⟩ := accounts11 o p w live pos x x
  omega

theorem comparisons11 {Ω : List Bits} (hu : Uniform Ω) (o : Wire) (p : Prog)
    (w : Guesses) (live : O11.live o p) {B : Nat} (pos : 0 < B)
    (hp : Supported Ω (prepared11 o p w B)) :
    total Ω (C11 o p w B) ≤ Ω.length*(H11 o p w B + 1) + 6*total Ω (U0 o p w) := by
  let ts := prepared11 o p w B
  have h := all_fails Ω ts hu hp
  have f := sum_bound Ω (failures ts) (U0 o p w) 0 3 (by
    intro x _; rw [Nat.zero_add]; exact failure_budget11 o p w live pos x)
  have c := sum_bound Ω (C11 o p w B) (U0 o p w) (H11 o p w B + 1 + originals ts) 0 (by
    intro x _; rw [Nat.zero_mul,Nat.add_zero]; exact pointwise_cmp11 o p w live pos x)
  rw [Nat.mul_zero] at f
  rw [Nat.mul_add,Nat.zero_mul] at c
  omega

theorem raw_hits11 {Ω : List Bits} (hu : Uniform Ω) (o : Wire) (p : Prog)
    (w : Guesses) (live : O11.live o p) {B : Nat} (pos : 0 < B)
    (hp : Supported Ω (prepared11 o p w B)) :
    Ω.length * Ω.length * J11 o p w B ≤
      4*pairSum Ω (O11.losses p) + 8*(Ω.length*total Ω (U0 o p w)) := by
  let ts := prepared11 o p w B
  have hi := pair_support Ω ts hp
  have h := grove_average hu ts hi
  have a := Guards.many_hits hu _ hi
  have e : measured ts = O11.losses p := by
    funext x y
    exact (accounts11 o p w live pos x y).2.2.2.2
  rw [e] at h
  have u := sum_bound Ω (edits ts) (U0 o p w) 0 2 (by
    intro x _; rw [Nat.zero_add]; exact (accounts11 o p w live pos x x).1)
  rw [Nat.mul_zero,Nat.zero_add] at u
  have cap := Nat.mul_le_mul_left Ω.length u
  rw [Nat.mul_left_comm Ω.length 2] at cap
  change Ω.length * Ω.length * (firsts ts).length ≤ _
  omega

theorem hits11 {Ω : List Bits} (hu : Uniform Ω) (ne : 0 < Ω.length) (o : Wire) (p : Prog)
    (w : Guesses) (live : O11.live o p) {B : Nat} (pos : 0 < B)
    (hp : Supported Ω (prepared11 o p w B)) (τ : Nat)
    (hl : 2*pairSum Ω (O11.losses p) ≤ Ω.length*(Ω.length*τ)) :
    Ω.length * J11 o p w B ≤ 2*(Ω.length*τ) + 8*total Ω (U0 o p w) := by
  have h := raw_hits11 hu o p w live pos hp
  apply Nat.le_of_mul_le_mul_left _ ne
  rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm Ω.length 2,Nat.mul_left_comm Ω.length 8]
  omega

/-- The original three11 inequalities with the sharpened constants. -/
theorem three11 {Ω : List Bits} (hu : Uniform Ω) (ne : 0 < Ω.length) (o : Wire) (p : Prog)
    (w : Guesses) (live : O11.live o p) {B : Nat} (pos : 0 < B)
    (proj : Projections Ω (prepared11 o p w B) B) (τ : Nat)
    (hl : 2*pairSum Ω (O11.losses p) ≤ Ω.length*(Ω.length*τ)) :
    (∀ x, M11 o p w B x ≤ H11 o p w B + J11 o p w B + 2*U0 o p w x) ∧
    total Ω (C11 o p w B) ≤ Ω.length*(H11 o p w B + 1) + 6*total Ω (U0 o p w) ∧
    Ω.length * J11 o p w B ≤ 2*(Ω.length*τ) + 8*total Ω (U0 o p w) := by
  have hp := support_of_width Ω _ B (size_cuts11 o p w pos).1 proj
  exact ⟨marks11 o p w live pos,comparisons11 hu o p w live pos hp,hits11 hu ne o p w live pos hp τ hl⟩


end Audit.O11
