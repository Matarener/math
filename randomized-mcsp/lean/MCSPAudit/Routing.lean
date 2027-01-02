import MCSPAudit.Bounds
import MCSPAudit.Select
/-! Physical certificates. Each physical AND has one permanent frame list.
The anchor can permute slots but cannot use one slot twice. -/
namespace Audit.Guards
open Classical
abbrev Slots := List (List Frame)

noncomputable def ticket (Ω : List Bits) (fs : List Frame) : Gate where
  ancestors := fs
  charged x := decide (∃ u : Tests, u <+: before (some x) fs ∧
    Ready Ω 4 u ∧ pass u x = true)

theorem automatic (Ω : List Bits) (fs : List Frame) : Eligible Ω (ticket Ω fs) := by
  intro x _ h
  exact of_decide_eq_true h

noncomputable def pathBills (x : Bits) (p : Path) := bills (visited x p)
noncomputable def treeBills (x : Bits) : Marked → List Tests
  | .pin p _ | .hit p .. => pathBills x p
  | .fork p _ _ l r => pathBills x p ++ treeBills x l ++ treeBills x r
noncomputable def partBills (x : Bits) : Part → List Tests
  | .cmp .. => []
  | .marked m .. => treeBills x m
noncomputable def receipts (x : Bits) (f : Forest) := f.flatMap (partBills x)

def Good (x : Bits) (l : List Tests) := ∀ t ∈ l, 4 ≤ kept t ∧ pass t x = true

theorem good_append (x : Bits) (l r : List Tests) :
    Good x (l ++ r) ↔ Good x l ∧ Good x r := by
  simp [Good, or_imp, forall_and]
  grind

theorem path_valid (x : Bits) (p : Path) : Good x (pathBills x p) :=
  fun _ m => (bills_ok x _ _ m (visited_pass x p)).2

theorem tree_valid (x : Bits) (m : Marked) :
    m.tails topDown x ≤ (treeBills x m).length ∧ Good x (treeBills x m) := by
  induction m with
  | pin p _ | hit p _ _ => exact ⟨extra_le x p,path_valid x p⟩
  | fork p i op l r il ir =>
    have h : Path.extra topDown x p ≤ (pathBills x p).length := extra_le x p
    simp only [treeBills, Marked.tails, List.length_append, good_append]
    exact ⟨by omega,⟨path_valid x p,il.2⟩,ir.2⟩

theorem valid (x : Bits) (f : Forest) :
    Forest.extra f topDown x ≤ (receipts x f).length ∧ Good x (receipts x f) := by
  induction f with
  | nil => simp [Forest.extra, receipts, Good]
  | cons a f ih =>
    have ha : a.extra topDown x ≤ (partBills x a).length ∧ Good x (partBills x a) := by
      cases a with
      | cmp => simp [Part.extra,partBills,Good]
      | marked m _ _ => exact tree_valid x m
    simp only [Forest.extra, receipts, List.flatMap_cons, List.map_cons, List.sum_cons,
      List.length_append,good_append] at *
    exact ⟨by omega,ha.2,ih.2⟩

/-- Structural condition only. A payment uses the ancestor list of an
unused physical gate. This condition says nothing about ranks or probabilities. -/
inductive Fits (x : Bits) : List Tests → Slots → Prop where
  | nil : Fits x [] []
  | skip {ts fs} (f : List Frame) : Fits x ts fs → Fits x ts (f :: fs)
  | use {t ts f fs} : t <+: before (some x) f → Fits x ts fs → Fits x (t :: ts) (f :: fs)

theorem pay (x : Bits) (Ω : List Bits) {ts : List Tests} {fs : Slots}
    (h : Fits x ts fs) (ok : Good x ts)
    (rich : ∀ f ∈ fs, Rich Ω (before none f)) :
    ts.length ≤ charges (fs.map (ticket Ω)) x := by
  induction h with
  | nil => simp
  | @skip ts fs f _ ih =>
    have lo := ih ok (fun a ha => rich a (by simp [ha]))
    simp only [charges,List.map_cons,List.countP_cons] at *
    omega
  | @use t ts f fs pre _ ih =>
    have lo := ih (fun a ha => ok a (by simp [ha])) (fun a ha => rich a (by simp [ha]))
    have ht := ok t (by simp)
    have rr := rich_mono (rich f (by simp)) (pre.trans (initial x f)).subset
    have active : (ticket Ω f).charged x = true :=
      decide_eq_true ⟨t,pre,ready_of_kept rr 4 ht.1,ht.2⟩
    simp only [charges,List.map_cons,List.countP_cons,List.length_cons,active,if_true] at *
    omega

theorem routedSix (Ω A : List Bits) (ids : List Nat) (acc : Bits → Prop)
    (f : Bits → Forest) (fs : Slots) (u : Bits → Nat)
    (N a S p b H J original τ : Nat)
    (hu : Uniform Ω) (sub : Ω ⊆ A) (correct : Local A ids acc)
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (size : N ≤ ids.length + p)
    (glue : ∀ x ∈ Ω, ∀ y, (∀ part ∈ f x, part.holds x y) → acc y)
    (physical : ∀ x ∈ Ω, Forest.cost (f x) + a ≤ S)
    (count : fs.length ≤ a) (rich : ∀ z ∈ fs, Rich Ω (before none z))
    (route : ∀ x ∈ Ω, ∃ ls, ls.Perm fs ∧ Fits x (receipts x (f x)) ls)
    (repair : RepairData Ω f u H J original)
    (hits : Ω.length*J ≤ 2*(Ω.length*τ) + 16*total Ω u) :
    7*(Ω.length*a) + 16*(Ω.length*N) ≤
      8*(Ω.length*S + 2*(Ω.length*p + Ω.length*b) + 3*Ω.length +
          25*(Ω.length*H) + 44*(Ω.length*τ) + 423*total Ω u) := by
  apply sectionSix Ω A ids acc topDown f (fs.map (ticket Ω)) u N a S p b H J original τ
    hu sub correct cap nd size glue physical (by simpa using count) _ _ repair hits
  · intro g hg
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
    exact automatic Ω z
  · intro x hx
    obtain ⟨ls,perm,fit⟩ := route x hx
    have bound := valid x (f x)
    have h := pay x Ω fit bound.2 (fun z hz => rich z (perm.mem_iff.mp hz))
    have eq := (perm.map (ticket Ω)).countP_eq (fun g => g.charged x)
    unfold charges at *
    exact Nat.le_trans bound.1 (eq ▸ h)
end Audit.Guards
