import MCSPAudit.Physical
/-! Static guards can be longer than the realized chains. Work with fixed
frames and prove directly that each actual receipt is a prefix. -/
namespace Audit.Cut
open Guards

def frames (h : Tests) : List Frame :=
  h.map (fun s => ⟨.leaf false (fun _ => false),s⟩)
theorem read_frames (h : Tests) (x : Option Bits) : before x (frames h) = h := by
  induction h with
  | nil => rfl
  | cons s t ih =>
    change before x (Frame.mk (.leaf false (fun _ => false)) s :: frames t) = _
    cases x <;> simp [before,Region.old,Region.repaired,ih]

def Cover (x : Bits) (b : List Tests) (fs : Slots) :=
  ∃ ls, List.Perm ls fs ∧ Fits x b ls

theorem empty_cover (x : Bits) (fs : Slots) : Cover x [] fs := by
  refine ⟨fs,.refl _,?_⟩
  induction fs with
  | nil => exact .nil
  | cons a l ih => exact .skip a ih

theorem fit_append {x : Bits} {a b : List Tests} {f g : Slots}
    (h : Fits x a f) (e : Fits x b g) : Fits x (a ++ b) (f ++ g) := by
  induction h with
  | nil => exact e
  | skip z _ ih => exact .skip z ih
  | use pre _ ih => exact .use pre ih

theorem Cover.join {x : Bits} {a b : List Tests} {f g : Slots}
    (h : Cover x a f) (e : Cover x b g) : Cover x (a ++ b) (f ++ g) := by
  obtain ⟨l,p,h⟩ := h
  obtain ⟨r,q,e⟩ := e
  exact ⟨_,p.append q,fit_append h e⟩

theorem Cover.permute {x : Bits} {a : List Tests} {f g : Slots}
    (h : Cover x a f) (e : f.Perm g) : Cover x a g := by
  obtain ⟨l,p,h⟩ := h
  exact ⟨l,p.trans e,h⟩

theorem Cover.pad {x : Bits} {a : List Tests} {f : Slots}
    (h : Cover x a f) (g : Slots) : Cover x a (f ++ g) := by
  simpa using h.join (empty_cover x g)

def own (k : Bool) (h : Tests) : Slots := if k then [frames h] else []
def down (k : Bool) (s : Side) (h : Tests) := if k then s :: h else h
def nextStep (k : Bool) (s : Side) (b : Bool) : Step :=
  if k then .gate s b else .plus s b

/-- A live chain extends at its bottom only if every previous test passed. -/
theorem visit_more (x : Bits) (p : Path) (s : Side) (k b : Bool) :
    visited x (p ++ [nextStep k s b]) =
      if pass (visited x p) x then down k s (visited x p) else visited x p := by
  induction p with
  | nil => cases k <;> cases e : s.eval x <;> simp [nextStep,visited,e,pass,down]
  | cons z p ih =>
    cases z with
    | plus => exact ih
    | gate t i =>
      cases e : t.eval x with
      | false => simp [visited,e,pass]
      | true =>
        have endPass (l : Tests) : pass (l ++ [t]) x = pass l x := by simp [pass,e]
        simp only [List.cons_append,visited,e,if_true,ih,endPass]
        cases k <;> cases pass (visited x p) x <;> simp [down]

structure Pending (x : Bits) (p : Path) (h : Tests) (ps : Slots) : Prop where
  paid : Cover x (pathBills x p) ps
  pre : pass (visited x p) x = true → visited x p <+: h

theorem start (x : Bits) (h : Tests) : Pending x [] h [] :=
  ⟨empty_cover x [],fun _ => by simp [visited]⟩

theorem forward {x : Bits} {p : Path} {h : Tests} {ps : Slots}
    (prev : Pending x p h ps) (k : Bool) (s : Side) (b : Bool) :
    Pending x (p ++ [nextStep k s b]) (down k s h) (ps ++ own k h) := by
  constructor
  · unfold pathBills
    rw [visit_more]
    split
    next ok =>
      cases k with
      | false => simpa [own,down] using prev.paid
      | true =>
        simp only [down,if_true,bills,own]
        split
        next =>
          obtain ⟨ls,perm,fit⟩ := prev.paid
          have pr : visited x p <+: before (some x) (frames h) := by
            rw [read_frames]; exact prev.pre ok
          exact ⟨frames h :: ls,(perm.cons _).trans (List.perm_append_comm (l₁ := [frames h])), .use pr fit⟩
        next => exact prev.paid.pad _
    next => exact prev.paid.pad _
  · rw [visit_more]
    split
    next ok =>
      have := prev.pre ok
      cases k <;> simp [down,this]
    next no => exact fun bad => False.elim (no bad)

def wrap (p : Path) (m : Marked) := p.foldr grow m

theorem wrap_more (p : Path) (k : Bool) (s : Side) (b : Bool) (m : Marked) :
    wrap p (extendM k s b m) = wrap (p ++ [nextStep k s b]) m := by
  simp [wrap,extendM,nextStep,List.foldr_append]

theorem wrap_pin (p : Path) (b : Bool) : wrap p (.pin [] b) = .pin p b := by
  induction p <;> simp_all [wrap,grow]
theorem wrap_hit (p : Path) (l r : Side) : wrap p (.hit [] l r) = .hit p l r := by
  induction p <;> simp_all [wrap,grow]
theorem wrap_fork (p : Path) (k : Bool) (op : Bool → Bool → Bool) (l r : Marked) :
    wrap p (.fork [] k op l r) = .fork p k op l r := by
  induction p <;> simp_all [wrap,grow]

def Supports (x : Bits) (h : Tests) (fs : Slots) : View → Prop
  | .flat _ => True
  | .active m _ => ∀ p ps, Pending x p h ps →
      Cover x (treeBills x (wrap p m)) (ps ++ fs)

theorem supports_flip (x : Bits) (h : Tests) (fs : Slots) (v : View) (b : Bool)
    (a : Supports x h fs v) : Supports x h fs (v.flip b) := by cases v <;> exact a
end Audit.Cut
