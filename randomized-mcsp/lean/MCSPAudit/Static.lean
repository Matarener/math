import MCSPAudit.ChainRoute

namespace Audit.Cut
open Guards Program Classical

theorem flat_children (i : Nat) (g : Op) (a b : Labeled) (s : Side)
    (h : (combine i g a b).v = .flat s) :
    (∃ l, a.v = .flat l) ∧ (∃ r, b.v = .flat r) := by
  unfold combine at h
  cases ha : a.v <;> cases hb : b.v <;> simp [ha,hb,View.flip,merge] at h ⊢

/-- Unmarked sides cannot vary with the repair pattern. -/
theorem rigid (t : Raw) (x y : Bits) (s u : Side)
    (a : (lower x t).v = .flat s) (b : (lower y t).v = .flat u) : s = u := by
  induction t generalizing s u with
  | reg j => exact View.flat.inj (a.symm.trans b)
  | stop z =>
    simp only [lower,Link.leaf] at a b
    cases e : z.guess with
    | none => simp [e] at a
    | some w =>
      simp only [e] at a b
      split at a <;> split at b <;> grind
  | node i g l r il ir =>
    rw [lower] at a b
    obtain ⟨⟨s1,hs1⟩,⟨s2,hs2⟩⟩ := flat_children _ _ _ _ _ a
    obtain ⟨⟨u1,hu1⟩,⟨u2,hu2⟩⟩ := flat_children _ _ _ _ _ b
    have el := il _ _ hs1 hu1
    have er := ir _ _ hs2 hu2
    simp only [combine,hs1,hs2,hu1,hu2,el,er] at a b
    exact View.flat.inj (a.symm.trans b)

noncomputable def fixedSide (t : Raw) :=
  if h : ∃ s, ∃ x, (lower x t).v = .flat s then h.choose else Side.bit false

theorem fixed_eq (t : Raw) (x : Bits) (s : Side) (h : (lower x t).v = .flat s) :
    fixedSide t = s := by
  unfold fixedSide
  split
  next e =>
    obtain ⟨y,b⟩ := e.choose_spec
    exact rigid _ _ _ _ _ b h
  next no => exact False.elim (no ⟨s,x,h⟩)

def Matches (v : View) (s : Side) := ∀ t, v = .flat t → t = s
theorem matches_side (t : Raw) (x : Bits) (sign : Bool) :
    Matches ((lower x t).v.flip sign) (signed (fixedSide t) sign) := by
  intro u h
  cases e : (lower x t).v with
  | active => simp [e,View.flip] at h
  | flat s =>
    rw [fixed_eq _ _ _ e]
    rw [e] at h
    exact (View.flat.inj h).symm

theorem flat_support (x : Bits) (h : Tests) (fs : Slots) (k : Bool) (l r : Side) :
    Supports x h fs (flatPair k l r).1 := by
  unfold flatPair
  split
  · split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · intro p ps prev
          rw [wrap_hit]
          exact prev.paid.pad _
  · trivial

theorem merge_support (x : Bits) (h : Tests) (k : Bool) (l r : View)
    (a b : Side) (ls rs : Slots)
    (ml : Matches l a) (mr : Matches r b)
    (hl : Supports x (down k b h) ls l) (hr : Supports x (down k a h) rs r) :
    Supports x h (own k h ++ ls ++ rs) (merge k l r).1 := by
  cases l with
  | flat s =>
    cases r with
    | flat t => exact flat_support ..
    | active m j =>
      have eq := ml s rfl
      subst a
      intro p ps prev
      rw [wrap_more]
      have got := hr _ _ (forward prev k s j)
      apply (got.pad ls).permute
      simp only [List.append_assoc]
      exact (List.perm_append_comm (l₁ := rs) (l₂ := ls)).append_left _ |>.append_left _
  | active m i =>
    cases r with
    | flat t =>
      have eq := mr t rfl
      subst b
      intro p ps prev
      rw [wrap_more]
      have got := hl _ _ (forward prev k t i)
      simpa only [List.append_assoc] using got.pad rs
    | active n j =>
      intro p ps prev
      rw [wrap_fork,treeBills]
      have l0 : Cover x (treeBills x m) ls := hl [] [] (start ..)
      have r0 : Cover x (treeBills x n) rs := hr [] [] (start ..)
      simpa only [List.append_assoc] using ((prev.paid.pad (own k h)).join l0).join r0

/-- One permanent slot per AND. Histories are allowed to extend beyond
a fork. Only actual prefixes can be used. -/
noncomputable def slots : Raw → Tests → Slots
  | .reg _, _ | .stop _, _ => []
  | .node _ g l r, h =>
    own g.isAnd h ++
    slots l (down g.isAnd (signed (fixedSide r) g.right.sign) h) ++
    slots r (down g.isAnd (signed (fixedSide l) g.left.sign) h)

theorem support (x : Bits) (t : Raw) (h : Tests) :
    Supports x h (slots t h) (lower x t).v := by
  induction t generalizing h with
  | reg => trivial
  | stop b =>
    simp only [lower,Link.leaf]
    cases b.guess with
    | none =>
      intro p ps prev
      rw [wrap_pin]
      exact prev.paid.pad _
    | some w =>
      simp only
      split
      · trivial
      · intro p ps prev
        rw [wrap_pin]
        exact prev.paid.pad _
  | node i g l r il ir =>
    simp only [lower,combine,slots]
    apply supports_flip
    exact merge_support x h g.isAnd _ _ _ _ _ _ (matches_side l x g.left.sign)
      (matches_side r x g.right.sign) (supports_flip _ _ _ _ _ (il _))
      (supports_flip _ _ _ _ _ (ir _))

noncomputable def pool (ts : Grove) := ts.flatMap (fun p => slots p.1 [])

theorem route_part (x : Bits) (p : Piece) :
    Cover x (partBills x (emit x p)) (slots p.1 []) := by
  have h := support x p.1 []
  unfold emit
  cases e : (lower x p.1).v with
  | flat => exact empty_cover x _
  | active m b =>
    rw [e] at h
    exact h [] [] (start ..)

theorem route (x : Bits) (ts : Grove) :
    Cover x (receipts x (forest x ts)) (pool ts) := by
  induction ts with
  | nil => exact empty_cover ..
  | cons t ts ih => exact (route_part x t).join ih

theorem same_bills (x : Bits) (f : Forest) :
    receipts x (prune x f) = receipts x f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    cases a with
    | marked m t s => simp [prune,receipts,needed] at *; exact ih
    | cmp s t h =>
      simp only [prune,receipts,List.filter_cons,List.flatMap_cons,partBills] at *
      split <;> simp [partBills,ih]
end Audit.Cut
