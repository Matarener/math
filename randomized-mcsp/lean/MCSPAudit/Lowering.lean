import MCSPAudit.Mark

namespace Audit.Cut
open Program Classical

def Link.leaf (b : Link) (x : Bits) : View :=
  match b.guess with
  | none => .active (.pin [] (b.truth x)) false
  | some w =>
    if w.read x == b.truth x then .flat (signed (.var w.src) w.sign)
    else .active (.pin [] (b.truth x)) false

theorem leaf_spec (b : Link) (x y : Bits) :
    (b.leaf x).eval y = b.val x y ∧ (b.leaf x).slots = [] := by
  unfold Link.leaf Link.val
  cases b.guess with
  | none => simp [View.eval,Marked.eval,Path.out,View.slots,markSlots,pathSlots]
  | some w =>
    simp only
    split
    · simp only [View.eval,signed_val,View.slots,signed_slots]
      simp [Side.eval,Side.row,Side.bias,parity,Wire.read,sideSlots]
    · simp [View.eval,Marked.eval,Path.out,View.slots,markSlots,pathSlots]

def Link.target (b : Link) (x : Bits) : Row :=
  match b.guess with
  | none => []
  | some w => if w.read x == b.truth x then [w.src] else []

theorem target_len (b : Link) (x : Bits) : (b.target x).length ≤ 1 := by
  unfold Link.target
  cases b.guess <;> simp <;> split <;> simp

theorem target_diff (b : Link) (x y : Bits) :
    (b.val x x ^^ b.val x y) = (parity x (b.target x) ^^ parity y (b.target x)) := by
  unfold Link.val Link.target
  cases b.guess with
  | none => simp [parity]
  | some w =>
    simp only
    split <;> simp [parity,Wire.read]
    cases w.sign <;> cases y w.src <;> decide

/-- A view and the IDs in the actual order of its physical slots. -/
structure Labeled where
  v : View
  ids : List Tag

noncomputable def combine (i : Nat) (g : Op) (a b : Labeled) : Labeled :=
  let t := merge g.isAnd (a.v.flip g.left.sign) (b.v.flip g.right.sign)
  ⟨t.1.flip g.neg,tag i g :: order t.2 a.ids b.ids⟩

noncomputable def lower (x : Bits) : Raw → Labeled
  | .reg j => ⟨.flat (.var j),[]⟩
  | .stop b => ⟨b.leaf x,[]⟩
  | .node i g l r => combine i g (lower x l) (lower x r)

theorem order_perm {α : Type} (k : Bool) (a b : List α) :
    (order k a b).Perm (a ++ b) := by
  cases k
  · exact List.Perm.refl _
  · exact List.perm_append_comm

theorem map_order (k : Bool) (a b : List Tag) :
    (order k a b).map Prod.snd = order k (a.map Prod.snd) (b.map Prod.snd) := by
  cases k <;> simp [order]

theorem faithful (x : Bits) (t : Raw) :
    (lower x t).ids.Perm t.tags ∧
    (lower x t).ids.map Prod.snd = (lower x t).v.slots ∧
    ∀ y, (lower x t).v.eval y = t.eval x y y := by
  induction t with
  | reg j => simp [lower,Raw.tags,View.slots,sideSlots,View.eval,Side.eval,
      Side.bias,Side.row,parity,Raw.eval]
  | stop b =>
    exact ⟨.nil,(leaf_spec b x x).2.symm,fun y => (leaf_spec b x y).1⟩
  | node i g l r il ir =>
    have h := merge_spec g.isAnd ((lower x l).v.flip g.left.sign)
      ((lower x r).v.flip g.right.sign)
    simp only [View.flip_val,View.flip_slots] at h
    simp only [lower,combine,Raw.tags,View.flip_slots]
    refine ⟨.cons _ ((order_perm ..).trans (il.1.append ir.1)),?_,?_⟩
    · simp only [List.map_cons,map_order,il.2.1,ir.2.1,tag,(h x).2]
    · intro y
      rw [View.flip_val,(h y).1,il.2.2,ir.2.2]
      rfl

def finish (x : Bits) (b : Link) : View → Part
  | .flat s => .cmp s (b.target x) (target_len b x)
  | .active m _ => .marked m (b.target x) (target_len b x)

theorem finish_slots (x : Bits) (b : Link) (v : View) :
    partSlots (finish x b v) = v.slots := by cases v <;> rfl

theorem finish_sound (x y : Bits) (b : Link) (v : View)
    (ha : v.eval x = b.val x x) (h : (finish x b v).holds x y) :
    v.eval y = b.val x y := by
  have eq := target_diff b x y
  cases v with
  | flat s =>
    have aux : ∀ a c d f p q : Bool, a = d → (a ^^ p) = (c ^^ q) →
        (d ^^ f) = (p ^^ q) → c = f := by decide
    exact aux _ _ _ _ _ _ ha h eq
  | active m k =>
    simp only [View.eval] at ha ⊢
    obtain ⟨e,w⟩ := h
    rw [← e,ha]
    rw [w] at eq
    simpa using eq

noncomputable def emit (x : Bits) (p : Piece) := finish x p.2 (lower x p.1).v
noncomputable def forest (x : Bits) (ts : Grove) : Forest := ts.map (emit x)
noncomputable def traceIds (x : Bits) (ts : Grove) := ts.flatMap (fun p => (lower x p.1).ids)

theorem forest_spec (x : Bits) (ts : Grove) :
    (traceIds x ts).Perm (inventory ts) ∧
    (traceIds x ts).map Prod.snd = layout (forest x ts) := by
  induction ts with
  | nil => exact ⟨.nil,rfl⟩
  | cons p ts ih =>
    have h := faithful x p.1
    refine ⟨h.1.append ih.1,?_⟩
    change ((lower x p.1).ids ++ traceIds x ts).map Prod.snd =
      partSlots (emit x p) ++ layout (forest x ts)
    rw [List.map_append,h.2.1,ih.2,emit,finish_slots]

theorem glue (x y : Bits) (ts : Grove) (ha : Sat x x x ts)
    (h : ∀ part ∈ forest x ts, part.holds x y) : Sat x y y ts := by
  intro p hp
  have e := (faithful x p.1).2.2
  rw [← e y]
  exact finish_sound x y p.2 _ ((e x).trans (ha p hp))
    (h _ (List.mem_map_of_mem (f := emit x) hp))
end Audit.Cut
