import MCSPAudit.Chop
import MCSPAudit.Price
/-! Marking and compression. Each Boolean in a layout is a gate slot
(true = AND, false = XOR). Signs and terminal leaves have no slots. -/
namespace Audit.Cut
open Program Classical

def sideSlots : Side → List Bool
  | .var _ | .bit _ => []
  | .neg s => sideSlots s
  | .add l r => false :: (sideSlots l ++ sideSlots r)
  | .keep l r | .fixed _ l r => true :: (sideSlots l ++ sideSlots r)

def pathSlots : Path → List Bool
  | [] => []
  | .gate s _ :: t => true :: (sideSlots s ++ pathSlots t)
  | .plus s _ :: t => false :: (sideSlots s ++ pathSlots t)

def markSlots : Marked → List Bool
  | .pin p _ => pathSlots p
  | .hit p l r => pathSlots p ++ true :: (sideSlots l ++ sideSlots r)
  | .fork p isX _ l r => pathSlots p ++ (!isX) :: (markSlots l ++ markSlots r)

def partSlots : Part → List Bool
  | .cmp s .. => sideSlots s
  | .marked m .. => markSlots m

theorem side_cost (s : Side) : (sideSlots s).countP (!·) = s.cost := by
  induction s <;> simp [sideSlots,Side.cost, *]

theorem path_cost (p : Path) : (pathSlots p).countP (!·) = Path.cost p := by
  induction p with
  | nil => rfl
  | cons z t ih => cases z <;> simp [pathSlots,Path.cost,side_cost,ih] <;> omega

theorem mark_cost (m : Marked) : (markSlots m).countP (!·) = m.cost := by
  induction m with
  | pin p _ => exact path_cost p
  | hit p l r => simp [markSlots,Marked.cost,side_cost,path_cost]; omega
  | fork p b f l r il ir =>
    cases b <;> simp [markSlots,Marked.cost,path_cost,il,ir] <;> omega

theorem part_cost (p : Part) : (partSlots p).countP (!·) = p.cost := by
  cases p with
  | cmp s _ _ => exact side_cost s
  | marked m _ _ => exact mark_cost m

def layout (f : Forest) := f.flatMap partSlots
theorem forest_cost (f : Forest) : (layout f).countP (!·) = Forest.cost f := by
  induction f with
  | nil => rfl
  | cons a f ih => simp [layout,Forest.cost,part_cost] at *; exact ih

def signed (s : Side) (b : Bool) := if b then Side.neg s else s
@[simp] theorem signed_val (s : Side) (b : Bool) (y : Bits) :
    (signed s b).eval y = (s.eval y ^^ b) := by
  cases b <;> simp [signed,Side.eval,Side.row,Side.bias]
@[simp] theorem signed_slots (s : Side) (b : Bool) :
    sideSlots (signed s b) = sideSlots s := by cases b <;> rfl

def grow (z : Step) : Marked → Marked
  | .pin p b => .pin (z :: p) b
  | .hit p l r => .hit (z :: p) l r
  | .fork p k f l r => .fork (z :: p) k f l r

def extendM (k : Bool) (s : Side) (b : Bool) (m : Marked) :=
  grow (if k then .gate s b else .plus s b) m

theorem extend_val (k : Bool) (s : Side) (b : Bool) (m : Marked) (y : Bits) :
    (extendM k s b m).eval y = logic k (s.eval y) (m.eval y ^^ b) := by
  cases k <;> cases m <;> simp [extendM,grow,Marked.eval,Path.out,logic,
    Bool.and_comm,Bool.xor_comm,Bool.xor_left_comm]

theorem extend_slots (k : Bool) (s : Side) (b : Bool) (m : Marked) :
    markSlots (extendM k s b m) = k :: (sideSlots s ++ markSlots m) := by
  cases k <;> cases m <;> simp [extendM,grow,markSlots,pathSlots]

inductive View where
  | flat (s : Side)
  | active (m : Marked) (inv : Bool)
namespace View
def eval (y : Bits) : View → Bool
  | flat s => s.eval y
  | active m b => m.eval y ^^ b
def slots : View → List Bool
  | flat s => sideSlots s
  | active m _ => markSlots m
def flip (b : Bool) : View → View
  | flat s => flat (signed s b)
  | active m c => active m (c ^^ b)
@[simp] theorem flip_val (y : Bits) (b : Bool) (v : View) :
    eval y (flip b v) = (eval y v ^^ b) := by
  cases v <;> simp [eval,flip]
@[simp] theorem flip_slots (b : Bool) (v : View) : slots (flip b v) = slots v := by
  cases v <;> simp [slots,flip]
end View

/-- The second field records whether the physical children change order.
All semantic tests are global, never tests at just the current anchor. -/
noncomputable def flatPair (k : Bool) (l r : Side) : View × Bool :=
  if k then
    if ∀ y, (l.eval y && r.eval y) = false then (.flat (.fixed false l r),false)
    else if ∀ y, (l.eval y && r.eval y) = l.eval y then (.flat (.keep l r),false)
    else if ∀ y, (l.eval y && r.eval y) = r.eval y then (.flat (.keep r l),true)
    else (.active (.hit [] l r) false,false)
  else (.flat (.add l r),false)

def order {α : Type} (b : Bool) (l r : List α) := if b then r ++ l else l ++ r

theorem flat_spec (k : Bool) (l r : Side) (y : Bits) :
    (flatPair k l r).1.eval y = logic k (l.eval y) (r.eval y) ∧
    (flatPair k l r).1.slots = k :: order (flatPair k l r).2 (sideSlots l) (sideSlots r) := by
  cases k with
  | false =>
    simp [flatPair,View.eval,View.slots,Side.eval,Side.row,Side.bias,logic,sideSlots,order,
      Bool.xor_comm,Bool.xor_left_comm]
  | true =>
    simp only [flatPair,if_true,logic]
    split
    next h => exact ⟨(h y).symm,rfl⟩
    next =>
      split
      next h => exact ⟨(h y).symm,rfl⟩
      next =>
        split
        next h => exact ⟨(h y).symm,rfl⟩
        next => simp [View.eval,Marked.eval,Path.out,View.slots,markSlots,pathSlots,order]

noncomputable def merge (k : Bool) : View → View → View × Bool
  | .flat l, .flat r => flatPair k l r
  | .flat s, .active m b => (.active (extendM k s b m) false,false)
  | .active m b, .flat s => (.active (extendM k s b m) false,true)
  | .active l b, .active r c =>
    (.active (.fork [] (!k) (fun a d => logic k (a ^^ b) (d ^^ c)) l r) false,false)

theorem merge_spec (k : Bool) (l r : View) (y : Bits) :
    (merge k l r).1.eval y = logic k (l.eval y) (r.eval y) ∧
    (merge k l r).1.slots = k :: order (merge k l r).2 l.slots r.slots := by
  cases l <;> cases r
  · exact flat_spec ..
  · simp [merge,View.eval,View.slots,extend_val,extend_slots,order]
  · have comm (a b : Bool) : logic k a b = logic k b a := by
      cases k <;> simp [logic,Bool.and_comm,Bool.xor_comm]
    simp [merge,View.eval,View.slots,extend_val,extend_slots,order,comm]
  · simp [merge,View.eval,Marked.eval,Path.out,View.slots,markSlots,pathSlots,order]
end Audit.Cut
