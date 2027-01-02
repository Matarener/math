import MCSPAudit.Packing
namespace Audit.Packing
open Program Repair Cut

def pick (c d x y : Bool) := if c ^^ d then y else x
def mix (c : Bool) (d : Bits) (f : Nat → Nat) (x y : Bits) : Bits :=
  fun j => pick c (d (f j)) (x j) (y j)

def diff (x y : Bool) := (x ^^ y).toNat
def spec (a b z : Nat) (k l r t : Bool) : Rules :=
  if l && r then
    if t then [.bin z a b k] else [.eq a b]
  else if t then [.eq z (if l then a else b)] else []

def condition (c u v w k l r t : Bool) : Prop :=
  if l && r then
    if t then w = op c k u v else u = v
  else if t then w = (if l then u else v) else True

theorem spec_ok (a b z : Nat) (k l r t c : Bool) (d : Bits)
    (h : solves c (spec a b z k l r t) d) :
    condition c (d a) (d b) (d z) k l r t := by
  cases l <;> cases r <;> cases t <;> simp_all [spec,condition,solves,Rule.ok]

/- Truth-table normalization. u,v,w are changes relative to corner c. -/
set_option maxHeartbeats 1000000 in
theorem table (a b e f k c u v w : Bool)
    (h : condition c u v w (!a) (a ^^ e) (b ^^ f) (logic k a b ^^ logic k e f)) :
    logic k (pick c u a e) (pick c v b f) =
      pick c w (logic k a b) (logic k e f) := by
  revert h
  cases a <;> cases b <;> cases e <;> cases f <;> cases k <;>
    simp only [condition,logic,Bool.false_eq_true,Bool.false_and,Bool.true_and,Bool.xor_self,Bool.true_xor,Bool.false_xor,Bool.not_false,if_false,if_true] <;> revert c u v w <;> decide

theorem signs (c d x y s : Bool) :
    (pick c d x y ^^ s) = pick c d (x ^^ s) (y ^^ s) := by simp [pick]; split <;> rfl

def out (g : Op) (x : Bits) := applyGate g (x g.left.src) (x g.right.src)
def block (g : Op) (x y : Bits) (f : Nat → Nat) (z : Nat) :=
  spec (f g.left.src) (f g.right.src) z (!g.left.read x)
    (x g.left.src ^^ y g.left.src) (x g.right.src ^^ y g.right.src) (out g x ^^ out g y)

theorem next_value (g : Op) (x y : Bits) (f : Nat → Nat) (z : Nat) (c : Bool) (d : Bits)
    (h : solves c (block g x y f z) d) :
    out g (mix c d f x y) = pick c (d z) (out g x) (out g y) := by
  have a := spec_ok _ _ _ _ _ _ _ c d h
  have e : ∀ x y s : Bool, ((x ^^ s) ^^ (y ^^ s)) = (x ^^ y) := by decide
  simp only [out,applyGate,mix,signs]
  rw [table _ _ _ _ _ _ _ _ _ (by
    rw [e,e]
    simp only [out,applyGate,Wire.read,e] at a
    exact a)]
  exact signs ..

def update (g : Op) (f : Nat → Nat) (z : Nat) : Nat → Nat :=
  fun i => if i = g.dst then z else f i

theorem step_mix (g : Op) (x y : Bits) (f : Nat → Nat) (z : Nat) (c : Bool) (d : Bits)
    (h : solves c (block g x y f z) d) :
    step g (mix c d f x y) =
      mix c d (update g f z) (step g x) (step g y) := by
  have eq (u : Bits) : step g u = write u g.dst (out g u) := rfl
  funext j
  by_cases e : j = g.dst
  · simp only [eq,write,e,if_true,next_value g x y f z c d h]
    simp [mix,update,write]
  · simp [eq,write,e,mix,update]

def costIn (g : Op) (x y : Bits) :=
  diff (x g.left.src) (y g.left.src) + diff (x g.right.src) (y g.right.src)

theorem spec_cost (a b z : Nat) (k l r t : Bool) (h : l = false → r = false → t = false) :
    (pins (spec a b z k l r t)).length + ((l ^^ r) && !t).toNat =
      l.toNat + r.toNat + t.toNat := by
  cases l <;> cases r <;> cases t <;> simp [spec,pins,Rule.pins] at *

theorem block_cost (g : Op) (x y : Bits) (f : Nat → Nat) (z : Nat) :
    (pins (block g x y f z)).length +
      lost g (x g.left.src) (x g.right.src) (y g.left.src) (y g.right.src) =
      costIn g x y + diff (out g x) (out g y) := by
  have aux : ∀ a b : Bool, (a == b) = !(a ^^ b) := by decide
  unfold block lost costIn diff
  rw [aux]
  apply spec_cost
  intro l r
  simp at l r
  simp [out,l,r]

def incidence : List Op → Bits → Bits → Nat
  | [],_,_ => 0
  | g :: p,x,y => costIn g x y + incidence p (step g x) (step g y)
def changes : List Op → Bits → Bits → Nat
  | [],_,_ => 0
  | g :: p,x,y => diff (out g x) (out g y) + changes p (step g x) (step g y)
end Audit.Packing
