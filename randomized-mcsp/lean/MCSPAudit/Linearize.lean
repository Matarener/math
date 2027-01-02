import MCSPAudit.Trees
/-! Section 7. Straight-line instructions read both inputs before writing.
A register can be read arbitrarily many times, including after an overwrite. -/
namespace Audit.Program

structure Wire where
  src : Nat
  sign : Bool
def Wire.read (w : Wire) (x : Bits) := x w.src ^^ w.sign

structure Op where
  dst : Nat
  left : Wire
  right : Wire
  isAnd : Bool
  neg : Bool

def add (x y : Bits) : Bits := fun i => x i ^^ y i
def write (x : Bits) (i : Nat) (v : Bool) : Bits := fun j => if j = i then v else x j

def step (g : Op) (x : Bits) : Bits :=
  let a := g.left.read x
  let b := g.right.read x
  write x g.dst ((if g.isAnd then a && b else a ^^ b) ^^ g.neg)

def lin (g : Op) (d : Bits) : Bits :=
  write d g.dst (if g.isAnd then false else d g.left.src ^^ d g.right.src)

def run (o : Wire) : List Op → Bits → Bool
  | [], x => o.read x
  | g :: p, x => run o p (step g x)

def ports (o : Wire) : List Op → Bits → List Bool
  | [], d => [d o.src]
  | g :: p, d =>
    let tail := ports o p (lin g d)
    if g.isAnd then d g.left.src :: d g.right.src :: tail else tail

def ands (p : List Op) := p.countP Op.isAnd
def xors (p : List Op) := p.countP (fun g => !g.isAnd)

theorem costs (o : Wire) (p : List Op) (d : Bits) :
    (ports o p d).length = 2 * ands p + 1 ∧ xors p + ands p = p.length := by
  induction p generalizing d with
  | nil => simp [ports,xors,ands]
  | cons g p ih =>
    have := ih (lin g d)
    cases h : g.isAnd <;>
      simp [ports,xors,ands,h] at * <;> omega

theorem lin_add (g : Op) (x y : Bits) :
    lin g (add x y) = add (lin g x) (lin g y) := by
  funext j
  by_cases hj : j = g.dst
  · cases h : g.isAnd <;> simp [add,lin,write,hj,h]
    cases x g.left.src <;> cases y g.left.src <;>
      cases x g.right.src <;> cases y g.right.src <;> decide
  · simp [add,lin,write,hj]

theorem linear (o : Wire) (p : List Op) (x y : Bits) :
    ports o p (add x y) = List.zipWith (· ^^ ·) (ports o p x) (ports o p y) := by
  induction p generalizing x y with
  | nil => rfl
  | cons g p ih =>
    cases h : g.isAnd <;> simp [ports,h,lin_add,ih,List.zipWith,add]

theorem step_diff (g : Op) (x d : Bits)
    (h : g.isAnd = true → d g.left.src = false ∧ d g.right.src = false) :
    step g (add x d) = add (step g x) (lin g d) := by
  funext j
  by_cases hj : j = g.dst
  · cases e : g.isAnd with
    | true =>
      obtain ⟨a,b⟩ := h e
      simp [step,lin,add,write,Wire.read,hj,e,a,b]
    | false =>
      simp only [step,lin,add,write,Wire.read,hj,e,if_true,Bool.false_eq_true,if_false]
      have aux : ∀ a b c d s t n : Bool,
        ((((a ^^ b) ^^ s) ^^ ((c ^^ d) ^^ t)) ^^ n) =
          ((((a ^^ s) ^^ (c ^^ t)) ^^ n) ^^ (b ^^ d)) := by decide
      exact aux _ _ _ _ _ _ _
  · simp [step,lin,add,write,hj]

def Kernel (o : Wire) (p : List Op) (d : Bits) := ∀ b ∈ ports o p d, b = false

theorem period (o : Wire) (p : List Op) (d : Bits) (h : Kernel o p d)
    (x : Bits) : run o p (add x d) = run o p x := by
  induction p generalizing x d with
  | nil =>
    have e := h (d o.src) (by simp [ports])
    simp [run,Wire.read,add,e]
  | cons g p ih =>
    have stable : g.isAnd = true → d g.left.src = false ∧ d g.right.src = false := by
      intro e
      exact ⟨h _ (by simp [ports,e]),h _ (by simp [ports,e])⟩
    have ht : Kernel o p (lin g d) := by
      intro b hb
      exact h b (by cases e : g.isAnd <;> simp [ports,e,hb])
    rw [run,run,step_diff g x d stable]
    exact ih _ ht _

/-- 'short' may include any set of forbidden, nonzero input shifts.
Only the same realization of the randomized circuit is used. -/
theorem distance (o : Wire) (p : List Op) (short : Bits → Prop)
    (witness : ∀ d, short d → ∃ x, run o p (add x d) ≠ run o p x) :
    ∀ d, short d → ¬ Kernel o p d := by
  intro d hd h
  obtain ⟨x,e⟩ := witness d hd
  exact e (period o p d h x)
end Audit.Program
