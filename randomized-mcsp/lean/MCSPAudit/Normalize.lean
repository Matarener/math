import MCSPAudit.Coverage
/-! All sixteen binary truth tables. A signed AND or XOR on the two
source registers (possibly repeated) suffices, even for a projection or
a constant. This normalization costs exactly one position per operation.
It is for conservation, not a claim of optimal simplification. -/
namespace Audit.Cut
open Program Classical

structure Binary where
  dst : Nat
  left : Nat
  right : Nat
  fn : Bool → Bool → Bool

def Binary.step (g : Binary) (x : Bits) : Bits :=
  write x g.dst (g.fn (x g.left) (x g.right))

def original (o : Wire) : List Binary → Bits → Bool
  | [], x => o.read x
  | g :: p,x => original o p (g.step x)

def formula (k s t a b c x y : Bool) :=
  logic k ((if s then y else x) ^^ a) ((if t then y else x) ^^ b) ^^ c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem sixteen (f : Bool → Bool → Bool) :
    ∃ k s t a b c : Bool, ∀ x y, formula k s t a b c x y = f x y := by
  have cases16 (v w u z : Bool) :
      ∃ k s t a b c : Bool,
        formula k s t a b c false false = v ∧
        formula k s t a b c false true = w ∧
        formula k s t a b c true false = u ∧
        formula k s t a b c true true = z := by
    cases v <;> cases w <;> cases u <;> cases z <;> decide
  obtain ⟨k,s,t,a,b,c,h0,h1,h2,h3⟩ :=
    cases16 (f false false) (f false true) (f true false) (f true true)
  exact ⟨k,s,t,a,b,c,by intro x y; cases x <;> cases y <;> assumption⟩

theorem one_op (g : Binary) :
    ∃ q : Op, q.dst = g.dst ∧
      (q.left.src = g.left ∨ q.left.src = g.right) ∧
      (q.right.src = g.left ∨ q.right.src = g.right) ∧
      ∀ x, step q x = g.step x := by
  obtain ⟨k,s,t,a,b,c,h⟩ := sixteen g.fn
  refine ⟨⟨g.dst,⟨if s then g.right else g.left,a⟩,
    ⟨if t then g.right else g.left,b⟩,k,c⟩,rfl,?_,?_,?_⟩
  · cases s <;> simp
  · cases t <;> simp
  · intro x
    have e := h (x g.left) (x g.right)
    cases s <;> cases t <;> simp [step,Binary.step,Wire.read,formula,logic] at * <;> rw [e]

noncomputable def normal (p : List Binary) : List Op := p.map (fun g => (one_op g).choose)

theorem normal_len (p : List Binary) : (normal p).length = p.length := by simp [normal]
theorem normal_run (o : Wire) (p : List Binary) (x : Bits) :
    run o (normal p) x = original o p x := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih =>
    change run o (normal p) (step (one_op g).choose x) = _
    rw [(one_op g).choose_spec.2.2.2,ih]
    rfl

/-- Unconditional conservation and preservation for arbitrary binary gates.
No acceptance, randomness, width, minimality or fan-out assumptions. -/
theorem arbitrary (o : Wire) (p : List Binary) (adv : Advice) {B : Nat} (pos : 0 < B)
    (x : Bits) :
    let q := normal p
    let f := compile o q adv B x
    let ids := traceIds x (prepared o q adv B)
    (ids.map Prod.fst).Perm (List.range' 0 p.length) ∧
    (ids.map Prod.fst).Nodup ∧ ids.map Prod.snd = layout f ∧
    Forest.cost f = xors q ∧ Forest.cost f + ands q = p.length ∧
    (∀ R : Reducer, ∀ y, Agree x y (R.keep (Forest.rows f R x)) →
      original o p y = original o p x) := by
  have h := physical o (normal p) adv pos x
  refine ⟨by simpa only [normal_len] using h.complete,h.unique,h.assignment,
    h.xor_cost,by simpa only [normal_len] using h.total,?_⟩
  intro R y a
  rw [← normal_run,← normal_run]
  exact affine_preserves o (normal p) adv pos R x y a
end Audit.Cut
