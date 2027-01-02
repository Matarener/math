import MCSPAudit.CodeChange
namespace Audit.C8.Inner
abbrev Product9 := Symbol → Symbol → Symbol

def frob (b : Product9) : Nat → Symbol → Symbol
  | 0, x => x
  | n+1, x => b (frob b n x) (frob b n x)

def polar (b : Product9) : Twists := fun t x y =>
  if t.val = 0 then b x y else add (b x (frob b t.val y)) (b y (frob b t.val x))

variable {β : Type} {B : Grid β} {g : Nat} {b : Product9}

/-- Numerical and multiplicative properties of one-point evaluation spaces.
No distance of a product code or a binary square is assumed here. -/
structure Layers (B : Grid β) (g : Nat) (b : Product9) where
  L : Nat → Outer β → Prop
  space : ∀ a, Space (L a)
  mono : ∀ {a d x}, a ≤ d → L a x → L d x
  product : ∀ {a d x y}, L a x → L d y → L (a+d) (twist b x y)
  many : ∀ a, g ≤ a → a < B.pts.length → Dim (L a) (9*(a+1-g))
  roots : ∀ a, a < B.pts.length → ∀ x, L a x → x ≠ nilV →
    B.pts.length - a ≤ B.pts.countP (nz x)

def power (b : Product9) (t : Nat) (x : Outer β) : Outer β :=
  fun p => frob b t (slice x p.1) p.2

theorem layers_power (D : Layers B g b) {a x} (hx : D.L a x) (t : Nat) :
    D.L (2^t*a) (power b t x) := by
  induction t with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact hx
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
    exact D.product ih ih

theorem layers_polar (D : Layers B g b) {a x y} (hx : D.L a x) (hy : D.L a y)
    (t : Fin 5) : D.L (17*a) (twist (polar b t) x y) := by
  have q : 2^t.val ≤ 16 := Nat.pow_le_pow_right (by decide) (show t.val ≤ 4 by omega)
  have bound : a + 2^t.val*a ≤ 17*a := by
    have := Nat.mul_le_mul_right a q
    omega
  by_cases z : t.val = 0
  · have e : polar b t = b := by funext u v; simp [polar,z]
    rw [e]; exact D.mono (by omega : a+a ≤ 17*a) (D.product hx hy)
  have e : twist (polar b t) x y =
      add (twist b x (power b t.val y)) (twist b y (power b t.val x)) := by
    funext p
    simp [twist,polar,z,add]
    rfl
  rw [e]
  exact D.mono bound ((D.space _).plus (D.product hx (layers_power D hy _))
    (D.product hy (layers_power D hx _)))

def FilteredTower (P g : Nat → Nat) (b : Product9) :=
  ∀ i, ∃ (β : Type) (B : Grid β), B.pts.length = P i-1 ∧ Nonempty (Layers B (g i) b)

theorem evaluations {P G} (f : FilteredTower P G b) : Evaluations P G (polar b) := by
  intro i a lo hi
  obtain ⟨β,B,len,⟨D⟩⟩ := f i
  refine ⟨β,B,D.L a,D.L (17*a),len,D.space _,D.space _,D.many a lo (by omega),
    fun _ _ x y t => layers_polar D x y t,?_⟩
  rw [← len]
  exact D.roots _ (by omega)

theorem from_layers {P G} (f : FilteredTower P G b) (l : List Op)
    (h : mix l = polar b) : Proposition15 P G :=
  concatenate (decoder l) (h.symm ▸ evaluations f)
end Audit.C8.Inner
