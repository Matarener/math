import MCSPAudit.WSGS
namespace Audit.C8.Projection
open Spec Spec.Test Repair Cut Guards
variable {α β F : Type} {ids : Row} {v : α → Column} {inputs : List Bits}
  {E : Code α β} {B : Grid β} {js : List Column} {Ω : List Bits}

theorem lift_built (A : Grid α)
    (raw : ∀ x ∈ inputs, Span ids (columns B E v) x)
    {x} (h : Built ids (A.pts.map v) inputs x) : Span ids (columns B E v) x := by
  induction h with
  | unit => exact .unit
  | rawBit e => exact raw _ e
  | xor _ _ p q => exact .plus p q
  | andGate e _ _ _ _ =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact .product (List.mem_map.mpr ⟨_,B.full _,recover E v i⟩)

theorem lift_raw (B : Grid β) (E : Code α β)
    (taps : ∀ x ∈ inputs, ∃ i, ma ids (v i) = x) :
    ∀ x ∈ inputs, Span ids (columns B E v) x := by
  intro x hx
  obtain ⟨i,rfl⟩ := taps x hx
  exact .left (List.mem_map.mpr ⟨_,B.full _,recover E v i⟩)

/-- Field identities used for interpolation. read c y models a fixed
nonzero binary functional on c*y. -/
structure Arithmetic (F : Type) where
  z : F
  e : F
  plus : F → F → F
  mul : F → F → F
  read : F → F → Bool
  ne : e ≠ z
  unit : ∀ x, mul x e = x
  cancel : ∀ x y, plus x y = z ↔ x = y
  zero : ∀ x, mul x z = z
  zero' : ∀ x, mul z x = z
  domain : ∀ x y, x ≠ z → y ≠ z → mul x y ≠ z
  distrib : ∀ x y z, mul (plus x y) z = plus (mul x z) (mul y z)
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  commute : ∀ x y z, mul x (mul y z) = mul y (mul x z)
  read_zero : ∀ c, read c z = false
  detect : ∀ x, x ≠ z → ∃ c, read c x = true
  read_add : ∀ c x y, read c (plus x y) = (read c x ^^ read c y)
  read_mul : ∀ c x y, read c (mul x y) = read (mul c x) y

variable (K : Arithmetic F) (X : Nat → F)

def pow (x : F) : Nat → F
  | 0 => K.e
  | n+1 => K.mul x (pow x n)

def signal (ids : Row) (c : F) (f : Nat → F) : Bits :=
  fun i => one ids i && K.read c (f i)

def Powers (ids : Row) (js : List Column) (r : Nat) :=
  ∀ t, t < r → ∀ c, Span ids js (signal K ids c (fun i => pow K (X i) t))

def Shows (ids : Row) (js : List Column) (r : Nat) (f : Nat → F) :=
  ∀ t, t < r → ∀ c, Span ids js
    (signal K ids c (fun i => K.mul (pow K (X i) t) (f i)))

theorem linear_factor {r : Nat} {f : Nat → F} (w : Shows K X ids js (r+1) f) (y : F) :
    Shows K X ids js r (fun i => K.mul (K.plus (X i) y) (f i)) := by
  intro t h c
  have p := Span.plus (w (t+1) (by omega) c) (w t (by omega) (K.mul c y))
  refine Eq.mp (congrArg (Span ids js) ?_) p
  funext i
  simp only [Program.add,signal,pow,K.assoc]
  rw [K.commute (pow K (X i) t) (K.plus (X i) y),K.distrib,K.read_add,
    K.read_mul c y]
  cases one ids i <;> simp
end Audit.C8.Projection
