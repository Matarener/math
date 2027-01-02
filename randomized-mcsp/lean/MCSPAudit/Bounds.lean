import MCSPAudit.Guards
import MCSPAudit.Price

/-! Unnormalized finite sums. U is a sum, not a mean. -/
namespace Audit
open Guards

def total (Ω : List Bits) (f : Bits → Nat) := (Ω.map f).sum

theorem aggregate (Ω : List Bits) (f : Bits → Forest) (gs : List Gate)
    (N a S p b : Nat)
    (h : ∀ x ∈ Ω, 2*N+a ≤ S+2*(p+b) +
      3*Forest.comparisons (f x) + 22*Forest.marks (f x) + 2*charges gs x) :
    2*(Ω.length*N)+Ω.length*a ≤ Ω.length*S+2*(Ω.length*p+Ω.length*b) +
      3*total Ω (fun x => Forest.comparisons (f x)) +
      22*total Ω (fun x => Forest.marks (f x)) + 2*total Ω (charges gs) := by
  induction Ω with
  | nil => simp [total]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

/-- A deterministic certificate for the inequalities at the two ends of
the repair step. Nonidentity comparisons include the exceptional targets. -/
structure RepairData (Ω : List Bits) (f : Bits → Forest) (u : Bits → Nat)
    (H J original : Nat) : Prop where
  fails : ∃ fail : Bits → Nat, Ω.length*original ≤ 2*total Ω fail ∧
    ∀ x ∈ Ω, fail x ≤ 3*u x
  cmp : ∀ x ∈ Ω, Forest.comparisons (f x) ≤ H + 1 + original + 3*u x
  marks : ∀ x ∈ Ω, Forest.marks (f x) ≤ H + J + 2*u x

theorem sum_bound (Ω : List Bits) (f u : Bits → Nat) (c k : Nat)
    (h : ∀ x ∈ Ω, f x ≤ c + k*u x) :
    total Ω f ≤ Ω.length*c + k*total Ω u := by
  induction Ω with
  | nil => simp [total]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.mul_add] at *
    omega

/-- Section 6, with all denominators cleared. The test for a physical gate is
fixed across anchors. No independence between charges at different gates. -/
theorem sectionSix (Ω A : List Bits) (ids : List Nat) (acc : Bits → Prop)
    (R : Reducer) (f : Bits → Forest) (gs : List Gate) (u : Bits → Nat)
    (N a S p b H J original τ : Nat)
    (hu : Uniform Ω) (sub : Ω ⊆ A) (correct : Local A ids acc)
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (size : N ≤ ids.length + p)
    (glue : ∀ x ∈ Ω, ∀ y, (∀ part ∈ f x, part.holds x y) → acc y)
    (physical : ∀ x ∈ Ω, Forest.cost (f x) + a ≤ S)
    (count : gs.length ≤ a) (eligible : ∀ g ∈ gs, Eligible Ω g)
    (cover : ∀ x ∈ Ω, Forest.extra (f x) R x ≤ charges gs x)
    (repair : RepairData Ω f u H J original)
    (hits : Ω.length*J ≤ 2*(Ω.length*τ) + 16*total Ω u) :
    7*(Ω.length*a) + 16*(Ω.length*N) ≤
      8*(Ω.length*S + 2*(Ω.length*p + Ω.length*b) + 3*Ω.length +
          25*(Ω.length*H) + 44*(Ω.length*τ) + 423*total Ω u) := by
  have joint := aggregate Ω f gs N a S p b (by
    intro x hx
    have bound := sharperAnchor A ids acc b correct cap nd x (sub hx) (f x) R (glue x hx)
    have := physical x hx
    have := cover x hx
    omega)
  have tails : 16 * total Ω (charges gs) ≤ Ω.length*a :=
    Nat.le_trans (all_gates hu gs eligible) (Nat.mul_le_mul_left _ count)
  obtain ⟨fail,hf,hs⟩ := repair.fails
  have bad := sum_bound Ω fail u 0 3 (by simpa using hs)
  have cmp := sum_bound Ω (fun x => Forest.comparisons (f x)) u (H+1+original) 3 repair.cmp
  have mk := sum_bound Ω (fun x => Forest.marks (f x)) u (H+J) 2 repair.marks
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero] at cmp mk bad
  omega
/-- Implication back to the constants of the original paper, including
the case S < 2*N. -/
theorem published (a N S pb unit H τ U : Nat)
    (h : 7*a + 16*N ≤ 8*(S + 2*pb + 3*unit + 25*H + 44*τ + 423*U)) :
    13*a + 32*N ≤ 16*(S + 2*pb + 3*unit + 42*H + 78*τ + 729*U) := by omega
end Audit
