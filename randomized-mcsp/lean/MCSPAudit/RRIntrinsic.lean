import MCSPAudit.RRTower
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

open Spec Spec.Test

/-- Alternative input: the cardinality consequence of Riemann--Roch is
only needed along a cofinal sequence of degrees. -/
def Late (A : Pointed β R) (g : Nat) :=
  ∀ b, ∃ a, b ≤ a ∧ ∃ s : List R, s.Nodup ∧ (∀ f ∈ s, InL A a f) ∧
    512^(a+1-g) ≤ s.length

theorem late_iff (A : Pointed β R) (g : Nat) :
    Late A g ↔ ∀ n, gaps A n ≤ g := by
  constructor
  · intro h n
    obtain ⟨a,le,s,ds,u,b⟩ := h n
    obtain ⟨t,_,v,len⟩ := enumerate A a
    have q := Nat.le_trans b (fits ds (show s ⊆ t from fun x hx => (v x).mpr (u x hx)))
    rw [len] at q
    have k : a+1-g ≤ a+1-gaps A a :=
      Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge q (Nat.pow_lt_pow_right (by decide) e))
    have := gap_le A a
    have := gap_mono A le
    omega
  · intro h n
    obtain ⟨l,d,u,r⟩ := enumerate A n
    exact ⟨n,Nat.le_refl _,l,d,fun x => (u x).mp,
      by rw [r]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (h n) _)⟩

/-- The classical RR identity with nonnegative correction, interpreted
over a field of 512 elements. No vanishing of the correction is needed. -/
theorem rr_identity {A : Pointed β R} {g : Nat}
    (h : ∀ b, ∃ a r t : Nat, b ≤ a ∧ r+g = a+1+t ∧
      ∃ s : List R, s.Nodup ∧ (∀ f ∈ s, InL A a f) ∧ s.length = 512^r) :
    ∀ n, gaps A n ≤ g := by
  apply (late_iff _ _).mp
  intro b
  obtain ⟨a,r,t,le,e,s,d,v,u⟩ := h b
  exact ⟨a,le,s,d,v,by rw [u]; apply Nat.pow_le_pow_right (by decide); omega⟩

/-- Only the marked affine data, without a dimension, gap or distance bound. -/
structure Family where
  idx : Nat → Type
  ring : Nat → Type
  points : ∀ i, Grid (idx i)
  data : ∀ i, Pointed (idx i) (ring i)

def points (F : Family) (i : Nat) := (F.points i).pts.length + 1
noncomputable def defect (F : Family) (i : Nat) :=
  gaps (F.data i) ((F.points i).pts.length - 1)

theorem at_defect (F : Family) : FilteredTower (points F) (defect F) mul := by
  intro i
  exact ⟨F.idx i,F.points i,rfl,⟨layers (F.data i) (F.points i) _ (Nat.le_refl _)⟩⟩

theorem at_genus (F : Family) {g} (u : ∀ i, Late (F.data i) (g i)) :
    FilteredTower (points F) g mul := by
  intro i
  exact ⟨F.idx i,F.points i,rfl,⟨layers (F.data i) (F.points i) _ ((late_iff _ _).mp (u i) _)⟩⟩

theorem intrinsic_spectrum (F : Family) {d₀} (a : Asymptotic (points F) (defect F) d₀) :
    ∃ K : Nat, ∀ m h : Nat, 1 ≤ m → 1 ≤ h →
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K 810 B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(810^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) :=
  F512.tower_to_spectrum a (at_defect F)

end Audit.C8.RR
