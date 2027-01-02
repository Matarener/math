import MCSPAudit.ITests
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical
theorem restrict_schedule {U V : Domain} {D C p s l} (sub : ∀ x, V x → U x)
    (h : Schedule U D C p s l) : Schedule V D C p s l := by
  have eq {f g} (a : Same U f g) : Same V f g := by
    obtain ⟨b,e⟩ := a
    exact ⟨b,fun x hx => e x (sub x hx)⟩
  induction p generalizing s l with
  | nil => trivial
  | cons g p ih =>
    cases g with
    | bin g => exact ih h
    | ask q =>
      refine ⟨?_,ih h.2⟩
      rcases h.1 with (⟨i,e⟩|⟨f,hf,e⟩|e)|⟨⟨f,hf,e⟩,a,n,w,u⟩
      · exact .inl (.inl ⟨i,eq e⟩)
      · exact .inl (.inr (.inl ⟨f,hf,eq e⟩))
      · exact .inl (.inr (.inr (eq e)))
      · exact .inr ⟨⟨f,hf,eq e⟩,a,n,w,fun x y hx hy => u x y (sub x hx) (sub y hy)⟩

open Sampling hiding eval budget
open Spec.Test C8.Projection
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {β F : Type} {inputs tests : List Bits} {s k n w m h J M d u t j H B L : Nat}
  {K : Arithmetic F} {X : Nat → F} {v : Fin m → Column} {E : Code (Fin m) β} {G : Grid β}

theorem mcsp_classes (src : Source ids inputs v k (2*B+1) K X) (f : Fast m h J M G E d)
    (cost : Cost E n) (limit : innerCost k n G.pts.length ≤ s) (big : 3 ≤ B)
    (bound : countBound inputs.length s < 2^(b+1)) (room : b*r < ids.length)
    (seeds : List Coin) {e M0 Z W : Nat}
    (small : testBound ids.length inputs.length s R r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (size : ∀ c ∈ seeds, S c.2 ≤ M0)
    (classes : ∀ c ∈ seeds, ∃ C, List.length C ≤ Z ∧
      Schedule (supported ids) W C c.2 id [])
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < L^j) (pos : 1 ≤ L)
    (test : X7.Threshold ids.length 0 b R B r L (t+w) H u d (Spec.mass (C8.columns G E v)))
    (bill : Budget W Z w) : 2*ids.length+t < M0 := by
  obtain ⟨Ω,draw⟩ := construct src f cost limit (by omega)
  obtain ⟨Y,tests,plan⟩ := make_plan src.addr bound room R
  apply on_tests plan draw big (List.ne_nil_of_length_pos (by omega)) seeds small err size _
    rad hr le power pos test bill
  intro c hc _
  obtain ⟨C,len,h⟩ := classes c hc
  exact ⟨C,len,restrict_schedule plan.validTests h⟩

theorem mcsp_rank (src : Source ids inputs v k (2*B+1) K X) (f : Fast m h J M G E d)
    (cost : Cost E n) (limit : innerCost k n G.pts.length ≤ s) (big : 3 ≤ B)
    (bound : countBound inputs.length s < 2^(b+1)) (room : b*r < ids.length)
    (seeds : List Coin) {e M0 Z W : Nat}
    (small : testBound ids.length inputs.length s R r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (size : ∀ c ∈ seeds, S c.2 ≤ M0)
    (rank : ∀ c ∈ seeds, ∃ B0, List.length B0 ≤ Z ∧
      RankOn (supported ids) W B0 c.2 id [])
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < L^j) (pos : 1 ≤ L)
    (test : X7.Threshold ids.length 0 b R B r L (t+w) H u d (Spec.mass (C8.columns G E v)))
    (bill : Budget W (2^Z-1) w) : 2*ids.length+t < M0 := by
  apply mcsp_classes src f cost limit big bound room seeds small err size _
    rad hr le power pos test bill
  intro c hc
  obtain ⟨B0,len,h⟩ := rank c hc
  have := Nat.pow_le_pow_right (by decide : 0 < 2) len
  have := sums_size B0
  exact ⟨sums B0,by omega,schedule_of_rank h⟩

end Audit.IR
