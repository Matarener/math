import MCSPAudit.OFreeze
import MCSPAudit.OBudget
namespace Audit.O11
open Program Cut Packing Repair
open X7 (supported)
open Sampling hiding eval budget
open Spec.Test C8.Projection
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {β F : Type} {inputs tests : List Bits} {s k n w m h J M d u t j H B L : Nat}
  {K : Arithmetic F} {X : Nat → F} {v : Fin m → Column} {E : Code (Fin m) β} {G : Grid β}

theorem mcsp_gain (src : Source ids inputs v k (2*B+1) K X) (f : Fast m h J M G E d)
    (cost : Cost E n) (limit : innerCost k n G.pts.length ≤ s) (big : 3 ≤ B)
    (bound : countBound inputs.length s < 2^(b+1)) (room : b*r < ids.length)
    (seeds : List Coin) {e M0 Q : Nat}
    (small : testBound ids.length inputs.length s R r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e)
    (size : ∀ c ∈ seeds, S c.2 ≤ M0)
    (ports : ∀ c ∈ seeds, arity c.2 ≤ Q)
    (ok : ∀ c ∈ seeds, ∀ g : Guesses, (∀ i, (g i).src ∈ ids) →
      (prepared11 c.1 (trimmed c) g B).flatMap addresses ⊆ ids)
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < L^j) (pos : 1 ≤ L)
    (test : Limit ids.length 0 b R B r L t H u Q 0 d (Spec.mass (C8.columns G E v))) :
    2*ids.length+t < M0 := by
  obtain ⟨Ω,draw⟩ := construct src f cost limit (by omega)
  obtain ⟨A,tests,plan⟩ := make_plan src.addr bound room R
  obtain ⟨c,hc,_,_,good,wit⟩ := O11.select plan draw hr seeds small err
  have ne : ids ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨_,sz,k,_⟩ := clean_spec c.1 c.2
  have split := (split_cost (trimmed c)).2.1
  have a := O11.budget draw.data.pos draw.data.le
    (show queries (trimmed c) ≤ arity (trimmed c) by omega)
    (Nat.le_trans k (ports c hc)) test
  exact Nat.lt_of_lt_of_le (O11.above_two good draw.data ne big draw.proj rad
    (ok c hc) wit hr le power pos a) (Nat.le_trans sz (size c hc))

end Audit.O11
