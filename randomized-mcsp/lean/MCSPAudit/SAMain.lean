import MCSPAudit.SADistribution
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {β F : Type} {inputs tests : List Bits} {s k n w m h J M d u t j H B L : Nat}
  {K : Arithmetic F} {X : Nat → F} {v : Fin m → Column} {E : Code (Fin m) β} {G : Grid β}

/-- The tests and sampling distribution are fixed before the coins.
Every retained realization preserves the full list and exact cylinder counts. -/
theorem before_coins (src : Source ids inputs v k w K X) (f : Fast m h J M G E d)
    (cost : Cost E n) (limit : innerCost k n G.pts.length ≤ s) (big : 2 ≤ w)
    (bound : countBound inputs.length s < 2^(b+1)) (room : b*r < ids.length)
    (hr : 2 ≤ r) (R : Nat) :
    ∃ Ω A tests, Draws Ω ids inputs (C8.columns G E v) s w d ∧
      Plan ids inputs s R r b A tests ∧ Exact Ω ids w ∧
      ∀ (seeds : List Seed) (e : Nat),
        (∀ x, supported ids x → seeds.countP (fun c => eval c x != mcsp ids inputs s x) ≤ e) →
        testBound ids.length inputs.length s R r * e < seeds.length →
        let cs := keep (mcsp ids inputs s) tests seeds
        0 < cs.length ∧ seeds.length ≤ cs.length + testBound ids.length inputs.length s R r*e ∧
        (∀ c ∈ cs, c ∈ seeds ∧ Frozen Ω A ids R r b w c) ∧
        ∀ event : Bits → Bool, (cs.flatMap (fun _ => Ω)).countP event =
          cs.length * Ω.countP event := by
  obtain ⟨Ω,draw⟩ := construct src f cost limit big
  obtain ⟨A,tests,plan⟩ := make_plan src.addr bound room R
  exact ⟨Ω,A,tests,draw,plan,exact_patterns draw.space.uniform draw.proj,
    fun seeds _ => finite_coins plan draw (by omega) hr seeds⟩

theorem gain (src : Source ids inputs v k (2*B+1) K X) (f : Fast m h J M G E d)
    (cost : Cost E n) (limit : innerCost k n G.pts.length ≤ s) (big : 3 ≤ B)
    (bound : countBound inputs.length s < 2^(b+1)) (room : b*r < ids.length)
    {support : Seed → Prop} {At : (Seed → Prop) → Nat → Prop} {S : Nat}
    (law : ErrorLaw support At (testBound ids.length inputs.length s R r))
    (err : ∀ x, supported ids x → At (fun c => eval c x ≠ mcsp ids inputs s x) 1)
    (size : ∀ c, support c → c.2.length ≤ S)
    (ok : ∀ c, support c → ∀ g : Guesses, (∀ i, (g i).src ∈ ids) →
      (prepared c.1 (core c.1 c.2) (advice g) B).flatMap addresses ⊆ ids)
    (rad : 2 ≤ R) (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < L^j) (pos : 1 ≤ L)
    (test : Threshold ids.length 0 b R B r L t H u d (Spec.mass (C8.columns G E v))) :
    2*ids.length+t < S := by
  obtain ⟨Ω,draw⟩ := construct src f cost limit (by omega)
  obtain ⟨A,tests,plan⟩ := make_plan src.addr bound room R
  obtain ⟨c,hc,z⟩ := law_freeze plan draw (by omega) hr law err
  have ne : ids ≠ [] := List.ne_nil_of_length_pos (by omega)
  exact Nat.lt_of_lt_of_le (source_above_two z.sample draw.data ne big draw.proj rad
    (ok c hc) z.witness hr le power pos test) (size c hc)

end Audit.Sampling
