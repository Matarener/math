import MCSPAudit.SACount
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {inputs : List Bits} {s w d : Nat} {js : List Column}
def testBound (N n s R r : Nat) := budget N (countBound n s) R r

structure Plan (ids : Row) (inputs : List Bits) (s R r b : Nat)
    (A tests : List Bits) : Prop where
  exactYes : ∀ x, x ∈ A ↔ mcsp ids inputs s x = true
  cap : A.length < 2^(b+1)
  checks : Checks A tests (mcsp ids inputs s) ids [] R r
  size : tests.length ≤ testBound ids.length inputs.length s R r
  validTests : ∀ x ∈ tests, supported ids x

theorem make_plan (a : Addresses ids inputs) (bound : countBound inputs.length s < 2^(b+1))
    (room : b*r < ids.length) (R : Nat) :
    ∃ A tests, Plan ids inputs s R r b A tests := by
  obtain ⟨A,d,h⟩ := all_positive a.nd inputs s
  have cap := count_mcsp (ids := ids) (inputs := inputs) (s := s) d (fun x => (h x).mp)
  have small := Nat.lt_of_le_of_lt cap bound
  have sep := no_period (symmetric a s) (mcsp_zero _ _ _) (fun x => (h x).mpr) small room
  have ne : ids ≠ [] := List.ne_nil_of_length_pos (by omega)
  have patch : Patch ids [] A (mcsp ids inputs s) :=
    ⟨fun x => (h x).mp,fun _ _ y _ _ => (h y).mpr⟩
  obtain ⟨ts,c,e⟩ := test_list a.nd ne patch sep R
  obtain ⟨l,t,le,v⟩ := trim c
  exact ⟨A,l,h,small,t,Nat.le_trans le (Nat.le_trans e
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _)),v⟩

structure Frozen (Ω A : List Bits) (ids : Row) (R r b w : Nat) (c : Seed) : Prop where
  unchanged : Ω.filter (eval c) = Ω
  uniform : Uniform (Ω.filter (eval c))
  patterns : Exact (Ω.filter (eval c)) ids w
  sample : Sample Ω A c.1 (core c.1 c.2) ids [] R b
  witness : ∀ v, Short ids r v → ∃ x, eval c (add x v) ≠ eval c x

variable {tests : List Bits}

theorem freeze (t : Plan ids inputs s R r b A tests) (draw : Draws Ω ids inputs js s w d)
    (pos : 0 < w) (hr : 2 ≤ r) {c : Seed}
    (pass : ∀ x ∈ tests, eval c x = mcsp ids inputs s x) : Frozen Ω A ids R r b w c := by
  have h : c ∈ keep (mcsp ids inputs s) tests [c] := kept.mpr ⟨by simp,pass⟩
  have sub : Ω ⊆ A := fun x hx => (t.exactYes x).mpr (draw.support x hx)
  obtain ⟨e,u,l,z⟩ := fixed h t.checks draw.space.nd sub t.cap (domain draw.coset)
    draw.space.uniform draw.proj pos hr
  exact ⟨e,u,exact_patterns u (by rw [e]; exact draw.proj),l,z⟩

theorem finite_coins (t : Plan ids inputs s R r b A tests)
    (draw : Draws Ω ids inputs js s w d) (pos : 0 < w) (hr : 2 ≤ r)
    {m : Nat} (seeds : List Seed)
    (err : ∀ x, supported ids x → seeds.countP (fun c => eval c x != mcsp ids inputs s x) ≤ m)
    (small : testBound ids.length inputs.length s R r * m < seeds.length) :
    let cs := keep (mcsp ids inputs s) tests seeds
    0 < cs.length ∧ seeds.length ≤ cs.length + testBound ids.length inputs.length s R r*m ∧
    (∀ c ∈ cs, c ∈ seeds ∧ Frozen Ω A ids R r b w c) ∧
    ∀ event : Bits → Bool, (cs.flatMap (fun _ => Ω)).countP event =
      cs.length * Ω.countP event := by
  have k := kept_bound (truth := mcsp ids inputs s) seeds tests
    (fun x hx => err x (t.validTests x hx))
  have le := Nat.mul_le_mul_right m t.size
  dsimp only
  refine ⟨by omega,by omega,?_,independent seeds _ Ω⟩
  intro c hc
  exact ⟨(kept.mp hc).1,freeze t draw pos hr (kept.mp hc).2⟩

end Audit.Sampling
