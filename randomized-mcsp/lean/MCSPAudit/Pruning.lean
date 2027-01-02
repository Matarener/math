import MCSPAudit.Consequence

namespace Audit.Repair
open Cut Program
open Guards (Uniform pairSum)

def trim (o : Wire) : List Op → List Op
  | [] => []
  | g :: p =>
    let q := trim o p
    if consumers o g.dst q = 0 then q else g :: q

theorem unused (o : Wire) (p : List Op) (j : Nat) (a b : Bits)
    (dead : consumers o j p = 0) (e : ∀ i, i ≠ j → a i = b i) :
    run o p a = run o p b := by
  induction p generalizing a b with
  | nil =>
    have hj : o.src ≠ j := by intro he; simp [consumers,he] at dead
    simp [run,Wire.read,e _ hj]
  | cons g p ih =>
    rw [consumers] at dead
    have hp : pinCount g j = 0 := by omega
    have hl : g.left.src ≠ j := by intro he; simp [pinCount,he] at hp
    have hr : g.right.src ≠ j := by intro he; simp [pinCount,he] at hp
    have eq : ∀ i, i = g.dst ∨ i ≠ j → step g a i = step g b i := by
      intro i h
      simp only [step,write,Wire.read,e _ hl,e _ hr]
      split
      · rfl
      next ne => exact e _ (h.resolve_left ne)
    rw [run,run]
    by_cases h : g.dst = j
    · have same : step g a = step g b := by
        funext i
        exact eq i (by rw [h]; exact Classical.em _)
      rw [same]
    · rw [if_neg h] at dead
      exact ih _ _ (by omega) (fun i ne => eq i (Or.inr ne))

theorem prune_live (o : Wire) (p : List Op) :
    Live o (trim o p) ∧ (trim o p).Sublist p ∧ ∀ x, run o (trim o p) x = run o p x := by
  induction p with
  | nil => exact ⟨trivial,.slnil,fun _ => rfl⟩
  | cons g p ih =>
    rw [trim]
    split
    next h =>
      refine ⟨ih.1,ih.2.1.cons _,fun x => ?_⟩
      rw [run,← ih.2.2 (step g x)]
      exact unused o _ g.dst _ _ h (fun i ne => by simp [step,write,ne])
    next h =>
      exact ⟨⟨by omega,ih.1⟩,ih.2.1.cons₂ _,fun x => ih.2.2 (step g x)⟩

noncomputable def core (o : Wire) (c : List Binary) := trim o (normal c)

theorem preserves (o : Wire) (c : List Binary) :
    Live o (core o c) ∧ (core o c).length ≤ c.length ∧
      ∀ x, run o (core o c) x = original o c x := by
  obtain ⟨live,sub,e⟩ := prune_live o (normal c)
  exact ⟨live,by simpa [core,normal_len] using sub.length_le,
    fun x => (e x).trans (normal_run o c x)⟩

/-- The quantities refer to the normalized and pruned program q.
No liveness assumption on the supplied source circuit. -/
theorem source_three {Ω : List Bits} (hu : Uniform Ω) (ne : 0 < Ω.length)
    (o : Wire) (c : List Binary) (w : Guesses) {B : Nat} (pos : 0 < B)
    (proj : Projections Ω (prepared o (core o c) (advice w) B) B) (τ : Nat)
    (hl : 2*pairSum Ω (L (core o c)) ≤ Ω.length*(Ω.length*τ)) :
    let q := core o c
    (∀ x, run o q x = original o c x) ∧ B*H o q w B ≤ c.length ∧
    (∀ x, M o q w B x ≤ H o q w B + J o q w B + 2*U o q w x) ∧
    total Ω (C o q w B) ≤ Ω.length*(H o q w B + 1) + 6*total Ω (U o q w) ∧
    Ω.length * J o q w B ≤ 2*(Ω.length*τ) + 8*total Ω (U o q w) := by
  obtain ⟨live,le,same⟩ := preserves o c
  exact ⟨same,Nat.le_trans (size_cuts o (core o c) (advice w) pos).2 le,
    three hu ne o _ w live pos proj τ hl⟩
end Audit.Repair
