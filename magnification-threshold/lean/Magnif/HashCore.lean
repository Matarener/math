import Mathlib

/-!
# Probabilistic core of the layered linear hash

Probabilities are expressed by counting over a finite seed space `Ω`
(the uniform distribution): "`Pr[E] ≤ K / |Ω|`" is written `#{ω | E ω} ≤ K`.

* `card_collision_le` : the union bound turning a per-vector bound
  `Pr[H w = 0] ≤ ε` into `Pr[H x ∈ H(A)] ≤ |A| ε` for `x ∉ A`.
* `card_comp_zero_le` : composing two independently seeded linear layers adds
  their failure probabilities.
-/

namespace Magnif

open Finset

variable {Ω V W U : Type*} [Fintype Ω] [DecidableEq Ω]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]

/-- **Union bound over the positive set.**
If every nonzero `w` is killed by at most `K` seeds, then for `x ∉ A` at most `|A|·K`
seeds map `x` onto the image of some `a ∈ A`. -/
theorem card_collision_le (H : Ω → V →+ W) [DecidableEq W] (A : Finset V) (x : V)
    (hx : x ∉ A) (K : ℕ)
    (hK : ∀ w : V, w ≠ 0 → (univ.filter fun ω => H ω w = 0).card ≤ K) :
    (univ.filter fun ω => ∃ a ∈ A, H ω x = H ω a).card ≤ A.card * K := by
  classical
  have hsub : (univ.filter fun ω => ∃ a ∈ A, H ω x = H ω a) ⊆
      A.biUnion (fun a => univ.filter fun ω => H ω (x - a) = 0) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨a, ha, hEq⟩ := hω
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨a, ha, by rw [map_sub, hEq, sub_self]⟩
  calc _ ≤ (A.biUnion fun a => univ.filter fun ω => H ω (x - a) = 0).card := card_le_card hsub
    _ ≤ ∑ a ∈ A, (univ.filter fun ω => H ω (x - a) = 0).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, K := by
        apply sum_le_sum
        intro a ha
        apply hK
        intro h0
        exact hx (by rw [sub_eq_zero] at h0; exact h0 ▸ ha)
    _ = A.card * K := by rw [sum_const, smul_eq_mul]

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq Ω₁] [DecidableEq Ω₂]

/-- **Composition of two independent layers.**
If layer `L` (seed `ω₁`) kills each nonzero vector for at most `K₁` seeds, and layer `F`
(independent seed `ω₂`) kills each nonzero vector for at most `K₂` seeds, then the composite
kills each nonzero vector for at most `K₁·|Ω₂| + |Ω₁|·K₂` of the `|Ω₁|·|Ω₂|` seed pairs,
i.e. the failure probabilities add. -/
theorem card_comp_zero_le (L : Ω₁ → V →+ W) (F : Ω₂ → W →+ U) [DecidableEq W] [DecidableEq U]
    (K₁ K₂ : ℕ)
    (h₁ : ∀ v : V, v ≠ 0 → (univ.filter fun ω => L ω v = 0).card ≤ K₁)
    (h₂ : ∀ w : W, w ≠ 0 → (univ.filter fun ω => F ω w = 0).card ≤ K₂)
    (v : V) (hv : v ≠ 0) :
    (univ.filter fun p : Ω₁ × Ω₂ => F p.2 (L p.1 v) = 0).card
      ≤ K₁ * Fintype.card Ω₂ + Fintype.card Ω₁ * K₂ := by
  classical
  set Z := univ.filter fun ω₁ => L ω₁ v = 0 with hZ
  have hsub : (univ.filter fun p : Ω₁ × Ω₂ => F p.2 (L p.1 v) = 0) ⊆
      (Z ×ˢ (univ : Finset Ω₂)) ∪
        (univ : Finset Ω₁).biUnion (fun ω₁ =>
          if L ω₁ v = 0 then ∅ else
            ((univ.filter fun ω₂ => F ω₂ (L ω₁ v) = 0).map
              ⟨fun ω₂ => (ω₁, ω₂), fun a b h => by simpa using h⟩)) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    by_cases h0 : L p.1 v = 0
    · exact mem_union_left _ (by simp [hZ, h0])
    · refine mem_union_right _ ?_
      simp only [mem_biUnion, mem_univ, true_and]
      refine ⟨p.1, ?_⟩
      simp only [h0, if_false, mem_map, mem_filter, mem_univ, true_and]
      exact ⟨p.2, hp, rfl⟩
  have hcard2 : ((univ : Finset Ω₁).biUnion (fun ω₁ =>
          if L ω₁ v = 0 then (∅ : Finset (Ω₁ × Ω₂)) else
            ((univ.filter fun ω₂ => F ω₂ (L ω₁ v) = 0).map
              ⟨fun ω₂ => (ω₁, ω₂), fun a b h => by simpa using h⟩))).card
        ≤ Fintype.card Ω₁ * K₂ := by
    calc _ ≤ ∑ ω₁ : Ω₁, (if L ω₁ v = 0 then (∅ : Finset (Ω₁ × Ω₂)) else
            ((univ.filter fun ω₂ => F ω₂ (L ω₁ v) = 0).map
              ⟨fun ω₂ => (ω₁, ω₂), fun a b h => by simpa using h⟩)).card := card_biUnion_le
      _ ≤ ∑ _ω₁ : Ω₁, K₂ := by
          apply sum_le_sum
          intro ω₁ _
          split_ifs with h0
          · simp
          · rw [card_map]; exact h₂ _ h0
      _ = Fintype.card Ω₁ * K₂ := by rw [sum_const, smul_eq_mul, card_univ]
  calc _ ≤ ((Z ×ˢ (univ : Finset Ω₂)) ∪ _).card := card_le_card hsub
    _ ≤ (Z ×ˢ (univ : Finset Ω₂)).card + _ := card_union_le _ _
    _ ≤ K₁ * Fintype.card Ω₂ + Fintype.card Ω₁ * K₂ := by
        gcongr
        · rw [card_product, card_univ]
          exact Nat.mul_le_mul_right _ (h₁ v hv)

end Magnif
