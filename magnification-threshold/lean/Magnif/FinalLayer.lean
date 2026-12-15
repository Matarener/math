import Mathlib

/-!
# The final polynomial-evaluation layer

The last layer maps `y ∈ 𝔽₂^M` to `P_y(z) = ∑ⱼ yⱼ zʲ ∈ K` for a seed `z` in a finite field `K`
of characteristic two. It is additive in `y`, and a nonzero `y` gives a nonzero polynomial of
degree `< M`, so at most `M - 1` seeds `z` send it to zero.
-/

namespace Magnif

open Finset Polynomial

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The final layer for a fixed seed `z`, as an additive map `𝔽₂^M → K`. -/
def finalLayer (M : ℕ) (z : K) : (Fin M → ZMod 2) →+ K where
  toFun y := ∑ j : Fin M, algebraMap (ZMod 2) K (y j) * z ^ (j : ℕ)
  map_zero' := by simp
  map_add' y y' := by simp [add_mul, sum_add_distrib]

/-- The polynomial `∑ⱼ yⱼ Xʲ`. -/
noncomputable def polyOf (M : ℕ) (y : Fin M → ZMod 2) : K[X] :=
  ∑ j : Fin M, C (algebraMap (ZMod 2) K (y j)) * X ^ (j : ℕ)

lemma polyOf_coeff (M : ℕ) (y : Fin M → ZMod 2) (j : Fin M) :
    (polyOf (K := K) M y).coeff j = algebraMap (ZMod 2) K (y j) := by
  classical
  unfold polyOf
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro b _ hb
    have : (j : ℕ) ≠ b := fun h => hb (Fin.ext h).symm
    simp [this]
  · simp

lemma polyOf_ne_zero (M : ℕ) (y : Fin M → ZMod 2) (hy : y ≠ 0) : polyOf (K := K) M y ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  intro h0
  have := polyOf_coeff (K := K) M y j
  rw [h0, coeff_zero] at this
  exact hj ((algebraMap (ZMod 2) K).injective (by rw [← this, map_zero]))

lemma polyOf_natDegree_le (M : ℕ) (y : Fin M → ZMod 2) :
    (polyOf (K := K) M y).natDegree ≤ M - 1 := by
  unfold polyOf
  apply natDegree_sum_le_of_forall_le
  intro j _
  calc (C (algebraMap (ZMod 2) K (y j)) * X ^ (j : ℕ)).natDegree ≤ (j : ℕ) :=
        natDegree_C_mul_X_pow_le _ _
    _ ≤ M - 1 := by omega

lemma eval_polyOf (M : ℕ) (y : Fin M → ZMod 2) (z : K) :
    (polyOf M y).eval z = finalLayer M z y := by
  simp [polyOf, finalLayer, eval_finsetSum]

/-- **Root bound for the final layer.** A nonzero input is sent to zero by at most `M - 1`
of the `|K|` seeds. -/
theorem card_finalLayer_zero_le [Fintype K] [DecidableEq K] (M : ℕ) (y : Fin M → ZMod 2) (hy : y ≠ 0) :
    (univ.filter fun z : K => finalLayer M z y = 0).card ≤ M - 1 := by
  classical
  have hp := polyOf_ne_zero (K := K) M y hy
  calc (univ.filter fun z : K => finalLayer M z y = 0).card
      ≤ (polyOf (K := K) M y).roots.toFinset.card := by
        apply card_le_card
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_polyOf, hz]
    _ ≤ (polyOf (K := K) M y).roots.card := Multiset.toFinset_card_le _
    _ ≤ (polyOf (K := K) M y).natDegree := card_roots' _
    _ ≤ M - 1 := polyOf_natDegree_le M y

end Magnif
