import Mathlib

/-!
# Parameter arithmetic

* `girth_param_ge` : the LUW parameters `t = ⌊(u-h)/(3h)⌋`, `g = 4t+4` give `g ≥ 4(u-h)/(3h)`.
* `layer_exponent` : the key inequality `(u - 7ℓ)·g ≥ (λ+2)·n²/ℓ + n` for the light-weight
  range of one layer, under an explicit largeness condition `n(λ+2) ≥ α(2k(λ+2)+1)ℓ²`.
* `gate_sum_le` : the cost of all layers is `2M₀ + 4ρM₀` when sizes shrink by `ρ ≤ 1/2`.
* `barrier_*` : the exponent comparison behind the "no crossing" discussion.
-/

namespace Magnif

/-- With `t = ⌊(u-h)/(3h)⌋` and `g = 4t+4` we have `g ≥ 4(u-h)/(3h)`. -/
theorem girth_param_ge (u h : ℕ) (hh : 0 < h) :
    (4 * (((u - h : ℕ) : ℝ)) / (3 * h)) ≤ ((4 * ((u - h) / (3 * h)) + 4 : ℕ) : ℝ) := by
  have h3 : (0 : ℝ) < 3 * h := by positivity
  set a := u - h
  have hdiv := Nat.lt_div_mul_add (a := a) (b := 3 * h) (by omega)
  -- a < (a / (3h)) * (3h) + 3h
  have : (a : ℝ) ≤ ((a / (3 * h) : ℕ) : ℝ) * (3 * h) + 3 * h := by
    have := hdiv.le
    exact_mod_cast this
  rw [div_le_iff₀ h3]
  push_cast
  nlinarith

/-- **Main inequality of one layer.** Let `α = 4/(3(λ+2))`, `0 < h ≤ αℓ - 1`, `k ≥ 7`,
`u ≥ n - (k-7)ℓ`, `n ≥ kℓ`, and the largeness condition `(λ+2)n ≥ α(2k(λ+2)+1)ℓ²`.
Then every `g ≥ 4(u-h)/(3h)` satisfies `(u - 7ℓ) g ≥ (λ+2) n²/ℓ + n`. -/
theorem layer_exponent (lam ℓ h u n k g : ℝ) (hlam : 0 < lam) (hℓ : 0 < ℓ) (hh : 0 < h)
    (hk : 7 ≤ k)
    (hhα : h ≤ (4 / (3 * (lam + 2))) * ℓ - 1)
    (hu : n - (k - 7) * ℓ ≤ u) (hn : k * ℓ ≤ n)
    (hlarge : (4 / (3 * (lam + 2))) * (2 * k * (lam + 2) + 1) * ℓ ^ 2 ≤ (lam + 2) * n)
    (hg : 4 * (u - h) / (3 * h) ≤ g) :
    (lam + 2) * n ^ 2 / ℓ + n ≤ (u - 7 * ℓ) * g := by
  set α := 4 / (3 * (lam + 2)) with hαdef
  have hl2 : 0 < lam + 2 := by linarith
  have hα : 0 < α := by positivity
  have hαl : α * (lam + 2) = 4 / 3 := by rw [hαdef]; field_simp
  have hαlt : α < 1 := by
    rw [hαdef, div_lt_one (by positivity)]; linarith
  -- h ≤ ℓ and αℓ - 1 > 0
  have hD : 0 < α * ℓ - 1 := by linarith
  have hhl : h ≤ ℓ := by nlinarith
  have hu7 : n - k * ℓ ≤ u - 7 * ℓ := by linarith
  have huh : n - k * ℓ ≤ u - h := by nlinarith
  have hnk : 0 ≤ n - k * ℓ := by linarith
  -- step 1: (u-7ℓ) g ≥ (u-7ℓ) * 4(u-h)/(3h)
  have hu7' : 0 ≤ u - 7 * ℓ := le_trans hnk hu7
  have step1 : (u - 7 * ℓ) * (4 * (u - h) / (3 * h)) ≤ (u - 7 * ℓ) * g :=
    mul_le_mul_of_nonneg_left hg hu7'
  -- step 2: 4/(3h) ≥ 4/(3(αℓ-1))
  have step2 : 4 * (u - h) / (3 * h) ≥ 4 * (n - k * ℓ) / (3 * (α * ℓ - 1)) := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 4 * (n - k * ℓ) * (3 * h) ≤ 4 * (u - h) * (3 * h) := by nlinarith
    nlinarith
  -- step 3: product bound
  have step3 : (n - k * ℓ) * (4 * (n - k * ℓ) / (3 * (α * ℓ - 1)))
      ≤ (u - 7 * ℓ) * (4 * (u - h) / (3 * h)) := by
    apply mul_le_mul hu7 step2 (by positivity) hu7'
  -- step 4: the algebraic core
  have hE : 0 ≤ 3 * n * ((lam + 2) * n - α * (2 * k * (lam + 2) + 1) * ℓ ^ 2)
      + 4 * k ^ 2 * ℓ ^ 3 + 3 * n * ℓ := by
    have hn0 : 0 ≤ n := by nlinarith
    have : 0 ≤ (lam + 2) * n - α * (2 * k * (lam + 2) + 1) * ℓ ^ 2 := by linarith
    positivity
  have step4 : (lam + 2) * n ^ 2 / ℓ + n ≤ (n - k * ℓ) * (4 * (n - k * ℓ) / (3 * (α * ℓ - 1))) := by
    rw [div_add' _ _ _ hℓ.ne', mul_div_assoc', div_le_div_iff₀ hℓ (by positivity)]
    have hid : (n - k * ℓ) * (4 * (n - k * ℓ)) * ℓ - ((lam + 2) * n ^ 2 + n * ℓ) * (3 * (α * ℓ - 1))
        = 3 * n * ((lam + 2) * n - α * (2 * k * (lam + 2) + 1) * ℓ ^ 2)
          + 4 * k ^ 2 * ℓ ^ 3 + 3 * n * ℓ := by
      linear_combination (-3 * (ℓ * n ^ 2 - 2 * k * ℓ ^ 2 * n)) * hαl
    linarith
  linarith

/-- **Total gate count of the layers.** If `0 ≤ ρ ≤ 1/2`, `M i ≥ 0` and `M (i+1) ≤ ρ M i`,
then `∑_{i<d} 2 M i ≤ 2 M 0 + 4 ρ M 0`. -/
theorem gate_sum_le (M : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hM : ∀ i, 0 ≤ M i)
    (hstep : ∀ i, M (i + 1) ≤ ρ * M i) (d : ℕ) :
    ∑ i ∈ Finset.range d, 2 * M i ≤ 2 * M 0 + 4 * ρ * M 0 := by
  have hpow : ∀ i, M i ≤ ρ ^ i * M 0 := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      calc M (i + 1) ≤ ρ * M i := hstep i
        _ ≤ ρ * (ρ ^ i * M 0) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (i + 1) * M 0 := by ring
  -- ∑_{i<d} ρ^i ≤ 1/(1-ρ) ≤ 1 + 2ρ  (since ρ ≤ 1/2)
  have hgeom : ∀ d, ∑ i ∈ Finset.range d, ρ ^ i ≤ 1 + 2 * ρ := by
    intro d
    have h1 : ∑ i ∈ Finset.range d, ρ ^ i ≤ ρ ^ 0 / (1 - ρ) := by
      rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hρ0 (by linarith)
    have h2 : ρ ^ 0 / (1 - ρ) ≤ 1 + 2 * ρ := by
      rw [pow_zero, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  calc ∑ i ∈ Finset.range d, 2 * M i ≤ ∑ i ∈ Finset.range d, 2 * (ρ ^ i * M 0) := by
        apply Finset.sum_le_sum; intro i _; linarith [hpow i]
    _ = 2 * M 0 * ∑ i ∈ Finset.range d, ρ ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ 2 * M 0 * (1 + 2 * ρ) := mul_le_mul_of_nonneg_left (hgeom d) (by linarith [hM 0])
    _ = 2 * M 0 + 4 * ρ * M 0 := by ring

/-! ### Exponent comparison (the barrier) -/

/-- The LUW-based threshold exponent is below the ideal (Moore) one. -/
theorem barrier_luw_lt_moore (lam : ℝ) (hlam : 0 < lam) :
    4 / (3 * (lam + 2)) < 2 / (lam + 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Even the ideal threshold exponent is below the lower-bound exponent `2/λ`. -/
theorem barrier_moore_lt_lower (lam : ℝ) (hlam : 0 < lam) :
    2 / (lam + 2) < 2 / lam := by
  rw [div_lt_div_iff₀ (by positivity) hlam]; nlinarith

/-- The size of the gap between the exponents. -/
theorem barrier_gap (lam : ℝ) (hlam : 0 < lam) :
    2 / lam - 4 / (3 * (lam + 2)) = (2 * lam + 12) / (3 * lam * (lam + 2)) := by
  field_simp; ring

/-- The numbers for `λ = 128`: `2/λ = 1/64`, `α = 2/195`, gap `67/12480`. -/
theorem barrier_128 :
    (2 : ℝ) / 128 = 1 / 64 ∧ (4 : ℝ) / (3 * (128 + 2)) = 2 / 195 ∧
    (2 : ℝ) / 128 - 4 / (3 * (128 + 2)) = 67 / 12480 := by
  norm_num

/-- Non-vacuity check: the hypotheses of `layer_exponent` hold for concrete values
(`λ = 1`, `ℓ = 100`, `h = 43`, `k = 17`, `n = u = 10⁷`). -/
example : (1 + 2) * (10 ^ 7 : ℝ) ^ 2 / 100 + 10 ^ 7
    ≤ ((10 ^ 7 : ℝ) - 7 * 100) * (4 * ((10 ^ 7 : ℝ) - 43) / (3 * 43)) :=
  layer_exponent 1 100 43 (10 ^ 7) (10 ^ 7) 17 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl

end Magnif
