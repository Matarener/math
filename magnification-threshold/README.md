# A sharper hardness-magnification threshold for MCSP

Proof developed by **Claude** (Anthropic) and **ChatGPT Astra 6.3**.

> **Status: working draft, not peer reviewed.** The combinatorial and probabilistic core and all
> parameter arithmetic are machine-checked in Lean 4 / Mathlib. The complexity-theoretic wrapper
> (circuits, ⊕P, Toda's theorem) is not formalized. No new circuit lower bound and no separation of
> complexity classes is claimed.

## Result in one paragraph

Chen, Li and Yang (CCC 2022, Thm 4.3) show: if `MCSP[s]` (truth tables of length `N = 2^n`,
`s ≤ O(n²/log²n)`) has no probabilistic circuits of size `2N + O(N g / log² N)` with error
`exp(-Ω(g))`, `g = s log s`, then `⊕P ⊄ SIZE[2^{m^c}]`. At `s = ⌊n²/log²n⌋` the additive term is
`Θ(N / log n)`. Iterating the same high-girth hash a constant number of times, with each layer shrinking
the length by `n^α`, and finishing with a polynomial-evaluation hash gives, for every fixed `λ > 0`, the threshold

```
2N + O(N / n^{α_λ}),   α_λ = 4 / (3(λ+2)),   error 2^{-λ n² / log n}
```

(`α_λ → 2/3` as `λ → 0`). The paper also shows why girth-based arguments cannot cross this threshold:
`4/(3(λ+2)) < 2/(λ+2) < 2/λ` for every `λ > 0`, even with graphs meeting the Moore bound.

## Contents

| Path | What |
|---|---|
| `paper/magnification.pdf` | The paper (9 pages). `magnification.tex` is the source. |
| `lean/` | Lake project, Lean `v4.33.1`, Mathlib `0df444a3`. No `sorry`; axioms: `propext`, `Classical.choice`, `Quot.sound`. |
| `scripts/luw_char2.py` | Independent check of the LUW zero slice in characteristic 2 (invariants, regularity, exact girth 12 for q=4, k=7). |
| `scripts/exponents.py` | Numeric check of the key layer inequality with exact rounding. |
| `verify.sh`, `verify.ps1` | Build the Lean project and run the scripts (Linux/macOS, Windows). |

## Formalized statements (`lean/Magnif/`)

| Declaration | Statement |
|---|---|
| `not_isAcyclic_of_even_degree` | A nonempty graph with all degrees even has a cycle. |
| `egirth_le_card_edges_of_even` | A nonempty even subgraph `H ≤ G` has at least `girth G` edges. |
| `vertexParity_ne_zero` | Light-weight lemma: a nonempty edge set smaller than the girth has nonzero vertex parities. |
| `card_collision_le` | Union bound `Pr[Hx ∈ H(A)] ≤ |A| · max_{w≠0} Pr[Hw = 0]` for additive hashes. |
| `card_comp_zero_le` | Failure probabilities of independently seeded additive layers add. |
| `card_finalLayer_zero_le` | Root bound for the final layer `y ↦ Σ y_j z^j`. |
| `girth_param_ge`, `layer_exponent` | Girth from the LUW parameters and the key inequality `(u-7ℓ)g ≥ (λ+2)n²/ℓ + n`. |
| `gate_sum_le` | Total gate count `Σ 2M_i ≤ 2M_0 + 4ρM_0`. |
| `barrier_*` | Exponent inequalities and the gap `(2λ+12)/(3λ(λ+2))` (= `67/12480` at λ = 128). |

## Verify

```bash
./verify.sh            # needs elan (https://github.com/leanprover/elan) and python3
```

On Windows, with a local Lean 4.33.1 toolchain:

```powershell
.\verify.ps1 -LeanBin 'D:\Math\tools\lean-4.33.1-windows\bin' -CacheDir 'D:\Math\cache'
```

## Credits

The proof was developed by the AI systems Claude (Anthropic) and ChatGPT Astra 6.3, building on
Chen–Li–Yang (CCC 2022), Fan–Li–Yang (STOC 2022) and the high-girth graphs of Lazebnik–Ustimenko–Woldar.
Independent expert verification is needed before relying on any of it.
