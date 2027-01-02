# Repair costs in Section 5 of the randomized sparse MCSP argument

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

Lean 4.24.0 companion to [Matarener, §§5–6](https://github.com/Matarener/math/blob/496ccec6f440fea5f3f91f9c74ec4060294133c5/randomized-mcsp/README.md). This release includes the previous decomposition library. The new proofs start with the register program and a fixed choice of signed input literals. The old repair certificate, independence of the marked pairs, and the pointwise spoilage estimate are now derived.

## Main theorem

[Audit.Repair.source_three](../MCSPAudit/Pruning.lean) starts with arbitrary binary truth tables, normalizes each instruction and removes unused operations. The resulting program $q$ has the same answer on every word and no more gates than its source. [Audit.Repair.three](../MCSPAudit/Three.lean) applies directly to a normalized program where every gate has a consumer.

For a nonempty uniform affine sample with the coordinate coverage specified below, put $U=\mathbb E U_X$. The mark count bound holds for every anchor, including anchors outside the sample. The comparison and first AND bounds are

$$
M_X\le H+J+2U_X,\qquad
\mathbb E C_X\le H+1+6U,\qquad
J\le 4\mathbb E_{X,Y}L(X,Y)+8U.
$$

The last expectation is over independent draws with replacement. The two-sided-error sampling step is separate. Substitution of the Section 4 input $2\mathbb E L\le\tau$ gives $J\le2\tau+8U$. The direct [raw_hits](../MCSPAudit/Three.lean) theorem has no $\tau$ hypothesis. These bounds imply all three requested estimates with coefficients $2,9,16$.

| Quantity | Draft estimate | This formalization |
|---|---|---|
| $M_X$ | $H+J+2U_X$ | same |
| $\mathbb E C_X$ | $H+1+9U$ | $H+1+6U$ |
| $J$ under the Section 4 input | $2\tau+16U$ | $2\tau+8U$ |

Two features are useful. A comparison at a surviving unmarked root cannot be newly nontrivial if the original comparison was an identity. Also, when one draw is fixed, the formal AND loss occurs for at most half of the other draws. See the [proof ledger](LEDGER.md) for the arguments and their limits.

## Consequence

[Audit.Repair.sectionSix](../MCSPAudit/Consequence.lean) combines the three estimates with the physical decomposition, affine fiber counting and the $1/16$ guard bound. With $S=|q|$, $a$ AND instructions, and $\Delta=S-2N$, this gives

$$
\frac78a\le\Delta+2(p+b)+3+25H+44\tau+238U .
$$

The preceding conditional version in this library had $423U$. The improvement is in the constants. The reduction still requires the other sections of the proof and gives no new exponent by itself. This release does not certify the full randomized lower bound or establish a complexity class separation.

## Scope and conventions

* Each instruction reads both pins before writing. The output port counts as a consumer. Weights and advice indices refer to $q$ **after** normalization and pruning. A literal may be chosen arbitrarily in advance for each instruction. Only branching choices affect the error sum.
* The finite list $\Omega$ may have multiplicities. Uniform means invariance of the list up to permutation under $x\mapsto x\oplus y\oplus z$ for all sampled $y,z$. Projections requires every assignment on at most $2B+1$ relevant coordinates to occur. A uniform affine space or coset with the independence in the draft suffices. The proof does not assume independence of the repair events.
* All displayed averages are written as finite sums in Lean. The two-sample denominator is $|\Omega|^2$. The parameter $\tau$ in the substituted result is a natural number. For a nonintegral upper bound use the direct rational inequality from raw_hits, or round up for the packaged implication.
* A positive cut size B is required. No membership or local correctness hypothesis is used to prove the three repair estimates. Local correctness and anchor acceptance enter Section 6.
