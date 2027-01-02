# Local identity and proof boundary

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

## Mathematical statement

Write $T$ for the polynomial variable and encode a symbol by the coefficients of $1,T,\ldots,T^8$, low coefficient first. In this model $T^9=1+T^4$. The map $\phi$ gives the nine coordinates followed by the 36 pair sums in the [original order](../MCSPAudit/CodeInner.lean). Let $D$ execute the [1,014 row additions](../MCSPAudit/FieldOps.lean) on a 45-bit block and split the result into five consecutive nine-bit symbols. For every pair $x,y$ the kernel verifies

$$
D(\phi(x)\odot \phi(y)) =
\big(xy,\ xy^2+yx^2,\ xy^4+yx^4,\ xy^8+yx^8,\ xy^{16}+yx^{16}\big).
$$

The symbol $\odot$ here means coordinatewise multiplication. Each row addition is an involution. Thus [decoder](../MCSPAudit/CodeChange.lean) is injective on the full 45-bit space, including sums of products. Equality on simple products identifies its action with the component formulas. [components](../MCSPAudit/CodeInner.lean) extends the membership claim by closure under addition. These are separate arguments.

## How the finite comparison is checked

1. [mask_bit](../MCSPAudit/FieldMasks.lean) computes the $i$th variable of an $n$-bit truth table as a natural number. Its bit at position $k<2^n$ is the $i$th bit of $k$. The induction constructs the two halves of a table explicitly. The proof of address constructs a position for any requested vector. Applied at $n=18$ it proves coverage of all input pairs, with the first symbol occupying the low nine address bits.
2. Every coordinate is now a natural number with one bit for each input pair. XOR, AND and the polynomial feedback rule act separately on the lanes. [FieldRun](../MCSPAudit/FieldRun.lean) and [FieldMul](../MCSPAudit/FieldMul.lean) prove that projecting any bit commutes with both evaluations. [FieldFast](../MCSPAudit/FieldFast.lean) uses direct list and pair recursion to help kernel reduction share repeated work. Its equivalence proof quantifies over arbitrary lists of operations.
3. [all_columns](../MCSPAudit/FieldIdentity.lean) compares five groups of nine natural numbers by the kernel reduction tactic **decide +kernel**. The 45 comparisons cover $45\cdot 2^{18}=11,796,480$ output bits. For arbitrary $x,y$, apply the equality at the position supplied by coverage, rewrite the two projections and use function extensionality. This yields the exact function equality in local_map.

The independent [Python check](../check_code.py) uses Gaussian elimination to recover the operations from basis pairs. Lean needs a valid list and proves its action. The elimination procedure, uniqueness of the list and optimality of its length are outside the claim. The 1,014 operations specify the local decoder used in the proof. They do not enter the encoder cost estimate in Section 8.

## Field certificate

[FieldMul](../MCSPAudit/FieldMul.lean) defines multiplication by nine steps of Horner evaluation. The high coefficient discarded by multiplication by $T$ contributes at positions zero and four. [FieldShift](../MCSPAudit/FieldShift.lean) gives a second implementation, using an integer shift, the feedback constant 0x211 and a recursion on the low bit of the second argument. The result is bounded by 511 and decodes to the Horner product. This is a proof about a Lean model of the loop. Python execution is not part of the trusted base.

The local comparison uses only the definitions of arithmetic. [FieldLaws](../MCSPAudit/FieldLaws.lean) then obtains commutativity from symmetry of the first component. Linearity of the shift proves distributivity. Commutation of the shift with multiplication gives associativity by induction on Horner evaluation. There is no circular reliance on an assumed field law.

[FieldCycle](../MCSPAudit/FieldCycle.lean) identifies the nine-bit symbols with the integers from 0 to 511. Starting at 1, the shift returns to 1 after 511 steps. A packed set of the first 511 values contains every nonzero residue. The multiplication lemma for powers supplies an explicit inverse exponent $511-k$ for a nonzero element represented by exponent $k$. [FieldCertificate](../MCSPAudit/FieldCertificate.lean) collects the laws in a project-local proposition. The project uses Lean Std, so this certificate does not require a Mathlib Field instance.

## Error witnesses and remaining assumptions

[FieldControls](../MCSPAudit/FieldControls.lean) proves that removing the last addition from row zero to row one changes the bit at index one in the first component on $(1,1)$. It also proves that the product of the top basis element and $T$ is 17, distinct from 1. These witnesses detect a truncated operation list and omission of the $T^4$ feedback term.

The generic [CodeEnd](../MCSPAudit/CodeEnd.lean) theorem still accepts arbitrary products and a matching local identity. The [field specialization](../MCSPAudit/FieldEnd.lean) fixes the product and supplies a proved decoder. Only the growth and rational-place conditions in [Asymptotic](../MCSPAudit/CodePlaces.lean) and the evaluation-space conditions in [FilteredTower](../MCSPAudit/CodeFilter.lean) remain as global inputs. For the spectral conclusion the chosen data must additionally satisfy Ready and SampleSpace. See [Section 8 notes](CODE-NOTES.md) for the derivation and its exact constants.
