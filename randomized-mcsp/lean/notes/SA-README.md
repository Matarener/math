# Sampling MCSP with two-sided error

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

A Lean 4.24.0 companion to [Sections 2 and 9 of the proposed randomized sparse MCSP lower bound](https://github.com/Matarener/math/blob/496ccec6f440fea5f3f91f9c74ec4060294133c5/randomized-mcsp/README.md). The new namespace is Audit.Sampling. The results are finite, with explicit circuit and numerical hypotheses.

## What happens to the distribution?

[before_coins](../MCSPAudit/SAMain.lean) constructs the list Ω, the list A of all positive truth tables and the checks **before** it quantifies over the list of deterministic circuits. The construction uses no random bits from the circuit under test. Allow repetitions of circuits in the list of seeds. Each seed can have its own output wire.

For N truth-table coordinates, local radius R and global radius r, define
$$V(N,j)=(j+1)N^j,\qquad C(n,s)=2^{6s+2}(s+2)(s+2n+2)^{s+1},$$
$$T=C(n,s)V(N,R)+2V(N,r).$$
The list of checks has length at most T. If every valid truth table has at most e wrong answers among M seeds and $Te<M$, at least $M-Te$ seeds pass every check. Errors of either sign are included. For **every** passing seed c the [Frozen certificate](../MCSPAudit/SAPlan.lean) gives

* filtering Ω by acceptance by c yields precisely Ω, including order and multiplicity,
* the retained list is invariant under affine translations by differences of two members,
* on j distinct coordinates, $j\le w$, every prescribed bit pattern occurs exactly $|\Omega|/2^j$ times,
* the live normalization satisfies the earlier Sample predicate and c has witnesses against all nonzero periods of weight at most r.

There are two separate arguments. [independent](../MCSPAudit/SAFix.lean) counts an arbitrary event on the product of the good seeds and Ω. This preserves its marginal probability whenever the two draws were independent in the first place. [unchanged](../MCSPAudit/SAFix.lean) proves that even a subsequent acceptance filter removes no row. [exact_patterns](../MCSPAudit/SAFrequency.lean) proves exact counts, strengthening mere attainability. A coupling that originally correlates seeds and rows is outside the statement.

[ErrorLaw](../MCSPAudit/SADistribution.lean) gives a distribution-independent union argument. Interpret At(E,k) as a probability bound of k times the single-test error. The interface requires the empty-event bound, subadditivity and impossibility of covering the support within the permitted budget. The file constructs the instance for finite seed lists. No general real-valued measure library is imported.

## Why the strict inequality matters

[boundary](../MCSPAudit/SABoundary.lean) treats any affine-uniform finite list of distinct positives of size at least four. Give one classifier to each row. That classifier changes the correct answer only on its own row. Every positive in Ω has error exactly $1/|\Omega|$. For each realization the accepted portion has odd length greater than one, so it cannot be affine-uniform. This is a distribution of functions with no circuit cost bound. It shows sharpness of the simultaneous-acceptance union bound at equality. It makes no claim of optimality for T, which also includes neighbourhoods, period witnesses and overcounting.

## How the mathematical inputs are constructed

1. [SAInner](../MCSPAudit/SAInner.lean) defines inner MCSP by bounded straight-line computation on the input columns. Pools retain earlier results at no further cost. The gate set allows every binary truth table. Constants and both signs of input columns are free. Signed internal uses can be absorbed into the consuming gate truth tables. [SAAddresses](../MCSPAudit/SAAddresses.lean) proves the address conditions for the usual n input columns on indices below $2^n$. Tables are represented by infinite Boolean functions set to zero off the chosen indices. [trim](../MCSPAudit/SAFrequency.lean) ensures every tested table respects that convention.
2. [SAHistory](../MCSPAudit/SAHistory.lean), [SASerialize](../MCSPAudit/SASerialize.lean) and [SACount](../MCSPAudit/SACount.lean) derive $|A|\le C(n,s)$ by a postfix traversal. Each computed gate is memoized. A previously seen value takes one reference. With d newly emitted values the stream has $2d+1$ tokens, d binary operations and $d+1$ references. The decoder is total and the proof establishes decoding on the constructed streams. The six bits in the leading per-gate overhead come from two shape bits and four truth-table bits. The final reference bound includes both input signs.
3. [SASymmetry](../MCSPAudit/SASymmetry.lean) proves closure under address translations. [SAPeriod](../MCSPAudit/SAPeriod.lean) obtains separation if $C(n,s)<2^{b+1}$ and $br<N$. A short period would give translations moving every coordinate. A fresh coordinate separates two disjoint copies of the previous orbit at each doubling. [make_plan](../MCSPAudit/SAPlan.lean) instantiates [the earlier finite test cover](../MCSPAudit/XBalls.lean), using the true membership bit and no sample-dependent choices.
4. [SACompile](../MCSPAudit/SACompile.lean) implements encoder costs in the inner circuit model. [SASupport](../MCSPAudit/SASupport.lean) and [SAConstruct](../MCSPAudit/SAConstruct.lean) give membership for every vector in the test span. If the auxiliary port bank costs k, each encoder run costs n_enc and the code has length L, the bound is $k+2n_{\rm enc}+4L+1$. The symbol n in the Lean signature of positive denotes encoder cost, distinct from address length.
5. [SASpace](../MCSPAudit/SASpace.lean) constructs a duplicate-free list for the actual affine coset. [SADual](../MCSPAudit/SADual.lean), [SAFlip](../MCSPAudit/SAFlip.lean) and [SATable](../MCSPAudit/SATable.lean) construct the character table. Characters are identified by their evaluations normalized at the base point. Two-coordinate projection separates the coordinate characters. Multiplication by a separating character permutes representatives up to signs. Summing in both orders proves the exact table size. The earlier [interpolation proof](../MCSPAudit/WSInterpolation.lean) supplies full projections from address powers.
6. [finite_gain](../MCSPAudit/SAFinite.lean) feeds the constructed sample directly into the earlier lower-bound proof and obtains $2N+t<S$ under its listed hypotheses. [gain](../MCSPAudit/SAMain.lean) gives the abstract distribution version.

## Larger threshold and the patch

[SAPatch](../MCSPAudit/SAPatch.lean) proves the overlap bound for a list of distinct shifts supported on P. For each truth table x and vector v there is at most one possible shift whose restriction equals that of x+v. Double counting selects a small slice. [translated_plan](../MCSPAudit/SATranslate.lean) constructs a new coset and its checks. [restricted_freeze](../MCSPAudit/SAEnd.lean) proves exact preservation on this coset with the patch-aware local condition. The global period bound uses the full positive set. It is independent of the smaller slice size bound.

## What is still conditional?

* [Source](../MCSPAudit/SAConstruct.lean) requires the auxiliary circuit computing supply ports, their permitted XOR/AND derivations, raw taps, injective field addresses, arithmetic and power readouts. The [canonical addresses](../MCSPAudit/SAAddresses.lean) provide the address-index part. A fast family of power circuits for all n is still needed.
* Fast and Cost for the encoder must fit the indicated inner size budget. [The prior code work](WS-README.md) describes the geometric inputs still needed for a growing family.
* For the larger threshold the supply of sufficiently many cheap shifts on a patch remains an input. The combinatorial family of Section 10 has not been constructed here.
* The finite gain theorem retains the address-coverage side condition on prepared circuits, the size bound per seed, and the explicit inequalities including Threshold. Deriving all these hypotheses uniformly in n, including the asymptotic error regime, is outside this build. The archive does not establish the full asymptotic lower bound.
