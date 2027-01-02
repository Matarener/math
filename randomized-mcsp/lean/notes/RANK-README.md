# Reusing adaptive answers in the above-2N argument

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

Lean 4.24.0 research companion. The new namespace is Audit.IR. This project extends the [oracle development](ORACLE-README.md) and the [finite two-sided MCSP sampling argument](SA-README.md). See [§11 of the draft](https://github.com/Matarener/math/blob/496ccec6f440fea5f3f91f9c74ec4060294133c5/randomized-mcsp/README.md#11-optional-extension-for-small-total-oracle-arity).

## Main results

* [joint](../MCSPAudit/IJoint.lean) uses one list of informative calls in the packing, affine and XOR constructions. For width at most $D$ and affine rank at most $r$ of all reply functions, their exposed argument count is at most $Dr$. A separate leaf count remains in the affine construction.
* [mcsp_classes and mcsp_rank](../MCSPAudit/IMain.lean) prove finite lower bounds on ordinary gates via a different, semantic compression argument. The bound is linear in the number of new reply classes at fixed essential width. Its general affine-rank version has an exponential dependence on rank.
* [one_call and all_pins](../MCSPAudit/IWide.lean) show why removing all width control is impossible. [unbounded_marks](../MCSPAudit/IExample.lean) pinpoints a limitation of the direct affine construction.

The two proof routes should be kept separate. No final $2N+T-O(Dr)$ lower bound for arbitrary bounded-width circuits is claimed.

## Three ways of counting answers

Fix a domain $U$ of initial inputs. A query's answer is a function of that initial input, including the whole preceding adaptive computation. All notions below compare functions on $U$.

1. A reply is **informative** if two inputs agree on every previous oracle reply but disagree on this one. Let $m$ be the number of such steps. A reply determined by any nonlinear function of earlier answers contributes zero. This is an ordered count of refinements of a partition, not Shannon entropy. It depends on the order.
2. The **affine rank** $r$ is the dimension of the span of the reply functions over the binary field modulo constants. A Lean certificate supplies a list of $r$ generators such that each reply agrees up to a fixed bit with the XOR of a sublist. The list need not be minimal. With this hypothesis on all replies, $m\le r$. Each informative step doubles a list of distinguishable sums of generators. The list lies in a cube with $2^r$ entries. See [IDouble](../MCSPAudit/IDouble.lean) and [IInnovation](../MCSPAudit/IInnovation.lean).
3. A **reply class** identifies a function with its complement. There are at most $2^r-1$ nonconstant classes. In the compiler we can also skip a reply already available as a register literal or a previously computed ordinary gate. A schedule gives a list of $M$ representatives for the remaining replies. The affine-rank assumption on this route can be restricted to those remaining replies. See [IRank](../MCSPAudit/IRank.lean) and [ISchedule](../MCSPAudit/ISchedule.lean).

For example, all nonempty parities on five coordinates give 31 classes, rank five and five informative calls. One may generate the parities successively with binary XOR queries. Conversely, two bits followed by their AND give two informative calls and rank three on the full two-bit cube. Counting distinct answers as independent would lose both distinctions.

## Direct route using one fixed policy

[IPolicy](../MCSPAudit/IPolicy.lean) chooses the complete list of ports before any comparison of endpoints. It exposes every argument of an informative query and none of a predictable query. The accounting counts a call once even when the answer has many consumers. Write $k_*$ for the exposed arity. Then $k_*\le Dm\le Dr$. In this route $D$ bounds actual arity.

**Packing.** [ITie](../MCSPAudit/ITie.lean) and [INetwork](../MCSPAudit/INetwork.lean) reuse a single selector, an input coordinate on which the endpoints differ. Every exposed argument is tied to it. A predictable reply follows the selected endpoint because all earlier replies already agree with that endpoint. No separate variable for each changed oracle result is needed. A diagonal argument handles equal endpoints. [IPair](../MCSPAudit/IPair.lean) proves for any $n\ge k_*$ under the usual local, size and rounding assumptions
$$2\,\mathrm{dist}(x,y)+C_{\rm bin}(x,y)+L(x,y)
\le I_{\rm bin}(x,y)+2n+K.$$
Here $C_{\rm bin}$ counts changed ordinary outputs and $I_{\rm bin}$ counts changed ordinary input pins. The packing rule count is at most $S+k_*$. The domain must contain every mixed input used in this argument. An arbitrary list of positive examples need not satisfy that condition.

**XOR.** [IScan](../MCSPAudit/IScan.lean) constructs the linear forms. [IXor](../MCSPAudit/IXor.lean) proves the Section 7 bound with $2A+k_*+1$ ports for $A$ ordinary AND gates. Agreement on the exposed ports forces zero reply differences in chronological order. For this step it suffices that both members of each short-period witness lie in the domain.

**Affine system.** [IForest](../MCSPAudit/IForest.lean) fixes only the exposed arguments at the anchor and substitutes the true anchor bit at every used reply. [ILocks](../MCSPAudit/ILocks.lean) proves the reconstruction implication and a permutation of the original numbered ordinary gates. With $H$ additional splits of size parameter $B$ the following are exact counts for these meters
$$ BH\le S,\qquad \mathrm{exceptional\ targets}=k_*+1+H,\qquad
\mathrm{fixed\ leaf\ pins}=\mathrm{fixedLeaves}+H.$$
The targets are counted before subsequent reductions. The leaf term counts substitutions still used by the forest, with multiplicity. Bounding it by $O(Dr)$ for this construction is false. One NAND followed by $n$ ordinary accumulator XORs using its value gives $n$ such leaves even though the rank is at most one. This circuit intentionally has cancellations. The example says nothing about optimal minimal circuits or about every possible affine encoding. A stronger argument would have to control the cost of enforcing shared values or amortize it against savings elsewhere. The direct proof does not carry a new spectral loss bound through all remaining sections.

## End-to-end route using a semantic compiler

[IDictionary](../MCSPAudit/IDictionary.lean), [ISupport](../MCSPAudit/ISupport.lean) and [ICompile](../MCSPAudit/ICompile.lean) build an equivalent register program on the chosen domain. Each ordinary instruction is copied to a fresh register with the appropriate input signs. Prior values remain accessible even after the source overwrites their registers. Repeated and complementary functions reuse a signed wire. Each genuinely new class needs a witness that its answer is determined by at most $D$ current source registers on this domain. The original query pins are always a valid witness at their full width. This allows a smaller essential width when some pins are redundant.

The compiler is an existence proof. It may choose a new deterministic truth table for each retained query. This is valid in the arbitrary free oracle model used for the lower bound. It does not give an efficient algorithm for detecting equivalent signals or a compiler preserving a fixed external API. One extra unary call supplies zero for the initial registers outside the input domain and for constants.

[IReduce](../MCSPAudit/IReduce.lean) proves the following before dead-code pruning, where $z'$ and $k'$ count calls and their total arity in the equivalent program
$$S'=S,\qquad z'\le M+1,\qquad k'\le DM+1,\qquad
k'-z'\le \max(D-1,0)M.$$
[ILegal](../MCSPAudit/ILegal.lean) and [IAddress](../MCSPAudit/IAddress.lean) now derive the input address condition for the compiled forest. [ITests](../MCSPAudit/ITests.lean) first selects a realization correct on the common test list, then requires equivalence only there. The *compiled* program satisfies the earlier sampling conditions. This avoids assuming that the original test list is closed under mixing. The compiler does not need to preserve output values away from the tests for this particular application. The wrapper in IMain also accepts schedules on all supported inputs.

Let $T=t+w$ be a successful trial gain in the ordinary X7.Threshold test. Put $K'=DM+1$ and $E'=\max(D-1,0)M$. The [budget theorem](../MCSPAudit/ICost.lean) gives $S_0>2N+t$ whenever
$$w\ge K',\qquad 99732w\ge1209K'+298336E'.$$
For $D=2$ one may take $w=\max(2M+1,\lceil(300754M+1209)/99732\rceil)$. For example, 100 such classes require a sufficient allowance of 302 gates regardless of the original number of repeated calls. For an affine rank certificate alone, substitute $M=2^r-1$. These are conservative sufficient allowances.

The finite MCSP theorem retains the source, cost, code, projection, radius, list-size and arithmetic hypotheses of the previous development. The per-input two-sided error count times the test-count bound must be strictly smaller than the number of seeds. No new union bound is spent on repeated queries. This release does not establish the infinite code tower or the larger threshold counting argument.

## Why width cannot be discarded

One call on all $N$ input positions can decide MCSP exactly with zero ordinary gates. Its rank is at most one on supported inputs and zero on the positive set modulo constants. Under the period-witness hypotheses of the MCSP test plan, any list of raw input coordinates determining this answer even just on the tests has length at least $N$. The proof uses the two tests differing in each individual coordinate. This rules out a width-independent rank-only extension in the stated oracle model.
