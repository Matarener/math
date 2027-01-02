# One local linear check per surviving AND

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

This companion to the [oracle compensation proof](COMP-README.md) contains 15 new Lean modules in the namespace Audit.Anchor. It gives a smaller coefficient in the finite MCSP proof and identifies a limitation of a purely local argument. It does not establish an unrestricted lower bound above $2N$ with arbitrary free oracle calls.

## The estimate

Use $N$ truth-table bits, ordinary gate count $S=X+A$ with $X$ XOR gates and $A$ AND gates, and a deterministic adaptive oracle program for each realization of the randomness. An informative call splits a class of inputs with identical past reply histories on the supported domain. Let $v$ be the sum of the arities of these calls. The oracle's truth functions are arbitrary and each reply is one bit.

Choose a positive truth table $x$ isolated among positives by $p$ coordinates. The symbolic pass below charges $C\le X$ XOR instructions and $B\le A$ nonlinear checks. Write

$$E=4(X-C)+9(A-B).$$

For the [Direct test](../MCSPAudit/ZDirect.lean) with parameters $(N,t,V,r,G)$, the following inequality holds for every realization passing the specified tests near $x$.

$$4(2N+t)+9V < 4C+9(p+v+B) = 4S+5A+9(p+v)-E.$$

See [bound and gap](../MCSPAudit/YBound.lean), [priceA](../MCSPAudit/YTrial.lean) and [survivor](../MCSPAudit/YRandom.lean). If $p+v\le V$, the sufficient condition

$$9B\le4(A+X-C)$$

gives $S>2N+t$. The condition allows arbitrarily many AND gates. It is not automatic. The [previous direct estimate](../MCSPAudit/ZRare.lean) has $14A$ in place of $5A$, omits $9p$ and uses a different refund. Choose whichever estimate is stronger for the given program. Both refunds account for overlapping gates and must not be added together.

The finite conditions are $r\ge2$, $2j\le r$, $1\le G$, $N<G^j$, distinct coordinates and

$$(5+4G)((r+1)(4t+9(V+1))+8N)<4(r+1)N.$$

## Selecting the anchor before the seed

[teach](../MCSPAudit/YTeach.lean) successively chooses a coordinate separating two remaining words and keeps the smaller nonempty side. For a nonempty list of $M$ words it needs at most $\lfloor\log_2 M\rfloor$ coordinates, possibly fewer if words repeat. In the MCSP application $M$ counts all positive tables. [pick](../MCSPAudit/YPick.lean) uses the existing circuit enumeration bound $M\le \mathrm{countBound}(n,s)<2^{b+1}$, so $p\le b$. An arbitrary positive word need not have this property.

Every nonzero mask $d$ of weight at most $r$ avoiding those coordinates changes $x$ to a negative table. The correctness tests consist of the anchor and its supported neighborhood, with at most $(r+1)N^r$ list positions for $N>0$. Their definition uses no seed. A passing realization distinguishes the anchor from every such perturbation. No common answer pattern for different seeds is assumed.

## Symbolic pass

Start with the raw coordinate forms on the support, zero elsewhere. Initialize the list of tests with the isolating coordinate forms. At each step let $H$ be the common kernel of all forms recorded so far. The difference of each register relative to the anchor is represented on $H$ by a linear form. For an informative oracle call, append the argument forms before overwriting its destination. On the smaller kernel the answer is constant. For a dependent call, equality of the previous replies suffices. In either case the destination difference is zero.

For a binary gate write $a,b$ for the input difference forms and $\ell,u$ for the signed input values at the anchor.

* If one form vanishes on $H$ or the two coincide there, the output difference is zero or a copy. No extra instruction or test is needed.
* Otherwise an XOR uses one XOR instruction. For an AND, append $a$ as a check and restrict to $a=0$. The output difference on this kernel is $\ell b$. The orientation always fixes the left input.
* Finally append the decision bit's difference form.

[nonlinear_iff](../MCSPAudit/YNonlinear.lean) proves the local criterion. When $a$ and $b$ are distinct and nonzero on the current kernel, the product difference cannot agree with any linear form there. [strict_cut](../MCSPAudit/YNonlinear.lean) shows that the new check removes a direction even after imposing every prior constraint. Independence here means linear independence of the new check from the preceding rows. The nonlinear responses of different gates have not been proved linearly independent as functions.

[Soundness](../MCSPAudit/YSound.lean) follows the actual register writes and proves equality of decisions on the final kernel. [Compilation](../MCSPAudit/YCompile.lean) realizes the retained forms in the XOR model with previously available forms and at most $C$ paid instructions. The semantic tests for linear dependence are used to choose a witness circuit. No runtime test is assumed free in the source program. The final $p+v+B+1$ forms separate every short nonzero mask, so the existing XOR lemma applies. [after_freeze](../MCSPAudit/YFrozen.lean) proves that directly frozen gates are already covered by the saving $E$.

## Randomized MCSP

For a uniform finite seed list of length $L_0$ allowing repetitions, suppose every supported input has at most $e$ incorrect positions. [rare_low](../MCSPAudit/YRandom.lean) bounds the number of realizations violating the strict weighted inequality by $(r+1)N^r e$. A filtered list of violating positions still has at most $e$ errors on each fixed input in absolute count. A larger list would contain a realization passing all local tests.

[rank_gain](../MCSPAudit/YCorollary.lean) gives a size bound when $(r+1)N^r e<L_0$ and the stated compensation condition holds for all relevant realizations and isolating choices. An affine generating list of length at most $\rho$ and query arity at most $D$ give $v\le D\rho$, so one can take $V=b+D\rho$. This direct argument avoids the total query arity. The eligibility condition on $B$ remains essential to that implication.

### Numerical specialization

[example_32 and many](../MCSPAudit/YCorollary.lean) use $n=s=32$, $N=2^{32}$, $b=500$, $r=128$, $G=2$, $j=33$, $V=2^{20}$ and $t=2^{27}$. At per-input error at most $2^{-4112}$, a common isolating choice exists for which all but at most $1/500$ of the list positions satisfy the weighted inequality. Indeed $500\cdot129\cdot2^{4096}\le2^{4112}$. At each of these positions, if $p+v\le2^{20}$ and $S\le2N+2^{26}$, then

$$9B>2^{28}+4(A+X-C),\qquad B\ge53\,687\,092.$$

This is a necessary condition on a small realization. It does not exclude all small realizations. The error assumption is much stronger than constant error.

## Combining the spectral AND bound with the new inequality

[poolA](../MCSPAudit/YTrial.lean) combines the two estimates under a trial assumption $S\le2N+t$. Write $D_s$ for the spectral denominator and $Q$ for the existing repair cost, so $D_s(7A+16N)\le8(D_s S+Q)$. The weighted excess over $8N$, including the last port, is at most

$$\frac{68}{7}t+9(p+v+1)-E+\frac{40}{7}\frac{Q}{D_s}.$$

The previous expression was $20t+9(v+1)-R+16Q/D_s$ with its own refund $R$. [gainA](../MCSPAudit/YGain.lean) and [on_testsA](../MCSPAudit/YTests.lean) carry the new expression through the finite spectral proof with all its code, projection, address, size and numerical assumptions. The spectral part still depends on total arity and query count. The proof uses a sampling plan with short-mask radius 2 for the original input-use argument and adds one radius-$r$ neighborhood before choosing the seed. The required error budget is written explicitly in on_testsA. The sample remains unchanged.

[stronger_example](../MCSPAudit/YCorollary.lean) verifies in the Lean kernel that the new arithmetic test succeeds at $t=2^{235}$ while the previous one fails for the stated parameters, with zero refunds. This compares sufficient tests only. It does not construct the corresponding spectral data or assert that those parameters are attained by MCSP. [Independent arithmetic](../check_anchor.py) also searches the two integer thresholds for that fixed example.

## Limit of the argument

[chain_truth, chain_counts and all_survive](../MCSPAudit/YChain.lean) analyze the conjunction of $N=n+1$ input bits in a register chain. Its only positive assignment on the input coordinates is all ones. There are no queries or XOR gates, $S=A=B=n$, and every AND incurs a new check for the chosen orientation. Thus sparsity and many independent checks at one positive input alone do not force ordinary cost above $2N$. This example is not MCSP. A stronger argument must use more than the structure exposed on this one restricted domain.
