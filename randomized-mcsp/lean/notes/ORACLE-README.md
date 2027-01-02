# Section 11 • Free adaptive oracle gates in the above-2N argument

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

A finite Lean 4.24.0 companion to [§11 of the research draft](https://github.com/Matarener/math/blob/496ccec6f440fea5f3f91f9c74ec4060294133c5/randomized-mcsp/README.md#11-optional-extension-for-small-total-oracle-arity). The proof uses a variant of the packing and repair constructions. All additions are in Audit.O11. See the [sampling development](SA-README.md) for the inherited prerequisites.

## Result in one line

Suppose the ordinary numerical test X7.Threshold succeeds at trial size $2N+T$. If every realization has total query arity at most $Q$ and the other hypotheses below hold, put
$$ w=\left\lceil\frac{299545Q}{99732}\right\rceil.$$
When $w\le T$, the bound on ordinary gates alone is **$S_0>2N+T-w$**. The [main theorem](../MCSPAudit/OMain.lean) uses $T=t+w$ and $299545Q\le99732w$ directly. Thus $Q=o(T)$ preserves the leading gain. Even $Q\le cT$ for fixed $c<99732/299545$ preserves a positive fraction for growing $T$. These are mathematical consequences of the finite statement. The coefficient is sufficient and has no optimality claim.

This transfer needs a successful *numerical test* for the no-oracle proof, not merely a known lower bound for a class without oracles. If the test fails, the argument is inconclusive. With unlimited repeated free queries, a separate [construction](../MCSPAudit/OCounter.lean) computes MCSP exactly with **zero** ordinary gates using only one fixed binary NAND function.

## Program and sampling assumptions

* [OBasic](../MCSPAudit/OBasic.lean) uses an acyclic register program. Each charged gate is an AND or XOR with arbitrary pin and output signs. Each free instruction reads a fixed nonempty ordered list of wires and returns one bit by a deterministic function. Arguments can repeat, a register can be overwritten, and later query bits can depend on earlier answers. A fixed oracle used repeatedly is a special case. This is circuit adaptivity with a fixed list of calls for each seed. There is no stateful oracle or data-dependent change in the number of instructions. Cost counts physical calls and ports, even when addresses or answers coincide. Constants and trivial gates are to be simplified before applying the theorem. The older normalization for circuits without queries has not been extended here to arbitrary interleaved source syntax.
* For one live program write $S$ for ordinary gates, $z$ for calls, $k$ for total arity ($k_0$ in the draft), and $e=k-z$. The [pruning proof](../MCSPAudit/OTrim.lean) preserves semantics and does not increase $S$ or $k$. The cap $Q$ can be checked before pruning.
* The [finite theorem](../MCSPAudit/OGain.lean) uses the original outer truth-table coordinates, MCSP predicate, source, code, cost, projection and parameter conditions. It assumes the prepared forest uses input addresses in the allowed domain for each legal guess. It requires a positive square distance $D$ with $D\le L$, where $L$ is the number of code positions. The power and radius conditions include $2j\le r$ and $N<F^j$. The statement is conditional on this data. It does not instantiate an infinite tower or the larger-threshold counting argument in §10.
* Seeds form a finite list, with repetitions allowed. For each supported input, at most $m$ seeds give either kind of error. The same test-count upper bound as in the previous development must satisfy $\mathrm{testBound}\cdot m<\#\mathrm{seeds}$. Tests and the sample are constructed before choosing the realization. [OFreeze](../MCSPAudit/OFreeze.lean) proves that filtering by the selected seed's acceptance leaves the **entire original list** unchanged and uniform. It then derives local correctness and the global period witnesses for that same pruned program. Oracle adaptivity introduces no additional union bound. This is not a constant-error result.

## How the loss enters

1. **Packing.** For a fixed pair of endpoints, take the list of changed arguments and the answer if it changed, separately for every query. On a list of length $m$ use $\max(m-1,0)$ star equalities between normalized labels. Every query sees a consistent endpoint vector. Two queries may choose different endpoints. The inductive register invariant, including the case of overwritten registers, suffices for consistency. [OTie](../MCSPAudit/OTie.lean) proves the local budget and [OPair](../MCSPAudit/OPair.lean) proves projection and the pair bound. In particular, a nonempty relevant change cannot disappear after projection to the inputs.
2. **Counting wires and averaging.** The total excess including the residual input uses is $S-N+1+e$. Write $P$ for the number of protected coordinates. Set
   $$K(u)=2(\lfloor N/(R+1)\rfloor+P+b+u),\qquad u_S=\lfloor\sqrt{2(S+k)b}\rfloor.$$
   [OWires](../MCSPAudit/OWires.lean) gives $2\mathbb E L_{\rm loss}\le \tau$ with
   $$\tau=S-2N+1+2K(u_S)+3e.$$
   The extra $e$ from fan-out and twice the $e$ from the pair inequality give $3e$. In the draft's global tying argument the corresponding linear term was $5k-z$. The square-root allowance is separate. [OAdvice](../MCSPAudit/OAdvice.lean) propagates the loss through the spectral estimate.
3. **Affine systems.** [OForest](../MCSPAudit/OForest.lean) fixes the argument registers at the anchor and locks each answer. If fan-out is $d\le2$, there are at most three fixed leaves including the lock. For $d\ge3$, the $d+1$ copies of a guessed literal, including the lock, satisfy $d+1\le2(d-1)$. The additional leaf is covered by the existing repair budget. [OMeter](../MCSPAudit/OMeter.lean) and [OLedger](../MCSPAudit/OLedger.lean) prove all counts directly. Before cutting there are at most $3z$ fixed leaves and exactly $1+k+z$ exceptional targets. A common upper bound replaces $H$ by $H+k+2z$ in the inequalities, keeping the separate final $+1$ on targets. This is a conservative charge. [OPhysical](../MCSPAudit/OPhysical.lean), [OThree](../MCSPAudit/OThree.lean) and [OSix](../MCSPAudit/OSix.lean) preserve the original numbered ordinary gates and account for the three repair bounds and the AND charges.
4. **XOR.** [OXor](../MCSPAudit/OXor.lean) linearizes a difference by setting the answer differences to zero and exposing all query argument differences. Silence on the ports implies identical query answers by induction, even on repeated calls. The number of output ports becomes $2A+k+1$ for $A$ ordinary AND gates. This contributes $9Dk$ inside the final inequality. Reuse of the same function does not automatically identify two different argument vectors.

## Exact finite comparison

The original trial uses cut bound $h$ and square-root bound $v$. The new one uses the same $h$ and a bound $u$ such that
$$2N+t<B(h+1),\qquad 2(2N+t+k)b<(u+1)^2.$$
Set $G=5+4F$, $T_0=t+1+2K(v)$ and
$$C(H,T)=D(2(P+b+1)+3+25H+44T)+6188LT.$$
The original strict margin is
$$M=4D(r+1)N-G\big((r+1)(D(20t+9)+16C(h,T_0))+8DN\big).$$
By [exact_debit](../MCSPAudit/OMargin.lean), the new [test](../MCSPAudit/OThreshold.lean) succeeds **if and only if** $\Delta<M$, where
$$\Delta=G(r+1)\big[9Dk+400D(k+2z)+16(44D+6188L)(3(k-z)+4(u-v))\big].$$
This equivalence concerns the displayed sufficient test with the stated rounding bounds. It is not a characterization of optimal oracle circuits. At $k=z=0$ the original test is recovered exactly. A necessary condition for this test, proved in [OCutoff](../MCSPAudit/OCutoff.lean), is
$$ (5+4F)(20t+9+1209k+298336(k-z))<4N.$$
Thus at large total arity the certificate can fail even at $t=0$. Neither this condition nor the constants below bound the actual savings of an algorithm.

For the transfer, take the same $u$ as at the higher trial $t+w$. If $w\ge k$ this already covers the new square root. Lowering the trial by $w$ saves $(724D+99008L)w$ inside the bracket. The new charges there total $(2521D+297024L)k-(1312D+297024L)z$. Since $L\ge D>0$, [OTransfer](../MCSPAudit/OTransfer.lean) proves it suffices that
$$ w\ge k,\qquad 99732w+298336z\ge299545k.$$
The [uniform budget](../MCSPAudit/OBudget.lean) takes the conservative envelope $k=Q,z=0$ without asserting that such a program exists. For example, at $T=10000,Q=1000$, the theorem retains $6996$ units of gain. This example illustrates only the transfer arithmetic.

## What genuinely fails

[ONand](../MCSPAudit/ONand.lean) proves closure under Boolean operations with the *same* NAND truth table. Intermediate registers are preserved while compiling the second operand. [free_mcsp](../MCSPAudit/OCounter.lean) builds a disjunction of tests for all positive tables and checks equality on supported inputs. This verifies zero ordinary gates with no bound on the number of binary queries. The construction may be enormous. There is still a gap between loss of the finite certificate and an efficient counterexample at a comparable query budget.
