# What repeated oracle answers save in the above-2N argument

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

This Lean 4.24.0 development extends the [rank analysis](RANK-README.md). It proves an exact saving in the XOR argument, a conditional lower bound on the number of ordinary gates and a distributional restriction on randomized MCSP circuits. The unrestricted rank-linear transfer remains open. The new results are in the namespace `Audit.Comp`.

## The restriction on randomized circuits

Write $N$ for the truth-table length. A realization has $X$ ordinary XOR gates, $A$ ordinary AND gates and $S=X+A$. The gates may have signed wires. Oracle calls are free, deterministic and adaptive. On the domain of all supported inputs, a call is informative if some two inputs agree on the entire previous reply history but disagree on this reply. Let $v$ be the sum of argument counts for informative calls only, including multiplicities. Let $R$ be the exact refund in weighted XOR units defined below.

[rare](../MCSPAudit/ZRare.lean) applies to a uniform finite list of realizations, with repetitions allowed. Suppose each input has at most $e$ erroneous list positions, of either sign. For parameters satisfying the finite conditions below, the number of positions satisfying

$$4S+14A+9v-R \le 4(2N+t)+9V$$

is at most $2(r+1)N^r e$. This statement uses the existence of an informative-call trace with the displayed inequality. There is no global width, minimality or rank assumption. $V$ is an arithmetic parameter and can be zero. The restriction controls a weighted quantity. A large number of AND gates or informative input pins can satisfy the lower bound even at low ordinary cost.

### Finite conditions

* The MCSP instance uses [Addresses](../MCSPAudit/SAInner.lean), with a list of distinct input positions representing every assignment on the distinct input columns exactly once. Let $n$ denote the length of the input variable list and $s$ the MCSP threshold. Require [countBound](../MCSPAudit/SACount.lean)$(n,s)<2^{b+1}$ and $br<N$.
* Require $r\ge 2$, $2j\le r$, $G\ge1$ and $N<G^j$. The code uses the name $F$ for $G$ in several files. Below, $F$ always denotes the fixed leaf count.
* Require the [Direct](../MCSPAudit/ZDirect.lean) test

$$(5+4G)\big((r+1)(4t+9(V+1))+8N\big)<4(r+1)N.$$

[Witness selection](../MCSPAudit/ZRandom.lean) needs at most two test inputs per short mask, bounded by $2(r+1)N^r$ tests. The tests are fixed before choosing any seed. Filter to the low-price positions. Each fixed input still has at most $e$ errors in this sublist in absolute count. If the sublist exceeds the bound, a single position passes all witnesses and contradicts [net_gap](../MCSPAudit/ZRare.lean). No independence assumption and no resampling from the positive inputs enter this argument.

### A finite example

[example_32 and dichotomy](../MCSPAudit/ZExample.lean) take $n=s=32$, $N=2^{32}$, $b=500$, $r=128$, $j=33$, $G=2$, $V=0$ and $t=2^{27}$. With a nonempty seed list and per-input error at most $2^{-4112}$, at least $249/250$ of its positions satisfy

$$ S>2N+2^{26} \quad\text{or}\quad 14A+9v>R+2^{28}.$$

The constant follows from $250\cdot258\cdot 2^{4096}\le 2^{4112}$. This example checks the arithmetic in Lean. It does not imply the same conclusion at error $1/3$. For a single all-input oracle deciding MCSP, $S=A=R=0$ and $v=N$ when both output values occur. The second alternative then holds.

## Where the saving comes from

Mark a register exactly when its latest write was a query. An ordinary write clears that mark. Let $F$ count fixed oracle leaves in the original forest before cutting, $s_X,s_A$ count ordinary gates of each type with at least one marked input, $d$ count gates with two marked inputs, $d_X$ count the XOR subset, and $a$ count marked informative argument positions plus the marked final output if present.

[Backward demand](../MCSPAudit/ZDemand.lean) and [forward counting](../MCSPAudit/ZBalance.lean) prove

$$ F=s_X+s_A+d+a,\qquad a\le v+1,\qquad d\le s_X+s_A.$$

A gate with two marked inputs contributes two pins and saves one physical gate. Repeated pins and in-place overwrites are allowed. The additional $H$ pins introduced by forest cuts are separate.

### Specializing to one input

[Fold](../MCSPAudit/ZFold.lean) and [specialize](../MCSPAudit/ZFiber.lean) freeze all replies at their values on an anchor $x$. Gates touching a frozen reply reduce to constants or signed copies. The resulting program costs $S_f=S-s_X-s_A$ ordinary gates and emits the exposed arguments followed by the decision. If $T$ is the original vector of those values and $T_x$ the specialized vector, then on the domain

$$ T_x(y)=T_x(x)\quad\Longleftrightarrow\quad T(y)=T(x).$$

Equality implies identical original decisions. The programs can disagree away from that fiber. Thus $F\le v+1+2(S-S_f)$ is a genuine local cost bound, with no implication that one frozen circuit replaces the original everywhere.

For $D\ge2$, [minimal_fiber](../MCSPAudit/ZMinimal.lean) improves this to $F+S_f=S+a$. It assumes minimal ordinary cost among globally equivalent programs with the same output wire, width at most $D$, and no more informative calls on the chosen domain. The class allows arbitrary free Boolean functions and unlimited total calls. [Promotion](../MCSPAudit/ZPromote.lean) turns every double-marked gate into a dependent query. Under the additional requirement of preserving one given affine generating list for all replies, [rank_safe](../MCSPAudit/ZRank.lean) and [no_double_x](../MCSPAudit/ZRankMin.lean) guarantee only $d_X=0$. The generating list consists of functions on the domain whose XORs and complements include all reply functions. These transformations need not be available for a fixed oracle API.

### The exact global XOR price

In the linear difference calculation oracle reply differences are set to zero. [Ports](../MCSPAudit/ZPorts.lean), [zero recovery](../MCSPAudit/ZZero.lean), [compilation](../MCSPAudit/ZThin.lean) and [xor_tight](../MCSPAudit/ZTight.lean) remove the corresponding forced-zero outputs and save each touched XOR once. With $K=2A+v+1$, the new XOR count and output count are

$$X'=X-s_X,\qquad K'=K-F+s_X+d_X.$$

[Payment](../MCSPAudit/ZTrial.lean) computes the exact decrease in the weighted quantity $4X+9K$ for this transformation.

$$R=(4X+9K)-(4X'+9K')=9F-5s_X-9d_X.$$

Always $2F\le R\le9F$. If $d_X=0$, then $R\ge4F$. These units cannot be subtracted directly from the number of ordinary gates.

## Consequences and remaining gap

1. [direct_gap and reuse_gain](../MCSPAudit/ZDirect.lean) give $S>2N+t$ when every short nonzero mask has a distinguishing pair in the domain, the Direct test and its $r,j,G$ conditions hold and $14A+9v\le R+9V$. With query width $D\ge2$, an affine generating list of length $\rho$ and the rank-preserving minimality above, $V=D\rho$ and $4F\ge14A$ suffice. This case avoids total arity and spectral sampling. [mcsp_gap](../MCSPAudit/ZRandom.lean) provides a sufficient all-seeds version with small two-sided error.
2. In the full spectral argument, [gain](../MCSPAudit/ZGain.lean) and [on_tests](../MCSPAudit/ZTests.lean) replace $20t+9+9k$ by $20t+9+9v-R$ in the trial, with $k$ the original total arity of the program under test. The AND bound and the other parts of the [trial](../MCSPAudit/ZTrial.lean) still use $k$.
3. [residual](../MCSPAudit/ZDirect.lean) checks the arithmetic of inserting a $22F$ charge into the term multiplied by 16. It leaves $343F\le352F-R\le350F$. This diagnoses the cost of that substitution only. A sharper affine analysis could avoid it. The next target is to bound the affine repair cost on those realizations with $14A+9v$ much larger than $R$, while counting cut pins separately.
