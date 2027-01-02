# Proof notes for the second coupling

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

All averages below are explanatory. The Lean files use integer sums. Write $h=|\Omega|>0$, $n=|\mathcal N|>0$ for the lengths of the sample and noise lists. A sign function in the text is represented by the sign of a Boolean signal. Noise maps may repeat.

## Fourier calculation

[Fourier](../MCSPAudit/Fourier.lean) uses the table of coordinate rows followed by the other rows. For distinct sample words a permutation negates every product of the two entries. Their sum is zero. For a repeated word this sum is $h$. Summing against a function gives inversion, then Parseval. Write $a_\chi=\sum_x g(x)\chi(x)$ and let $v_\chi$ be the unnormalized eigenvalue of the sum of the $n$ noise operators. The two identities are

$$
\sum_\chi a_\chi^2=h^2,\qquad
h\sum_{x,u}g(x)g(u(x))=\sum_\chi v_\chi a_\chi^2.
$$

[Spectrum](../MCSPAudit/Spectrum.lean) uses a positive integer gap $G$ with $2v_i+n=0$ for coordinate rows and $2v_\chi+n\ge G$ for the others. For $d=\sum_i a_i^2$, the resulting inequality is

$$
G(h^2-d)\le nh^2+2h\sum_{x,u}g(x)g(u(x)).
$$

Thus $\gamma=G/(2n)$. The test uses $n=64L$ and $G=48D$. Every shift permutes the sample by [preserves_sample](../MCSPAudit/TestNoise.lean). Uniform sampling of all coefficient triples keeps their multiplicities even in degenerate columns. A linear map onto the span has fibers that are translates of its kernel. The Lean statement works directly with the coefficient draws.

## Moment argument

Let $T=\sum_i a_iZ_i$ and $V=2(d^2-\sum_i a_i^4)$. The second, fourth and sixth moments of $T$ are respectively $d$, $d^2+V$ and at most $d^3+7dV$. The proofs use [cancellation with repeated factors](../MCSPAudit/Six.lean), [binomial expansions](../MCSPAudit/Expand.lean) and [induction over the coordinate list](../MCSPAudit/Moments.lean). Adding a coefficient $a$ increases $V$ by $4a^2d$. The sixth-moment induction uses $V\le2d^2$.

For $Q=T^2-d$ we have $\mathbb E T^2 Q^2\le5dV$. Also $\mathbb E Tg=d$ and $d\le h^2$. [Residual](../MCSPAudit/Residual.lean) uses the nonnegative polynomial

$$
(12h^2(T-hg)-(T+hg)Q)^2+((T-hg)Q)^2.
$$

After averaging and cancellation this gives $V\le12h^2(h^2-d)$. For a coordinate of maximum squared correlation, $r=|a_i|$, the lower bound $V\ge2d(d-r^2)$ gives $h(h-r)\le13(h^2-d)$ when $2d\ge h^2$. The other case follows from $0\le r\le h$. [Literal](../MCSPAudit/Literal.lean) selects the orientation with $2e=h-r$, where $e$ is the number of sample errors. This proves $2he\le13(h^2-d)$.

## Physical gate accounting

Let $C_g$ count the ordered pairs $(x,u)$ with $g(x)\ne g(u(x))$. Combining the two estimates gives

$$
2Ge\le13(3hn-4C_g).
$$

[GateWeights](../MCSPAudit/GateWeights.lean) counts every read up to the next overwrite and reserves one consumer per live signal. Extra reads of initial registers are separated from gate outputs. [AdviceCost](../MCSPAudit/AdviceCost.lean) chooses exactly one signed input literal per instruction, preserving earlier guesses under induction. Its total error uses the existing function Repair.U. No error independence is assumed.

The input coordinates have $4C_i=3hn$. For all extra raw reads $4C_i\le3hn$. Combining the weighted gate inequality with $D_{\rm input}\le D_w+K$ and $W=S+1-N$ yields

$$
2G\sum_x U_x\le13hn\,[3(W-N)+4K]=13hn(3\tau-2K).
$$

[Section4](../MCSPAudit/Section4.lean) proves this stronger form before dropping the nonpositive correction. It passes the same advice to the bounds for marks, comparisons and first ANDs. [AffineSample](../MCSPAudit/AffineSample.lean) also eliminates the sum of errors from the Section 6 inequality.

## Independent tests

The Python check enumerates every ordered list of one to four cells from the four possible $(A,B)$ values, including duplicates. It evaluates 4680 local characters directly on the shifts. On the three-bit cube with one column having three distinct cells, it tests all 256 sign functions using rational arithmetic. The parity of all three bits has zero degree-one mass and correlation $-1/8$, witnessing equality for the gap $3/8$ on this example. This test does not address optimality for the asymptotic MCSP code family.
