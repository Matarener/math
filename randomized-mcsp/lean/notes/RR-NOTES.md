# One-point proof and quantitative consequences

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

## The interface at the marked place

Write $q=512$, let $Q$ be the marked rational place and let $L$ be the number of other evaluation points. The binary length of the base code is $45L$. A function in the intended affine domain has no poles away from $Q$. For a nonzero function the pole order at $Q$ is nonnegative, with order zero for a constant. Give zero order zero by convention.

[Pointed](../MCSPAudit/RRPlace.lean) lists exactly the laws used in the proof. They concern the pole order, the coefficients of $t^{-n}$ for $n\ge0$ in a local parameter at $Q$, the characteristic-two additive laws, cancellation by nonzero factors and distinct rational evaluations into the verified field. In particular, two different evaluation points must be separated by at least one function. These laws are hypotheses on abstract data. A geometric implementation has to justify them.

The space $L(aQ)$ consists of functions of pole order at most $a$. In divisor notation the relevant law is
$$
\operatorname{div}(fh)=\operatorname{div}(f)+\operatorname{div}(h)
$$
for nonzero factors. The Lean proof takes its local order identity at $Q$ as input, treats zero factors separately and derives $L(aQ)L(bQ)\subseteq L((a+b)Q)$. It derives additive closure from the coefficient support. No general divisor library is assumed.

## Counting sections and principal parts

Let $G(a)$ count positive orders through $a$ that do not occur. [enumerate](../MCSPAudit/RRCount.lean) proves
$$
|L(aQ)|=512^{a+1-G(a)}.
$$
At order zero the constant coefficient determines the function. At a gap the space is unchanged. At an attained order choose a monic function $u$ using the field inverse. Every new section has a unique decomposition as a lower section plus $cu$. A [coset enumeration](../MCSPAudit/RRCosets.lean) proves distinctness and completeness, including the zero coefficient.

There are three ways to use this count.

1. [Principal parts](../MCSPAudit/RRParts.lean) are sequences of negative-power coefficients, without the constant term. Two parts are equivalent when their difference is realized by a function regular off $Q$. The difference is addition in characteristic two. A normal part is supported only on gaps. [normalize](../MCSPAudit/RRGenus.lean) cancels attainable leading coefficients recursively. Two normal parts equivalent in this sense agree, since a nonzero difference would have a leading term at an attained order. The proof constructs $512^{G(a)}$ inequivalent examples. A label in a space of size $512^g$ separating inequivalent parts therefore implies $G(a)\le g$. The input ObstructionBound expresses precisely that labeling requirement. The intended geometric source is the space of obstructions to realizing principal parts. Identifying its dimension with the geometric genus is external.
2. [late_iff and rr_identity](../MCSPAudit/RRIntrinsic.lean) allow an alternative geometric input. The existence on a cofinal sequence of degrees of at least $512^{a+1-g}$ distinct sections is equivalent to $G(n)\le g$ at every degree. The cardinality consequence of the classical identity $\ell(aQ)+g=a+1+\ell(K-aQ)$ suffices because the correction is nonnegative. The identity itself is not assumed to hold for arbitrary affine data.
3. [at_defect](../MCSPAudit/RRIntrinsic.lean) takes $G(L-1)$ as the parameter of the filtration. It works for any family satisfying Pointed, including when no comparison with a geometric genus has been supplied. A numerical asymptotic bound on this parameter is a separate question.

## The zero bound

For nonzero $f\in L(aQ)$ take a list of $z$ distinct evaluation points at which $f$ vanishes. For each point, [indicator](../MCSPAudit/RRSeparate.lean) constructs a function equal to one there and zero at the other selected points. Multiply the pairwise separating functions after shifting and rescaling. There is one finite pole bound $n$ covering all indicators. It may depend on the selected list.

Multiplication by $f$ injects $L(nQ)$ into $L((n+a)Q)$, with all selected values zero. [release](../MCSPAudit/RRZeros.lean) adds the scalar multiples of each indicator in turn, keeping the remaining selected values zero. This produces distinct elements, hence
$$
512^z |L(nQ)|\le |L((n+a)Q)|\le 512^a |L(nQ)|.
$$
The last inequality uses monotonicity of $G$. Cancellation gives $z\le a$. This counts distinct rational zeros and requires neither a global product formula nor a multiplicity count at higher-degree places.

[Evaluation](../MCSPAudit/RRLayers.lean) is consequently injective for $a<L$, since the difference of two functions with identical evaluations vanishes at every point. A nonzero evaluated word has weight at least $L-a$. The proof supplies the original binary dimension certificate by mapping a list of distinct functions to words and using $512^k=2^{9k}$.

## Two concrete tests

The [projective-line implementation](../MCSPAudit/RRLine.lean) uses finitely supported coefficient sequences, convolution and evaluation by Horner recursion. [Polynomial arithmetic](../MCSPAudit/RRPoly.lean), [evaluation](../MCSPAudit/RREval.lean) and [degree](../MCSPAudit/RRDegree.lean) establish the required laws. All principal parts are realized by polynomials. For $a=16$, [line_spectrum](../MCSPAudit/RRExample.lean) yields
$$
m=153,\quad L_{\rm bin}=23040,\quad D\ge240,\quad
\frac{D}{L_{\rm bin}}\ge\frac1{96}.
$$
The Section 4 integer gap is $48\cdot240=11520$, so the normalized gap is at least $1/256$ under the stated sample hypotheses. Tensor powers have length $23040^h$ and distance at least $240^h$ for $m\le153^h$. Their relative guarantee decays with $h$.

The second example restricts to the [cusp algebra](../MCSPAudit/RRCusp.lean) of polynomials with zero linear coefficient. It separates field elements by squaring. The only gap is one. The example tests the gap branch of enumeration without claiming that a singular model and its smooth normalization have the same genus.

## Which gaps enter the asymptotic result?

[one_degree](../MCSPAudit/RRLocal.lean) constructs the binary code at degree $a$ with message capacity $9(a+1-G(a))$, subject to $17a<L$. The zero bound at degree $17a$ works independently of the genus. Only $G(a)$ enters the dimension estimate.

[constants283](../MCSPAudit/RRRate.lean) uses $a=\lfloor14L/283\rfloor$. The same asymptotic hypothesis on the tower allows an eventual ratio $748/37$, strictly between $283/14$ and $465/23$. When $748g\le37(L+1)$ and $L\ge34000n$ for $n\ge1$, Lean proves $9(a+1-g)\ge n$ and
$$
283(L-17a)\ge45L.
$$
For the local proof one may replace the genus bound by the corresponding bound on the early gaps. The original $101/5$ tail alone would not suffice for this choice of $a$.

[improved](../MCSPAudit/RRFinal.lean) chooses the first level above the new threshold. With $k$ the start of a suitable tail and $d_0$ the jump bound, $K=45(P_k+34000d_0)$ suffices. The old threshold was $20n$ with a potentially earlier starting level. The gain concerns relative distance and the spectral constant. It does not improve the exponent of the encoder budget. The conditional guarantee is now
$$
D/L_{\rm bin}\ge283^{-h},\qquad \gamma\ge\frac{3}{8\cdot283^h}.
$$
The [existing repair estimate](../MCSPAudit/CodeGap.lean) can use the resulting Fast certificate with $M=283$ when its further circuit and projection assumptions hold.

The arithmetic_limit theorem rules out replacing 283 by 282 **using this numerical certificate** if $23L\le465g$ and $a\ge g$. It gives no upper bound on the true square distance. A better tower, smaller local gap count or stronger distance argument may change the constant. No optimality or priority claim is made.
