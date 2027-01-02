# Weierstrass gaps and the MCSP sample

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

Companion to [the randomized sparse MCSP argument](https://github.com/Matarener/math/blob/496ccec6f440fea5f3f91f9c74ec4060294133c5/randomized-mcsp/README.md). This is a conditional Lean development. No growing BBGS tower or unconditional randomized MCSP lower bound is claimed here.

## Main result and assumptions

[Projection.level_to_repair](../MCSPAudit/WSMain.lean) chooses the encoder before the sample and the tested program. Given a family of pointed evaluation domains, the level growth data, sufficiently many sections and the numerical genus bound, for every positive message length m and depth parameter h there is a Fast encoder with M = 283, K = 45 · 511 · 84480 and encoder cost s satisfying

$$s^h\le (2h(2K)^h)^h m^{h+1}.$$

Under the displayed auxiliary computation, address, coset, character and fixed-program conditions, the theorem gives guesses with
$$\sum_{x\in\Omega} U(x)\le 26\cdot283^h\,|\Omega|\,\tau.$$
The encoder cost bound covers the encoder alone. The inputs n of the dimension estimate below count message bits. They need not equal the address length of an MCSP instance.

## All levels

Use the [BBGS tower](https://arxiv.org/pdf/1202.5922#page=12) with q = 2, j = 5, k = 4. Index the rational base by 0. Let D be the extension degree over the base. The nonzero rational fibres give 511D rational places by [complete splitting](https://arxiv.org/pdf/1202.5922#page=13). Reserve one for Q and keep L = 511D−1 evaluations. A single rational place works at each level. Compatibility of the different choices of Q under the tower maps is unnecessary.

1. [WSRamification](../MCSPAudit/WSRamification.lean) derives the level-selection hypotheses from strict growth and a step ratio at most 256. At the two ramified fibres record the pairs (ef, δf) with ramification index e, residue degree f and different exponent δ. Given the two sums of ef equal to D, the Hurwitz equality and the local bounds $15\delta\le526e$ at zero and $31\delta\le542e$ at infinity, Lean obtains $465g\le11753D+465$. These inputs correspond to [BBGS equations 24–26](https://arxiv.org/pdf/1202.5922#page=14). Proving the bound above zero in the actual tower is a major outstanding step.
2. One approach would use a separate Riemann inequality at a rational place. This package starts at the following interface. [The common statement](../MCSPAudit/WSShared.lean) requests arbitrarily late lists of at least $512^{a+1-g}$ distinct functions of pole order at most a. [from_many](../MCSPAudit/WSMain.lean) derives the early gap bound at every a in the affine model. Constructing [Pointed](../MCSPAudit/RRPlace.lean) for the BBGS fields and transporting sections into it remain open in Lean.
3. [WSGrowth](../MCSPAudit/WSGrowth.lean) chooses the first D at least $30n+300$. It is at most $84480n$. For $a=\lfloor14L/283\rfloor$ the bound $465G(a)\le11753D+465$ implies
$$9(a+1-G(a))\ge n,\qquad 17a<L,\qquad 45L\le283(L-17a).$$
[The existing code proof](../MCSPAudit/RRLocal.lean) then supplies the length and square-distance guarantees. This does not require a description of every Weierstrass semigroup.

**Route avoiding the library.** [WSSplit](../MCSPAudit/WSSplit.lean) counts polynomial multiples with pole budgets $w_j$ in a completely split fibre of D places. At most $(D-1)a$ symbols of principal parts outside Q are retained. If equal labels give regular differences injectively for each reference element, the finite counting proof gives $G(a)+D\le1+\sum w_j$. Thus $465\sum w_j\le12218D$ suffices. A family of such bases or other Split certificates has yet to be constructed. This route does not assume the Riemann inequality.

## First nontrivial level

In the [BBGS Kummer presentation](https://arxiv.org/pdf/1202.5922#page=6), write $A=\mathrm{Tr}_5(u)$ and $B=\mathrm{Tr}_4(u)+1$ so $x^{511}=A/B^{32}$. Here the trace polynomials sum successive binary powers. At the place above the pole of u, [WSKummer](../MCSPAudit/WSKummer.lean) obtains orders −511, 240 and −4088 for u, x and B from the Chart hypotheses. For $0\le r<511$ and $k\ge0$, the functions
$$u^k x^r B^{\lceil32r/511\rceil}$$
give orders $511k+4088\lceil32r/511\rceil-240r$. The ceiling is already 2 at r = 16. The progressions are disjoint by their residues modulo 511.

[WSLevel](../MCSPAudit/WSLevel.lean) counts exactly **1405** orders in this list through 6471, including zero. This is a lower bound on the true count given Chart. A preliminary count of 1551 was incorrect. The kernel checks the enumeration. With the separate 130816-point hypothesis, this gives 12645 bits, binary length 5886720 and square distance at least 20809. In this calculation Q lies outside the evaluation fibres, allowing all 511 · 256 points. The general growth argument reserves one point instead. [Independent checks](../check_ws.py) verify the 256 trace roots, the finite arithmetic and the residue count. They do not construct places in Lean.

[WSGS](../MCSPAudit/WSGS.lean) tests the [second Garcia–Stichtenoth semigroup recursion](https://arxiv.org/pdf/cs/0609161#page=2). Its field size is a square. For q = 16 the recursion has at most 12 possible orders in the enlarged cutoff $283x\le210\cdot16^{m+1}$ at level m+1. This comparison concerns that recursion and cutoff only.

## Getting from the code to the sample

* [WSProjection](../MCSPAudit/WSProjection.lean) lifts raw taps and auxiliary XOR/AND computations through the systematic columns. The address field may be different from the fixed alphabet of 512 symbols.
* [WSEnd](../MCSPAudit/WSEnd.lean) obtains all required linear readouts from coordinate bits of address powers. [WSInterpolation](../MCSPAudit/WSInterpolation.lean) isolates each selected address by multiplying factors vanishing at the others. It proves that every pattern on at most r positions occurs.
* [WSSample](../MCSPAudit/WSSample.lean) proves translation invariance for an enumeration without repetitions of the entire affine coset. [The combined theorem](../MCSPAudit/WSMain.lean) then invokes the earlier repair bound for r at least 6.

See the [sampling argument](SA-README.md) for the transition to fixed programs, the treatment of pointwise errors and the outstanding source and encoder requirements.
