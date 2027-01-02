# A proposed lower bound above 2N for randomized sparse MCSP

**Research draft for independent checking · Matarener · 27 December 2026**

[Overview](../README.md) · [Tests](tests/) · [Verification log](../results/verification.txt) · [CC BY 4.0](../LICENSE-CC-BY-4.0.txt)

**Lean companion · 2 January 2027** — [Guide and verification](lean/README.md) · [PDF](lean/guide.pdf) · [LaTeX](lean/guide.tex) · [Theorem catalogue](lean/topics/README.md)

The companion checks finite reductions with explicit hypotheses. See [remaining obligations](lean/README.md#what-remains-open) for the construction and asymptotic steps still to be formalized. The original draft below remains a proposal for review.

## 1. Statement and status

Let $N=2^n$, $\ell=\log_2 n$ and let $A$ be the truth tables of functions on $n$ variables computed with at most $s$ gates. Use all binary Boolean gates, arbitrary fan-out, constants and free inversions both inside the definition of $A$ and in the circuit deciding membership. Draw a deterministic circuit from a distribution supported on circuits of size at most $S_0$. On **each fixed input** the probability of the wrong membership bit is at most $\delta=2^{-\lambda n^2/\ell}$. Both false positives and false negatives are allowed.

**Claim for review.** For fixed $\lambda$, the proposed bound is

$$
S_0\ge 2N+\Omega_\lambda(N/n^{2/\lambda})
$$

in the following regimes.

| Inner threshold | Error parameter | Test distribution |
|---|---|---|
| $s=\lfloor n^2/\ell^2\rfloor$ | $\lambda>2$ | §§8–9 |
| $s=\lfloor n^2/\ell\rfloor$ | $\lambda>16$ | §§8–10 |

The second regime has an additional counting argument. Readers can check the first without it. At $\lambda=128$ the exponent is $1/64$. This is a linear lower bound with an additive term. It does not separate P from NP.

**Correction to the working notes.** At the smaller threshold the elementary description bound gives $\log|A|\le(2+o(1))n^2/\ell$. An earlier summary dropped a logarithmic factor. We accordingly choose the local radius coefficient strictly below $\lambda-2$. This changes the local union bound but leaves the global radius and the claimed exponent unchanged.

For comparison, [Thistlethwaite, v3](https://github.com/cubicexpression/gap-mcsp-beyond-2n) gives a stronger linear coefficient for exact MCSP in the overlapping range. Its distributional corollary requires zero false positives and allows larger false-negative probability. See the [discussion of the error direction](https://github.com/cubicexpression/gap-mcsp-beyond-2n/blob/main/paper/unrestricted_gap_mcsp_beyond_2N_v3.tex#L730) and [Chen, Li and Yang](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.23/LIPIcs.CCC.2022.23.pdf#page=7). We make no priority claim.

## 2. Local correctness and global periods in one realization

Write $T=N/n^{2/\lambda}$, choose $2/\lambda<\alpha<1$ and let $B=\lceil n^\alpha\rceil$. We need a patch $P$ of $p\le\sqrt N$ coordinates, a set $A_*\subseteq A$ with $b=\log|A_*|$ and a probability measure $\mu$ supported on $A_*$. Within $A$, membership in $A_*$ depends only on the patch. For the smaller threshold use $A_*=A$, $P=\varnothing$ and the corrected estimate above. For the larger one require $b\le16s$.

Under $\mu$ any $2B+1$ distinct coordinates are uniform and independent. A second coupling of two draws has a constant spectral gap in the precise sense of §4. We construct these objects in §§8–10.

Take $R=\lfloor cn/\ell\rfloor$, with $0<c<\lambda-2$ or $0<c<\lambda-16$ respectively. With probability $1-o(1)$ the sampled circuit accepts $A_*$ and rejects every negative within distance $R$ of it, by the bound $\delta\,2^b(R+1)N^R=o(1)$. Thus an accepted move of weight at most $R$ outside $P$ from a member of $A_*$ stays in $A_*$. This can be iterated.

A period is a mask whose XOR preserves membership on every input. The period space of $A$ has dimension at most $\log|A|=O(n^2)$ since a translate of the space lies in $A$. Translating the **addresses** of a period by XOR gives other periods because input inversions are free. The supports of the translates of a nonzero mask cover all coordinates, so a basis selected from them also covers all coordinates. Hence any nonzero period has weight at least $N/\log|A|$.

Set $r=\lfloor\lambda n/\ell\rfloor-1$. For every nonzero mask of weight at most $r$ choose in advance a pair witnessing different correct answers. The failure probability on these pairs is at most $2\delta(r+1)N^r=o(1)$. Fix a single realization satisfying both events. It uses every input and has no nonzero period of weight at most $r$.

## 3. Changes on a pair of positive inputs

We may assume $S_0\le3N$. Prune unused gates, projections and constants. Up to edge signs the remaining gates are AND and XOR. Write $S$ for their number and $a$ for the number of ANDs. Include one output port. For each signal, including raw inputs, let $w_v$ be its number of consumers minus one. Then $W=\sum_v w_v=S-N+1$.

For $x,y$ in the support of $\mu$, let $D$ be their distance, $D_w$ the sum of weights of changed signals, and $L$ the number of gates with exactly one changed argument and unchanged output. Normalize the two values of each signal by complementing if necessary to obtain 00 or 01. Freeze unchanged signals. A gate with one changed argument that changes its output copies that argument. A gate with one changed argument and fixed output stays fixed. A gate with two changed inputs and changed output is AND or OR after normalization, by its values on 00 and 11. Let $m$ count these gates. At each of the $e$ gates with two changed inputs but unchanged output impose equality of its normalized arguments. The reduced system is a monotone network on $D$ variables with $e$ equalities. Every solution lifts to acceptance by induction. Counting wires from changed signals gives

$$
D_w=m+2e-D+L.
$$

**Packing lemma.** At the all-zero and all-one corners together there are at least $2D-2e-m$ nonempty moves to solutions, pairwise disjoint in their changed signals **within each corner**.

To prove it, remove tautological equalities. A variable occurring only once and only in an equality can be restored by copying its other side after induction. The target count is unchanged, and disjointness is preserved. Remove an unused gate and apply induction. On restoring an AND, at the zero corner at most one move can change its output. At the one corner at most two can, so discard at most one move. OR is dual. This costs at most the unit gained by removing the gate. In the remaining case all gate outputs have a use. An unused variable contributes one move at each corner. A variable used just once at a gate contributes one at that gate's blocking corner with no internal change. If their counts are $d_0,d_1$, counting the $2m+2e$ slots gives $2m+2e\ge m+2D-2d_0-d_1$. This proves the lemma, including circuits with shared signals.

At each corner discard moves touching $P$ or changing more than $R$ input bits. At most $p+N/(R+1)$ are lost there. Among $k$ remaining moves join two if they affect different arguments of one gate. There are at most $S$ edges by disjointness. For an independent set, every subset of its moves can be superimposed: each gate sees either its original inputs or those of one move, and equality constraints remain satisfied. Successive additions are short accepted moves outside $P$. The resulting distinct inputs all lie in $A_*$. An independent set of size at least $k^2/(k+2S)$ exists by retaining vertices first among their neighbors in a random order and applying Cauchy–Schwarz. Hence $k\le b+\sqrt{6Nb}$ and

$$
D_w\ge D+L-K,\qquad K=2N/(R+1)+2p+2b+2\sqrt{6Nb}.
$$

## 4. Two couplings and approximate literals

Put $\tau=W-N+2K$, $g_v=(-1)^{f_v}$ for a signal function and $Z_i(X)=(-1)^{X_i}$. The pair inequality says

$$
\sum_v w_v g_v(X)g_v(Y)\le\sum_i Z_i(X)Z_i(Y)+\tau-2L.
$$

For independent draws the left expectation is nonnegative, so $\mathbb E L\le\tau/2$ and $\tau\ge0$. For the second coupling each $Z_i$ has correlation $-1/2$ with itself across the pair, and for every sign function $g$ we require

$$
\mathbb E[g(X)g(Y)]\ge-1/2+\gamma\eta,\qquad
\eta=1-\sum_i c_i^2,\qquad c_i=\mathbb E[g(X)Z_i(X)]
$$

with constant $\gamma>0$. Hence $\gamma\sum_v w_v\eta_v\le\tau+(W-N)/2\le3\tau/2$.

Here are details of the approximation step. Write $l=\sum c_iZ_i$, $d=\sum c_i^2\le1$, $Q=l^2-d$, $M=\mathbb E Q^2$. Six-wise independence suffices. In $lQ$ the degree-one coefficients are $2c_i(d-c_i^2)$, with sum of squares at most $2dM$. The degree-three coefficients have sum of squares at most $3dM$ by Cauchy–Schwarz on their three summands. Thus $\mathbb E l^2Q^2\le5M$. Since $M=\mathbb E[(l-g)(l+g)Q]$ and $\mathbb E(l-g)^2=\eta$, we get $M\le12\eta$. Also $M=2(d^2-\sum c_i^4)\ge2d(d-\max c_i^2)$. For $d\ge1/2$ this gives $1-\max|c_i|\le13\eta$, and the bound is trivial for $d<1/2$.

Choose a nearest signed literal for every gate having at least two consumers. It disagrees with probability at most $13\eta_v/2$. Let $U_X$ sum the weights of erroneous choices at $X$. Then $U=\mathbb E U_X\le39\tau/(4\gamma)$.

## 5. Constructing an affine system through a random positive input

Cut at every branching gate, keeping the gate in just one tree. Each consumer gets a separate leaf with its chosen literal. The tree producing the gate gets the same literal as its target. The final output has target one. Working upwards, cut off a subtree from its parent whenever it has accumulated at least $B$ gates since previous cuts. There are $H\le S/B$ extra cuts, at most $2B-1$ gates and at most $2B$ leaves per part.

Mark leaves from extra cuts. Elsewhere propagate formal affine expressions until the first nonaffine gate, mark it and propagate no expression above a mark. There are $J$ such ANDs with independent linear parts. For independent draws their formal argument pair is uniform at each draw. The probability of just one changed argument and unchanged output is $1/4$ (four ordered pairs out of sixteen). The subtrees below these ANDs are disjoint by occurrence. An erroneous literal at either draw spoils in expectation at most $4U$ tests in total since fan-out $d_v\le2w_v$ for branching gates. Therefore

$$
J/4\le\mathbb E L+4U,\qquad J\le2\tau+16U.
$$

**Repairs at $X$.** Fix both ends of extra cuts to their values at $X$. Replace every erroneous branching literal at both ends by its actual value at $X$. Mark each repaired input occurrence and remove old AND marks above it. Every removed mark has a replacement beneath it. The remaining marks are disjoint and number at most $M_X=H+J+2U_X$. Unmarked subtrees retain their original formal affine expressions.

In unmarked trees equate the root and its target. There are at most $H+1+6U+3U_X$ nonidentity comparisons. Indeed, set aside the extra-cut targets and final output. Before repairs, every nonidentity comparison of an affine expression with a literal fails with probability at least $1/2$ by independence on $2B+1$ coordinates. It can fail only in a tree touched by an erroneous choice. Including root targets, at most $3U_X$ trees are touched. Thus there are at most $6U$ original nonidentities plus at most $3U_X$ affected trees at the current input.

**Marked trees.** Fix the target and the two arguments of every surviving marked AND to their values at $X$. Follow the union of paths from marks to the root. At a junction it suffices to preserve both active children. Between junctions are at most two single-active-child chains per mark. Process a chain from its top down. Fix side arguments of ANDs, including input signs, through the first blocking zero or the chain end. Impose one equation on the sum of XOR side expressions above the stop, or over the whole chain if there is no stop. At a zero the lower signal has no effect above it. Otherwise the fixed lower signal and the XOR sum determine the upper one. Induction up these trees and then across cuts proves that every solution is accepted.

**Why an input-dependent chain can be charged.** For each physical AND record, before drawing $X$, the side arguments at its strict AND ancestors, starting immediately above it and moving up to the end of its part or the first ancestor having an original mark in a side branch. Stop before that ancestor. The direction at each ancestor is determined by the path from the given gate. The listed expressions are fixed and affine. A charge beyond the first four independent AND equations on a chain requires that the previously processed part above this gate have rank at least four and that every AND side argument there be one. Read upwards, that part is an initial segment of the fixed list. An original mark in a side branch cannot disappear without a new mark below it. Repairs can only shorten the segment. The first four independent entries of the fixed list must therefore all equal one, an event of unconditional probability $1/16$ by the leaf bound. If the list lacks four independent entries the charge is impossible. This uses no conditioning on the realized chain.

Compute rank separately within each chain before taking the union. Each physical AND pays at most once. Per mark allow two argument rows, one target and two chains of five rows each (four AND rows and one XOR sum). With $q_X$ the rank of the resulting consistent system,

$$
\mathbb E q_X\le H+1+9U+13(H+J+2U)+a/16.
$$

## 6. Bounding the number of ANDs without charging any XOR twice

Select a basis of original rows of this affine system, retaining their right sides. Consistency at $X$ ensures the same solutions. Put $q=q_X$ and let $I$ be the sum of the weights of their linear parts. Delete columns in $P$. In the remaining kernel, the span of vectors of weight at most $R$ has dimension at most $b$, since its translate through $X$ is reachable by consecutive short accepted moves. Delete an information set of this span (at most $b$ coordinates on which restriction is injective). No zero or duplicate column remains: either would yield a kernel word of weight one or two vanishing on that information set. There are at most $q$ columns of weight one. Consequently

$$
2(N-p-b)-q\le I\le S-a+2q.
$$

For the upper bound, an affine subtree with $j$ XOR gates has linear weight at most $j+1$. An AND preserving affinity has a constant argument or equal nonzero linear parts. Comparing with a target adds at most one bit. For a sum of $k$ XOR side forms the extra units of weight are paid for by the $k$ chain XORs themselves. The argument subtrees at marks, side subtrees and entire unmarked trees are disjoint in physical operations. A fixed literal target costs at most one. These observations give $\sum_i(\mathrm{wt}(w_i)-2)_+\le S-a$ over the retained rows $w_i$, proving the upper bound.

Writing $\Delta=S-2N$, we have $a\le\Delta+2(p+b)+3\mathbb E q_X$. Substitution from §5 gives

$$
\frac{13}{16}a\le\Delta+2(p+b)+3+42H+78\tau+729U.
$$

Since $H,K,p,b,1=o(T)$ and $\tau=\Delta+1+2K$, it follows that $a\le C_\lambda\max(\Delta,0)+o(T)$.

## 7. An independent XOR lemma and the final combination

Consider $k$ linear outputs computed from $N$ inputs using $s_X$ XORs. Suppose their joint kernel has no nonzero word of weight at most $r\ge2$. With $j=\lfloor r/2\rfloor$ and $F=2+N^{1/j}$ the following finite inequality suffices:

$$
s_X+\tfrac94 k\ge 2N+\frac N{5+4F}-\frac{2N}{r+1}.
$$

Remove unused gates, zero ports, copies and duplicate forms, redirecting all consumers. The final inequality only weakens on restoring the original counts. Every input is used. Write $D_0=s_X-2N$ and let $J_X$ be the sum of fan-out minus one over **gate outputs only**, counting output ports.

For a mask of weight $D$ let $t$ ports change, $D_w$ be the total changed fan-out excess including inputs, and $e$ XORs cancel two changes. Counting wires yields $D_w=2e-D+t$. Attach one variable to each active input. An active XOR copies an active variable, a cancelling XOR requires equality and an active port requires zero. This leaves at least $D-e-t$ free groups, each giving a disjoint nonzero kernel word of weight at least $r+1$. Therefore $D_w\ge D-t-2D/(r+1)$.

Choose mask bits independently with probability $3/4$. A form of weight $i$ is active with probability $(1-(-1/2)^i)/2$, at most $9/16$ for $i\ge2$. The total excess is $s_X-N+k$. It follows that

$$
\tfrac34N-\tfrac34k-\frac{3N}{2(r+1)}
\le\mathbb E D_w\le\tfrac34(s_X-N+k)-\tfrac3{16}J_X,
$$

so $J_X\le4D_0+8k+8N/(r+1)$.

Merge XORs into trees along edges leaving gates with exactly one consumer. For each tree record the parity row of direct raw inputs, ignoring the leaves from earlier trees. Add a unit row for each direct raw output. There are $u\le J_X+k$ rows, since roots either branch or lead to ports. By induction over trees their joint kernel lies in the original kernel. Columns are nonzero and distinct. The number of wires from raw inputs is $s_X+k-J_X$. At most $u$ inputs have degree one and at most $D_0+k-J_X+u$ have degree at least three by excess over degree two. Inputs of degree two thus give at least $m\ge N-D_0-3k-J_X$ edges of a simple graph on the rows. A loop or parallel edge would violate column distinctness or nonvanishing. Every cycle gives a kernel word, so the girth exceeds $r$.

We have $m\le Fu$. For $u>N$ use $m\le N$. Otherwise if $d=\lfloor m/u\rfloor\ge3$, repeatedly removing vertices of degree below $d$ cannot delete all edges. From any surviving vertex, nonbacktracking paths out to depth $j$ form a tree, giving $(d-1)^j\le u$. Smaller $d$ are immediate. Now

$$
N\le D_0+(3+F)k+(1+F)J_X.
$$

Insert the bound for $J_X$ and divide by $5+4F$. The coefficient of $k$ is $(11+9F)/(5+4F)\le9/4$ and the radius term is at most $2N/(r+1)$. This proves the lemma.

**Use the same realization.** Set AND outputs to zero and discard affine constants to obtain a linear circuit. Expose both arguments of every AND and the final answer as ports. A shift in the kernel preserves the first AND's arguments. Inductively all earlier ANDs are unchanged, so their contributions cancel in the difference at the next AND. Thus the shift preserves the original answer on every input. By §2 the joint kernel has the required distance. Since $s_X\le S-a$ and $k\le2a+1$,

$$
\Delta+\tfrac72a+\tfrac94\ge\frac N{5+4F}-\frac{2N}{r+1}=(1/4+o(1))T.
$$

Here $N^{1/j}=n^{2/\lambda}(1+o(1))$ and $\lambda>2$. Combining with §6 forces $\Delta=\Omega_\lambda(T)$. This completes the argument subject to the test distributions below.

## 8. Binary codes whose coordinatewise squares have distance

For each fixed $\eta>0$ we need a systematic binary linear code $E$ on $m$ bits with length $L=O_\eta(m)$, encoding cost $O_\eta(m^{1+\eta})$ and positive relative distance $\Delta_*$ for the linear span of all coordinatewise products of two codewords.

Use [Randriambololona, Proposition 15, Theorem 17 and the subsequent remark](https://arxiv.org/pdf/1204.3057#page=14) with base field size two and auxiliary parameter four. The tower over $\mathbb F_{2^9}$ in [Bassa, Beelen, Garcia and Stichtenoth, Theorem 1.2](https://arxiv.org/pdf/1202.5922#page=4) with parameters 4 and 5 has limiting points-to-genus ratio at least $2/(1/15+1/31)=465/23>17$. Choose the divisor degree divided by the number of evaluation points strictly between $23/465$ and $1/17$. The rate and square distance bounds are then positive constants.

Lengths are $45(P_i-1)$ with $P_i$ rational places. The fixed recursive equation bounds each extension degree by a constant $d_0$, so $P_{i+1}\le d_0P_i$ by restriction of places. Taking the first sufficiently long code and a subcode of the desired dimension gives linear length for any sufficiently large dimension. The square of a subcode is contained in the original square. Choose systematic coordinates.

To bound encoding cost, fix an integer $h\ge1/\eta$ and fill an array of $h$ axes of length $\lceil m^{1/h}\rceil$, padding by zeros. Encode successively on each axis using the linear-length codes. Dense linear transforms cost $O_h(m^{1+1/h})$ in total. The square lies in the tensor product of the constituent squares by bilinearity. Relative distances multiply: a nonzero slice gives at least the corresponding minimum number of nonzero transverse lines, each with its own minimum distance. Iterate over axes. The number of axes is fixed.

## 9. The test space and its spectrum

Over $\mathbb F_{2^n}$ compute address powers 1 through $2B$. For any fixed $\xi>0$ this costs $O_\xi(B n^{1+\xi})$ binary gates. To justify the arithmetic bound, split binary polynomials into $k$ blocks and interpolate at $2k-1$ points of a fixed extension field. Recursing over that same field costs $2k-1$ multiplications at block length plus linear work for fixed $k$. Choose $\log_k(2k-1)<1+\xi$. For modular reduction obtain the quotient by reversing the high coefficients, multiplying by the precomputed truncated inverse of the reversed monic modulus and truncating. Multiply the quotient by the modulus to recover the remainder. Binary field operations in the fixed auxiliary extension have constant cost.

Represent this auxiliary circuit by XOR, AND and constants. Make two lists of AND arguments, one per port, and append pairs of each raw address bit with zero. Encode the lists separately by §8. Let $A_j,B_j$ be the resulting paired signals as Boolean functions of the address, and define over $\mathbb F_2$

$$
U_j=\langle1,A_j,B_j\rangle,\qquad
V=\sum_j\langle1,A_j,B_j,A_jB_j\rangle.
$$

Systematic positions recover raw address bits and all original AND products. Thus all power bits belong to $V$. A uniform $X\in V$ is uniform and independent on any $2B+1$ distinct addresses: interpolation of field values there by degree at most $2B$, followed by a nonzero binary linear functional, realizes all binary patterns from the linear span of the power bits and the constant.

Choose $j$ uniformly, $u,v$ independently uniform in $U_j$, independently of $X$, and put $Y=X+1+uv$ with pointwise multiplication. Both marginals are uniform on $V$. For any linear functional $l$ on $V$ the character $(-1)^{l(X)}$ has eigenvalue

$$
(-1)^{l(1)} L^{-1}\sum_j 2^{-r_j},\qquad
r_j=\mathrm{rank}((u,v)\mapsto l(uv)\text{ on }U_j).
$$

Indeed averaging over $v$ leaves precisely the radical in $u$. If $l(1)=0$ the eigenvalue is nonnegative. Otherwise $r_j\ge1$. The vector with entries $e_j=l(A_jB_j)+l(A_j)l(B_j)$ lies in the code square: extend $l$ to a sum of evaluations, then the first term is a sum of codeword products and the second a product of two codewords. If $e=0$, the systematic coordinates enforce multiplication at every original AND. By induction through the auxiliary circuit, linearity of encoding and the same multiplication identities on all encoded pairs, $l$ on the generators of $V$ is evaluation at the address given by its values on the raw bits.

Every evaluation character has $r_j=1$ everywhere. For other characters with $l(1)=1$, a fraction at least $\Delta_*$ of the indices have $e_j=1$. The minor using the constant and the two arguments then has rank two. Their eigenvalues are at least $-1/2+\Delta_*/4$. Expanding a sign function in the orthonormal character basis proves §4 with $\gamma=\Delta_*/4$. Translating to a coset $f+V$ only changes the signs of coordinate characters.

Choose $\xi,\eta>0$ so that $(1+\alpha+\xi)(1+\eta)<2$. Both the dimension and the cost of evaluating any member of $V$ are $O(n^{2-\kappa})$ for some $\kappa>0$, including the final products and linear sums. At the smaller threshold this is $o(s)$, so take $\mu$ uniform on $V\subseteq A$. The description count in [the width paper, §1](../mcsp-width/README.md) gives $b\le s\log s+O(s)\le(2+o(1))n^2/\ell$. This completes the first regime.

## 10. Extra counting argument for the larger threshold

At $s=\lfloor n^2/\ell\rfloor$ we seek many distinct tables supported on a single patch. Put $h=\log s$, $D=2^{\lceil2\log h\rceil}$, $d=\log D$, $s_0=\lfloor s-s/h^2\rfloor$. Let $m$ be the largest even integer at most $(s_0-n)/(3D+5)$. In this section $D$ is a width multiplier. Construct layers of widths

$$
w_j=m2^{\min(j,2d-j)},\qquad 0\le j\le2d.
$$

Layer zero consists of ANDs on distinct unordered pairs from $u=\lfloor n/4\rfloor$ variables. Alternate OR and AND thereafter. Supply each rising layer's argument slots by concatenating four permutations of the preceding layer, and each falling layer's slots by one permutation. Pair consecutive slots. The widths are even, so each pair stays inside a permutation. There are $G=(3D-2)m$ gates before selecting one of the $m$ outputs. A binary selector with zero padding costs less than $6m$ gates, and checking the remaining unused address bits for zero and gating the result costs at most $n$. Thus total size is at most $s_0$. The fixed patch $P$ has size at most $2^{u+\lceil\log m\rceil}\le\sqrt N$.

**Recoverability.** Choose the permutations independently uniformly and sample the bottom pairs without replacement. A good output has $2D^2$ different variable labels in its unfolded tree, and each gate above layer zero in that tree has a parent pair unique in its layer. The expected bad fraction is

$$
O(D^4/m+D^4/u+dD^2/m)=o(h^{-5}).
$$

Indeed, exposing from the top, conditional on higher layers until the first collision, distinct places in a permutation have distinct images. A cross-permutation collision costs at most $1/m$ per pair of exposed slots, with $O(D^2)$ slots in a tree. Two distinct bottom pairs intersect with probability $O(1/u)$. On a rising layer duplicates have expected count $O(1)$ since each cross-permutation comparison has probability $1/\binom{w_{j-1}}2$. A duplicate gate can affect at most $4^d=D^2$ outputs. Falling layers have no duplicates. By averaging and Markov's inequality fix the bottom pairs so at least half the permutation tuples have at most $m/h^5$ bad outputs.

Provide the set of bad indices as side information. The table determines each good output function by selector restriction. On its essential variables, join two variables if they occur together in a minimal true assignment, identified with its set of ones. At AND the graph is a complete join of the child graphs, and at OR their disjoint union, by disjoint supports and monotonicity. In an alternating tree the connected components of the graph or of its complement recover the two children recursively. Distinct bottom pairs and the uniqueness at good gates identify equal subtrees across good outputs exactly with shared gates. Every gate has a descendant among the outputs, so at most $2D^2m/h^5=o(s/h)$ gates are missing from this reconstruction.

**Counting permutations.** For one table, recording the bad set costs at most $m=o(s)$ bits. Restoring missing gates by their slots and incident parent references costs $o(s)$ bits at $O(h)$ per missing gate. Label the recovered gates within each layer at cost at most $\sum_j w_j\log w_j+o(s)$ bits (use joint enumerative indices). Order the two arguments at each gate using at most $G$ bits. The resulting ordered layered description specifies the original permutations by cutting each layer's argument list at the known boundaries. Thus this bounds the log multiplicity of a table.

The log number of tuples is $\sum_{j=1}^{2d} (2w_j/w_{j-1})\log(w_{j-1}!)$. Applying $\log(w!)\ge w\log w-2w$ and subtracting the multiplicity and one bit for the good fraction gives

$$
\log|\mathcal F|\ge\sum_jw_j\log w_j-2m(D-1)-5G-o(s).
$$

Here $2w_j\log w_{j-1}=2w_j(\log w_j\mp1)$ on rising and falling layers respectively, and $m\log m=o(s)$. Also $s-G=O(s/h^2+n+D)$ and

$$
\sum_j w_j\log w_j=G\log(mD)-2mD\sum_{i=1}^d i2^{-i}
=sh-(\log 3+4/3+o(1))s.
$$

Since $\log 3+4/3+2/3+5<9$, this gives $\log|\mathcal F|\ge sh-9s$ for sufficiently large $n$. Conversely a depth-first description of a circuit uses four bits per gate type, two discovery flags per gate and at most $s+1$ pointers into $n+s+2$ choices. Encode the pointer tuple jointly to avoid a per-pointer rounding cost. Thus $\log|A|\le sh+(6+o(1))s$.

For $f\in\mathcal F$ put $A_f=\{x\in A:x|_P\in f|_P+V|_P\}$. Each $x$ lies in at most $2^{\dim V}$ such sets since $f$ vanishes off $P$. Some $f$ satisfies

$$
\log|A_f|\le\log|A|+\dim V-\log|\mathcal F|\le16s.
$$

The slack $s-s_0$ dominates $O(n^{2-\kappa})+1$, so $f+V\subseteq A_f$. Use $A_*=A_f$ and $\mu$ uniform on $f+V$. This supplies exactly the patch and coupling needed in §2.

## 11. Optional extension for small total oracle arity

This extension can be reviewed independently. Allow arbitrary single-output oracle gates in the same acyclic circuit, with later queries depending on earlier answers. Let $z$ count queries of positive arity and $k_0=o(T)$ be their total arity. Remove constant queries. Only ordinary gates count toward $S$.

Now $W=S-N+1+k_0-z$. If $e_0$ answers and $t$ query arguments change, add the changed answers as variables and tie all $t+e_0$ normalized changed query signals to a common value using at most $t+e_0$ equalities. The complete transcript agrees with one endpoint. Acyclicity makes the answer variables unique given the inputs, so nonempty solution changes remain nonempty on projection. The packing argument gives $2(D+e_0)-2(e+t+e_0)-m\le K$. Since $D_w=m+2e-D-e_0+L+t$, use $D_w\ge D+L-K-2k_0$ and $\tau=W-N+2K+4k_0$.

Make each query argument a target fixed at $X$, even for a direct wire. A single-use oracle output becomes a fixed marked leaf. For a shared oracle output use the literal procedure and pin its correct literal at $X$ by one extra equation when it is not repaired to a constant. This adds at most $k_0$ targets, $z$ marks and $z$ extra rows. Induction keeps all queries and answers fixed throughout the affine system. For §7 set oracle outputs to zero as well and expose the $k_0$ query arguments as extra ports. The additional terms are $o(T)$. This reasoning makes no claim for an unrestricted-width free oracle.

## Reproduction and review priorities

Run `python verify.py randomized-mcsp` at the repository root. The XOR script checks small networks and masks. The second script tests pair identities, disjoint changes, affine fibers, chain charges and oracle transcripts on small examples. A separate spectral script evaluates all characters for a toy code using rational arithmetic. These tests do not verify the asymptotic code construction, circuit counts or either union bound by enumeration.

Please try to falsify the following steps independently before relying on the result.

1. The disjoint-move induction and the superposition argument in §3.
2. The choice of unconditional affine tests on input-dependent chains in §5 and the accounting of physical gates in §6.
3. The square-code length and spectrum arguments in §§8–9.
4. The recovery of the permutation tuple from partial trees in §10. A failure here affects the larger threshold separately.

The two-sided error guarantee, total oracle arity and nonuniformity assumptions are part of the statement.
