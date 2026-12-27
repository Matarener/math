# Exact space for sparse streaming membership with one bit probe per block

**Research draft · Matarener · 27 December 2026**

[Overview](../README.md) · [Tests](tests/) · [Verification log](../results/verification.txt) · [CC BY 4.0](../LICENSE-CC-BY-4.0.txt)

## Question and answer

A word has $N=2^n$ bits. Can a reader with very little memory recognize an arbitrary sparse language by consulting a single fixed bit array once per block of $n$ input bits? We propose a matching upper and lower bound on the number of **addressable cells**. The key upper-bound problem is to realize the savings from coding several probes together while meeting every streaming deadline.

Write $Q=\lceil N/n\rceil$, $S=2^u$, with integer $u=n\log_2 n+O(n)$. Write $[a]=\{0,\ldots,a-1\}$. All logarithms are binary unless specified otherwise.

**Model.** For each $L\subseteq\{0,1\}^N$, $|L|\le S$, preprocessing chooses an array of $A$ bits and ordinary nonuniform Boolean circuits of size polynomial in $n$ per input position. Their description length is at most $H=N\,\mathrm{poly}(n)$, with one polynomial bound for the family. They may depend on $L$ and the position. Preprocessing time is unrestricted. The program reads left to right, with $u+O(n)$ bits between steps. At each block end, including the possibly short last block, it can read at most one cell, addressed using the current input and its state. It may use earlier answers. There are no queries after the stream. The decision must be exact on every word. Unused and zero cells within the allocated interval count.

**Proposed theorem.** In the worst case over these languages, the optimal asymptotic cost is

$$
A_{\rm opt}=(1/e+o(1))QSN.
$$

Precisely, every admissible family has normalized worst-case liminf at least $1/e$, and one family has limsup at most $1/e$. This order of quantifiers rules out choosing a different polynomial bound at each length. The lower bound says nothing about the cost of any particular language, including MCSP.

## 1. Lower bound

Fix the ordinary program. The acceptance predicate on each fixed word $x$ is a decision tree of depth at most $Q$ in the array bits. Summing the products of literals along accepting paths gives a multilinear polynomial $p_x$ of degree at most $Q$ on the Boolean cube. Repeated reads cause no problem since powers reduce to degree one.

For each size-$S$ language $T$ realized with this program, choose a witnessing array. On these arrays the products $\prod_{x\in T}p_x$ evaluate to the identity matrix, since distinct equal-size sets do not contain one another. Thus they are linearly independent. Counting monomials and then padded program descriptions gives

$$
\binom{2^N}{S}\le 2^H\sum_{j=0}^{\min(A,SQ)}\binom Aj.
$$

This is the polynomial method of [Radhakrishnan, Sen and Venkatesh, Theorem 5](https://arxiv.org/pdf/quant-ph/0007021#page=14), with the program count included. If $A<SQ$, then $S(N-u)\le H+A$, impossible for large $n$. Otherwise the sum is at most $(eA/(SQ))^{SQ}$ by the binomial theorem with weight $SQ/A$. Hence

$$
\frac A{QSN}\ge e^{-1}2^{-(nQ-N+u)/Q-H/(SQ)}=1/e-o(1).
$$

## 2. One prescribed continuation

Set $\ell=2\lceil\log n\rceil$, $t=\lfloor n/\ell\rfloor$, $B=2^\ell$, $R=2^{n-\ell}$, $H_0=\lceil B(t!)^{1/t}\rceil$, and $G=(H_0+t)R$. A group of $t$ blocks supplies a header of $t\ell$ bits followed by $t$ digits $d_i\in[R]$. Inject the header into a nonnegative vector $(h_1,\ldots,h_t)$ of sum at most $H_0$. There is room because

$$
\binom{H_0+t}t\ge H_0^t/t!\ge B^t.
$$

For example, unrank the header in colex order among the $t$-subsets of $[H_0+t]$, then use gaps between consecutive elements, starting at $-1$ and subtracting one per gap. Compute strictly increasing one-based positions

$$
p_0=0,\qquad p_i=p_{i-1}+Rh_i+d_i+1\le G.
$$

Store ones at exactly these positions for the prescribed group. Accept the input group if all its own probes return one. Containment between two size-$t$ sets forces equality. Sorted differences recover the gaps and digits by quotient and remainder. By contrast, superimposing two allowed groups could accept a third group.

For example, with the toy parameters $n=3,\ell=1,t=3$ we have $G=28$. Header 000 and digits 01, 10, 11 give positions 2, 5, 9. The advantage in space is asymptotic. Stirling's formula yields

$$
G/(tN)=(t!)^{1/t}/t+O(1/B)=1/e+O(\log^2 n/n).
$$

Probe $i$ needs $t\ell+i(n-\ell)\le in+n$ bits from the start. One block of advance reading suffices. Only the header, the current position and a bounded number of pending blocks persist. Since $H_0=O(n^3)$, combinatorial unranking by binomial comparisons has polynomial circuit size. Recompute each needed gap from the header.

## 3. Schedule and branching budget

Reject the empty language directly. For other languages put $D=32$, $K=2^{\lfloor2n/3\rfloor}$ and take the largest multiple $P$ of $D$ at most $Q-D-128$. For sufficiently large $n$, $K$ is divisible by $D$. Read $D$ full blocks before starting the main schedule. Process logical blocks 1 through $P$ at physical slots $D+1$ through $D+P$, in epochs of $K$ followed by at most one shorter epoch. The last $F=Q-P-D$ slots satisfy $128\le F\le159$. At each epoch boundary the queue contains $D$ full blocks.

A live prefix extends to a word in $L$. Maintain distinct codes of $m=u+4$ bits for the live prefixes at each boundary. Initially there is one code. A live prefix has $d$ distinct continuations to the next boundary, possibly with many later completions. Full epochs use an ordinary branch for $d=1$ and a branching routine for $d\ge2$.

Let $s_i$ count live prefixes at boundary $i$ and $T_i$ count the children of branching prefixes in full epoch $i$. Then

$$
T_i=\sum_{d\ge2}d\le2(s_{i+1}-s_i).
$$

Use the branching routine for every prefix in the short epoch, adding at most $S$ children. Consequently $\sum_i T_i\le3S$. This telescoping estimate makes the more expensive routine affordable.

## 4. Ordinary epochs and dense numbering

A table bit indexed by the current code selects the branch. For ordinary prefixes, use a permutation on $16S$ codes that sends all ordinary codes to distinct numbers in $[S]$. The permutation is stored as switch settings of a [Beneš network](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-spring-2015/mit6_042js15_textbook.pdf#page=392) with $2m-1$ layers. A layer flips one prescribed bit conditionally on a single probe. To see routability, pair input and output ports. The routes form a bipartite multigraph of degree two on the pairs. Alternate colors on each even cycle, including double edges. The first layer chooses a color and the last puts each route in the correct output port. Recursing in parallel on the two colors gives the claimed depth, starting with a single switch.

Use $2m$ triples of slots at the start of each ordinary epoch. Slot one of each triple selects the branch in the first triple and runs one permutation layer thereafter. Slots two and three check the two nearly equal halves of the corresponding $3n$ input bits by direct lookup indexed by the current code and the half. All three blocks are already buffered. Each intermediate permutation is injective, so the code identifies the required string. A mismatch rejects permanently. No previous copy of the long code is needed.

After $6m$ slots, use the group construction on the remaining full groups with exactly $S$ rows per group. Directly check fewer than $t$ residual blocks at $SN$ cells per block. The output code lies in $[S]$. The triples cost $O(mSN^{3/2})$ per full epoch. Dense numbering avoids paying for $16S$ rows in the leading term.

## 5. Branching epochs and false candidates

Write $T=T_i$. Skip the routine if $T=0$. In each window of 32 slots the corresponding 32 logical blocks are available at its start. Slot 1 makes the common branch selection if necessary and otherwise idles. Slots 2–29 filter 28 nearly equal chunks of at most $\lceil8n/7\rceil$ bits each. Slots 30 and 31 retrieve a new short code. Slot 32 checks validity. Store the old code and the entire processed part of this window until recoding. The next 32 blocks arrive during the window.

At any internal cut at most $T$ prefixes are live, by extending to distinct children. Before a chunk of $b$ bits there are at most $2T$ candidate prefixes, including false ones. Hash their at most $2T2^b$ extensions pairwise independently into the next power of two at least $4T2^b$. Mark cells of live extensions. The expected number of dead extensions still passing is at most $T/2$. Choose a hash retaining all live keys and at most $2T$ total candidates. Make these choices successively, using all possible survivors from the preceding filter.

Let $Y$ be the final candidate set and $a=\lceil\log(2T)\rceil$. Give each key an edge between two sides of size $2^{a+1}$ by two independent $k$-wise independent functions, $k=a+4$. Counting ordered distinct keys and the starting side, a cycle of length $j\le k$ needs $j$ equalities, a simple path of length $k$ needs $k-1$. The union bounds are

$$
2\sum_{j\ge2,\ j\ {\rm even}}2^{-j}=2/3,\qquad
2\cdot2^a 2^{-(k-1)}=1/4.
$$

Parallel edges count as a cycle. A longer cycle contains such a path, so a forest exists. Root each tree and assign each edge its child endpoint. Label vertices with bits whose endpoint XOR gives the side of the child. This is possible by propagation from the root. Two probes recover the side and hence an injective code on **all** survivors. One final lookup by code tests liveness exactly. This last step prevents splicing a dead candidate into a later window.

The endpoint needs $a+2\le u+3$ bits. Offset the branching code by $8S$ at epoch exit to separate it from ordinary codes. This establishes the boundary invariant inductively. The total branching cost is $O(SK N^{8/7})$.

All limited-independence functions used here and below can be obtained by evaluating random polynomials of degree below the independence parameter over binary extension fields large enough for the keys and outputs. Interpolation gives independence, and truncating to the required bits preserves it. The field representations, coefficients and interval offsets are polynomial-size constants at each position. Their selection is nonuniform.

## 6. Removing the delay

There are $F$ physical slots left and $Dn$ buffered bits. In each of the first $F-2$ slots consume $n+\min(\lceil n/2\rceil,\text{remaining debt})$ bits after reading the block, decreasing the debt by the extra amount. It vanishes within $2D$ slots. Use the preceding filter with $T=S$ at each cut and keep the old boundary code and the complete tail fragment. This uses $u+O(n)$ bits because $F$ is bounded. At most $2S$ candidates remain before the penultimate full block. This phase costs $O(SN^{3/2})$ cells.

A direct lookup on these candidates and the last two blocks could cost $2SN^2$. To preserve the leading constant we need $o(SN^2/n)$.

## 7. The final two probes

Let $U$ consist of candidate keys extended by the penultimate block, $|U|\le H'=2SN$. At most $S$ are live. Choose a hash $q:U\to[4SN]$ of load at most $d=u+n+4$. Under $d$-wise independence the probability of even reaching load $d$ is at most

$$
4SN\binom{|U|}d(4SN)^{-d}\le4SN\,2^{-d}/d!<1.
$$

Set $R_*=2^{u+n-\lceil2\log n\rceil}$. Each key $x$ gets two candidates $(b,f(x,b))$, $b=0,1$, where $f$ ranges over $[R_*]$. The penultimate probe at $q(x)$ chooses the bit $b$. The last probe uses the chosen candidate and the final block, padded injectively for its known length.

Form a bipartite multigraph with occupied $q$-cells on the left and only those right candidates touched by at least one live key. Keep a distinct edge for every incident pair $(x,b)$ hitting a retained candidate, including dead keys. If this graph is a forest, root each nonempty component on the left. Each left root chooses an arbitrary bit. Every other left cell chooses the side opposite to that of its parent. Each retained candidate can now be chosen only by its parent, via a single edge. Dropped candidates are touched only by dead keys. Thus live keys are separated from each other and from the dead. Fill the last array with exactly the allowed final blocks for each selected live code, and zeros elsewhere.

**Forest estimate.** Fix $q$ and use a $3n$-wise independent function on distinct pairs $(x,b)$. Count cycles with $l$ right vertices and $g=l$ left vertices or simple left-to-left paths with $l$ right vertices and $g=l+1$ left vertices, $1\le l\le n$. Include the parallel-edge case. If $p$ of the left positions have a live preimage, the number of ordered descriptions with $2l$ distinct incidences is at most

$$
\binom gp S^p(H')^{g-p}(2d)^{2l}.
$$

Each right position requires a same-side collision. At least $j=\max(0,l-2p)$ right positions are incident only to left cells without live preimages along the walk. For the first $j$ of these, retention requires additional live witnesses on the respective sides. There are at most $S^j$ choices. Their pairs are distinct from the main incidences and from one another, since the right vertices are distinct and the corresponding left neighbors have no live preimage. The same live key on opposite sides is allowed. The resulting bound for a fixed main description is $R_*^{-l}(S/R_*)^j$, using $2l+j\le3n$ independent values.

Put $\rho=S/R_*$ and $\beta=16d^2(H'/R_*)\sqrt{\rho}$. Since $S/H'\le\rho<1$, $p+j\ge l/2$ and $2^g\le4^l$, summing over $p$ costs at most $(H')^{g-l}\beta^l$. Now $\log\beta=-n/2+O(\log n)$, so

$$
\sum_{l=1}^n\beta^l+H'\beta^n=o(1).
$$

A longer cycle would contain one of the length-$2n$ paths. The forest exists. The last lookup costs at most $2R_*N\le2SN^2/n^2$ cells.

## 8. Full accounting

Allocate disjoint intervals of one array. Each position knows the possible branches and their constant number of offsets. The input queue, current short-lived keys and header together use $O(n)$ bits beyond a single long code. Field operations, unranking and address arithmetic have polynomial size per step.

| Region | Cells, upper bound |
|---|---:|
| Single-continuation groups | $QSG/t$ |
| Permutations and triples | $O((Q/K)mSN^{3/2})$ |
| Ungrouped residual blocks | $O((Q/K)tSN)$ |
| Branching and short epoch | $O(SK N^{8/7})$ |
| Closing slots | $O(SN^{3/2}+SN^2/n^2)$ |

After division by $QSN$, the overhead beyond $G/(tN)$ is $O(mN^{-1/6}+t/K+nN^{-4/21}+nN^{-1/2}+1/n)$. This gives the proposed constant with upper error $O(\log^2 n/n)$.

**Rounding matters.** The logarithm of the required interval is $u+2n-\log n-\log e+o(1)$. Paying for the whole address cube rounds this logarithm up. With minimum rounding the normalized liminf and limsup become $1/e$ and $2/e$: for $n$ between consecutive powers of two the fractional parts of $\log n$ traverse the unit interval with vanishing mesh. Approach the rounding threshold from each side at fixed positive distances first, then let the distances go to zero.

## Reproduction and questions

Run `python verify.py streaming-membership` at the repository root. The tests use explicit maps and toy schedules, including short final blocks, instead of building enormous arrays. `sizes.py` checks integer budgets. Its ratio column is an upper-bound calculation, not a measured minimum. The sufficient numerical certificate for the forest estimate is checked only for the listed $n\ge256$.

The lower-bound technique and permutation network are standard. For related models see [Pagh, §3.3](https://www.rasmuspagh.net/papers/probe.pdf#page=6), [Garg and Radhakrishnan](https://arxiv.org/abs/1504.02035) and [Dietzfelbinger and Pagh](https://arxiv.org/abs/0803.3693). The proposed contribution is the matching streaming construction under the stated constraints. Independent checks of the tail witness count, the probe deadlines and the nonuniformity budget are particularly welcome. Can the finite-size correction be improved? What happens with a uniform preprocessing requirement?
