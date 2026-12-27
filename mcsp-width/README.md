# Read-once complexity of MCSP and Gap-MCSP

**Research draft · Matarener · 27 December 2026**

[Overview](../README.md) · [Tests](tests/) · [Verification log](../results/verification.txt) · [CC BY 4.0](../LICENSE-CC-BY-4.0.txt)

The two arguments below have different purposes. For exact recognition we count splices globally across rectangles with different partitions. For a promise problem, even a large rectangle may contain no mandatory negative input. We instead compare the information retained at many successive cuts.

## 1. Definitions and proposed bounds

Write $N=2^n$ and let $Y_s$ be the set of length-$N$ truth tables computed on $n$ inputs by at most $s$ binary gates. Allow all binary operations, constants, free inversions and unrestricted fan-out. Logs are binary. Exact MCSP at threshold $s$ means membership in $Y_s$. A Gap-MCSP program must accept $Y_s$ and reject the complement of $Y_t$, with $s<t$.

**Exact problem.** For a partition $A\sqcup B=[N]$ with both parts of size at least $N/4$, a rectangle is a product of sets of assignments to $A$ and $B$. Let $R(Y)$ be the least number of such rectangles whose union is $Y$. Each rectangle can choose its own partition. For fixed $c>0$, $0<\mu<1$ and $cn\le s\le 2^{\mu n}$ we propose

$$
s\log s-O_{c,\mu}(s\log\log s)\le\log R(Y_s)\le s\log s+O_c(s).
$$

The same estimates hold for log minimum size of syntactically read-once nondeterministic branching programs, their deterministic restriction and binary decomposable negation normal forms (DNNFs). At $s=n$ the lower error improves to $O(n)$.

**Gap problem.** For fixed $c\ge1$, $0<\beta<1/2$, put $t=\lfloor N^\beta\rfloor$, $s=\lfloor N^\beta/(cn)\rfloor$. The proposed lower bound on the maximum layer width $W$ is

$$
\log W\ge s\log s-O_{c,\beta}(s\log n)=(\beta/c-o(1))N^\beta.
$$

This covers deterministic adaptive read-once programs and nondeterministic programs with a fixed complete order. With free transition tables, $\log W\le s\log s+O(s)$ suffices. For nondeterminism with differing syntactic read-once orders we prove a weaker bound on log **size** in §9.

**Counting convention.** Traverse a circuit from its output in a fixed order, ignoring unused gates. Of the $2a$ argument slots for $a\ge1$ gates, $a-1$ discover new gates. The other $a+1$ reference earlier discoveries, variables or constants. Flags, types and rounding cost $O(a)$ bits. Including direct outputs and the choice of $a$ gives

$$
\log|Y_s|\le(s+1)\log(n+s+2)+O(s+\log(n+2)).
$$

For $s\ge cn$ this is $s\log s+O_c(s)$. Singletons, a prefix trie with a reject state, and an OR of full minterms give the three upper bounds. The size overhead of $O(N)$ per word adds only $O_c(s)$ to the logarithm. For Gap-MCSP accepting exactly $Y_s$ is permitted.

## 2. One bound for all rectangle partitions

Identify a word $x$ with its sign vector $((-1)^{x_i})_i$ and normalize inner products by $N$. Suppose $\mathcal C\subseteq Y$ has absolute pairwise correlations at most $1/16$ for distinct elements. Then

$$
R(Y)\ge\frac{|\mathcal C|^2}{60|Y|}.
$$

Indeed, if $m$ vectors have inner product at least $\tau>1/4$ with a unit vector, then $m^2\tau^2\le m+m(m-1)/16$. There are at most six at $\tau=15/32$. At most five can agree on any prescribed assignment to at least a quarter of the coordinates, by normalizing the partially specified sign vector and taking $\tau=1/2$.

Assign each member of $\mathcal C$ to one covering rectangle and write $m_j$ for the counts. For an ordered pair $x,y$ assigned to the same rectangle splice $x$ on its first part and $y$ on the second to obtain $z\in Y$. Coordinatewise,

$$
\langle z,x\rangle+\langle z,y\rangle=1+\langle x,y\rangle.
$$

One source has correlation at least $15/32$ with $z$. Choose its role in two ways and the source in at most six. **Its assignment recovers the rectangle and the partition**, even in an overlapping cover. The other source then has at most five choices. Consequently $\sum_j m_j^2\le60|Y|$. Cauchy–Schwarz proves the claim. The same proof bounds the number of witnesses in any $L$ such rectangles contained in $Y$ by $\sqrt{60L|Y|}$.

## 3. A packed table used in both proofs

Store $M=abq$ arbitrary bits at addresses specifying a row in $[a]$, group in $[b]$ and position in $[q]$, using the ceiling log of each range. Unused addresses are zero. An optional extra address bit must be zero for validity. With total address length $d$ the gate budget is

$$
a(b+20)+O((b+1)2^q+b+q+d).
$$

Build value indicators by extending binary prefixes, using fewer than $2^{h+1}$ ANDs for a field of $h$ bits. Build every subset of the $q$ valid position indicators by adding one term per subset. Conjoin every group indicator with every such pattern. Each row chooses one precomputed signal per group by its wiring, takes their OR and gates it by the row indicator. Finally OR the rows and test the optional padding bit. The 20 covers the row decoder and row combining cost. Each table is queried once per evaluation. The packing is related to [Li's fixed-order construction](https://rstation.ai/problems/computer_science/papers/2).

## 4. Exact MCSP via distinct sign functions on a walk

Take $u=\lfloor\log s\rfloor$, $b=u$, $q=\lfloor u-6\log u\rfloor$ and

$$
\eta=\min(1/16,(1/\mu-1)/16),\quad h=\lfloor\eta u\rfloor,\quad
a=\left\lfloor\frac{s(1-1/u)}{h(b+20)}\right\rfloor.
$$

Use $h$ tables and pad to even address length $d$. Then $M\le L=2^d\le16M$, $M=\Theta_\mu(s)$, $d=u+O_\mu(1)$ and $hM=s\log s-O_\mu(s\log\log s)$. Flooring $a$ loses less than $hbq$ bits. The table cost is at most $s(1-1/u)+O(s/u^4+u^2)$.

Start uniformly on pairs modulo $2^{d/2}$. With probability $1/2$ stay put and otherwise choose uniformly among

$$
(x\pm2y,y),\quad(x\pm(2y+1),y),\quad(x,y\pm2x),\quad(x,y\pm(2x+1)).
$$

This lazy Margulis–Gabber–Galil walk has symmetric transition operator $P$ of norm at most a constant $\lambda<1$ off the constants. See [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/LinialHooryWigderson_expander_survey.pdf#page=65). Laziness controls the negative eigenvalues. Four bits and $O(d)$ gates implement a step. The input provides $d+4(h-1)\le n$ bits for large $n$ since $4\eta<1/\mu-1$. Ignore unused inputs. Output the XOR of $T_i(V_i)$ over the $h$ visited vertices. Addressing and XOR cost $O_\mu(u^2)$, within the slack.

For a sign function $g$, let $D_g$ denote multiplication by $g$, $J$ projection onto constants, $\sigma^2=1-(\mathbb E g)^2$ and $\gamma=(1-\lambda^2)/32$. Then

$$
\|PD_gP\|_{2\to2}\le\exp(-\gamma\sigma^2).
$$

For a unit vector $w=a_0\mathbf1+v$, $v$ mean zero, the first step loses at least $(1-\lambda^2)\|v\|^2$ in squared norm. This suffices if $\|v\|\ge\sigma/4$. Otherwise $|a_0|\ge\sqrt{15}/4$ and $\|(I-J)D_gPw\|\ge |a_0|\sigma-\|Pv\|\ge\sigma/2$. Apply the loss on the last step. In either case the squared norm is at most $1-(1-\lambda^2)\sigma^2/16$.

For two table arrays take $g_i=(-1)^{T_i\oplus T_i'}$. Their correlation is

$$
\langle\mathbf1,D_{g_1}P D_{g_2}\cdots P D_{g_h}\mathbf1\rangle.
$$

Group disjoint triples $PD_{g_i}P$ at even internal positions, then separately at odd internal positions. If absolute correlation exceeds $1/16$, summing the two estimates gives $\sum_i(1-(\mathbb E g_i)^2)\le2+2\ln(16)/\gamma$. With $\Delta_i$ disagreements among the useful bits,

$$
1-(\mathbb E g_i)^2=4(\Delta_i/L)(1-\Delta_i/L)
\ge (2/L)\min(\Delta_i,M-\Delta_i).
$$

Up to independently complementing the useful parts of tables, the total Hamming distance is $O(M)$. The number of descriptions conflicting with a fixed description is at most

$$
2^h\sum_{j\le C M}\binom{hM}j=2^{O_\mu(s\log\log s)}
$$

by the binary ball bound for sufficiently large $h$, with $C$ constant. Greedily choose a description and remove all its conflicts, including itself. Equal outputs conflict. The resulting single family has log size at least $s\log s-O_\mu(s\log\log s)$ and works for every partition. Apply §§1–2.

## 5. Linear threshold and transfer to other models

For $s=n$ use $d=\lfloor(\log n)/10\rfloor$, $g=\lfloor n/d\rfloor$, $k=gd$. Partition the first $k$ variables into $g$ groups of size $d$, ordering the variables in each group. XOR the group outputs, each a nested alternating AND/OR chain starting with AND. This costs $k-1$ gates. The degree-$d$ monomials over the binary field recover the groups, since each chain has its full monomial and all chains vanish at zero. Set the other groups to zero to recover a chain. At length at least three only the first variable can force the chain to a constant by itself. Set it to its neutral value and recurse. Only the last two positions are interchangeable. Thus there are $k!/(2^g g!)$ functions with log count $n\log n-O(n)$.

For two functions let $J$ be the essential variables of their XOR. For each $i\in J$ let $W_i$ be the union of its two groups. Each has size at most $2d$ and each variable occurs in at most $2d$ unions. Greedily choose at least $|J|/(4d^2)$ disjoint unions. Fixing the unchosen variables makes the XOR affine in the selected variables, since no group contains two of them. Its coefficients are nonzero derivative functions on disjoint sets of unchosen variables, independently nonzero with probability at least $2^{-2d}$. Averaging over the selected variables bounds absolute correlation by

$$
(1-2^{-2d})^{|J|/(4d^2)}.
$$

For $|J|\ge\sqrt n$ this tends to zero. Otherwise specify $J$ and the ordered groups of the second function meeting it. Setting variables outside $J$ to zero recovers the difference from the first function, hence recovers the second. This costs $O(\sqrt n\,d\log n)=o(n)$ bits. Greedy deletion and §2 give $\log R(Y_n)\ge n\log n-O(n)$.

**Branching programs.** Use acyclic graphs with single-bit tests on edges and optional empty edges. Every graph path from the source to acceptance must test each bit at most once. Any accepting path leaves at most $\log|Y_s|=o(N)$ bits free, by the subcube it accepts. Select a vertex after exactly $N/2$ tests. Let $A_v$ contain all bits ever tested on any path to that vertex. No accepting continuation can test these bits, by concatenation. Thus $A_v$ and its complement each have size at least $N/4$, and acceptance through $v$ is a rectangle. For fixed complete order this uses only the middle layer.

**DNNFs.** Literals occur at leaves. At every AND, syntactic variable sets of the children are disjoint. A satisfying trace chooses one true child at OR and both at AND, unfolding shared gates. It mentions at least $N-\log|Y_s|$ distinct variables. Descend while syntactic support exceeds $3N/4$, following the selected OR edge or the larger AND child. The first support of size at most $3N/4$ either has size at least $N/4$ or was reached via OR. In the latter case pad it to $N/4$ from the parent support, fixed per edge. The outside trace uses no parent variables in this OR case, by decomposability at every AND ancestor. In the ordinary case it uses no variables of the selected gate. Thus a satisfying subtrace and any outside witness for that edge combine freely across the partition. These rectangles cover all accepting inputs, with at most two edges per binary gate. See also [Bova et al., Theorem 6](https://florent.capelli.me/publi/kc_meets_cc.pdf).

## 6. Why Gap-MCSP needs multiple cuts

At a fixed lexicographic cut, splice the prefix of a member of $Y_s$ to the suffix of another. An address comparison and selection cost $2s+O(n)\le t$ in total. The product of all such prefixes and suffixes therefore avoids every mandatory NO. A single cut loses the constraint that the same program must work at later cuts.

Let $A$ be the actual accepting set, $U=\log|A|\le\log|Y_t|=O(tn)$. A deterministic program's state, together with the step index, determines the next address and transition. All data affecting future behavior count toward width. No bit may be read twice on a path.

Split the reading into consecutive blocks. Write $Q_{i-1},X_i,Q_i$ for starting state, block of answers and ending state. For an arbitrary distribution on accepted inputs we claim

$$
\sum_i H(X_i\mid Q_{i-1})\le U.
$$

At a reachable state $v$ let $R(v)$ count accepting answer strings for the remaining steps. A halt with $j$ remaining steps has count $2^j$ for acceptance and zero otherwise. This counts a full set of dummy answers only for analysis. On each path they bijectively encode the unread coordinates in increasing order. At nonterminal states the counts are independent of the history: the future decisions depend only on the state, and every assignment to new queries is possible by read-once behavior. Thus $R(\mathrm{start})=|A|$ and $R(v)=\sum_x R(v(x))$ across a block with end state $v(x)$. We use adaptive blocks completed before halt on the witness paths. Nonnegativity of relative entropy against $R(v(x))/R(v)$ gives

$$
H(X_i\mid Q_{i-1}=v)\le\log R(v)-\mathbb E[\log R(Q_i)\mid Q_{i-1}=v].
$$

Average and telescope. The last potential is nonnegative, so a prefix of the blocks suffices.

For fixed-order complete nondeterministic reading, select one accepting path per accepted witness. Count distinct suffixes with some accepting continuation from each state. For block $x$ let $M_x$ be the maximum $R(v')$ among reachable end states, zero if none. Then $\sum_x M_x\le R(v)$ because different $x$ give disjoint strings. Use the subprobability $M_x/R(v)$ in the entropy inequality and $M_x\ge R(Q_i)$ along the chosen path. This proof needs a common order.

Suppose the input is uniform on a witness family of log size $D$, and the starting state and answers leave at most $K_i$ witnesses possible. Describing the witness by the state, answers and list index gives

$$
H(X_i\mid Q_{i-1})\ge D-H(Q_{i-1})-\log K_i.
$$

With $b$ usable blocks and $K_i\le K$ it follows that $\sum_{i=1}^{b-1}H(Q_i)\ge b(D-\log K)-U$.

As an exact-problem example, repeat the alternating chain on permutations of the last $m=n-\lceil\log n\rceil$ variables. Lexicographic order gives $2^{n-m}$ identical copies. Each identifies the function, so $K_i=1$ and $D=\log(m!/2)=n\log n-O(n)$. With threshold $n$ the sum of the nonnegative entropy deficits $D-H(Q_i)$ is at most $U-D=O(n)$. The leading lower bound therefore holds on every internal copy boundary.

## 7. A witness family for the promise

Use the packed tables of §3 with

$$
p=n^5,\quad b=n,\quad q=\lfloor\log s-10\log n\rfloor,\quad
a=\left\lfloor\frac{s(1-1/n)}{p(b+20)}\right\rfloor.
$$

Use $p$ tables, now without even-length padding. Then $M=abq\le 2^d\le8M$ and $D_0=pM=s\log s-O_{c,\beta}(s\log n)$. Table cost is at most $s(1-1/n)+O(s/n^4+\mathrm{poly}(n))$. All subsequent polynomial-size arithmetic fits the slack.

For $h=\lceil10\log n\rceil$, use $2d+2h\le n$ input bits for independent uniform $A,B\in\mathbb F_{2^d}$ and $U_0,V_0\in\mathbb F_{2^h}$. This is where $\beta<1/2$ is needed. With distinct field elements $\xi_i$ and a nonzero binary linear functional $\phi$ on the second field, set

$$
J_i=A+\xi_i B,\qquad \sigma_i=\phi(U_0 V_0^{i-1}),\qquad
f_T=\bigoplus_{i=1}^p\sigma_i T_i(J_i).
$$

Use $V_0^0=1$. Field multiplication with fixed irreducible polynomials, linear maps and XOR need only polynomially many gates, so every $f_T$ belongs to $Y_s$.

For descriptions at Hamming distance at least $D_0/n$, let $Z$ count selected positions where their bits differ. The $J_i$ are pairwise independent and uniform by the two-equation determinant. Hence $\mathbb E Z\ge p/(8n)$, $\mathrm{Var}(Z)\le\mathbb E Z$ and $\Pr[Z=0]\le8n/p$. For $Z>0$ the sum of the corresponding powers is a nonzero polynomial of degree at most $p-1$. Averaging over $U_0$ kills the sign bias except at roots in $V_0$. Thus absolute correlation is at most $8n/p+p2^{-h}\le9n^{-4}$.

Greedy distance packing removes at most $2^{D_0 H_2(1/n)}$ descriptions per selection, with $H_2$ binary entropy. The resulting family has distinct outputs and log size

$$
D\ge D_0(1-H_2(1/n))\ge s\log s-O_{c,\beta}(s\log n).
$$

If $K$ functions agree on a fraction $\delta$ of the coordinates, the squared norm of their sign sum lies between $\delta K^2$ and $K+9n^{-4}K(K-1)$. Thus $K\le1/(\delta-9n^{-4})$ whenever the denominator is positive.

## 8. The width bound and a wire-length corollary

Let $r=2^{\lceil2\log n\rceil}$. For large $n$ a set of $N/r$ coordinates gives list size at most $2r$. Any accepting path reads at least $N-U$ different coordinates by its accepted subcube. Since $U=o(N/r)$, on witnesses the first $r-1$ blocks of $N/r$ tests always finish. Within each such block the starting state and answers determine the addresses even under adaptive reading. Section 6 gives

$$
(r-2)\log W\ge(r-1)(D-\log(2r))-U.
$$

Here $U/r=O_{c,\beta}(s)$. For fixed complete nondeterministic order use all $r$ blocks in §6. This proves the gap bounds of §1.

For an ordinary acyclic Boolean circuit, partition the inputs equally among $r$ parts and place each gate in some part. Let $L$ be the number of interpart wires and $l_i$ the number incident to part $i$. Fix the values on all interpart wires for an accepting computation. Local input assignments consistent with each part's incident values, including the required output one in its part, combine freely by topological induction. Their counts $M_i$ therefore obey $\prod_i M_i\le2^U$. On uniform witnesses, a local transcript and local assignment identify the witness up to $2r$ choices. Thus $D\le l_i+\mathbb E\log M_i+\log(2r)$ and

$$
2L\ge r(D-\log(2r))-U.
$$

Place the inputs bijectively at $0,\ldots,N-1$ and gates at these same sites with repetitions allowed. For a uniformly shifted partition into $r$ equal circular intervals a wire of linear length $b$ crosses with probability at most $rb/N$. Taking expectations yields total linear wire length at least $(N/2)(D-\log(2r)-U/r)$. This measures geometric length, not the number of gates.

## 9. Syntactic nondeterminism with varying orders

Let $B_0$ count vertices. Select one accepting path per witness, recording $Q_i$ after $iN/r$ tests for $1\le i<r$. Take fixed source and common accepting sink, adding a sink if needed. Let $A_v$ be the union of coordinates tested along any prefix reaching $v$ and set the sink's set to all coordinates. Along a path these sets are nested. Each segment $u$ to $v$ tests only coordinates in $A_v\setminus A_u$, since otherwise concatenation would give a syntactically forbidden path.

For a fixed boundary sequence, assignments on the successive differences that enable their respective segments combine freely. Write $M_i(Q_{i-1},Q_i)$ for their counts. Then $\sum_i\log M_i\le U$. Each difference has size at least $N/r-U\ge N/(2r)$, including the last one. The list size is at most $4r$. Describing a witness by the two boundary vertices, a local assignment and a list index yields

$$
2(r-1)\log(B_0+1)\ge r(D-\log(4r))-U.
$$

In particular $\log B_0\ge(\beta/(2c)-o(1))N^\beta$. The factor two comes from recording both endpoints.

## 10. A control problem with cheap updates

Let $P$ be the least power of two at least $D_0$. Replace the first $P$ bits of each $f_T$ by its complete description followed by zeros. Use all descriptions to define a new exact language $G$. Each resulting word still lies in $Y_s$: multiplex the address to each packed table between its original role and the decoded prefix address, then select the appropriate table output in prefix mode. The same tables serve both roles with polynomial overhead.

On the distance-packed subfamily the change in correlation is at most $2P/N=o(n^{-4})$. The leading width estimate persists with $U=D_0$. Yet in lexicographic order one stores the description, checks the padding and subsequently computes each required bit by a fixed XOR of at most $p=n^5$ stored bits, accumulating a single error flag. Memory is $D_0+1$, with $O(n^5)$ gates per position when unchanged wires are free. This example rules out inferring expensive transitions from this list-size argument alone.

## Reproduction and related work

Run `python verify.py mcsp-width` at the repository root after installing NumPy. Tests cover miniature packed selectors, sign products, chains, rectangle assignments, entropy inequalities and segment splicing. The schedule tests also exercise exploratory extensions beyond the stated theorems. They cannot establish the asymptotic estimates.

Compare [Glinskih and Riazanov, LATIN 2022](https://dblp.org/rec/conf/latin/GlinskihR22.html), [Li on ordered width](https://rstation.ai/problems/computer_science/papers/2), [Li on restricted branching programs](https://rstation.ai/problems/p_vs_np/papers/2), and [McKay, Murray and Williams on streaming](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf). The distinction between a fixed order and a partition chosen separately by each rectangle is essential. Independent checks of the packing cost, adaptive entropy argument and nondeterministic quantifiers are welcome.
