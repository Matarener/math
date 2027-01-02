# Proof map for Section 8

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

The formal statements are finite inequalities over natural numbers and integers. The normalizations below explain how to read them. A square means the binary linear span of all pairwise coordinate products, including self-products. A distance certificate is a lower bound, and need not equal the exact minimum.

## Two routes into the proof

1. The short route uses [Tower and Proposition15](../MCSPAudit/CodeTower.lean). The second premise specializes [Randriambololona, Proposition 15](https://arxiv.org/pdf/1204.3057#page=13) to $q=2$ and auxiliary parameter four. With $P$ rational places, genus $g$ and divisor degree $a$, the length is $45(P-1)$, dimension at least $9(a+1-g)$ and square distance at least $P-1-17a$. The premise is expressed using a space of actual bit vectors and a list of distinct words.
2. The detailed route uses [Asymptotic](../MCSPAudit/CodePlaces.lean), [FilteredTower](../MCSPAudit/CodeFilter.lean) and a local equality between two maps on pairs of nine-bit symbols. For the concrete product the local equality is now a theorem. These inputs imply the two premises above after discarding an initial segment. The detailed route does not assume a distance bound for any binary square.

### Tower

The intended external source for the point-to-genus ratio is [Bassa, Beelen, Garcia and Stichtenoth, Theorem 1.2](https://arxiv.org/pdf/1202.5922#page=4) at parameters 4 and 5. The numerical lower bound is $2/(1/15+1/31)=465/23>101/5$. The formal growth premise says that genera tend to infinity. The ratio premise uses every strict rational lower bound on $465/23$. A third premise provides an injection of the next rational places into the present ones times a set of size $d_0$, as obtained by enumerating the fibres of the restriction of places for bounded extension degrees.

The proof counts the injection and finds a common tail with $P\ge101$, $101g\le5P$, $P_{i+1}\le d_0P_i$ and unbounded $P$. There is no monotonicity requirement on $P_i$. The existence of the tower, its asymptotic properties and the fibre bound are external.

### Evaluation and concatenation

[Layers](../MCSPAudit/CodeFilter.lean) is a filtration of binary subspaces of words over nine-bit symbols. Its hypotheses are nesting, closure under pointwise multiplication with degree addition, a dimension lower bound and an evaluation weight bound for degree below the number of points. The intended implementation evaluates functions with a single allowed pole at the omitted place. Counting sections and bounding the number of zeros would require the corresponding algebraic geometry theorems.

For $0\le t\le4$ use the five components

$$
B_0(x,y)=xy,\qquad B_t(x,y)=xy^{2^t}+yx^{2^t}\quad(t>0).
$$

[layers_power and layers_polar](../MCSPAudit/CodeFilter.lean) put every component in layer $17a$ by repeated squaring and degree addition. The scalar multiplication function is a parameter. This argument needs only the filtration laws.

[Inner.phi](../MCSPAudit/CodeInner.lean) outputs the nine bits and all 36 pair sums. The verifier checks that the order of the pairs matches the Lean table. [decoder](../MCSPAudit/CodeChange.lean) proves that every sequence of elementary XOR row additions, followed by grouping into five symbols, is linear and injective. The premise called local_map identifies its action on $\phi(x)\odot\phi(y)$ with the five components above.

[check_code.py](../check_code.py) takes the polynomial $X^9+X^4+1$ and verifies that the residue of $X$ cycles through all 511 nonzero residues. It obtains the 45 matrix columns using pairs of basis vectors, performs row reduction and checks the resulting [1,014 operations](../inner_ops.json). Each entry is a zero-based source and destination. Low bits come first. Lookup tables for the five groups of bits speed up the complete comparison on $512^2$ ordered input pairs. Run with --write to regenerate the JSON. This finite computation is separate from the Lean kernel. The [current Lean proof](../MCSPAudit/FieldIdentity.lean) proves this identity independently of the script. The [specialization](../MCSPAudit/FieldEnd.lean) uses the resulting decoder directly.

[components](../MCSPAudit/CodeInner.lean) works by induction on square membership, so cancellation between products is allowed. A nonzero binary word must have a nonzero decoded component. Any block supporting that component contains at least one set bit. [binary_distance and concatenate](../MCSPAudit/CodeOuter.lean) therefore transfer the symbol bound to the binary square without losing an extra factor of five.

## From linear length to small encoding circuits

For base message size $n\ge1$ take the first level with $P-1\ge20n$ and set $a=\lfloor(P-1)/18\rfloor$. The integer [estimates](../MCSPAudit/CodeTower.lean) give

$$
9(a+1-g)\ge n,\quad D_0=P-1-17a>0,\quad
45(P-1)\le810D_0.
$$

The first level could already suffice. Including its size in $K=45(P_0+20d_0)$ handles that case. In the other case the preceding level has at most $20n$ points. Here $P_0$ refers to the first level of the retained tail.

[Systematic](../MCSPAudit/Systematic.lean) repeatedly chooses a separating coordinate. Translation puts a large slice in the subspace vanishing there. The recursion constructs taps and clears the old taps in a new pivot word. [CodeBasic](../MCSPAudit/CodeBasic.lean) transfers square distance to a subcode. This is an existence argument. No algorithm for finding the code description is included in the online XOR budget.

[CodeTensor](../MCSPAudit/CodeTensor.lean) proves commutation of the two linear transforms and restricts an arbitrary word of the square to transverse lines. A nonzero column forces at least $D_1$ nonzero rows, each of weight at least $D_2$. Induction gives the product bound. [CodePad](../MCSPAudit/CodePad.lean) and [CodePower](../MCSPAudit/CodePower.lean) allow $m\le n^h$ by zero padding. They preserve the taps. The array length, certified distance and cost are $L_0^h$, $D_0^h$ and at most $hnL_0^h$ respectively.

[CodeCost](../MCSPAudit/CodeCost.lean) models a reusable pool of signals and converts its budget to the earlier Section 7 XOR circuit relation. [CodeFamily](../MCSPAudit/CodeFamily.lean) chooses the least $n$ with $m\le n^h$ and proves $n^h\le2^h m$. Writing $C=2h(2K)^h$ gives $s^h\le C^h m^{h+1}$. [CodePair](../MCSPAudit/CodePair.lean) composes both encoders in the same pool. For positive integers $p,q$ and $hp\ge q$ it gives $(2s)^q\le(2C)^q m^{q+p}$. These are the costs for encoding the two vectors of already available inputs. Computing the inputs and further nonlinear gates is separate.

## Transfer to Section 4

[CodeColumns](../MCSPAudit/CodeColumns.lean) evaluates both sides of a list of pairs using one encoder. Pullback to the indexed coordinates preserves multiplicity, including repeats. The taps recover the original list entries. [CodeSpan](../MCSPAudit/CodeSpan.lean) shows that the required generators can be built from the original signals under the Ready hypothesis.

[SampleSpace](../MCSPAudit/CodeGap.lean) requires a nonempty uniform sample, distinct coordinate identifiers, all address patterns on the input list, differences in the generated span, closure under translations by that span, and a complete character table with the specified linear rows. These properties must still be supplied for the target MCSP family.

The same file constructs the existing Section 4 test certificate and invokes the [spectral proof](SPECTRAL.md). With $64L$ noise choices, integer gap $48D$ and fraction $\rho$ of Fourier energy outside the coordinate rows, its normalized consequence for sign signals is

$$
\operatorname{Corr}\ge -\tfrac12+\frac{3D}{8L}\rho
\ge -\tfrac12+\frac{3}{8\cdot810^h}\rho .
$$

The two inequalities use the general spectrum and the new relative bound respectively. With the additional circuit and projection assumptions listed in repair_cost, the error bound is $\mathbb E U\le26\cdot810^h\tau$. All normalization denominators are positive. [CodeEnd](../MCSPAudit/CodeEnd.lean) assembles the implications.

## A finite example with no geometric assumptions

[CodeExample](../MCSPAudit/CodeExample.lean) uses the seven nonzero linear forms on three bits. Every product has even parity, as checked on all 64 ordered message pairs by kernel reduction. Parity is linear, so every nonzero word in the square has weight at least two. The tensor family has length $7^h$, input size up to $3^h$, certified distance $2^h$ and XOR budget $3h7^h$. Its relative guarantee decreases as $h$ grows. This example checks the finite argument independently of the asymptotic hypotheses.
