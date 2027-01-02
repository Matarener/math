# Proof notes and checks

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

The references below point to Lean files in the order of the mathematical argument. The formal proof uses a different packing induction and a deterministic selection argument. No random ordering theorem is needed.

## 1. Joint packing

[Masks](../MCSPAudit/Masks.lean) and [Packing](../MCSPAudit/Packing.lean) work with a list of equalities and signed binary monotone rules. A mask records deviations from one fixed corner. A binary rule acts as AND at one corner and OR at the other. Count two occurrences per equality and three per binary rule, with multiplicity. For a list $V$ of distinct labels and occurrence count $I$, the two families have combined size at least $2|V|-I$.

Use singleton moves wherever possible. A label of degree zero contributes two. A degree-one label that has neither singleton move must be a private equality endpoint or a private binary output. Remove its rule and the label. On restoration, copying an endpoint costs no moves. The binary output can require discarding at most one move across the two corners, since its input labels are each changed by at most one move per corner. The remaining case follows by counting occurrences. This induction also accommodates repeated pins.

## 2. Physical program

[NormalizePair](../MCSPAudit/NormalizePair.lean) checks the local truth table with both edge signs and the output sign. [PairModel](../MCSPAudit/PairModel.lean) allocates a fresh label for each changed result, proves that every solution preserves the answer, and rules out active moves with empty input support. The traceSep predicate checks actual executed outputs at every instruction. Reusing a register preserves the distinction between its successive values.

Write $T$ for the number of changed gates and $F$ for the number of changed input pins across all gates. The model has $D+T$ active labels and satisfies $I+L=F+T$. [Exact](../MCSPAudit/Exact.lean) proves $F=T+L+m+2e$ by gate cases. Hence the packing budget is $2D-m-2e$. A move at one corner may overlap a move at the other.

## 3. Bounding the number of moves

[PairBound](../MCSPAudit/PairBound.lean) discards at most $p+\lfloor N/(R+1)\rfloor$ moves per corner. In [Selection](../MCSPAudit/Selection.lean), a move pays one unit for each rule whose arguments it touches. Total fees are at most $2S$. Select a minimum-fee move among the remaining moves, remove its neighbors and repeat. If $d$ neighbors are removed, their total fee is at least $d^2$. The formal quadratic inequality yields $(k-j)^2\le 2Sj$ for $k$ short moves and $j$ selected moves.

[Superpose](../MCSPAudit/Superpose.lean) splits the dictionary on an input changed by the first selected move. Each half retains the remaining moves, with this input added to the patch. This proves $2^j\le|A_*|$. Thus $j\le b$ and $k\le b+\lfloor\sqrt{2Sb}\rfloor$. The selection proof targets this conclusion directly. It makes no claim to reproduce the intermediate independent-set bound in the manuscript.

## 4. Averaging

[WireIdentity](../MCSPAudit/WireIdentity.lean) accounts for the actual reads up to the next overwrite. One read is reserved for each live result and each listed input. The other reads give a fixed list of signal functions with length $S+1-N$. If unlisted registers are read, their initial values are fixed across the sample and contribute zero distance.

For equal answers, $F=T+D+D_w$. Together the preceding identities give $D+L\le D_w+K$. In [MeanLoss](../MCSPAudit/MeanLoss.lean), a signal that is true on $q$ of the $h$ sample positions differs on $2q(h-q)$ ordered pairs. Twice this count is at most $h^2$, with equality for a balanced signal. Apply equality to the inputs and the upper bound to the extra reads. This proves the mean inequality including its sign. [Section3](../MCSPAudit/Section3.lean) supplies the integer square root and the interface to the earlier proofs.

## 5. Regression and scope

[PackingTests](../MCSPAudit/PackingTests.lean) instantiates all Sample hypotheses on the inputs 000 and 111 with the full three-bit dictionary. The program computes the negation of $(x_0\oplus x_1)\land x_2$, overwriting register 0. Its ordered loss sum is 2 on 4 pairs. This is a consistency test of the hypotheses, not a sharpness example. [RepairTests](../MCSPAudit/RepairTests.lean) covers earlier read and pruning cases.

[SourceLoss](../MCSPAudit/SourceLoss.lean) transfers the finite assumptions through normalization and pruning. The result counts losses on the pruned program. For randomized MCSP, obtaining a single suitable realization and controlling the guessed-literal errors via a second coupling are separate tasks.
