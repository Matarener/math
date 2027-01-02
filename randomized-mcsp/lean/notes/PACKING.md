# Packing and the expected number of losses in randomized sparse MCSP

[Release guide](../README.md) · [All theorem statements](../topics/README.md)

Lean 4.24.0 companion to [Matarener, Sections 3–4 of the randomized MCSP argument](https://github.com/Matarener/math/blob/496ccec6f440fea5f3f91f9c74ec4060294133c5/randomized-mcsp/README.md). The project contains the earlier repair and decomposition proofs. The new results are in the namespace `Audit.Packing`. This is a finite, conditional result about a fixed circuit and sample.

## Statements

* [packing_lemma](../MCSPAudit/Exact.lean) gives two families of nonempty moves. Their combined size is at least $2D-m-2e$. Within each family, every changed input and every executed gate output is changed by at most one move. Either endpoint can serve as the reference corner. The endpoint answers need only agree.
* [identity](../MCSPAudit/SourceLoss.lean) proves $D+D_w=m+2e+L$ and $N+W=S+1$, counting both pins and the output port. The same weight list works for every equal-answer pair.
* [pointwise and mean_raw](../MCSPAudit/MeanLoss.lean) give $D+L\le D_w+K$ and an integer form of the expectation inequality with no subtraction.
* [expectation and paper_budget](../MCSPAudit/Section3.lean) prove $\tau\ge0$ and $2\mathbb E L\le\tau$. [source_expectation](../MCSPAudit/SourceLoss.lean) starts with arbitrary binary truth tables and witnesses that each listed input affects the answer. $S$ and $L$ refer to the equivalent live normalized program.
* [combined](../MCSPAudit/Section3.lean) supplies this expectation to [the Section 6 repair estimate](../MCSPAudit/Consequence.lean), deriving the required one- and two-bit closure from $R\ge2$. It retains affine uniformity, the projection condition and a positive cut size. The term for errors of the fixed guessed literals still needs a separate bound.

For $N$ listed inputs, $S$ live instructions, patch length $p$, radius $R$ and an integer $b$ satisfying $|A_*|<2^{b+1}$, put

$$
K=2\left(\left\lfloor\frac{N}{R+1}\right\rfloor+p+b+
\left\lfloor\sqrt{2Sb}\right\rfloor\right),\qquad
\tau=S+1+2K-2N.
$$

The choice $b=\lfloor\log_2|A_*|\rfloor$ suffices. For $S\le3N$, paper_budget uses $\lfloor\sqrt{6Nb}\rfloor$ instead. With this choice of $b$, both budgets are at most the real-valued one in the manuscript. Section 6 uses a separate integer bound on the number of bits needed for the dictionary, given by columnBits.

The sample $\Omega$ is a nonempty list, with multiplicities allowed. For two independent uniform positions in this list the formal statement is

$$
2\sum_{x,y\in\Omega}L(x,y)+2N|\Omega|^2
\ \le\ (S+1+2K)|\Omega|^2.
$$

The sum includes diagonal pairs. Nonnegativity of $\tau$ is proved before using natural subtraction. Only balanced single-coordinate marginals are used in this averaging argument.

## Scope

[Sample](../MCSPAudit/MeanLoss.lean) records all hypotheses. Each listed input is used, all instructions are live, and the listed inputs are distinct. The sampled words are accepted members of the finite dictionary $A_*$. They agree off the listed coordinates. [ShortLocal](../MCSPAudit/Superpose.lean) says that from any dictionary word, an accepted word at distance at most $R$ that agrees on the patch and off the input domain remains in the dictionary. The off-domain condition matters because registers are indexed by all natural numbers.

See the [packing ledger](LEDGER.md) for the first coupling. The [spectral argument](SPECTRAL.md) handles the second coupling. The [XOR bound](XOR-PROOF.md) and [sampling argument](SA-README.md) use additional hypotheses.
