# Randomized sparse MCSP in Lean

**1,176 named theorems · 258 source modules · 15 topics · Lean 4.24.0**

[PDF guide](guide.pdf) · [All theorem types](topics/README.md) · [TSV index](theorems.tsv) · [Research draft](../README.md) · [Verification report](results/verification.txt) · [LaTeX](guide.tex)

This is the formal companion to Matarener's [research draft at revision 496ccec](https://github.com/Matarener/math/blob/496ccec6f440fea5f3f91f9c74ec4060294133c5/randomized-mcsp/README.md). The main question is whether a randomized circuit that recognizes truth tables of small circuits can stay close to two gates per truth-table bit when either kind of error is allowed.

**What Lean establishes.** The library proves finite implications, including a strict gate bound under explicit sampling, encoding and numerical hypotheses. It also treats several restricted oracle models. The asymptotic theorem in the research draft remains open in this formalization. [Outstanding obligations](#what-remains-open) identify the missing inputs. The declaration count includes auxiliary lemmas, examples and counterexamples.

## Where to begin

For a function of $n$ variables, $N=2^n$ is the length of its truth table. The inner size threshold is $s$. The outer recognizer reads the table, with a per-input error budget allowing both false positives and false negatives. Use the following four entry points to see where each hypothesis enters.

| Question | Formal statement | Reading guide |
|---|---|---|
| When does the finite reduction exclude size at most $2N+t$? | [Audit.X7.source_above_two](MCSPAudit/AboveTwo.lean#L51) | [Quantitative XOR proof](notes/XOR-PROOF.md) |
| Why does fixing an admissible seed preserve uniformity? | [Audit.Sampling.before_coins](MCSPAudit/SAMain.lean#L12) | [Choosing tests before seeds](notes/SA-README.md) |
| How do these conclusions apply to a distribution on MCSP circuits? | [Audit.Sampling.gain](MCSPAudit/SAMain.lean#L31) | [Sampling hypotheses](notes/SA-README.md#what-is-still-conditional) |
| What does a budget on total oracle arity buy? | [Audit.O11.mcsp_transfer](MCSPAudit/OMain.lean#L14) | [Adaptive queries](notes/ORACLE-README.md) |

The distinction between pointwise correctness and simultaneous correctness matters. For a fixed list of at most $T$ tests and $M$ seed positions with at most $e$ errors per input, at least $M-Te$ positions pass all tests. The sufficient condition $Te<M$ is strict. For each surviving seed, filtering the sample by acceptance leaves the entire list unchanged. The proof uses the same realization for the local and global tests.

## Topics and proof notes

The linked topic pages show the types printed from Lean's imported environment and link to the exact source lines. Names and module paths remain stable across the original library. The [topic partition](topics.json) groups files without renaming them. The [module map](modules.md) lists direct imports. Two definition-only modules are counted in the module total.

| Topic | Theorems | Proof notes |
|---|---:|---|
| [01 · Register programs and physical gates](topics/01-registers.md) | 181 | [Physical accounting](notes/LEDGER.md) |
| [02 · Packing and the first coupling](topics/02-packing.md) | 82 | [Packing](notes/PACKING.md) |
| [03 · Spectral control of literal errors](topics/03-spectrum.md) | 86 | [Fourier and moment estimates](notes/SPECTRAL.md) |
| [04 · Repairs and the affine system](topics/04-repairs.md) | 83 | [Repair bounds](notes/REPAIRS.md) |
| [05 · Finite reduction and failure examples](topics/05-reduction.md) | 46 | [Reduction](MCSPAudit/Final.lean) and [counterexamples](MCSPAudit/Pitfalls.lean) |
| [06 · The quantitative XOR argument](topics/06-xor.md) | 77 | [XOR proof](notes/XOR-PROOF.md) |
| [07 · Product codes and encoder cost](topics/07-codes.md) | 87 | [Code construction](notes/CODE-NOTES.md) |
| [08 · The local map over the field of 512 elements](topics/08-field.md) | 48 | [Kernel evaluation](notes/FIELD-NOTES.md) |
| [09 · Pole orders and rational evaluations](topics/09-places.md) | 97 | [One-point argument](notes/RR-NOTES.md) |
| [10 · Weierstrass gaps and projections](topics/10-gaps.md) | 52 | [Section counts](notes/WS-README.md) |
| [11 · Sampling with two-sided error](topics/11-sampling.md) | 87 | [Error and coverage](notes/SA-README.md) |
| [12 · Adaptive queries and total arity](topics/12-oracles.md) | 96 | [Oracle transfer](notes/ORACLE-README.md) |
| [13 · Informative replies and affine rank](topics/13-rank.md) | 67 | [Rank and width](notes/RANK-README.md) |
| [14 · Repeated replies and the XOR budget](topics/14-refunds.md) | 49 | [Savings and limitations](notes/COMP-README.md) |
| [15 · One local check per surviving AND](topics/15-anchors.md) | 38 | [Local checks](notes/ANCHOR.md) |

## What remains open

* **Growing codes.** The [field identity](MCSPAudit/FieldIdentity.lean) covers all $512^2$ ordered symbol pairs. A growing family of evaluation domains must still meet the pointed-place, section-count and growth assumptions. See [WSMain](MCSPAudit/WSMain.lean) and [RRPlace](MCSPAudit/RRPlace.lean).
* **Inner cost.** Supply the auxiliary circuit in [Source](MCSPAudit/SAConstruct.lean), with its raw taps, arithmetic and power readouts. Provide the encoder and fit both costs within the stated threshold at every required length.
* **Asymptotic instantiation.** Prove the coverage, support and size conditions for the prepared programs and satisfy the [numerical test](MCSPAudit/XThreshold.lean) and strict error bounds together for all sufficiently large lengths. The draft proposes $2N+\Omega_\lambda(N/n^{2/\lambda})$ with per-input error at most $2^{-\lambda n^2/\log_2 n}$.
* **Higher threshold.** The small threshold $\lfloor n^2/(\log_2 n)^2\rfloor$ with fixed $\lambda>2$ can be reviewed independently. For $\lfloor n^2/\log_2 n\rfloor$ with fixed $\lambda>16$, the cheap shifts on a patch from Section 10 must also be supplied.

The oracle results have additional premises. In particular, rank control alone does not yield a general final loss linear in reply rank. Unrestricted repeated free NAND queries can compute the entire decision function with zero ordinary gates.

## Reproduce the verification

Use [Lean and Lake](https://lean-lang.org/install/) with the [pinned toolchain](lean-toolchain) and Python 3.10 or later. Python checks use only the standard library. The main Lean build has no external package dependencies. A fresh clone gives a clean build.

~~~sh
git clone https://github.com/Matarener/math.git
cd math/randomized-mcsp/lean
lake env lean --version
python -B verify.py
~~~

The separate repository-level runner tests the papers' finite examples. The command above runs this complete Lean companion. It checks the toolchain, builds [MCSPAudit](MCSPAudit.lean), executes ten Python checks, audits [all listed declarations](Axioms.lean) and checks that the generated catalogues match the imported environment. Keep Python assertions enabled and leave PYTHONOPTIMIZE unset. Local output goes to verification.local.txt. The [recorded run](results/verification.txt) and [clean build](results/clean-build.txt) are separate.

To inspect a single declaration, put these lines in Inspect.lean and run **lake env lean Inspect.lean** in this directory.

~~~lean
import MCSPAudit
#check Audit.Sampling.gain
#print axioms Audit.Sampling.gain
~~~

The allowed axiom set is **propext**, **Classical.choice** and **Quot.sound**. The report tracks logical dependencies. Hypotheses are arguments in the theorem types, so they are absent from the axiom list. The trust boundary includes Lean's kernel and the pinned toolchain. The Python tests are independent finite controls. The catalogue covers explicit named theorem declarations in the 258 library source modules. It excludes definitions and automatically generated declarations.

## Update the catalogue and PDF

[Inventory.lean](Inventory.lean) checks the declaration kind in the imported environment and prints its module and type. [catalog.py](catalog.py) matches this output against the names in Axioms.lean and the source declarations, then verifies the topic partition and generated files. Types are presented with Lean's ordinary pretty printer. The source remains authoritative for implicit arguments, local notation and definitions.

After an intentional change, update the topic assignments, expected counts, axiom commands and guide references as needed. Regenerate the topic pages, module map, TSV and LaTeX tables. Run the verification again and inspect the PDF before committing.

~~~sh
lake build
python -B catalog.py --write
python -B verify.py
tectonic guide.tex
~~~

The [main LaTeX source](guide.tex) includes [contents.tex](contents.tex) and [catalogue.tex](catalogue.tex). Keep all three together. The generated files are checked in, so rebuilding the guide alone does not require Lean. Tectonic may download standard TeX resources on first use. Source links in the PDF use the main branch. For a stable citation use the Git commit containing the guide and the corresponding module and theorem name.

## Attribution and review

Matarener, *Randomized sparse MCSP in Lean*, January 2027. Developed with AI assistance. The [paper and its references](../README.md) describe the research context. The geometric motivation includes [Randriambololona, Proposition 15](https://arxiv.org/abs/1204.3057) and [Bassa, Beelen, Garcia and Stichtenoth, Theorem 1.2](https://arxiv.org/abs/1202.5922). No external function-field adapter is required or included in this release.

For review, please report the commit, theorem name, exact hypothesis and a reproducer or mathematical objection. Original code is under [MIT](../../LICENSE). Prose, PDF, LaTeX documentation and reports are under [CC BY 4.0](../../LICENSE-CC-BY-4.0.txt). No claim of priority or independent peer review is made.
