# What the scripts check

[Return to the papers](../README.md) · [Recorded output](verification.txt)

The reference run used CPython 3.10.6, NumPy 2.2.6 and the repository runner with hash seed zero. The scripts contain the instance generators, fixed test parameters and random seeds. The only data file is the combined standard output. Counts are for the finite examples in these scripts. They are not extrapolations or measurements of asymptotic complexity.

| Script | Scope |
|---|---|
| [Streaming group and integration tests](../streaming-membership/tests/check.py) | Enumerates 70,160 group inputs across toy cases and all 40,320 permutations on eight ports. Exercises ordinary and branching continuations, false keys, partial epochs and short final blocks. |
| [Integer budgets](../streaming-membership/tests/sizes.py) | Tests schedule arithmetic and upper-bound terms for 14 values of n. The S factor is divided out. The last column is a conservative bound on the base-two logarithm of the forest parameter. The sufficient forest certificate is asserted only for listed n at least 256. |
| [Selection and collisions](../streaming-membership/tests/prior.py) | Auxiliary routines used by the integration test. Standalone checks cover selector graphs, cyclic examples and an earlier protocol with alternative schedules. Counts labeled impossible concern those toy placements. |
| [Gap and entropy](../mcsp-width/tests/check.py) | Enumerates or samples block distributions, chain functions, field masks, short systematic examples, partitions and cyclic shifts. |
| [Segment products](../mcsp-width/tests/check_segments.py) | Tests 120 small nondeterministic graphs and splicing across segment boundaries. |
| [Rectangle and walk checks](../mcsp-width/tests/check_rectangles.py) | Tests assignment multiplicities, chain derivatives, walk matrices, two explicit selectors and 23 large budget cases. Uses the local [circuit helper](../mcsp-width/tests/check_reuse.py) and NumPy. Numerical norm checks have tolerances in the script. |
| [Related schedules](../mcsp-width/tests/check_schedule.py) | Exploratory tests of schedule colorings, invertible affine maps, repeated copies and adaptive paths. No general read-twice theorem is asserted. |
| [XOR lemma](../randomized-mcsp/tests/check_xor.py) | Checks 745 small networks and 41,895 masks, including direct ports and internal reuse. |
| [Pair and cut checks](../randomized-mcsp/tests/verify.py) | Exhaustive stage on a restricted three-gate class, then additional instances with and without oracle queries. Checks affine fibers and examples involving adaptive chains. |
| [Spectral example](../randomized-mcsp/tests/check_spectrum.py) | Computes all 256 characters exactly for a toy three-variable construction. The eight evaluation characters have eigenvalue −1/2. The other minimum is −103/254. The small simplex code does not establish the asymptotic coding argument. |

Run `python verify.py` at the repository root to regenerate the output on standard output. Compare the assertions and counts before comparing text byte for byte. Python, platform and numerical library differences can affect formatting and iteration order.

## What remains mathematical

The test suites do not check all circuit sizes, certify spectral estimates for infinite families, verify claims in linked papers, or rule out every adversarial input. The drafts specify where the external results enter. A failure of a sufficient condition in a small example is meaningful only when the hypotheses and the parameter range of that condition are met.
