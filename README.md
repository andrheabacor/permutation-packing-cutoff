# No universal cutoff for permutation packing counts

> **Priority note (added on review, 27 Nov 2026).** This is not the first answer to the universal-cutoff question. Cinna Davis published a written proof on 26 Nov 2026 ([solved-conjectures, `results/blitvic-kammoun-steingrimsson-packing-cutoff`](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/blitvic-kammoun-steingrimsson-packing-cutoff); [tracking issue #374](https://github.com/1337isnot1337/solved-conjectures/issues/374), opened 24 Nov). It uses patterns of length 3L+1 that agree through L occurrences, and it has no Lean proof. The result should be credited to that work. This repository is an independent construction (length 4d+2, overlap 2d) with a complete Lean 4 proof. Davis's family also gives a slightly stronger length-dependent lower bound, about (K−1)/3 + 1 compared with ⌊(K−2)/4⌋ + 1 here.

For any number of observations, two permutation patterns can have the same packing counts through the last observation and different counts at the next. This answers the universal-cutoff question posed by Natasha Blitvić, Mohammed Slim Kammoun and Einar Steingrímsson. [Original question, §7, item 8](https://arxiv.org/html/2610.29846v1#S7)

[Read the four-page proof](output/pdf/packing-cutoff.pdf) · [HTML edition](packing-cutoff.html) · [Lean theorem statements](PackingCutoff.lean)

## What Lean verifies

For every integer `d ≥ 2`, the construction gives two admissible patterns of length `4d + 2` with overlap `2d`. At each occurrence count `1 ≤ j ≤ d`, both have exactly `(j!)²` packings. At `d + 1` their counts are `((d + 1)!)²` and `((d + 1)!)² + (d!)²`. The second count stays strictly larger thereafter. The theorem also allows padding the patterns to any longer length.

| Lean theorem | Statement |
| --- | --- |
| `PackingCutoff.arbitrary_delay` | The exact counts above, for every delay and every padding length. |
| `PackingCutoff.length_dependent_lower_bound` | For each pattern length `K ≥ 10`, a sufficient cutoff must be at least `⌊(K − 2)/4⌋ + 1`. |
| `PackingCutoff.no_universal_cutoff` | No finite cutoff works for every length, even when each comparison uses two patterns of the same length. |

The formal definition enumerates permutations of all positions in increasing order of their assigned values. It keeps exactly those whose restriction to each prescribed window is the translated pattern. Extra occurrences elsewhere are allowed. The proof shows that this direct count equals the count obtained by inserting one position in a smaller packing. Both the correspondence and the arithmetic are checked in Lean. [Definition and enumeration equivalence](PackingCutoff/Enumeration.lean) · [Window restrictions](PackingCutoff/Positions.lean)

## Reproduce the verification

Use the Lean version pinned in `lean-toolchain` (4.24.0). The project uses the standard library and has no external Lean package dependencies. From the repository root, run

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The build checks the proofs. The audit checks that the three principal theorems use only `propext`, `Classical.choice`, and `Quot.sound`. It also checks the two printed 22-entry patterns and their counts for six and seven windows. The replay command reads the compiled declarations, submits the safe project declarations to Lean’s kernel in a fresh standard-library environment, and checks that every selected declaration was recovered. A successful run reports 388 declarations and names all three theorems.

An independent Python program counts the permitted position orderings directly. It reproduces 392 counts for lengths 10 through 37 and checks its counting algorithm against exhaustive enumeration in 24 small cases. Run `python verify_packing.py` with Python 3.10 or newer. [Counting program](verify_packing.py)

## Literature and scope

The source paper poses the cutoff as an open question. Its companion paper develops the rooted-tree counting formula underlying the construction. The optimal cutoff for a given pattern length is a separate question. The research note records the literature check of 27 November 2026. Lean verifies the mathematical implication from the definitions. Establishing priority and independent mathematical review are separate matters. [Part I](https://arxiv.org/html/2610.29846v1#S7) · [Part II, §6.1](https://arxiv.org/html/2611.12829v1#S6.SS1)
