# Independent sets in strong powers of odd cycles

[Paper (PDF)](dist/Donahue_2026_odd_cycle_infinite_family.pdf) · [LaTeX](paper/main.tex) · [Current Lean theorem](lean/CurrentBounds.lean) · [Proof sources](lean/InfiniteFamily.lean) · [Verification record](VERIFICATION_RECEIPT.txt) · [Changes](CHANGELOG.md)

For $j\ge 1$, let $n=16j+9$, $M=(n^2-n-8)/16$ and $m=M-2$. There is an independent set in the sixteenth strong power of $C_n$ of size

$$
(M^4+6m^2+8m+6)n^8 > (Mn^2)^4.
$$

The right side is the fourfold product of the fourth-power bound in [Codenotti, Gerace and Resta, Theorem 1, p. 246](https://combinatorialpress.com/article/ars/Volume%20066/volume-66-paper-19.pdf#page=4). The strict inequality holds throughout the family. For four individual cycles, the following constructions give larger lower bounds.

| Cycle length | Power | Lower bound on Shannon capacity | Steps before `C4b` |
|---:|---:|---:|---|
| 25 | 144 | 12.344900235675682 | `T3c` twice |
| 41 | 432 | 20.356925009821411 | `T3c` three times |
| 57 | 864 | 28.362066152175756 | one `T2a` followed by three `T3c` |
| 73 | 1728 | 36.364949330019131 | two `T2a` followed by three `T3c` |

Eric W. Weisstein identified the improvement using four `T3c` steps on the last two cycles. The paper compares those results with the original and mixed chains. The substitution method builds on [Buys, Polak and Zuiddam](https://arxiv.org/abs/2607.29681). The search covers a specified collection of tables up to power 3,888. It does not establish global optimality, exact capacity or priority.

## What Lean proves

[`Solution.t1_infinite_family_cgr_beat`](lean/Solution.lean) gives the universal finite-set statement. [`OddCycleInfiniteFamily.current_lower_bounds`](lean/CurrentBounds.lean) collects all four rows above. For a displayed decimal $t/10^{15}$ the theorem gives a set of size $S$ with $t^p\le S(10^{15})^p$. Its [distance predicate](lean/PalomarSolution.lean) requires every two distinct indices to differ by cyclic distance at least two somewhere. Taking positive roots and using the defining supremum for capacity is a paper argument.

The [original comparator](lean/comparator.json) retains its five targets, including the earlier values for 57 and 73. Identifiers containing `world_record` are historical names. `Challenge.lean` and `PalomarChallenge.lean` each have five deliberately unfinished statements. The default proof modules do not import them. No external registry acceptance or peer review is claimed. This graph result does not resolve Erdős problem #142.

## Reproduce version 1.1.1

Use an unmodified checkout with Python 3.12, Node.js 22 and Elan. The package selects Lean 4.35.0 without Mathlib. From the repository root, run

```sh
python3 -I -B test_release.py
python3 -I -B verify.py --controls
node verify_mixed.cjs
cd lean
lake build
cd ..
python3 -I -B test_release.py --lean
cd lean
lake env leanchecker --fresh Solution
lake env leanchecker --fresh CurrentBounds
```

* Python evaluates all eight chains from the paper with integers and rejects a changed polynomial and an incremented target. The upper check at the next decimal applies to the chosen construction.
* Node checks 4,493 separation pairs, rejects duplicate words in `T2a` and `C4b`, and enumerates 1,224 chains per cycle using `T2a`, `T3c`, `T3e` and terminal codes `C4a` or `C4b`. Both implementations consume the [same tables](lean/ZeroErrorFrontier/SeparationCalculus.lean). The tests compare LF and CRLF input.
* The standalone audit checks 15 declarations, including the five comparator wrappers and the combined theorem. It requires exactly `propext`, `Classical.choice` and `Quot.sound` on each. The two fresh replays check the original and current entry points.
* [SHA-256 checksums](CHECKSUMS.sha256) cover the tracked payload except the manifest itself. They identify bytes. For source provenance, compare the Git commit with the release tag. A checksum alone does not authenticate authorship.

Rebuild the paper with `tectonic paper/main.tex`. The [source archive](dist/arxiv_submission.tar.gz) contains the same self-contained `main.tex`. The PDF and source archive are provided for inspection and reuse. Their presence makes no claim of journal or preprint-server acceptance.

## Attribution

Alexander Stephen Donahue, 2026. AI-assisted research, formalization and exposition. Cite the edition in [CITATION.cff](CITATION.cff). [Apache License 2.0](LICENSE).
