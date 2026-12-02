# Pisot · Phase 2A

**All six numbered Section 6 lemmas and the height-finiteness helper have checked proofs.** The final `lake build Pisot.Sec6_SpanAnnihilator` passed with no Section 6 warnings. The final `lake build` passed all 2,370 jobs on the Phase 1 pins, Lean 4.24.0 and Mathlib v4.24.0. No new axioms were introduced.

## Proofs and adversarial audit

| Result | Checked argument and edge cases |
|---|---|
| 6.3 · `periodic` | One nonzero signed atom gives a nonzero compactly supported test. Density and a finite subcover give a uniform bound on gaps. For each pair of distinct records on the closed inner window, a test supported strictly inside a larger window separates them, including discrepancies at either endpoint. Compactness makes the separation uniform in phase. Two distinct atoms with sufficiently close phases give equal weights, which propagate in both directions. This proof is independent of every substitution theorem. |
| 6.2 · `weightedFactor` | Cuts in matched cells enclose every start contributing at the test point. Evaluating the annihilated difference chain there gives equality on phase fibers. Continuity follows from a finite sum in suspension coordinates, locally uniform in the offset. To count records, the proof bounds both relative positions and the signed sums of the contributing row, label and shift triples. Coincident contributions and complete cancellation are included. |
| 6.4 · `descent` | A periodic atom supplies infinitely many translates with the same contributing row and shift. Injective lattice height forces their displacement vectors to be rationally proportional. The uniform transverse bound of Lemma 3.6 then forces a nonzero multiple of the frequency vector to be integral, contradicting rational independence in dimension at least two. This also handles negative periods. |
| 6.5 · `halfSeriesFinite`, `boundaryTerms` | Below a height, retained starts lie in a bounded interval in each row. Injective height gives finite lattice fibers. At each vertex the predecessor cancels the outgoing edge except at the initial cut. Coincident cuts contribute with multiplicity and one sign, so the boundary polynomial is nonzero. Above the largest cut plus the shift radius, the retained weighted sum equals the full zero measure. Associativity is proved for a finite polynomial acting on an arbitrary coefficient list. |
| 6.6 · `oneSided` | A positive integer grading separates the finite support of a chosen nonzero entry. Every retained step increases its grade. Below each cutoff the proof sums the original coefficient identity over an explicit finite set and counts each row separately. After a common exponent shift, division by a common factor of $X-1$ preserves the relation because the resulting cumulative sum is constant and vanishes below a lower bound. Balance gives the limiting density $r f_i/(u^\top f)$, also for every fixed shift of the cutoff. The normalized polynomial values at one would give a nonzero rational relation among the frequencies. |
| 6.1 · `spanCycles` | Section 5 gives the forward inclusion. A linear functional separating a point from the span has finitely many coordinates, so a single nonzero denominator clears them all. Descent, the boundary formula and one-sided independence make the resulting polynomial row proportional to the boundary over the fraction field. Both cancelled elements are proved nonzero. |

No Section 6 gap, extra mathematical hypothesis or incompatible Section 3–5 interface surfaced. The larger test window in 6.3 and the finite cutoff in 6.6 discharge the two particularly sensitive passages. The latter proof explicitly derives the cumulative identity from the original lattice relation.

## Trust boundary

There are **0** source `sorry` occurrences in Section 6 and **29** in the project’s Lean sources. Sections 2, 3, 4, 5 and 7 contain 4, 10, 6, 4 and 5 respectively. Lean returned the following for the seven public Section 6 results.

```text
'Pisot.spanCycles' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Pisot.weightedFactor' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Pisot.periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pisot.descent' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Pisot.boundaryTerms' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Pisot.halfSeriesFinite' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Pisot.oneSided' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

Tracing the project declarations reachable from `spanCycles` found 15 earlier declarations whose own bodies contain `sorryAx`.

| Section | Earlier proof obligations |
|---|---|
| 2 | `balance`, `contraction`, `independent` |
| 3 | `hullData`, `markedData`, `parents`, `phaseMap`, `samePhase`, `solenoidData`, `transverse` |
| 4 | `families`, `matching`, `rankExists` |
| 5 | `differenceBoundary`, `liftData` |

## Interface and file changes

- In `Pisot/Sec6_SpanAnnihilator.lean`, the seven proof bodies replace the Phase 1 placeholders. `spanCycles` moved to the end so it can invoke 6.4–6.6. Added the Mathlib Urysohn import, local scope openings and private proof helpers. The new private data definitions are `MassIndex`, `contributes`, `sumWeights`, `familyMass`, `tileTerm`, `phaseValue`, `MassTest`, `observe`, `record`, `conv`, `Ray`, `rayWord`, `rayLabel`, `rayPoint`, `grade`, `stop`, `countTo`, `shifts`, `shiftRow`, `meanGrade` and `rowForm`. They express finite sums, coordinates, test functions and linear maps used in the proofs. No existing definition required refactoring.
- Compared Phase 1 and final Lean expression hashes for all seven theorem types, the Section 6 definitions and their types, the point-measure topology instance, and the `Cuts` type and constructor. All matched. The manuscript, protected files and other Lean modules are byte-identical to the baseline.
- The other project changes are this summary and `.gitignore`, which covers the requested Lean, LaTeX, editor and OS artifacts and the local Git bundle. The only initially tracked file was `README.md`. No tracked artifacts required removal. The manifest, toolchain pin and manuscript source are tracked.

## Git checkpoints and push

| Commit | Checkpoint |
|---|---|
| `8e741ff` | Original repository |
| `dcb41f8` | Phase 1 baseline and ignore rules |
| `e807100` | Lemma 6.3 |
| `1e84b12` | Lemma 6.2 |
| `556b71c` | Lemma 6.4 |
| `fbcee8f` | Lemma 6.5 and height finiteness |
| `fb5c4d2` | Lemma 6.6 |
| `1c20825` | Lemma 6.1 |
| Bundle `main` tip | `Phase 2A: record build and adversarial audit` |

The project checkout contains the final files. Its `main` tracks `origin/main` at `https://github.com/slakov/pisot.git`. The sandbox denied creation of `.git/index.lock` with `Operation not permitted`, so the commits were made in a writable local clone and packaged in `PHASE2A.bundle`. The checkout’s own branch is still at `8e741ff`. The push dry run failed with `Could not resolve host: github.com`. Shell network approval is unavailable. In this environment `gh auth status` also reported the default token invalid, so remote write authorization remains unverified.

Run this single command from the project directory in a network-enabled terminal to import the commits and push. The guards require a clean index and a fast-forward from the current commit. The mixed reset preserves working files.

```sh
git fetch ./PHASE2A.bundle refs/heads/main && git diff --cached --quiet && git merge-base --is-ancestor HEAD FETCH_HEAD && git reset --mixed FETCH_HEAD && git push -u origin main
```

## Phase 2B

**Section 3, high effort.** Start with `markedData` and the marked-vertex geometry, then `transverse`, `vertexChange` and `samePhase`. Section 6 now has concrete consumers of both the exact offset and the uniform transverse estimate. The main new stress test is continuity as a marked tile approaches a supertile boundary.
