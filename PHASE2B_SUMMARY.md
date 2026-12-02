# Pisot · Phase 2B

**All ten Section 3 obligations have checked proofs.** The targeted build passed all 2,441 jobs with zero Section 3 warnings. The full `lake build` passed all 2,449 jobs on Lean 4.24.0 and the Phase 1 Mathlib pin. Section 3 has **0** source `sorry` occurrences, down from 10. The project has **19**, down from 29.

## Theorem outcomes

| Obligation | Result and proof |
|---|---|
| `hullData` | Proved. A compact strip maps onto the hull. Equality of layouts is exactly integer reindexing. The open quotient is Hausdorff and second countable, hence metrizable by compactness. Dense shift orbits, bounded window patches and absence of shift periods give minimality, FLC and aperiodicity. Positive cylinder masses give a positive mean roof. The specified Borel probability is invariant and unique. |
| `parents` · 3.1 | Proved. Strictly increasing child indices concatenate the substituted bi-infinite word. Every finite child block sits inside the substitution of a legal parent block. Exact starts and labels identify its layout with the specified raw inflation. The continuous map intertwines translations with scaling by ρ. Its closed image contains a dense orbit. |
| `historyData` | Proved. The inverse limit is an intersection of closed coordinate conditions in a compact product. Prepending inflation and deleting the first coordinate give continuous two-sided inverses. |
| `markedData` | Proved. The two-sided start sequence crosses every real coordinate. Consecutive starts enclose it in exactly one half-open tile. Positive minimum length bounds the indices of all starts in a bounded window. |
| `transverse` · 3.2 | Proved. Rational independence of heights identifies each integer displacement after inflation. Section 2 balance and contraction give a uniform geometric bound on consecutive projected prefixes. Completeness in Euclidean norm gives the limit, its height zero, and the claimed tail and total bounds. |
| `vertexChange` · 3.3 | Proved. Subtract the interval count from the difference of the two depth-j prefixes. Its height identifies it with an inflated displacement between two depth-j starts. Its projection tends to zero by balance and contraction. |
| `torusPhase` · 3.4 | Proved. Changing ground vertex adds an integer vector before reduction. At any depth-j start the corresponding ground prefix is empty. These starts give uniform torus approximations, yielding continuity and both equivariances, including at a supertile boundary. |
| `solenoidData` | Proved. The closed inverse limit inherits compactness and metrizability. The frequency eigenvector equation puts the continuous additive flowline in it. The advance map is an additive automorphism with continuous coordinate-deletion inverse. |
| `phaseMap` · 3.5 | Proved. Coordinate identities give continuity and equivariance. A finite cylinder pulls back to an open condition at its largest index. The given Kronecker theorem makes every orbit dense there. The image is compact, nonempty and contains an entire orbit, which proves surjectivity. |
| `samePhase` · 3.6 | Proved. Equal torus classes give an integer difference vector. Height gives the exact displacement, rational independence gives uniqueness, and the two transverse bounds give the constant 2C. Coordinate bounds give a finite integer box for each window. Exact tile recovery holds at every signed depth. |

## Adversarial audit

- **Quotient and measure.** A continuous quotient of a compact strip alone would not prove Hausdorff separation. In any bounded offset neighborhood, only finitely many graphs of changes of mark meet the equivalence relation. This makes its complement open and separates distinct tilings. The half-open fundamental domain has a measurable inverse section. Normalization follows by summing cylinder masses times roof lengths. Invariance follows by moving the extra upper fiber interval to the lower interval over the shifted word. For uniqueness, lifting an arbitrary invariant probability by counting all representatives produces translation-invariant vertical marginals. A strip shorter than the minimum roof gives local finiteness. Haar uniqueness yields a product with Lebesgue measure, and reindexing makes its finite base measure shift invariant. Normalizing the two probabilities fixes the scalar.
- **Supertile boundaries.** The proof transports a start at a fixed depth. The set of tilings having a start of its label in a prescribed open interval is open in the quotient. An approximating tiling can therefore supply a nearby start. At that start half-open ownership gives an empty prefix exactly. The transverse bound controls both torus errors uniformly before the depth increases.
- **Exact tile recovery.** At a fixed signed depth, recover the given label separately in each sequence by choosing nearest starts in a bounded window. Both starts converge to the limiting start. Equal phases put their difference eventually in a fixed finite set. The nonzero part of that set is closed and misses zero, forcing eventual equality.
- **Finding.** These passages close under the existing hypotheses and definitions. No additional recognizability, unique-parent, unimodularity or boundary-exclusion assumption was needed.

## Interfaces and trust

Compared compiled Lean expression hashes against commit `287f2ea`. All 32 public declaration types matched, as did the bodies of all 22 public definitions and abbreviations. Sections 4–7 rebuilt unchanged, including the verified Section 6 consumers. No new axiom was introduced. The 19 remaining source placeholders are in Sections 2 (4), 4 (6), 5 (4) and 7 (5).

Lean produced the following `#print axioms` output, with line wrapping condensed.

```text
'Pisot.samePhase' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound, Pisot.External.cylinderFrequencies, Pisot.External.primitiveShift]
'Pisot.phaseMap' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound, Pisot.External.cylinderFrequencies, Pisot.External.kronecker, Pisot.External.primitiveShift]
'Pisot.torusPhase' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound, Pisot.External.cylinderFrequencies, Pisot.External.primitiveShift]
```

Tracing each of the three results found the same four project declarations directly using `sorryAx`, in Section 2, namely `primitivity`, `independent`, `balance` and `contraction`.

## Phase 2C

**Section 4, high effort.** Start with `rankExists` and `families`. Use exact recovery from 3.6 for closedness on the common-phase locus. In `localPair` and `matching`, check that the extra inflation depth and matching constants are uniform over all families and windows.

## Git checkpoint

The checkpoint is based on `287f2ea` and includes the Section 3 proofs, this summary and the general `*.bundle` ignore rule. The intended remote branch is `origin/main`.

Staging in the project checkout stopped at `.git/index.lock` with `Operation not permitted`. The push was therefore never reached. The single checkpoint is packaged as branch `main` in `PHASE2B.bundle`, a fast-forward from the Phase 2A tip. The bundle is excluded from Git. From the project root, run this single command to import and push. The guards require a clean index and a fast-forward, and the mixed reset preserves working files.

```sh
git fetch ./PHASE2B.bundle refs/heads/main && git diff --cached --quiet && git merge-base --is-ancestor HEAD FETCH_HEAD && git reset --mixed FETCH_HEAD && git push origin main
```
