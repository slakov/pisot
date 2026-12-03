# Pisot · Phase 2D

**All five Section 7 proofs are complete.** Lean checks both main theorems against their Phase 1 statements. Their dependencies are the three standard Lean axioms and the literature axioms listed below.

## Build, axiom and verification status

| Check | Result |
|---|---|
| Toolchain | Lean 4.24.0, Lake 5.0.0-src+797c613, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| `lake build Pisot.Sec7_MainTheorem` | 2,723 jobs, 0 warnings, 0 errors |
| `lake build` | 2,726 jobs, 0 warnings, 0 errors |
| Fresh build of all 13 project modules with only pinned dependency caches | 2,726 jobs, 0 warnings, 0 errors. All five axiom reports reproduced byte for byte |
| Project Lean sources | 13 files, including the root import. Zero occurrences of `sorry`, `admit` or `sorryAx` |
| Project axiom declarations | Exactly five, all in `Pisot/ExternalAxioms.lean`. Zero elsewhere |
| Protected files | The five foundational modules, Sections 2–6, the manuscript, build pins and ignore rules match the Phase 2C checkpoint byte for byte |
| Interface comparison | A separate build of Phase 1 commit `dcb41f885700cdeff2c8b8276ecdbeef35a4baf4` produced identical compiled expression hashes for every entry below |

### Exact output of `lake env lean`

```text
'Pisot.pisot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Pisot.External.cylinderFrequencies,
 Pisot.External.kronecker,
 Pisot.External.periodicTilingCriterion,
 Pisot.External.perronFrobenius,
 Pisot.External.primitiveShift]
'Pisot.transposedLetters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Pisot.External.cylinderFrequencies,
 Pisot.External.kronecker,
 Pisot.External.perronFrobenius,
 Pisot.External.primitiveShift]
'Pisot.pureTiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Pisot.External.cylinderFrequencies,
 Pisot.External.kronecker,
 Pisot.External.periodicTilingCriterion,
 Pisot.External.perronFrobenius,
 Pisot.External.primitiveShift]
'Pisot.changeRoof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Pisot.External.cylinderFrequencies,
 Pisot.External.perronFrobenius,
 Pisot.External.primitiveShift]
'Pisot.denominator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Pisot.External.cylinderFrequencies,
 Pisot.External.perronFrobenius,
 Pisot.External.primitiveShift]
```

### Compiled expression hashes

Both builds used the pinned Lean and Mathlib versions. The audit imported each build's compiled Section 7 module and evaluated `hash c.type` and, for definitions, `hash i.value`. The table covers both definitions in `Statement.lean`, all five declarations in `ExternalAxioms.lean`, and the seven public Section 7 declarations. Each number is the common baseline and final value. A dash denotes an axiom or a theorem whose proof body was outside the comparison.

| Declaration in `Pisot` | Type hash | Definition body hash |
|---|---:|---:|
| `PisotConjecture` | 3944470172 | 3112846429 |
| `TransposedEstimate` | 3944470172 | 3129765940 |
| `External.perronFrobenius` | 272559518 | - |
| `External.primitiveShift` | 634445826 | - |
| `External.cylinderFrequencies` | 2521827656 | - |
| `External.kronecker` | 2571658025 | - |
| `External.periodicTilingCriterion` | 2311582832 | - |
| `denominator` | 2787894309 | - |
| `transposedLetters` | 967921811 | - |
| `pureTiling` | 3463800477 | - |
| `roofSum` | 4216071773 | 1983476447 |
| `transfer` | 3901763222 | 3573110016 |
| `changeRoof` | 2843692516 | - |
| `pisot` | 2190535831 | - |

## Theorem-by-theorem outcomes

| Declaration | Checked proof |
|---|---|
| `denominator` · Lemma 7.1 | Picks a least-height support point, isolates its coefficient, and iterates a finite-strip estimate. One constant works for every setting with the prescribed roof, every depth, and every chain in the closed strip. |
| `transposedLetters` · Theorem 2 | Clears a common Laurent denominator from the finite fraction-field representation of the square cycle. Semilinearity, decay and division yield the bound. Injective lattice height and strict ordering of tags give the exact edit-distance identity. The maximum over letter pairs is finite. |
| `pureTiling` · Proposition 7.3 | In the one-letter case, identifies the hull with a circle and applies Fourier completeness. In larger dimension, constructs a legal adjacent pair, proves the translation ratio irrational, proves dense eventual interior coincidence, and applies the periodic-tiling criterion. |
| `changeRoof` · Lemma 7.4 | Two-sided balance bounds the signed roof sums. Their negated supremum is measurable and satisfies the cocycle identity for every integer shift. Adding or subtracting this transfer on representatives gives a measurable equivalence, exact flow intertwining, and an invariant image probability. |
| `pisot` · Theorem 1 | Assembles a positive roof and unique shift probability, proves both conclusions for each permitted normalization, and derives shift spectrum from the constant-roof time map via the adjoint of the base pullback. |

## Adversarial audit findings

1. **The upper strip endpoint counts.** If the support contains more than one term, let $a$ be its unique least-height point and $δ>0$ the gap to the second point. The proof uses $mδ>L$. The coefficient norm below height $nρ^kδ$ obeys the recursion $K_0=0$, $K_{n+1}=(1+rK_n)/|D(a)|$, where $r$ is the sum of the other absolute coefficients. Unrolling gives the finite geometric sum. For singleton support the proof uses one strip and obtains $1/|D(a)|$. When no setting has the prescribed roof, $K=0$ suffices.
2. **The factor of two is exact at every depth, including zero.** A positive roof orders each path's tags strictly by height. Filtering one list to the tags in the other gives a common sublist of maximal length. Rational independence identifies equal physical tags with equal lattice edges. Summing absolute coefficient differences counts each unmatched edge once across both paths, giving twice the defined edit distance.
3. **One letter requires a separate probability argument.** A shift probability supplies a point of the subsingleton base and equals its Dirac mass. For a roof of length $b>0$, the hull is homeomorphic to $ℝ/bℤ$. The specified normalized suspension measure maps to probability Haar measure. This proves flow invariance and makes the Fourier completeness theorem applicable to precisely this measure. The identity shift has every nonzero $L^2$ function as an eigenfunction of eigenvalue one.
4. **The periodic test uses actual interiors.** Aperiodicity gives a legal adjacent unequal pair. The two repeated patches furnish the words in opposite orders on every translated period. If an open window has no common interior, unmatched closed tiles and finitely many starts cover it. The starts have zero Lebesgue measure. After rescaling, the upper bound tends to zero, contradicting positive window length. The formal application uses a positive inflation depth and works when the window starts at a period boundary. The external input is Barge–Štimac–Williams, Theorem 3.1. [Published article](https://doi.org/10.3934/dcds.2013.33.579)
5. **The roof conjugacy includes boundary points and negative indices.** The negative-index estimate comes from the legal block starting at the negative index. Taking the supremum after shifting its integer index gives the transfer identity for every integer. The forward map uses the original half-open Borel section. For the inverse, the floor of $s/b$ gives the unique reindexing into $[0,b)$. Measurability of the canonical base sequence is checked letter by letter on separate sets for zero and positive offset, using open tile-occurrence tests. Thus both maps are Borel and inverse on every hull point. The target carries the image probability.
6. **Projection of eigenfunctions can give zero.** The time-$b$ map advances the normalized base sequence by one shift. The projected probability is shift invariant, so uniqueness identifies it with the original base measure. If $J$ denotes pullback of base functions, $J$ is an isometry and $J^*J=I$. The proof uses $J^*$ to express the orthogonal projection $JJ^*$ in base coordinates. Intertwining follows by testing inner products and using surjectivity of the invertible base shift operator. The adjoint sends each flow eigenfunction to a shift eigenfunction or zero, and its surjectivity gives density of their span.

These checks closed every Section 7 obligation. The formal result retains the Phase 1 trust boundary of five explicitly declared literature inputs.

## Git checkpoint

The checkpoint is based on `1deeba7c3eb8fc4cef8ebf71119dcc0d4456d014` and contains exactly `Pisot/Sec7_MainTheorem.lean` and this report. The destination is `origin/main`.

Staging in the project checkout failed when Git tried to create `.git/index.lock` with `Operation not permitted`. The chained commit and push stopped there. A writable local clone supplied one commit on `main`, packaged in `PHASE2D.bundle` with the base commit as its prerequisite. The existing `*.bundle` rule excludes it from the commit. Verification covers the parent, fast-forward, changed paths, and byte-for-byte contents of both files.

Run this single command in a local terminal to import the checkpoint and push it. The mixed reset preserves working files. The preceding guards require the correct branch, a clean index and a fast-forward.

```sh
cd /Users/perdixin/Documents/pisot && test "$(git branch --show-current)" = main && git diff --cached --quiet && git fetch ./PHASE2D.bundle refs/heads/main && git merge-base --is-ancestor HEAD FETCH_HEAD && git reset --mixed FETCH_HEAD && git push origin main
```
