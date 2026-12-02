# Pisot · Phase 2C

**All 14 obligations have checked proofs. Sections 2–6 contain zero `sorry`s.** The full `lake build` succeeded in 2,690 jobs on Lean 4.24.0 and the pinned Mathlib revision `f897ebc`. The only five warnings came from the existing Section 7 placeholders. All three targeted builds passed with zero warnings in the target module.

| Section | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Remaining source `sorry`s | 0 | 0 | 0 | 0 | 0 | 5 |

## Proof outcomes

| Section | Obligation | Checked argument |
|---|---|---|
| 4 | `rankExists` | Select a tile covering zero in each row. Its label and start relative to a reference row inject the rows into a uniformly finite set. A singleton tuple witnesses positivity, and boundedness in ℕ gives an attained global maximum. |
| 4 | `families` | Common phase is closed. Exact recovery at a fixed depth makes a shared limit tile incompatible with eligibility along a convergent sequence. A shared parent tile has a common child, which gives backward invariance. The compact phase image contains a dense translation orbit. |
| 4 | `cellTypes` | Finite offsets bound cell lengths below and give a finite encoding of all row configurations. Relative covering tiles propagate under substitution. In the subdivision comparison, scaled parent endpoints remain vertices even when a child shares an endpoint. |
| 4 | `agreementClasses` | Successively shrink an open interval for each of the finitely many row pairs. Raise two agreement witnesses to a common depth and restrict both patches to the intersection to prove transitivity. Disjointness excludes a second representative on the same side. |
| 4 | `localPair` | Take a joint convergent subsequence of centered, inflated representatives. Exact recovery at a fixed additional depth turns a shared limit tile into agreement inside the original interval. Adding an unpaired row to the opposite family would exceed the global rank. |
| 4 | `matching` | A common agreement depth gives one matched child. Subdivision invariance and finite configurations give a single depth for every pair. Inverse inflation gives the interval estimate. A finite disjoint-cell length sum and induction in blocks give the volume estimate. |
| 5 | `chainAction` | Express substitution as a sum of twisted Laurent coefficients times paths. The path boundary telescopes to endpoint minus start. Rational invertibility makes transpose expansion injective on the integer lattice, preserving the coefficient norm at every iterate. |
| 5 | `liftData` | Equal ground phases give a preimage of every vertex offset under height. Each selected start belongs to a bounded interval expanded by the maximum tile length. Local finiteness by label gives a finite patch. |
| 5 | `differenceBoundary` | Index the selected tiles consecutively and telescope their lifted boundaries. The remaining monomials come from the start of the tile covering the lower cut and the **end** of the tile covering the upper cut. Each cut cancels by its own equality of covering-tile sets. |
| 5 | `decay` | Identify the pushed chain with the difference of two finite descendant sets. Check the coefficient formula and the three possible signed coefficients. Each surviving tile lies in the scaled window and meets only unmatched cells away from vertices. Disjoint interiors within each row give the norm estimate. |
| 2 | `primitivity` | The span of the powers of a coordinate vector is invariant and nonzero. Its restriction has the full irreducible characteristic polynomial as minimal polynomial, forcing full dimension. This gives reachability. The nonzero constant coefficient gives invertibility. The Pisot root and strict dominance supply the remaining inputs to the existing Perron–Frobenius axiom. Separability gives distinct complex roots for 2.3. |
| 2 | `independent` | A rational relation belongs to the kernel of a rational-linear functional invariant under the transpose action. Positivity makes the kernel proper, so irreducibility forces it to vanish. Apply this to both eigenvectors. A periodic orbit would give the unique shift probability rational cylinder masses, contradicting independence for $d\ge 2$. |
| 2 | `contraction` | Build a complex eigenbasis indexed by the distinct roots, choosing the unit-frequency vector at the Perron root. Projection kills that vector. Bounds on the other eigenvalues and the basis coordinate functionals give exponential decay, which is transferred to the specified Euclidean norm. |
| 2 | `balance` | Split each prefix into substituted complete letters and a bounded remainder. Induct with an arbitrary additional matrix power to sum the contraction losses uniformly. Subtract two prefixes for a legal word. Summing coordinates gives the length discrepancy and the count discrepancy with one common constant. |

## Adversarial audit

- **Uniformity in 4.4–4.5.** The subsequence is common to all representatives. Only after taking the limit does the proof fix the extra depth $j$. The recovered tile midpoint stays bounded in centered coordinates, so dividing by $\rho^{k_n+j}$ returns it to the original open interval. The uniform matching depth comes from the finite configuration set. The exponent and volume constant precede the family and window quantifiers.
- **Boundary cells in 4.5.** Enlarge the original closed window to outer ground vertices. Their scaled copies exclude protruding descendants from crossing the enlarged boundary. The added ground length is at most twice the maximum tile length. This also covers a singleton window. The proof bounds whole open cells in `badCells`.
- **Edge cancellation in 5.2.** Disjointness within a family prevents duplicate tiles at the same depth. Injective height identifies physical tiles with lifted edges at the chosen origin. If a surviving descendant had a parent covering either cut, that parent and its descendants would occur on both sides. If the opposite row contained the descendant in the window, its own parent would have been selected. The finite set of vertices in the window has zero length. These checks yield the admissible constant $2rC(1+u-l)/h_-$ for a fixed chain representation.
- **Reachability and contraction in §2.** The invariant-subspace argument applies Cayley–Hamilton to the restriction. For reachability, nonnegativity turns failure of positive reachability into vanishing of every power entry. For contraction, the eigenbasis estimate keeps its coordinate norms in the constant. The proof needs neither orthogonal eigenvectors nor a unimodular incidence matrix.

No mathematical gap or missing hypothesis surfaced in these 14 interfaces. The five existing literature axioms remain the project's external trust boundary.

## Interface and kernel checks

Compared compiled expression hashes with a separate build of baseline `ec0a97c`. All 124 declaration types checked across Sections 2–6 agreed, including the structure fields, constructors, recursors, and point-measure topology instance. The 68 public definition and abbreviation bodies and the topology instance body also agreed. The protected modules, manuscript, and pins are byte-identical to baseline. Section 7 rebuilt with its five existing warnings.

Lean's `#print axioms` output follows with line wrapping condensed.

```text
'Pisot.spanCycles' depends on axioms: [propext, Classical.choice, Quot.sound, Pisot.External.cylinderFrequencies, Pisot.External.kronecker, Pisot.External.perronFrobenius, Pisot.External.primitiveShift]
'Pisot.decay' depends on axioms: [propext, Classical.choice, Quot.sound, Pisot.External.cylinderFrequencies, Pisot.External.kronecker, Pisot.External.perronFrobenius, Pisot.External.primitiveShift]
'Pisot.matching' depends on axioms: [propext, Classical.choice, Quot.sound, Pisot.External.cylinderFrequencies, Pisot.External.kronecker, Pisot.External.perronFrobenius, Pisot.External.primitiveShift]
'Pisot.balance' depends on axioms: [propext, Classical.choice, Quot.sound, Pisot.External.cylinderFrequencies, Pisot.External.perronFrobenius]
```

## Section 7 handoff

| Obligation | Next proof step |
|---|---|
| `denominator` | Separate singleton support. For larger support use injective height to isolate a unique least term, and choose a strict cutoff beyond the closed strip endpoint. Keep the constant uniform in the setting and depth. |
| `pureTiling` | For the periodic-tiling criterion, construct the legal patch, the irrational ratio and dense coincidence in tile interiors. Handle the one-letter case separately from `Setting`. |
| `changeRoof` | Apply the third balance inequality at both signs of the integer index. Check reindexing in the supremum, measurability in both directions, and the transported measure. |
| `transposedLetters` | Combine the fraction-field span, denominator bound and decay with the exact factor between unmatched edges and tagged deletions. |
| `pisot` | Pass the constant-roof flow spectrum to the shift, including the invariant measure and the relevant closed subspace of $L^2$. |

## Git checkpoint

The four checkpoint files are the three proof modules and this report. The base is `ec0a97c045ab3d38d1802ef9995f94fab95d0fe8`. The destination is `origin/main`. The existing `*.bundle` rule excludes the transport bundle.

The checkout denied creation of `.git/index.lock` on the single staging attempt. The push was never reached. A writable local clone supplied one commit on `main`, packaged in `PHASE2C.bundle` with the base commit as its prerequisite. The import verification checks the parent, the fast-forward, and the contents of all four files.

Run this single command from the project checkout. The branch and clean-index guards protect the mixed reset, which preserves the working files.

```sh
test "$(git branch --show-current)" = main && git diff --cached --quiet && git fetch ./PHASE2C.bundle refs/heads/main && git merge-base --is-ancestor HEAD FETCH_HEAD && git reset --mixed FETCH_HEAD && git push origin main
```
