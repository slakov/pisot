# Pisot substitution conjecture · Phase 1

**All 29 numbered results have Lean interfaces.** Start with [Statement.lean](Pisot/Statement.lean). It gives the two closed propositions without importing a section proof or a literature axiom. The proof obligations are in [Sec7_MainTheorem.lean](Pisot/Sec7_MainTheorem.lean). Mathematical verification remains open.

## Build and trust boundary

| Check | Result |
|---|---|
| Manuscript | `pisot.tex`, SHA-256 `b89cd5ed5033c53a09b81c11abd691f6b15f8f41fae98e7e5445842ba9f16bfd` |
| Local toolchain | Lean 4.24.0, arm64 macOS, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. Lake 5.0.0-src+797c613 |
| Mathlib | `v4.24.0`, commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, locked in `lake-manifest.json`. `lake exe cache get` succeeded using compiled artifacts |
| Default build | `lake build` succeeded, zero errors, 36 expected proof-placeholder warnings, zero other warnings |
| Project sources | 13 Lean files including the root import. Five project axioms, all in [ExternalAxioms.lean](Pisot/ExternalAxioms.lean) |
| Proof inventory | 28 numbered internal proofs and eight unnumbered manuscript assertions use one `sorry` each. The 29th numbered result is the cited BSW criterion |

The eight additional obligations expose suspension geometry, hierarchy compactness and inversion, marked-vertex counts, solenoid structure, existence of an attained positive rank, lift domains and finiteness, cancellation at the two cuts, and finiteness below a height for one-sided series. Definitions that select a lift of inflation or the family rank point to their specifying existence theorem.

Lean's `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for both **proposition definitions**. The declarations `Pisot.pisot` and `Pisot.transposedLetters` also report `sorryAx`. Actual theorem-to-theorem proof dependencies can be audited once proofs replace the placeholders.

## Module and dependency map

| File under `Pisot/` | Contents |
|---|---|
| `Words`, `Dynamics`, `Statement` | Row incidence, Pisot condition, language, tagged LCS, edge action, suspension and complex L² spectra, then Theorems 1–2. Theorem 1 explicitly requires existence of a positive roof and a unique shift probability and asserts that the suspension measure is invariant and normalized. Both theorems include the one-letter case. |
| `Intro_EditExponent` | Independent branch from `Words`. Edit diameter and upper edit exponent from §1. |
| `Geometry`, `ExternalAxioms` | Raw tile operations, legal patches, FLC and coincidence for periodic test tilings, then the five literature interfaces below. |
| `Sec2_PerronBalance` | 2.1 primitivity, 2.2 rational independence and aperiodicity, 2.3 Euclidean contraction, 2.4 all three balance inequalities. |
| `Sec3_TilingsPhases` | 3.1 parents, 3.2 transverse limit, 3.3 vertex change, 3.4 torus phase, 3.5 solenoid phase, 3.6 both same-phase assertions. |
| `Sec4_MatchingFamilies` | 4.1 maximal families, 4.2 cell configurations, 4.3 agreement classes, 4.4 local pairing, 4.5 three uniform matching estimates. |
| `Sec5_LatticeCycles` | 5.1 all substitution identities, 5.2 decay for the geometrically constructed difference cycles. |
| `Sec6_SpanAnnihilator` | 6.1 fraction-field span, 6.2 weighted factor, 6.3 periodicity, 6.4 vanishing, 6.5 boundary terms, 6.6 one-sided independence. |
| `Sec7_MainTheorem` | 7.1 denominator, 7.2 imported BSW criterion, 7.3 flow spectrum, 7.4 roof conjugacy, proof obligations for Theorems 2 and 1. |

Sections 2–7 import their predecessor. Section 2 imports the literature interfaces. Section 7 also imports the main statements. The root `Pisot.lean` builds both Section 7 and the edit-exponent branch.

## Complete external axiom audit

The pinned Mathlib source was searched for matrix Perron–Frobenius theory, substitution dynamics, torus orbit density and substitution tiling criteria. Exact source numbering is recorded wherever the manuscript supplies it.

| Axiom | Source, role and interface check |
|---|---|
| `perronFrobenius` | Lemma 2.1 names Perron–Frobenius without a bibliographic entry or theorem number. The interface requires reachability, a positive root and strict dominance over distinct eigenvalues. It yields primitivity and positive lengths. The argument from rational polynomial irreducibility to reachability and dominance remains internal. Mathlib supplies characteristic polynomials, with no matching PF interface located. |
| `primitiveShift` | Queffélec, *Substitution Dynamical Systems—Spectral Analysis*, 2nd ed. (2010), §1 citation without a theorem number. Given primitivity and growth greater than one, supplies dense integer orbits and exactly one invariant Borel probability. Mathlib's general minimality and ergodic APIs do not identify this substitution language. |
| `cylinderFrequencies` | Durand–Host–Skau (1999) and Queffélec (2010), cited together after 2.1 without theorem numbers. Gives positivity, normalization and the transpose eigenvector equation for the actual cylinder masses. The rational independence of these masses is an internal obligation. No direct substitution-frequency result was located. |
| `kronecker` | Lemma 3.5 names Kronecker's theorem without a bibliographic entry or theorem number. Rational independence of the velocity gives dense **real-time** range in a finite product of circles. Mathlib's `AddCircle.denseRange_zsmul_coe_iff` treats integer multiples on one circle. Density on the inverse limit remains internal. |
| `periodicTilingCriterion` | Barge–Štimac–Williams (2013), Theorem 3.1, used as Lemma 7.2. The one-dimensional interface tests a consecutive legal word of positive geometric length, an irrational translation-to-period ratio, and dense eventual coincidence in tile interiors. Primitivity, aperiodicity and FLC are explicit. The repeated test patch lives in the ambient tile space. No Mathlib tiling-spectrum criterion was located. [Published article](https://doi.org/10.3934/dcds.2013.33.579) |

The §3 suspension-measure formula remains a proof obligation. Walters' spectral interpretation, the introductory historical results, BSW Lemma 5.8 and the related Kellendonk–Lenz theorem serve as exposition or comparisons. None supplies a step through an additional axiom.

## Skeptical referee findings

1. **Phase continuity and exact tile recovery** (`le:transverse`, `le:torus-phase`, `le:samephase`). At a supertile boundary the tile covering a *fixed* real point can change along a convergent sequence. The proof must transport the mark with the finite ancestor patch at fixed depth, then use a uniform tail estimate before increasing depth. Ordinary convergence of the two start positions alone never gives equality. The finite same-phase offset set supplies that step.
2. **Maximal rank and pairing** (`le:families`, `le:localpair`, `le:match`). The maximum is over all phases. One needs nonemptiness and a uniform integer bound before selecting an attained rank. Closedness of total disjointness uses persistence of a shared tile *inside the common-phase locus*. For local pairing the extra inflation depth is fixed after taking a joint subsequence. For matching the exponent and constants precede the choice of families and interval.
3. **Signed periodicity** (`le:weighted-factor`, `le:periodic`, `le:descent`). Opposite contributions at the same position can cancel. Finiteness of positions alone gives no control over disappearing weights. The interface records signed weights after summation. The proof must use the larger test window to recover closed-window records by vague convergence, obtain relatively dense atoms uniformly, then propagate exact agreement through both neighboring atoms. A common period across all phases would exceed the stated conclusion.
4. **One-sided series** (`le:boundary-terms`, `le:onesided`). There is no unrestricted specialization of arbitrary lattice-indexed coefficient lists to one variable. For the chosen positive integer direction, monotone growth along each of finitely many retained rows gives finite fibers and a lower bound. Phase 2 must establish both before pushing an identity forward or cancelling powers of $1-z$. Equal initial vertices contribute with multiplicity and the same negative sign.
5. **Uniform division** (`le:denominator`, `th:cycle`). A least-height term is unique by rational independence. The cutoff needs $m\delta>L$, strictly, because the upper strip endpoint is included. The Lean constant precedes the system with the prescribed lengths, depth and input chain. The singleton support case requires its own argument. The factor two in Theorem 2 is a separate equality of unmatched edge counts and tagged deletions.
6. **Spectral passage** (`le:bsw`, `pr:flow`, `le:roof`, `th:pisot`). The test word is legal even when its bi-infinite repetition is outside the hull. Null endpoints cost no length but do matter for pointwise coincidence. For roof change, bounded two-sided sums justify the supremum. Both directions must be Borel on the half-open fundamental domains. The target carries the image measure. Its projection to the shift and the reducing L² subspace still require proof.
7. **Manuscript defect.** Line 131 refers to `sec:nakaishi`. This source has no such label or section, so its promised discussion of Nakaishi's Proposition 5 cannot be audited here. The reference does not occur in the deduction of either main theorem.

I found no counterexample to a numbered statement during translation. The highest-risk mathematical implications above remain unproved.

## Phase 2 execution and cost plan

**Start in `Sec6_SpanAnnihilator` with Lemma 6.3 (`le:periodic`).** Its statement quantifies over an arbitrary compact metrizable abelian group and has no substitution hypotheses. It can therefore be tested before proving any geometry. Then formalize 6.2 against that exact interface and 6.5–6.6 against the coefficient-list definitions.

| Tier | Numbered results | Staffing and acceptance check |
|---|---|---|
| A · routine | 2.2, 5.1, 7.1 | Low/medium effort once the structural inputs are available. Check transposes, coefficient signs, normalization and the strict cutoff. |
| B · Mathlib integration | 2.1, 2.3–2.4, 3.1–3.3, 3.5, 4.2–4.3, 5.2, 6.4, 7.2–7.3 | Medium effort. Budget separately for quotient topology, matrix norms, finite patches and source-hypothesis checks. 7.2 needs an interface review. Its external proof is outside the paper. |
| C · high mathematical risk | 3.4, 3.6, 4.1, 4.4–4.5, 6.1–6.3, 6.5–6.6, 7.4, Theorems 1–2 | Frontier/high effort. Review compactness and uniformity arguments independently. For 6.1 audit spans over the fraction field. For Theorem 1 check the spectral factor passage after roof change. |

Prioritize Tier C reasoning on the interfaces between Sections 3–4 and 5–6. Tier A algebra and the Tier B prerequisites can be developed independently once their types are agreed. A monetary estimate would require model rates and observed throughput for the first Tier C proof.
