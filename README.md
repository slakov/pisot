# The Pisot substitution conjecture via edit exponents

**Andrew Best and Yuval Peres** · [Manuscript](pisot.tex) · [Formal statements](Pisot/Statement.lean)

[![Lean verification](https://github.com/slakov/pisot/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/slakov/pisot/actions/workflows/ci.yml)

Lean checks **28 internal numbered proofs** in Sections 1–7, with **0 `sorry`s, 0 build warnings and 5 explicit literature axioms**. The 29th numbered result, Lemma 7.2, is one of those five inputs. Section 8 of the draft, a discussion of Nakaishi’s preprint independent of the proof, was excluded before formalization. The manuscript still contains a forward reference to that section.

| Reproduction pin | Value |
|---|---|
| `pisot.tex` SHA-256 | `b89cd5ed5033c53a09b81c11abd691f6b15f8f41fae98e7e5445842ba9f16bfd` |
| [Lean toolchain](lean-toolchain) | Lean 4.24.0 |
| [Mathlib lockfile](lake-manifest.json) | `v4.24.0` at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |

## What Lean checked

Write $M_{ij}$ for the number of copies of letter $j$ in the image of $i$. The common hypothesis is that the characteristic polynomial of $M$ is irreducible over $\mathbb Q$ and has a real Pisot root $\rho>1$. A Pisot root is an algebraic integer whose other conjugates have modulus less than one. The alphabet is finite and nonempty. Primitivity is derived in Lemma 2.1.

| Closed statement | Mathematical conclusion |
|---|---|
| [Theorem 1 · `PisotConjecture`](Pisot/Statement.lean#L10) | A positive Perron length vector and a unique shift-invariant probability exist. The two-sided substitution shift has pure point spectrum for this probability. For every positive normalization of the Perron lengths, the tiling flow preserves its suspension probability and has pure point spectrum. Here pure point means that the eigenfunctions span a dense subspace of complex $L^2$. |
| [Theorem 2 · `TransposedEstimate`](Pisot/Statement.lean#L15) | Fix Perron lengths $h$. For some finite $C$ and $0<\varepsilon<1$, every distinct pair $a,b$ and every $k\geq0$ satisfy $2A_k(a,b)=\lVert\sigma_*^k c_{ab}\rVert_1\leq C\rho^{(1-\varepsilon)k}$. The words compared are $\sigma^k(ab)$ and $\sigma^k(ba)$. A match requires both the same letter and the same geometric starting position. |

Lean’s kernel checks every internal deduction in the formal proof through Sections 2–7, including the applications that yield both main theorems. A human referee has two mathematical checks to make.

1. **Read the definitions and conclusions against the manuscript.** Check the row convention, Pisot hypothesis, tags and half edit distance in [Words](Pisot/Words.lean), the shift, suspension measure and spectra in [Dynamics](Pisot/Dynamics.lean), the tiling and coincidence conventions in [Geometry](Pisot/Geometry.lean), and the hypotheses and quantifiers of both theorems in [Statement](Pisot/Statement.lean).
2. **Check the literature inputs at their stated generality.** The five declarations below are the full project-specific assumptions. Lean checks the hypotheses each time an input is applied. The identification of each declaration with its published mathematical result is the referee’s responsibility.

## External axiom audit

The manuscript names Perron–Frobenius and Kronecker without bibliographic locators. The corresponding rows give independent references. For the substitution results, the locators identify where to compare incidence and shift conventions.

| Declaration | What the proof assumes | Literature |
|---|---|---|
| [`perronFrobenius`](Pisot/ExternalAxioms.lean#L10) | For a reachable nonnegative incidence matrix, a positive eigenvalue strictly dominating every distinct eigenvalue gives a positive right eigenvector and a strictly positive matrix power. | A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), [Thm. 2.2.1(i), (iii) and the period criterion in §2.2](https://aeb.win.tue.nl/2WF02/spectra.pdf#page=32). |
| [`primitiveShift`](Pisot/ExternalAxioms.lean#L18) | For a primitive substitution with positive Perron lengths and growth greater than one, every two-sided shift orbit is dense and there is exactly one invariant probability. | M. Queffélec, *Substitution Dynamical Systems—Spectral Analysis*, 2nd ed., LNM 1294, Springer (2010), [§§5.2, 5.4, especially Thm. 5.6](https://doi.org/10.1007/978-3-642-11212-6). |
| [`cylinderFrequencies`](Pisot/ExternalAxioms.lean#L23) | Under the same hypotheses, the one-letter cylinder masses $f_i$ are positive, sum to one and satisfy $M^\top f=\rho f$. The transpose comes from counting images in rows. | Queffélec, [§5.4, letter and factor frequencies](https://doi.org/10.1007/978-3-642-11212-6). The manuscript also cites F. Durand, B. Host and C. Skau, [“Substitutional dynamical systems, Bratteli diagrams and dimension groups,” *ETDS* **19** (1999), 953–993](https://arxiv.org/abs/0807.3621). |
| [`kronecker`](Pisot/ExternalAxioms.lean#L29) | If the coordinates of $v$ are rationally independent, the real-time orbit $t\mapsto tv\bmod\mathbb Z^d$ is dense in the torus. | B. Hasselblatt and A. Katok, *A First Course in Dynamics*, Cambridge (2003), [Prop. 5.1.3](https://doi.org/10.1017/CBO9780511998188). |
| [`periodicTilingCriterion`](Pisot/ExternalAxioms.lean#L33) | In a primitive aperiodic tiling system of finite local complexity with Pisot inflation, repeat a legal patch of length $L>0$. If this periodic tiling and its translate by $v$ have dense eventual interior coincidence and $v/L$ is irrational, the legal tiling flow has pure point spectrum. | M. Barge, S. Štimac and R. F. Williams, [“Pure discrete spectrum in substitution tiling spaces,” *DCDS* **33** (2013), 579–597, Thm. 3.1](https://doi.org/10.3934/dcds.2013.33.579), specialized to dimension one. |

## Paper-to-Lean index

Each paper number opens the statement in the manuscript. Each declaration opens its proof or, for Lemma 7.2, its external interface.

| Paper | Result | Lean declaration |
|---|---|---|
| [Theorem 1](pisot.tex#L119) | Pisot substitution conjecture | [`Pisot.pisot`](Pisot/Sec7_MainTheorem.lean#L1203) |
| [Theorem 2](pisot.tex#L234) | Estimate for transposed letters | [`Pisot.transposedLetters`](Pisot/Sec7_MainTheorem.lean#L456) |
| [Lemma 2.1](pisot.tex#L314) | Primitivity | [`Pisot.primitivity`](Pisot/Sec2_PerronBalance.lean#L116) |
| [Lemma 2.2](pisot.tex#L335) | Rational independence | [`Pisot.independent`](Pisot/Sec2_PerronBalance.lean#L216) |
| [Lemma 2.3](pisot.tex#L374) | Contraction | [`Pisot.contraction`](Pisot/Sec2_PerronBalance.lean#L381) |
| [Lemma 2.4](pisot.tex#L391) | Balance | [`Pisot.balance`](Pisot/Sec2_PerronBalance.lean#L538) |
| [Lemma 3.1](pisot.tex#L481) | Existence of parents | [`Pisot.parents`](Pisot/Sec3_TilingsPhases.lean#L1078) |
| [Lemma 3.2](pisot.tex#L567) | The transverse coordinate | [`Pisot.transverse`](Pisot/Sec3_TilingsPhases.lean#L1440) |
| [Lemma 3.3](pisot.tex#L589) | Changing the vertex | [`Pisot.vertexChange`](Pisot/Sec3_TilingsPhases.lean#L1473) |
| [Lemma 3.4](pisot.tex#L614) | The torus phase under translation and inflation | [`Pisot.torusPhase`](Pisot/Sec3_TilingsPhases.lean#L1636) |
| [Lemma 3.5](pisot.tex#L672) | Phase map | [`Pisot.phaseMap`](Pisot/Sec3_TilingsPhases.lean#L1809) |
| [Lemma 3.6](pisot.tex#L704) | Tilings with the same phase | [`Pisot.samePhase`](Pisot/Sec3_TilingsPhases.lean#L1911) |
| [Lemma 4.1](pisot.tex#L765) | Families over each phase | [`Pisot.families`](Pisot/Sec4_MatchingFamilies.lean#L145) |
| [Lemma 4.2](pisot.tex#L852) | Finitely many cell configurations | [`Pisot.cellTypes`](Pisot/Sec4_MatchingFamilies.lean#L643) |
| [Lemma 4.3](pisot.tex#L883) | Agreement classes | [`Pisot.agreementClasses`](Pisot/Sec4_MatchingFamilies.lean#L718) |
| [Lemma 4.4](pisot.tex#L903) | Local pairing of the rows | [`Pisot.localPair`](Pisot/Sec4_MatchingFamilies.lean#L805) |
| [Lemma 4.5](pisot.tex#L940) | Matching under inflation | [`Pisot.matching`](Pisot/Sec4_MatchingFamilies.lean#L1212) |
| [Lemma 5.1](pisot.tex#L1030) | Substituting a path | [`Pisot.chainAction`](Pisot/Sec5_LatticeCycles.lean#L157) |
| [Lemma 5.2](pisot.tex#L1081) | Decay of a difference cycle | [`Pisot.decay`](Pisot/Sec5_LatticeCycles.lean#L928) |
| [Lemma 6.1](pisot.tex#L1118) | Span of the difference cycles | [`Pisot.spanCycles`](Pisot/Sec6_SpanAnnihilator.lean#L1502) |
| [Lemma 6.2](pisot.tex#L1164) | Dependence on the phase | [`Pisot.weightedFactor`](Pisot/Sec6_SpanAnnihilator.lean#L426) |
| [Lemma 6.3](pisot.tex#L1210) | Periodicity | [`Pisot.periodic`](Pisot/Sec6_SpanAnnihilator.lean#L663) |
| [Lemma 6.4](pisot.tex#L1256) | Vanishing of the weighted measure | [`Pisot.descent`](Pisot/Sec6_SpanAnnihilator.lean#L787) |
| [Lemma 6.5](pisot.tex#L1294) | The two boundary terms | [`Pisot.boundaryTerms`](Pisot/Sec6_SpanAnnihilator.lean#L1000) |
| [Lemma 6.6](pisot.tex#L1315) | Independence of the one-sided series | [`Pisot.oneSided`](Pisot/Sec6_SpanAnnihilator.lean#L1428) |
| [Lemma 7.1](pisot.tex#L1380) | Division on a bounded interval of heights | [`Pisot.denominator`](Pisot/Sec7_MainTheorem.lean#L110) |
| [Lemma 7.2](pisot.tex#L1459) | Periodic-tiling criterion | [`Pisot.External.periodicTilingCriterion`](Pisot/ExternalAxioms.lean#L33) |
| [Proposition 7.3](pisot.tex#L1475) | Pure point spectrum for the tiling flow | [`Pisot.pureTiling`](Pisot/Sec7_MainTheorem.lean#L934) |
| [Lemma 7.4](pisot.tex#L1520) | Changing the roof to its mean | [`Pisot.changeRoof`](Pisot/Sec7_MainTheorem.lean#L999) |

## Non-vacuity and Figure 1

The alphabet starts at $a=0$. Each characteristic polynomial below is computed from the actual substitution. The four hypothesis tests and both distance calculations use only the standard Lean foundations. [Sanity checks](Pisot/SanityChecks.lean)

| Substitution | Kernel-checked result |
|---|---|
| $a\mapsto aa$ | The characteristic polynomial is $X-2$ and $2$ satisfies the Pisot condition. |
| Fibonacci, $a\mapsto ab,\ b\mapsto a$ | $X^2-X-1$ is irreducible and $\varphi=(1+\sqrt5)/2$ satisfies the Pisot condition. With $h=(\varphi,1)$, Lean proves $A_0(a,b)=A_2(a,b)=2$. At depth two, `abaab` and `ababa` share exactly their first three tagged edges, so the distance is $(5+5)/2-3=2$. |
| Tribonacci, $a\mapsto ab,\ b\mapsto ac,\ c\mapsto a$ | $X^3-X^2-X-1$ is irreducible. A root $\rho\in(1,2)$ exists and every other conjugate has modulus less than one. This supplies a three-letter instance. |
| Thue–Morse, $a\mapsto ab,\ b\mapsto ba$ | The characteristic polynomial factors as $X(X-2)$, so every candidate $\rho$ fails the irreducibility hypothesis. |

The declarations `Pisot.Sanity.fib_spectrum` and `Pisot.Sanity.trib_spectrum` apply Theorem 1 directly to the two Pisot witnesses.

## Local reproduction

From a checkout with [elan](https://github.com/leanprover/elan) installed, run the following three commands. The default build includes the standalone sanity module. The core target `lake build Pisot` keeps its original import graph.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) checks both theorem types and prints their transitive axiom dependencies. The periodic-tiling criterion occurs only in the spectral theorem. The three unqualified names in each report are Lean’s standard foundations for propositional extensionality, classical choice and quotients.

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
```
