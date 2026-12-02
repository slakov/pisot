import Pisot.ExternalAxioms
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Pisot
open MeasureTheory
variable {d : ℕ}
/-- §2 after the one-letter reduction [sec:psc-setting]. The only standing data. -/
structure Setting (d : ℕ) where
  two : 2 ≤ d
  σ : Subst d
  ρ : ℝ
  hp : IrredPisot σ ρ
  h : Fin d → ℝ
  hl : Lengths σ ρ h
  ν : Measure (Omega σ)
  hv : ShiftProbability σ ν
/-- Lemma 2.1 [le:primitive], independently of the choice of roof or measure. -/
theorem primitivity [NeZero d] (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ) :
    Primitive σ ∧ IsUnit ((matrix σ).map fun n => (n : ℚ)) ∧ 0 < ρ ∧
    (((matrix σ).map fun n => (n : ℂ)).charpoly).IsRoot ρ ∧
    ∀ z : ℂ, (((matrix σ).map fun n => (n : ℂ)).charpoly).IsRoot z → z ≠ ρ → ‖z‖ < ρ := by
  sorry
variable (S : Setting d)
/-- Lemma 2.2 [le:independent]. Both independent tuples and absence of periodic sequences. -/
theorem independent : LinearIndependent ℚ S.h ∧ LinearIndependent ℚ (freq S.ν) ∧
    ∀ x : Omega S.σ, ∀ n : ℤ, shift S.σ n x = x → n = 0 := by
  sorry
/-- §2 before Lemma 2.3 [le:contraction]. Minimum positive tile length. -/
def minTile := (Finset.univ : Finset (Fin d)).inf' (Finset.univ_nonempty_iff.mpr
  ⟨⟨0, by have := S.two; omega⟩⟩) S.h
/-- §2 before Lemma 2.3 [le:contraction]. Counts per unit geometric length. -/
def unitFreq (i : Fin d) := freq S.ν i / meanRoof S.ν S.h
/-- §2 before Lemma 2.3 [le:contraction]. Linear height on real columns. -/
def height (v : Fin d → ℝ) := ∑ i, S.h i * v i
/-- §2 before Lemma 2.3 [le:contraction]. The real frequency line. -/
def frequencyLine := Set.range (fun t : ℝ => t • unitFreq S)
/-- §2 before Lemma 2.3 [le:contraction]. The contracting hyperplane E. -/
def hyperplane : Set (Fin d → ℝ) := {v | height S v = 0}
/-- §2 before Lemma 2.3 [le:contraction]. Projection along the frequency line. -/
def proj (v : Fin d → ℝ) : Fin d → ℝ := v - height S v • unitFreq S
/-- §2, Lemma 2.3 [le:contraction]. Euclidean norm (the function-space norm would be sup). -/
def euclid (v : Fin d → ℝ) := Real.sqrt (∑ i, v i ^ 2)
/-- §2, Lemma 2.3 [le:contraction]. Operator norm estimate in pointwise form. -/
def Contracts (θ : ℝ) := 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, ∀ j : ℕ, ∀ v : Fin d → ℝ,
  euclid ((((matrix S.σ).map fun n => (n : ℝ)).transpose ^ j).mulVec (proj S v))
    ≤ C * θ^j * euclid v
/-- Lemma 2.3 [le:contraction]. Exponential contraction. -/
theorem contraction : ∃ θ, Contracts S θ := by sorry
/-- Lemma 2.4 [le:balance]. All three bounds with one uniform constant. -/
theorem balance : ∃ C : ℝ, ∀ w, Legal S.σ w →
    euclid ((fun i => (ab w i : ℝ)) - lengthH S.h w • unitFreq S) ≤ C ∧
    euclid ((fun i => (ab w i : ℝ)) - (w.length : ℝ) • freq S.ν) ≤ C ∧
    |lengthH S.h w - meanRoof S.ν S.h * w.length| ≤ C := by sorry
end Pisot
