import Pisot.Dynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Pisot
open MeasureTheory

/-! Closed propositions for independent review. The two proof obligations are in Sec7_MainTheorem. -/
/-- Theorem 1 [th:pisot]. Both spectra, for every positive normalization of the Perron roof. -/
def PisotConjecture : Prop := ∀ {d : ℕ} [NeZero d] (σ : Subst d) (ρ : ℝ), IrredPisot σ ρ →
    (∃ h, Lengths σ ρ h) ∧ (∃! ν, ShiftProbability σ ν) ∧
    ∀ ν, ShiftProbability σ ν → ShiftSpectrum σ ν ∧ ∀ h, Lengths σ ρ h →
      FlowProbability (suspMeasure ν h) ∧ FlowSpectrum (suspMeasure ν h)
/-- Theorem 2 [th:cycle, eq:goal]. The constants precede both letters and the depth. -/
def TransposedEstimate : Prop := ∀ {d : ℕ} [NeZero d] (σ : Subst d) (ρ : ℝ),
    IrredPisot σ ρ → ∀ h : Fin d → ℝ, Lengths σ ρ h →
    ∃ C ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ a b : Fin d, a ≠ b → ∀ k : ℕ,
      2 * aligned σ h a b k = edgeNorm ((push σ)^[k] (square a b)) ∧
      edgeNorm ((push σ)^[k] (square a b)) ≤ C * ρ ^ ((1-ε)*(k:ℝ))
end Pisot
