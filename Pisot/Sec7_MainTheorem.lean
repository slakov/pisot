import Pisot.Sec6_SpanAnnihilator
import Pisot.Statement

noncomputable section
namespace Pisot
open MeasureTheory Set
variable {d : ℕ} (S : Setting d)
/-- Lemma 7.1 [le:denominator]. Uniform in k and all chains in the closed initial height strip. -/
theorem denominator (h : Fin d → ℝ) (D : Laurent d) (hD : D ≠ 0) (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, ∀ S : Setting d, S.h = h → ∀ k : ℕ, ∀ w : Chain d,
      (∀ i p, w i p ≠ 0 → ht S p ∈ Icc 0 (S.ρ^k*L)) →
      edgeNorm w ≤ K*edgeNorm (twist S.σ k D • w) := by sorry
/-! Lemma 7.2 [le:bsw] is External.periodicTilingCriterion. -/
/-- Proposition 7.3 [pr:flow], including the one-letter case. -/
theorem pureTiling [NeZero d] (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ)
    (h : Fin d → ℝ) (hl : Lengths σ ρ h) (ν : Measure (Omega σ)) (hv : ShiftProbability σ ν) :
    FlowSpectrum (suspMeasure ν h) := by sorry
/-- §7, Lemma 7.4 [le:roof]. Signed Birkhoff sums for every integer, including negative times. -/
def roofSum (x : Omega S.σ) (n : ℤ) := start S.h x n - n*meanRoof S.ν S.h
/-- §7, Lemma 7.4 [le:roof]. Transfer function; boundedness and its coboundary equation are asserted below. -/
def transfer (x : Omega S.σ) := -sSup (range (roofSum S x))
/-- Lemma 7.4 [le:roof]. Explicit Borel conjugacy for all times and its transported probability. -/
theorem changeRoof :
    let b := meanRoof S.ν S.h
    let h' : Fin d → ℝ := fun _ => b
    (∃ C : ℝ, ∀ x n, |roofSum S x n| ≤ C) ∧ Measurable (transfer S) ∧
    (∀ x, transfer S (shift S.σ 1 x) - transfer S x = S.h (x.1 0) - b) ∧
    ∃ F : Hull S.σ S.h ≃ᵐ Hull S.σ h',
      (∀ x s, F (suspend S.σ S.h (x,s)) = suspend S.σ h' (x,s+transfer S x)) ∧
      (∀ P t, F (flow t P) = flow t (F P)) ∧
      FlowProbability (Measure.map F (suspMeasure S.ν S.h)) := by sorry
/-- Theorem 2 [th:cycle, eq:goal]. Proof obligation for the referee-facing statement. -/
theorem transposedLetters : TransposedEstimate := by sorry
/-- Theorem 1 [th:pisot]. Proof obligation for the referee-facing statement. -/
theorem pisot : PisotConjecture := by sorry
end Pisot
