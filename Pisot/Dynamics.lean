import Pisot.Words
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential

noncomputable section
namespace Pisot
open MeasureTheory Set
variable {d : ℕ}
/-- §3, Lemma 3.1 [le:parents] setting. Signed displacement of vertex n from vertex zero. -/
def start (h : Fin d → ℝ) (x : ℤ → Fin d) : ℤ → ℝ
  | .ofNat n => lengthH h (block x 0 n)
  | .negSucc n => -lengthH h (block x (-((n:ℤ)+1)) (n+1))
/-- §3, Lemma 3.1 [le:parents] setting. A tile is determined by its start and label. -/
abbrev Tiles (d : ℕ) := Set (ℝ × Fin d)
/-- §3, Lemma 3.1 [le:parents] setting. Place the zeroth tile at minus s. -/
def layout (h : Fin d → ℝ) (x : ℤ → Fin d) (s : ℝ) : Tiles d :=
  {e | ∃ n : ℤ, e = (start h x n - s, x n)}
/-- §3, Lemma 3.1 [le:parents] setting. The legal hull as actual labeled tilings. -/
def Hull (σ : Subst d) (h : Fin d → ℝ) := {P : Tiles d // ∃ x : Omega σ, ∃ s, P = layout h x s}
/-- §3, Lemma 3.1 [le:parents] setting. Suspension quotient map to the hull. -/
def suspend (σ : Subst d) (h : Fin d → ℝ) (z : Omega σ × ℝ) : Hull σ h :=
  ⟨layout h z.1 z.2, z.1, z.2, rfl⟩
/-- §3, Lemma 3.1 [le:parents] setting. Final topology of the suspension quotient. -/
instance (σ : Subst d) (h : Fin d → ℝ) : TopologicalSpace (Hull σ h) :=
  TopologicalSpace.coinduced (suspend σ h) inferInstance
/-- §3, Lemma 3.1 [le:parents] setting. Borel sets of that topology. -/
instance (σ : Subst d) (h : Fin d → ℝ) : MeasurableSpace (Hull σ h) := borel _
/-- §3, Lemma 3.1 [le:parents] setting. The measurable structure is exactly the Borel structure. -/
instance (σ : Subst d) (h : Fin d → ℝ) : BorelSpace (Hull σ h) := ⟨rfl⟩
/-- §3, Lemma 3.1 [le:parents]. Translate each tile start by minus t. -/
def move (t : ℝ) (P : Tiles d) : Tiles d := {e | (e.1+t,e.2) ∈ P}
/-- §1, Theorem 1 [th:pisot]. The Perron tiling flow. -/
def flow {σ : Subst d} {h : Fin d → ℝ} (t : ℝ) (P : Hull σ h) : Hull σ h :=
  ⟨move t P.1, by
    obtain ⟨x,s,hP⟩ := P.2
    refine ⟨x,s+t, ?_⟩
    rw [hP]
    ext ⟨u,i⟩
    change (∃ n : ℤ, (u+t,i) = (_,x.1 n)) ↔ ∃ n : ℤ, (u,i) = (_,x.1 n)
    simp only [Prod.mk.injEq]
    constructor <;> rintro ⟨n,hn,hi⟩ <;> exact ⟨n, by linarith, hi⟩⟩
/-- §1, Theorem 1 [th:pisot]. Invariant Borel probability on the shift. -/
def ShiftProbability (σ : Subst d) (ν : Measure (Omega σ)) :=
  IsProbabilityMeasure ν ∧ MeasurePreserving (shift σ 1) ν ν
/-- §2, Lemma 2.2 [le:independent] setting. Actual single-letter cylinder masses. -/
def freq {σ : Subst d} (ν : Measure (Omega σ)) (i : Fin d) : ℝ :=
  ν.real {x | x.1 0 = i}
/-- §2, Lemma 2.4 [le:balance] setting. Mean roof under the given shift probability. -/
def meanRoof {σ : Subst d} (ν : Measure (Omega σ)) (h : Fin d → ℝ) :=
  ∑ i, h i * freq ν i
/-- §3, Lemma 3.1 [le:parents] setting. Push the normalized product on the half-open fundamental domain. -/
def suspMeasure {σ : Subst d} (ν : Measure (Omega σ)) (h : Fin d → ℝ) : Measure (Hull σ h) :=
  (ENNReal.ofReal (meanRoof ν h))⁻¹ • Measure.map (suspend σ h)
    ((ν.prod volume).restrict {z | 0 ≤ z.2 ∧ z.2 < h (z.1.1 0)})
/-- §3, Lemma 3.1 [le:parents] setting. Invariant Borel probability for every real time. -/
def FlowProbability {σ : Subst d} {h : Fin d → ℝ} (μ : Measure (Hull σ h)) :=
  IsProbabilityMeasure μ ∧ ∀ t : ℝ, MeasurePreserving (flow t) μ μ
/-- §1, Theorem 1 [th:pisot]. The complex linear span of the shift eigenfunctions is dense. -/
def ShiftSpectrum (σ : Subst d) (ν : Measure (Omega σ)) :=
  Dense (↑(Submodule.span ℂ {g : Lp ℂ 2 ν | g ≠ 0 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧
    ∀ᵐ x ∂ν, g (shift σ 1 x) = z * g x}) : Set (Lp ℂ 2 ν))
/-- §1, Theorem 1 [th:pisot] and pr:flow. For each t the equation holds in L². -/
def FlowSpectrum {σ : Subst d} {h : Fin d → ℝ} (μ : Measure (Hull σ h)) :=
  Dense (↑(Submodule.span ℂ {g : Lp ℂ 2 μ | g ≠ 0 ∧ ∃ ξ : ℝ, ∀ t : ℝ,
    ∀ᵐ P ∂μ, g (flow t P) = Complex.exp (2 * Real.pi * Complex.I * ξ * t) * g P}) :
      Set (Lp ℂ 2 μ))
end Pisot
