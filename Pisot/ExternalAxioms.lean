import Pisot.Geometry

noncomputable section
namespace Pisot.External
open Set MeasureTheory
variable {d : ℕ} [NeZero d]
/-- §2, proof of Lemma 2.1 [le:primitive]. Perron–Frobenius for irreducible
nonnegative matrices. The manuscript names the theorem without a source or number.
Reachability is matrix irreducibility. The positive dominant eigenvalue is supplied. -/
axiom perronFrobenius (σ : Subst d) (ρ : ℝ)
    (reachable : ∀ i j, ∃ k : ℕ, 0 < (matrix σ ^ k) i j)
    (pos : 0 < ρ)
    (root : (((matrix σ).map fun n => (n : ℂ)).charpoly).IsRoot ρ)
    (dominant : ∀ z : ℂ, (((matrix σ).map fun n => (n : ℂ)).charpoly).IsRoot z →
      z ≠ (ρ : ℂ) → ‖z‖ < ρ) : Primitive σ ∧ ∃ h, Lengths σ ρ h
/-- §1 before Theorem 1 [th:pisot]. Queffélec, Substitution Dynamical
Systems—Spectral Analysis, 2nd ed. (2010), cited without a theorem number. -/
axiom primitiveShift (σ : Subst d) (hp : Primitive σ) (ρ : ℝ) (h : Fin d → ℝ)
    (hl : Lengths σ ρ h) (growth : 1 < ρ) :
    (∀ x : Omega σ, DenseRange (fun n : ℤ => shift σ n x)) ∧ ∃! ν, ShiftProbability σ ν
/-- §2 between Lemmas 2.1 and 2.2 [le:primitive, le:independent]. Durand–Host–Skau
(1999) and Queffélec (2010), both cited without theorem numbers. -/
axiom cylinderFrequencies (σ : Subst d) (hp : Primitive σ) (ρ : ℝ) (h : Fin d → ℝ)
    (hl : Lengths σ ρ h) (growth : 1 < ρ) (ν : Measure (Omega σ)) (hv : ShiftProbability σ ν) :
    (∀ i, 0 < freq ν i) ∧ (∑ i, freq ν i) = 1 ∧
    ∀ i, ∑ j, (matrix σ j i : ℝ)*freq ν j = ρ*freq ν i
/-- §3, proof of Lemma 3.5 [le:phase]. Kronecker's theorem, continuous-time form.
The manuscript supplies no numbered reference. -/
axiom kronecker (v : Fin d → ℝ) (hv : LinearIndependent ℚ v) :
    DenseRange (fun t : ℝ => fun i => ((t*v i : ℝ) : UnitAddCircle))
/-- §7, Lemma 7.2 [le:bsw]. Barge–Štimac–Williams (2013), Theorem 3.1,
specialized to a legal consecutive patch in dimension one. -/
axiom periodicTilingCriterion (σ : Subst d) (ρ : ℝ) (h : Fin d → ℝ)
    (hp : Primitive σ) (hl : Lengths σ ρ h) (pi : IsPisot ρ)
    (ap : AperiodicHull σ h) (flc : FLC σ h) (w : List (Fin d)) (legal : Legal σ w)
    (positive : 0 < lengthH h w) (v : ℝ) (irr : ∀ q : ℚ, (q : ℝ) ≠ v / lengthH h w)
    (coinc : DenselyEventually σ ρ h (repeatPatch h w) (move v (repeatPatch h w)))
    (ν : Measure (Omega σ)) (hv : ShiftProbability σ ν) : FlowSpectrum (suspMeasure ν h)
end Pisot.External
