import Pisot.Sec5_LatticeCycles
import Mathlib.Topology.Metrizable.Basic

noncomputable section
namespace Pisot
open Set Function Topology
variable {d : ℕ} (S : Setting d)
/-- §5–6, Lemma 6.1 [le:span]. Rational function field of the lattice group algebra. -/
abbrev RatFuncField (d : ℕ) := FractionRing (Laurent d)
/-- §6, Lemma 6.1 [le:span]. Coordinatewise inclusion in the fraction field. -/
def rationalize (c : Chain d) : Fin d → RatFuncField d := fun i => algebraMap _ _ (c i)
/-- §6 after Lemma 6.1 [le:span]. Full fraction-field annihilator. -/
def annihilator : Set (Fin d → RatFuncField d) :=
  {η | ∀ c ∈ differences S, ∑ i, η i * rationalize c i = 0}
/-- Lemma 6.1 [le:span]. Equality over the fraction field, with the full boundary kernel. -/
theorem spanCycles :
    (↑(Submodule.span (RatFuncField d) (rationalize '' differences S)) :
      Set (Fin d → RatFuncField d)) = {c | ∑ i, rationalize boundaryRow i * c i = 0} := by sorry
/-- §6, Lemma 6.2 [le:weighted-factor]. Polynomial rows after clearing denominators. -/
def Annihilates (η : Chain d) := ∀ c ∈ differences S, pairRow η c = 0
/-- §6 before Lemma 6.2 [le:weighted-factor]. Real signed weights with locally finite nonzero support.
No bound on total variation over the entire line. -/
def PointMeasure := {w : ℝ → ℝ // ∀ a b, {x ∈ Icc a b | w x ≠ 0}.Finite}
/-- §6, Lemma 6.2 [le:weighted-factor]. Vague topology tested by every continuous compactly supported function. -/
instance : TopologicalSpace PointMeasure := ⨅ f : {f : C(ℝ,ℝ) // HasCompactSupport (⇑f)},
  TopologicalSpace.induced (fun w : PointMeasure => ∑ᶠ x : ℝ, w.1 x * f.1 x) inferInstance
/-- §6 before Lemma 6.2 [eq:measure]. A unit atom as a weight function. -/
def delta (s : ℝ) : ℝ → ℝ := Pi.single s 1
/-- §6 before Lemma 6.2 [eq:measure]. Maximum shift radius, including the zero row. -/
def shiftRadius (η : Chain d) : ℝ :=
  let Q := insert (0 : Lattice d) (Finset.univ.biUnion (fun i => (η i).support))
  Q.sup' (Finset.insert_nonempty _ _) (fun q => |ht S q|)
/-- §6, eq:measure. Weight at x, including all signed cancellations and row multiplicities. -/
def mass (η : Chain d) (F : Family S) (x : ℝ) : ℝ := by
  classical
  exact ∑ r, ∑ i, (η i).sum fun q a =>
    if (x-ht S q,i) ∈ ((F.1 r).1 0).1 then (a:ℝ) else 0
/-- §6, Lemma 6.2 [le:weighted-factor] and le:periodic. Atom-centred closed-window records of signed weights. -/
def FiniteRecords {Y : Type*} (Q : Y → PointMeasure) :=
  ∀ R : ℝ, 0 < R → {w : ℝ → ℝ | ∃ y x, (Q y).1 x ≠ 0 ∧
    w = (Icc (-R) R).indicator (fun z => (Q y).1 (z+x))}.Finite
/-- Lemma 6.2 [le:weighted-factor]. Continuous equivariant factor on the actual solenoid. -/
theorem weightedFactor (η : Chain d) (ha : Annihilates S η) :
    ∃ Q : solenoid S → PointMeasure, Continuous Q ∧
      (∀ (F : Family S) (y : solenoid S), familyPhase S F = y.1 → mass S η F = (Q y).1) ∧
      (∀ (y z : solenoid S) t, z.1 = y.1-flowline S t → ∀ x, (Q z).1 x = (Q y).1 (x+t)) ∧
      FiniteRecords Q := by sorry
/-- Lemma 6.3 [le:periodic]. Arbitrary compact metrizable abelian group and real signed weights. -/
theorem periodic {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] (ξ : ℝ →+ G) (hc : Continuous ξ) (hd : DenseRange ξ)
    (Q : G → PointMeasure) (hq : Continuous Q)
    (he : ∀ y t x, (Q (y-ξ t)).1 x = (Q y).1 (x+t)) (hf : FiniteRecords Q) :
    (∀ y, (Q y).1 = 0) ∨ ∀ y, ∃ t : ℝ, t ≠ 0 ∧ ∀ x, (Q y).1 (x+t) = (Q y).1 x := by sorry
/-- Lemma 6.4 [le:descent]. Every weight vanishes in every family. -/
theorem descent (η : Chain d) (ha : Annihilates S η) (F : Family S) : mass S η F = 0 := by sorry
/-- §6, Lemma 6.6 [le:onesided]. A base row vertex and an arbitrary cut vertex in every row. -/
structure Cuts (F : Family S) where
  base : ℝ
  isBase : ∃ r, base ∈ vertices (((F.1 r).1 0).1)
  cut : Fin (rank S) → ℝ
  isVertex : ∀ r, cut r ∈ vertices (((F.1 r).1 0).1)
/-- §6, Lemma 6.5 [le:boundary-terms]. Coefficient lists, including repeated starts across rows. -/
def halfSeries (F : Family S) (A : Cuts S F) (i : Fin d) (p : Lattice d) : ℚ := by
  classical
  let s := A.base + ht S p
  exact ∑ r, if A.cut r ≤ s ∧ (s,i) ∈ (((F.1 r).1 0).1) then 1 else 0
/-- §6, Lemma 6.5 [le:boundary-terms]. Polynomial multiplication on coefficient lists uses only finite sums. -/
def applySeries (V : Chain d) (H : Fin d → Lattice d → ℚ) (p : Lattice d) : ℚ :=
  ∑ i, (V i).sum fun q a => a * H i (p-q)
/-- §6 paragraph before Lemma 6.5 [le:boundary-terms]. Local finiteness of the retained one-sided series. -/
theorem halfSeriesFinite (F : Family S) (A : Cuts S F) (i : Fin d) (b : ℝ) :
    {p | ht S p ≤ b ∧ halfSeries S F A i p ≠ 0}.Finite := by sorry
/-- Lemma 6.5 [le:boundary-terms]. Both finite boundary terms, sign, nonvanishing and final identity. -/
theorem boundaryTerms (η : Chain d) (F : Family S) (A : Cuts S F) (hz : mass S η F = 0) :
    let H := halfSeries S F A
    let Z : Laurent d := -(∑ r, mon (liftAt S A.base (A.cut r)))
    ∃ Y : Laurent d, (∀ p, applySeries η H p = Y p) ∧
      (∀ p, applySeries boundaryRow H p = Z p) ∧ Z ≠ 0 ∧
      applySeries (Z • η - Y • boundaryRow) H = 0 := by sorry
/-- Lemma 6.6 [le:onesided]. No nonzero Laurent-polynomial row relation. -/
theorem oneSided (F : Family S) (A : Cuts S F) (V : Chain d)
    (hv : applySeries V (halfSeries S F A) = 0) : V = 0 := by sorry
end Pisot
