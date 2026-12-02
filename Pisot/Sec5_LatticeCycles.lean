import Pisot.Sec4_MatchingFamilies
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace Pisot
open Set Function
variable {d : ℕ}
/-- §5, Lemma 5.1 [le:chainaction]. Boundary row, endpoint minus start. -/
def boundaryRow (i : Fin d) : Laurent d := mon (step i) - 1
/-- §5, Lemma 5.1 [le:chainaction]. Pair a row of Laurent polynomials with an edge column. -/
def pairRow (η c : Chain d) := ∑ i, η i * c i
/-- §5, Lemma 5.1 [le:chainaction]. Boundary of a chain. -/
def boundary (c : Chain d) := pairRow boundaryRow c
/-- §5, Lemma 5.1 [le:chainaction]. Replace every exponent by its k-fold transpose image. -/
def twist (σ : Subst d) (k : ℕ) (D : Laurent d) : Laurent d :=
  D.sum fun p q => Finsupp.single ((expand σ)^[k] p) q
/-- Lemma 5.1 [le:chainaction]. Paths, semilinearity, norm of a twist, boundary and cycles. -/
theorem chainAction [NeZero d] (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ)
    (k : ℕ) (p : Lattice d) (w : List (Fin d)) (c : Chain d) (D : Laurent d) :
    (push σ)^[k] (path p w) = path ((expand σ)^[k] p) ((substWord σ)^[k] w) ∧
    (push σ)^[k] (D • c) = twist σ k D • (push σ)^[k] c ∧
    polyNorm (twist σ k D) = polyNorm D ∧ boundary ((push σ)^[k] c) = twist σ k (boundary c) ∧
    (boundary c = 0 → boundary ((push σ)^[k] c) = 0) := by sorry
variable (S : Setting d)
/-- §5, Lemma 5.2 [le:decay]. Height on integer lattice points. -/
def ht (p : Lattice d) := height S (fun i => p i)
/-- §5, Lemma 5.2 [le:decay]. Inverse of height on its image, used only at same-phase vertex offsets. -/
def liftAt (o v : ℝ) : Lattice d := invFun (ht S) (v-o)
/-- §5, Lemma 5.2 [le:decay]. Include exactly the tiles from the tile containing l through the tile containing u. -/
def selected (P : Tiles d) (l u : ℝ) := patchOn S.h P (Icc l u)
/-- §5, Lemma 5.2 [le:decay]. Finite path sum in one row between the two cuts. -/
def rowPath (P : Tiles d) (o l u : ℝ) : Chain d :=
  ∑ᶠ e : selected S P l u, Pi.single e.1.2 (mon (liftAt S o e.1.1))
/-- §5, Lemma 5.2 [le:decay]. Exactly the chains constructed by the paper; no cycle or decay condition. -/
def differences : Set (Chain d) := {c | ∃ (B : FamilyPair S) (o l u : ℝ),
  (∃ i, o ∈ vertices (rowTiles S B 0 i)) ∧ l < u ∧
  (∀ x ∈ ({l,u} : Set ℝ), ∃ a b, Cell S B 0 a b ∧ Matched S B 0 a b ∧ x ∈ Ioo a b) ∧
  c = (∑ i, rowPath S (rowTiles S B 0 (false,i)) o l u) -
    ∑ i, rowPath S (rowTiles S B 0 (true,i)) o l u}
/-- §5, construction immediately before Lemma 5.2 [le:decay].
The lifted finite sums use offsets in the image of height. -/
theorem liftData (B : FamilyPair S) (o : ℝ) (ho : ∃ i, o ∈ vertices (rowTiles S B 0 i)) :
    (∀ i v, v ∈ vertices (rowTiles S B 0 i) → ht S (liftAt S o v) = v-o) ∧
    ∀ i l u, (selected S (rowTiles S B 0 i) l u).Finite := by sorry
/-- §5, construction immediately before Lemma 5.2 [le:decay]. Cancellation at both cuts. -/
theorem differenceBoundary (c : Chain d) (hc : c ∈ differences S) : boundary c = 0 := by sorry
/-- Lemma 5.2 [le:decay]. Same exponent as Lemma 4.5; constant may depend on the chain. -/
theorem decay (m : ℕ) (ε C : ℝ) (hm : 1 ≤ m) (he : 0 < ε) (hlt : ε < 1)
    (hmatch : MatchingEstimate S m ε C) (c : Chain d) (hc : c ∈ differences S) :
    ∃ K : ℝ, ∀ k : ℕ, edgeNorm ((push S.σ)^[k] c) ≤ K*S.ρ^((1-ε)*(k:ℝ)) := by sorry
end Pisot
