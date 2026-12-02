import Pisot.Sec3_TilingsPhases

noncomputable section
namespace Pisot
open Set MeasureTheory
variable {d : ℕ} (S : Setting d)
/-- §4, Lemma 4.1 [le:families]. No shared ground tile at any forward depth. -/
def DisjointHist (P Q : History S) := ∀ k : ℕ,
  Disjoint (((forward S)^[k] P).1 0).1 (((forward S)^[k] Q).1 0).1
/-- §4, Lemma 4.1 [le:families]. A candidate tuple before maximizing the common-phase multiplicity. -/
def Eligible {n : ℕ} (F : Fin n → History S) :=
  (∀ a b, phase S (F a) = phase S (F b)) ∧ ∀ a b, a ≠ b → DisjointHist S (F a) (F b)
/-- §4 paragraph before Lemma 4.1 [le:families]. The global maximum is positive and attained. -/
theorem rankExists : ∃ r : ℕ, 0 < r ∧ IsGreatest {n | ∃ F : Fin n → History S, Eligible S F} r := by
  sorry
/-- §4, Lemma 4.1 [le:families]. Global rank; a witnessed maximum, independent of phase. -/
def rank := (rankExists S).choose
/-- §4, Lemma 4.1 [le:families]. Ordered maximal tuple with the product subspace topology. -/
abbrev Family := {F : Fin (rank S) → History S // Eligible S F}
/-- §4, Lemma 4.1 [le:families]. Common phase, evaluated at the first row of the nonempty tuple. -/
def familyPhase (F : Family S) := phase S (F.1 ⟨0,(rankExists S).choose_spec.1⟩)
/-- Lemma 4.1 [le:families]. Compactness, invariance in both directions, and full phase range. -/
theorem families : IsCompact {F : Fin (rank S) → History S | Eligible S F} ∧
    (∀ F : Family S, (∀ t, Eligible S (fun i => moveH S t (F.1 i))) ∧
      ∀ k : ℤ, Eligible S (fun i => atDepth S k (F.1 i))) ∧
    range (familyPhase S) = solenoid S := by sorry
/-- §4, Lemma 4.2 [le:celltypes]. An ordered pair of families in one phase fiber. -/
structure FamilyPair where
  left : Family S
  right : Family S
  same : familyPhase S left = familyPhase S right
/-- §4, Lemma 4.2 [le:celltypes]. Two families retain their ordering via a side and a row index. -/
abbrev Row := Bool × Fin (rank S)
/-- §4, Lemma 4.2 [le:celltypes]. History of each row. -/
def rowHist (B : FamilyPair S) (i : Row S) := if i.1 then B.right.1 i.2 else B.left.1 i.2
/-- §4, Lemma 4.2 [le:celltypes]. Ground tiles in the given row after k inflations. -/
def rowTiles (B : FamilyPair S) (k : ℕ) (i : Row S) := (((forward S)^[k] (rowHist S B i)).1 0).1
/-- §4, Lemma 4.2 [le:celltypes]. Cells are open between successive union vertices. -/
def Cell (B : FamilyPair S) (k : ℕ) (l u : ℝ) :=
  let V := ⋃ i, vertices (rowTiles S B k i)
  l < u ∧ l ∈ V ∧ u ∈ V ∧ Disjoint (Ioo l u) V
/-- §4, Lemma 4.2 [le:celltypes]. Tiles seen in a fixed row at a point. -/
def seen (B : FamilyPair S) (k : ℕ) (i : Row S) (x : ℝ) :=
  {e ∈ rowTiles S B k i | covers S.h e x}
/-- §4, Lemma 4.2 [le:celltypes]. Exact equality including starts and labels, unordered across rows. -/
def Matched (B : FamilyPair S) (k : ℕ) (l u : ℝ) :=
  (⋃ i, seen S B k (false,i) ((l+u)/2)) = ⋃ i, seen S B k (true,i) ((l+u)/2)
/-- §4, Lemma 4.2 [le:celltypes]. Length and ordered row tiles in left-endpoint coordinates. -/
def config (B : FamilyPair S) (k : ℕ) (l u : ℝ) :=
  (u-l,fun i => move l (seen S B k i ((l+u)/2)))
/-- §4, Lemma 4.2 [le:celltypes]. Child configuration and its offset in the rescaled parent. -/
def subdivision (B : FamilyPair S) (k : ℕ) (l u : ℝ) :=
  {z | ∃ a b, Cell S B k a b ∧ S.ρ^k*l ≤ a ∧ b ≤ S.ρ^k*u ∧
    z = (a-S.ρ^k*l,config S B k a b)}
/-- §4, Lemma 4.2 [le:celltypes]. Maximum tile length, over the finite nonempty alphabet. -/
def maxTile := (Finset.univ : Finset (Fin d)).sup' (Finset.univ_nonempty_iff.mpr
  ⟨⟨0, by have := S.two; omega⟩⟩) S.h
/-- Lemma 4.2 [le:celltypes]. Bounds, finite types, subdivision and persistence of matching. -/
theorem cellTypes :
    (∃ b : ℝ, 0 < b ∧ ∀ B l u, Cell S B 0 l u → b ≤ u-l ∧ u-l ≤ maxTile S) ∧
    {z | ∃ B l u, Cell S B 0 l u ∧ z = config S B 0 l u}.Finite ∧
    (∀ B D l u v w, Cell S B 0 l u → Cell S D 0 v w → config S B 0 l u = config S D 0 v w →
      ∀ k, subdivision S B k l u = subdivision S D k v w) ∧
    ∀ B l u, Cell S B 0 l u → ∀ k, ∀ x ∈ Ioo (S.ρ^k*l) (S.ρ^k*u),
      (∃ i, x ∈ vertices (rowTiles S B k i)) ∨
      ∃ a b, Cell S B k a b ∧ x ∈ Ioo a b ∧ S.ρ^k*l ≤ a ∧ b ≤ S.ρ^k*u ∧
        (Matched S B 0 l u → Matched S B k a b) := by sorry
/-- §4, Lemma 4.3 [le:agreementclasses]. Eventual local agreement near x, including its whole neighborhood. -/
def agreement (B : FamilyPair S) (i j : Row S) : Set ℝ := {x | ∃ k : ℕ, ∃ l u,
  S.ρ^k*x ∈ Ioo l u ∧ patchOn S.h (rowTiles S B k i) (Ioo l u) =
    patchOn S.h (rowTiles S B k j) (Ioo l u)}
/-- §4, Lemma 4.3 [le:agreementclasses]. Constant membership pattern on the open interval J. -/
def Stable (B : FamilyPair S) (J : Set ℝ) := ∀ i j, J ⊆ agreement S B i j ∨ Disjoint J (agreement S B i j)
/-- Lemma 4.3 [le:agreementclasses]. At most one member of each side per equivalence class. -/
theorem agreementClasses (B : FamilyPair S) (l u : ℝ) (hc : Cell S B 0 l u) :
    ∃ a b, a < b ∧ Ioo a b ⊆ Ioo l u ∧ Stable S B (Ioo a b) ∧
      Equivalence (fun i j => Ioo a b ⊆ agreement S B i j) ∧
      ∀ i j, Ioo a b ⊆ agreement S B i j → i.1 = j.1 → i = j := by sorry
/-- Lemma 4.4 [le:localpair]. Every interval of Lemma 4.3 admits a pairing. -/
theorem localPair (B : FamilyPair S) (l u a b : ℝ) (hc : Cell S B 0 l u)
    (hab : a < b) (hsub : Ioo a b ⊆ Ioo l u) (hs : Stable S B (Ioo a b)) :
    ∀ i : Row S, ∀ side : Bool, ∃! j : Row S, j.1 = side ∧ Ioo a b ⊆ agreement S B i j := by sorry
/-- §4, Lemma 4.5 [le:match](iii). Union of entire unmatched cells meeting the window. -/
def badCells (B : FamilyPair S) (k : ℕ) (I : Set ℝ) : Set ℝ := {x | ∃ l u,
  Cell S B k l u ∧ ¬ Matched S B k l u ∧ (I ∩ Ioo l u).Nonempty ∧ x ∈ Ioo l u}
/-- §4, Lemma 4.5 [le:match]. All three estimates including full boundary cells. -/
def MatchingEstimate (m : ℕ) (ε C : ℝ) := 0 ≤ C ∧ ∀ B : FamilyPair S,
  (∀ l u, Cell S B 0 l u → ∃ a b, Cell S B m a b ∧ S.ρ^m*l ≤ a ∧ b ≤ S.ρ^m*u ∧ Matched S B m a b) ∧
  (∀ t : ℝ, ∃ a b, Cell S B 0 a b ∧ t ≤ a ∧ b ≤ t+2*S.ρ^m*maxTile S ∧ Matched S B 0 a b) ∧
  (∀ l u : ℝ, l ≤ u → ∀ k : ℕ, volume (badCells S B k (Icc (S.ρ^k*l) (S.ρ^k*u))) ≤
    ENNReal.ofReal (C*(1+(u-l))*S.ρ^((1-ε)*(k:ℝ))))
/-- Lemma 4.5 [le:match]. Uniform constants, outside the family and cell quantifiers. -/
theorem matching : ∃ (m : ℕ) (ε C : ℝ), 1 ≤ m ∧ 0 < ε ∧ ε < 1 ∧ MatchingEstimate S m ε C := by sorry
end Pisot
