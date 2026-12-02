import Pisot.Dynamics
import Mathlib.Analysis.Normed.Group.AddCircle

noncomputable section
namespace Pisot
open Set MeasureTheory
variable {d : ℕ}
/-- §3, Lemma 3.1 [le:parents] and §7, le:bsw. Inflate raw tiles, also outside the legal hull. -/
def inflate (σ : Subst d) (ρ : ℝ) (h : Fin d → ℝ) (P : Tiles d) : Tiles d :=
  {e | ∃ b ∈ P, ∃ t ∈ tagged h (σ.word b.2), e = (ρ*b.1+t.2,t.1)}
/-- §3, Lemma 3.1 [le:parents]. Labels and positions of tiles meeting a window. -/
def patchOn (h : Fin d → ℝ) (P : Tiles d) (I : Set ℝ) : Tiles d :=
  {e | e ∈ P ∧ (I ∩ Ico e.1 (e.1+h e.2)).Nonempty}
/-- §3 before Lemma 3.1 [le:parents]. A finite collection from one legal tiling. -/
def IsPatch (σ : Subst d) (h : Fin d → ℝ) (Q : Tiles d) :=
  Q.Finite ∧ ∃ P : Hull σ h, Q ⊆ P.1
/-- §3 before Lemma 3.1 [le:parents]. Graph of the word read between two vertices.
The empty word reads the degenerate interval. -/
def ReadsInterval (h : Fin d → ℝ) (P : Tiles d) (v w : ℝ) (word : List (Fin d)) :=
  (∃ i, (v,i) ∈ P) ∧ (∃ j, (w,j) ∈ P) ∧ lengthH h word = w-v ∧
  patchOn h P (Ico v w) = {e | ∃ t ∈ tagged h word, e = (v+t.2,t.1)}
/-- §7, Lemma 7.2 [le:bsw]. Finite local complexity up to translation, for each window length. -/
def FLC (σ : Subst d) (h : Fin d → ℝ) := ∀ R : ℝ, 0 < R →
  ∃ pats : Finset (Tiles d), ∀ P : Hull σ h, ∀ u : ℝ, ∃ p ∈ pats, ∃ t,
    patchOn h P.1 (Icc u (u+R)) = move t p
/-- §7, Lemma 7.2 [le:bsw]. Repeat a finite patch at period L, with a start at zero. -/
def repeatPatch (h : Fin d → ℝ) (w : List (Fin d)) : Tiles d :=
  {e | ∃ t ∈ tagged h w, ∃ n : ℤ, e = (t.2+n*lengthH h w,t.1)}
/-- §7, Lemma 7.2 [le:bsw]. Eventual coincidence uses a common tile interior and positive depth. -/
def DenselyEventually (σ : Subst d) (ρ : ℝ) (h : Fin d → ℝ) (P Q : Tiles d) :=
  ∀ l u : ℝ, l < u → ∃ x ∈ Ioo l u, ∃ k : ℕ, 1 ≤ k ∧
    ∃ e ∈ (inflate σ ρ h)^[k] P ∩ (inflate σ ρ h)^[k] Q,
      ρ^k*x ∈ Ioo e.1 (e.1+h e.2)
/-- §7, Lemma 7.2 [le:bsw]. Absence of tiling periods in the hull. -/
def AperiodicHull (σ : Subst d) (h : Fin d → ℝ) :=
  ∀ P : Hull σ h, ∀ t : ℝ, move t P.1 = P.1 → t = 0
end Pisot
