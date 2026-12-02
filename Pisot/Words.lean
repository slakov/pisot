import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Words and lattice edges from §§1, 2 and 5. Alphabet indices start at zero. -/
noncomputable section
namespace Pisot
variable {d : ℕ}
/-- §1, before Theorem 1 [th:pisot]. Each letter has a nonempty image. -/
structure Subst (d : ℕ) where
  word : Fin d → List (Fin d)
  nonempty : ∀ i, word i ≠ []
/-- §1, Theorem 1 [th:pisot] setting. Substitution acts by concatenation. -/
def substWord (σ : Subst d) (w : List (Fin d)) := w.flatMap σ.word
/-- §1, before Theorem 1 [th:pisot]. Row counts. -/
def matrix (σ : Subst d) : Matrix (Fin d) (Fin d) ℤ := fun i j => (σ.word i).count j
/-- §1, before Theorem 1 [th:pisot]. Positive matrix power. -/
def Primitive (σ : Subst d) := ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (matrix σ ^ k) i j
/-- §1, before Theorem 1 [th:pisot]. Pisot algebraic integer, with all other conjugates tested. -/
def IsPisot (ρ : ℝ) := 1 < ρ ∧ IsIntegral ℤ ρ ∧ ∀ z : ℂ,
  (minpoly ℚ ρ).aeval z = 0 → z ≠ (ρ : ℂ) → ‖z‖ < 1
/-- §1, Theorem 1 [th:pisot]. No primitivity or unimodularity hypothesis. -/
def IrredPisot (σ : Subst d) (ρ : ℝ) :=
  let p := ((matrix σ).map (fun n => (n : ℚ))).charpoly
  Irreducible p ∧ p.aeval ρ = 0 ∧ IsPisot ρ
/-- §1, before Theorem 1 [th:pisot]. Positive Perron length column, arbitrary scale. -/
def Lengths (σ : Subst d) (ρ : ℝ) (h : Fin d → ℝ) :=
  (∀ i, 0 < h i) ∧ ∀ i, ∑ j, (matrix σ i j : ℝ) * h j = ρ * h i
/-- §1, before Theorem 1 [th:pisot]. Block starting at an integer index. -/
def block (x : ℤ → Fin d) (j : ℤ) (n : ℕ) := (List.range n).map fun k => x (j+k)
/-- §1, before Theorem 1 [th:pisot]. Two-sided substitution shift. -/
def Omega (σ : Subst d) : Set (ℤ → Fin d) := {x | ∀ j n, ∃ k a,
  (block x j n).IsInfix ((substWord σ)^[k] [a])}
/-- §1, before Theorem 1 [th:pisot]. Legal in an actual bi-infinite sequence. -/
def Legal (σ : Subst d) (w : List (Fin d)) := ∃ x ∈ Omega σ, ∃ j, block x j w.length = w
/-- §1, before Theorem 1 [th:pisot]. The integer shift on legal sequences. -/
def shift (σ : Subst d) (n : ℤ) (x : Omega σ) : Omega σ :=
  ⟨fun i => x.1 (i+n), by
    intro j m
    have H := x.property (j+n) m
    simpa only [block, add_right_comm j n] using H⟩
/-- §1, eq:aligned. Abelianization column. -/
def ab (w : List (Fin d)) : Fin d → ℤ := fun i => w.count i
/-- §1, eq:aligned. Geometric word length. -/
def lengthH (h : Fin d → ℝ) (w : List (Fin d)) := (w.map h).sum
/-- §1, eq:aligned. Tag each letter by its geometric starting coordinate. -/
def tagged (h : Fin d → ℝ) (w : List (Fin d)) :=
  w.zipIdx.map fun (a,j) => (a, lengthH h (w.take j))
/-- §1, eq:aligned. Maximum over bounded common sublist lengths, including zero. -/
def lcs {α : Type*} (u v : List α) : ℕ := by
  classical exact (Finset.range (u.length+1)).sup fun n =>
    if ∃ t : List α, t.length = n ∧ t.Sublist u ∧ t.Sublist v then n else 0
/-- §1, eq:aligned. Insertion/deletion edit distance, allowing half integers. -/
def edit {α : Type*} (u v : List α) : ℝ := ((u.length : ℝ) + v.length)/2 - lcs u v
/-- §1, eq:aligned. Aligned distance for transposed letters. -/
def aligned (σ : Subst d) (h : Fin d → ℝ) (a b : Fin d) (k : ℕ) :=
  edit (tagged h ((substWord σ)^[k] [a,b])) (tagged h ((substWord σ)^[k] [b,a]))
/-- §5, Lemma 5.1 [le:chainaction] setting. Integer lattice. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ
/-- §5, Lemma 5.1 [le:chainaction] setting. Multivariate rational Laurent polynomials. -/
abbrev Laurent (d : ℕ) := AddMonoidAlgebra ℚ (Lattice d)
/-- §5, Lemma 5.1 [le:chainaction] setting. Columns of edge polynomials. -/
abbrev Chain (d : ℕ) := Fin d → Laurent d
/-- §5, Lemma 5.1 [le:chainaction] setting. Unit coordinate step. -/
def step (i : Fin d) : Lattice d := Pi.single i 1
/-- §5, Lemma 5.1 [le:chainaction] setting. A single translated monomial. -/
def mon (p : Lattice d) : Laurent d := Finsupp.single p 1
/-- §5, Lemma 5.1 [le:chainaction] setting. Sum of oriented edges from p. -/
def path (p : Lattice d) : List (Fin d) → Chain d
  | [] => 0
  | i :: w => Pi.single i (mon p) + path (p + step i) w
/-- §1, Theorem 2 [th:cycle]. Square cycle with positive path ab. -/
def square (a b : Fin d) := path 0 [a,b] - path 0 [b,a]
/-- §5, Lemma 5.1 [le:chainaction]. Transposed integer incidence action. -/
def expand (σ : Subst d) (p : Lattice d) := (matrix σ).transpose.mulVec p
/-- §1, Theorem 2 [th:cycle] and §5, le:chainaction. Substitute each oriented edge. -/
def push (σ : Subst d) (c : Chain d) : Chain d :=
  ∑ i, (c i).sum fun p q => q • path (expand σ p) (σ.word i)
/-- §5, Lemma 5.1 [le:chainaction]. Sum of the absolute rational coefficients. -/
def polyNorm (D : Laurent d) : ℝ := D.sum fun _ q => |(q : ℝ)|
/-- §1, Theorem 2 [th:cycle]. Coefficient norm of a chain. -/
def edgeNorm (c : Chain d) := ∑ i, polyNorm (c i)
end Pisot
