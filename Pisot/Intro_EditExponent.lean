import Pisot.Words
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup

noncomputable section
namespace Pisot
open Set Filter
variable {d : ℕ}
/-- §1 after Theorem 2 [th:cycle]. The attainable edit distances at a fixed length. -/
def editValues (σ : Subst d) (n : ℕ) : Set ℝ := {x | ∃ u v,
  Legal σ u ∧ Legal σ v ∧ u.length = n ∧ v.length = n ∧ x = edit u v}
/-- §1 after Theorem 2 [th:cycle]. Equal-length distances are integers from zero
through n. A diagonal pair of actual legal blocks witnesses nonemptiness. -/
def editDiameter (σ : Subst d) (hn : Nonempty (Omega σ)) (n : ℕ) : ℝ := by
  classical
  let w := block hn.some.1 0 n
  let values := (Finset.range (n+1)).filter fun k : ℕ => (k : ℝ) ∈ editValues σ n
  exact (insert (edit w w) (values.image fun k : ℕ => (k : ℝ))).max' (Finset.insert_nonempty _ _)
/-- §1 after Theorem 2 [th:cycle]. Upper edit exponent. Shifting the index by two
discards precisely the problematic log denominators at zero and one. -/
def upperEditExponent (σ : Subst d) (hn : Nonempty (Omega σ)) : ℝ :=
  limsup (fun n : ℕ => Real.log (1+editDiameter σ hn (n+2)) / Real.log (n+2 : ℝ)) atTop
end Pisot
