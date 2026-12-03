import Pisot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Real.GoldenRatio
import Mathlib.Tactic.ComputeDegree

/-! Concrete tests of the manuscript's row incidence, Pisot condition and aligned edit metric. -/
noncomputable section
namespace Pisot.Sanity
open Polynomial
open scoped goldenRatio

def doubling : Subst 1 := ⟨fun _ => [0, 0], by decide⟩
def fib : Subst 2 := ⟨![[0, 1], [0]], by decide⟩
def trib : Subst 3 := ⟨![[0, 1], [0, 2], [0]], by decide⟩
def thueMorse : Subst 2 := ⟨![[0, 1], [1, 0]], by decide⟩

private abbrev incidence {d : ℕ} (σ : Subst d) :=
  (matrix σ).map fun n => (n : ℚ)

private def quadratic (R : Type*) [CommRing R] : R[X] := X ^ 2 - X - 1
private def cubic (R : Type*) [CommRing R] : R[X] := X ^ 3 - X ^ 2 - X - 1

private theorem doubling_char : (incidence doubling).charpoly = X - C 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  rfl

private theorem fib_char : (incidence fib).charpoly = quadratic ℚ := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply, incidence, matrix, fib, quadratic]
  ring

private theorem trib_char : (incidence trib).charpoly = cubic ℚ := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  have entries : incidence trib = !![1, 1, 0; 1, 0, 1; 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp (config := { decide := true }) [entries, Matrix.cons_val, cubic]
  ring

private theorem thueMorse_char : (incidence thueMorse).charpoly = X * (X - 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply, incidence, matrix, thueMorse]
  ring

private theorem quadratic_irreducible : Irreducible (quadratic ℚ) := by
  have hm : (quadratic ℤ).Monic := by unfold quadratic; monicity!
  have h2 : Irreducible (quadratic (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have h : (quadratic (ZMod 2)).natDegree = 2 := by unfold quadratic; compute_degree!
      simp [h]
    · intro x
      simp only [IsRoot, quadratic, eval_sub, eval_pow, eval_X, eval_one]
      fin_cases x <;> decide
  have hi := hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _
    (by simpa [quadratic] using h2)
  simpa [quadratic] using (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi

private theorem cubic_irreducible : Irreducible (cubic ℚ) := by
  have hm : (cubic ℤ).Monic := by unfold cubic; monicity!
  have h3 : Irreducible (cubic (ZMod 3)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have h : (cubic (ZMod 3)).natDegree = 3 := by unfold cubic; compute_degree!
      simp [h]
    · intro x
      simp only [IsRoot, cubic, eval_sub, eval_pow, eval_X, eval_one]
      fin_cases x <;> decide
  have hi := hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _
    (by simpa [cubic] using h3)
  simpa [cubic] using (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi

theorem doubling_pisot : IrredPisot doubling 2 := by
  unfold IrredPisot
  rw [show ((matrix doubling).map fun n => (n : ℚ)).charpoly = _ from doubling_char]
  refine ⟨irreducible_X_sub_C _, by simp, by norm_num, ?_, ?_⟩
  · exact ⟨X - C (2 : ℤ), monic_X_sub_C _, by simp⟩
  · intro z hz hne
    have hm := minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (2 : ℚ))
      (show Polynomial.aeval (2 : ℝ) (X - C (2 : ℚ)) = (0 : ℝ) by simp) (monic_X_sub_C _)
    rw [← hm] at hz
    exact (hne (by simpa using sub_eq_zero.mp (by simpa using hz : z - 2 = 0))).elim

theorem fib_pisot : IrredPisot fib φ := by
  have root : (quadratic ℚ).aeval φ = 0 := by simp [quadratic]
  have hm := minpoly.eq_of_irreducible_of_monic quadratic_irreducible root
    (show (quadratic ℚ).Monic by unfold quadratic; monicity!)
  refine ⟨fib_char ▸ quadratic_irreducible, fib_char ▸ root, Real.one_lt_goldenRatio,
    ⟨quadratic ℤ, by unfold quadratic; monicity!, by simp [quadratic]⟩, ?_⟩
  intro z hz hne
  rw [← hm] at hz
  simp [quadratic] at hz
  have hφ : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  have hf : (z - φ) * (z - (1 - φ)) = 0 := by linear_combination hz - hφ
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne))
  rw [he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr Real.one_lt_goldenRatio)]
  linarith [Real.goldenRatio_lt_two]

theorem thueMorse_not_pisot (ρ : ℝ) : ¬ IrredPisot thueMorse ρ := by
  intro hp
  have h := hp.1
  change Irreducible (incidence thueMorse).charpoly at h
  rw [thueMorse_char] at h
  exact (h.isUnit_or_isUnit rfl).elim (irreducible_X.not_isUnit)
    (by simpa only [map_ofNat] using (irreducible_X_sub_C (2 : ℚ)).not_isUnit)

/-- A root in (1,2), isolated by signs at the two endpoints. -/
private theorem cubic_root_exists : ∃ r : ℝ, 1 < r ∧ r < 2 ∧ r^3 - r^2 - r - 1 = 0 := by
  let f (x : ℝ) := x^3 - x^2 - x - 1
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc (f := f) (by norm_num : (1 : ℝ) ≤ 2)
    (by fun_prop) (show (0 : ℝ) ∈ Set.Icc (f 1) (f 2) by constructor <;> norm_num [f])
  change r^3 - r^2 - r - 1 = 0 at hroot
  exact ⟨r, lt_of_le_of_ne hr.1 (by rintro rfl; norm_num at hroot),
    lt_of_le_of_ne hr.2 (by rintro rfl; norm_num at hroot), hroot⟩

def tribRoot : ℝ := cubic_root_exists.choose

private theorem cubic_conjugate {r : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (root : r^3 - r^2 - r - 1 = 0) {z : ℂ}
    (hz : z^3 - z^2 - z - 1 = 0) (hne : z ≠ (r : ℂ)) : ‖z‖ < 1 := by
  -- Dividing by the real linear factor leaves a quadratic with constant term 1/r.
  let b := r^2 - r - 1
  have hb : r * b = 1 := by dsimp [b]; nlinarith only [root]
  have bp : 0 < b := pos_of_mul_pos_right (hb ▸ zero_lt_one) (by linarith : 0 ≤ r)
  have blo : 1 / 2 < b := by nlinarith [mul_lt_mul_of_pos_right hr2 bp]
  have bhi : b < 1 := by nlinarith [mul_lt_mul_of_pos_right hr bp]
  have rc : (r : ℂ)^3 - r^2 - r - 1 = 0 := by exact_mod_cast root
  have factor : (z - r) * (z^2 + (r - 1) * z + (b : ℂ)) = 0 := by
    dsimp [b]; push_cast; linear_combination hz - rc
  have q := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hne)
  have qr := congrArg Complex.re q
  have qi := congrArg Complex.im q
  simp [pow_two, Complex.mul_re, Complex.mul_im] at qr qi
  have im_ne : z.im ≠ 0 := by
    intro hi
    rw [hi] at qr
    nlinarith [sq_nonneg (2 * z.re + (r - 1)), mul_pos (by linarith : 0 < 2-r)
      (by linarith : 0 < r)]
  have hre : 2 * z.re + (r - 1) = 0 := by
    apply (mul_eq_zero.mp (show (2 * z.re + (r - 1)) * z.im = 0 by nlinarith only [qi])).resolve_right im_ne
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  nlinarith [show (2 * z.re + (r - 1)) * z.re = 0 by rw [hre, zero_mul], sq_nonneg (‖z‖-1)]

theorem trib_pisot : IrredPisot trib tribRoot := by
  obtain ⟨hr, hr2, eqn⟩ := cubic_root_exists.choose_spec
  change 1 < tribRoot at hr
  change tribRoot < 2 at hr2
  change tribRoot^3 - tribRoot^2 - tribRoot - 1 = 0 at eqn
  have root : (cubic ℚ).aeval tribRoot = 0 := by simpa [cubic] using eqn
  have hm := minpoly.eq_of_irreducible_of_monic cubic_irreducible root
    (show (cubic ℚ).Monic by unfold cubic; monicity!)
  refine ⟨trib_char ▸ cubic_irreducible, trib_char ▸ root, hr,
    ⟨cubic ℤ, by unfold cubic; monicity!, by simpa [cubic] using eqn⟩, ?_⟩
  intro z hz hne
  rw [← hm] at hz
  exact cubic_conjugate hr hr2 eqn (by simpa [cubic] using hz) hne

/-- Perron lengths normalized by giving letter b length one. -/
def fibLengths : Fin 2 → ℝ := ![φ, 1]

theorem fib_lengths : Lengths fib φ fibLengths := by
  constructor
  · intro i
    fin_cases i
    · exact Real.goldenRatio_pos
    · exact zero_lt_one
  · intro i
    fin_cases i <;> simp [fibLengths, matrix, fib, Fin.sum_univ_two, ← sq]

/-- A common prefix is a longest common sublist if every remaining tag on
the first path is absent from the entire second path. -/
private theorem lcs_prefix {α : Type*} (p s t : List α)
    (disjoint : ∀ x ∈ s, x ∉ p ++ t) : lcs (p ++ s) (p ++ t) = p.length := by
  classical
  unfold lcs
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    split
    · obtain ⟨l, rfl, hs, ht⟩ := ‹∃ _, _›
      exact (hs.of_sublist_append_left (fun x hx hxs => disjoint x hxs (ht.mem hx))).length_le
    · exact Nat.zero_le _
  · have hs := List.sublist_append_left p s
    have ht := List.sublist_append_left p t
    have h := Finset.le_sup (f := fun n => if ∃ w : List α, w.length = n ∧
        w.Sublist (p ++ s) ∧ w.Sublist (p ++ t) then n else 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hs.length_le))
    simpa only [if_pos (show ∃ w : List α, w.length = p.length ∧
      w.Sublist (p ++ s) ∧ w.Sublist (p ++ t) from ⟨p, rfl, hs, ht⟩)] using h

theorem fib_aligned_zero : aligned fib fibLengths 0 1 0 = 2 := by
  let s : List (Fin 2 × ℝ) := [(0, 0), (1, φ)]
  let t : List (Fin 2 × ℝ) := [(1, 0), (0, 1)]
  have hs : tagged fibLengths [0, 1] = s := by simp [tagged, lengthH, fibLengths, s]
  have ht : tagged fibLengths [1, 0] = t := by simp [tagged, lengthH, fibLengths, t]
  have hl := lcs_prefix [] s t (by
    simp [s, t]
    linarith [Real.sqrt_nonneg 5])
  change edit (tagged fibLengths [0, 1]) (tagged fibLengths [1, 0]) = 2
  rw [hs, ht, edit, show lcs s t = 0 by simpa using hl]
  norm_num [s, t]

theorem fib_aligned_two : aligned fib fibLengths 0 1 2 = 2 := by
  let p : List (Fin 2 × ℝ) := [(0, 0), (1, φ), (0, φ + 1)]
  let j := φ + 1 + φ
  let s : List (Fin 2 × ℝ) := [(0, j), (1, j + φ)]
  let t : List (Fin 2 × ℝ) := [(1, j), (0, j + 1)]
  have hs : tagged fibLengths [0, 1, 0, 0, 1] = p ++ s := by
    simp [tagged, lengthH, fibLengths, p, s, j, add_assoc]
  have ht : tagged fibLengths [0, 1, 0, 1, 0] = p ++ t := by
    simp [tagged, lengthH, fibLengths, p, t, j, add_assoc]
  have hl := lcs_prefix p s t (by
    simp [s, t, p, j]
    constructor
    · linarith [Real.goldenRatio_pos]
    · linarith [Real.sqrt_nonneg 5])
  change edit (tagged fibLengths [0, 1, 0, 0, 1]) (tagged fibLengths [0, 1, 0, 1, 0]) = 2
  rw [hs, ht, edit, hl]
  norm_num [s, t, p]

/-- The two concrete systems inherit both spectral conclusions of Theorem 1. -/
theorem fib_spectrum (ν) (hv : ShiftProbability fib ν) :
    ShiftSpectrum fib ν ∧ ∀ h, Lengths fib φ h →
      FlowProbability (suspMeasure ν h) ∧ FlowSpectrum (suspMeasure ν h) :=
  (Pisot.pisot fib φ fib_pisot).2.2 ν hv

theorem trib_spectrum (ν) (hv : ShiftProbability trib ν) :
    ShiftSpectrum trib ν ∧ ∀ h, Lengths trib tribRoot h →
      FlowProbability (suspMeasure ν h) ∧ FlowSpectrum (suspMeasure ν h) :=
  (Pisot.pisot trib tribRoot trib_pisot).2.2 ν hv

end Pisot.Sanity
