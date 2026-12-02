import Pisot.ExternalAxioms
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.Perfect

noncomputable section
namespace Pisot
open MeasureTheory Set Function Polynomial
variable {d : ℕ}
/-- §2 after the one-letter reduction [sec:psc-setting]. The only standing data. -/
structure Setting (d : ℕ) where
  two : 2 ≤ d
  σ : Subst d
  ρ : ℝ
  hp : IrredPisot σ ρ
  h : Fin d → ℝ
  hl : Lengths σ ρ h
  ν : Measure (Omega σ)
  hv : ShiftProbability σ ν
private abbrev ratMatrix (σ : Subst d) := (matrix σ).map fun n => (n : ℚ)

private theorem restrict_aeval {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Module.End ℚ M) (V : Submodule ℚ M) (stable : ∀ x ∈ V, f x ∈ V)
    (p : ℚ[X]) (v : V) : ((aeval (f.restrict stable) p v : V) : M) = aeval f p v.val := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp,hq]
  | monomial n a ih =>
    simp only [pow_succ,← mul_assoc,map_mul,aeval_X,Module.End.mul_apply]
    simpa only [map_mul,Module.End.mul_apply] using ih (f.restrict stable v)

private theorem invariant_end {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (f : Module.End ℚ M) (irr : Irreducible f.charpoly) (V : Submodule ℚ M)
    (stable : ∀ x ∈ V, f x ∈ V) : V = ⊥ ∨ V = ⊤ := by
  classical
  by_cases h : V = ⊥
  · exact Or.inl h
  right
  letI : Nontrivial V := V.nontrivial_iff_ne_bot.mpr h
  let g := f.restrict (p := V) stable
  have root : aeval g f.charpoly = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (restrict_aeval f V stable f.charpoly v).trans (LinearMap.congr_fun f.aeval_self_charpoly v.val)
  have eq := minpoly.eq_of_irreducible_of_monic irr root f.charpoly_monic
  have deg := Polynomial.natDegree_le_of_dvd g.minpoly_dvd_charpoly g.charpoly_monic.ne_zero
  rw [← eq,LinearMap.charpoly_natDegree,LinearMap.charpoly_natDegree] at deg
  exact by_contra fun ht => (not_lt_of_ge deg) (Submodule.finrank_lt ht)

private theorem invariant_trivial (A : Matrix (Fin d) (Fin d) ℚ) (irr : Irreducible A.charpoly)
    (V : Submodule ℚ (Fin d → ℚ)) (stable : ∀ x ∈ V, A.mulVec x ∈ V) : V = ⊥ ∨ V = ⊤ :=
  invariant_end A.mulVecLin (by simpa only [Matrix.charpoly_mulVecLin] using irr) V stable

private theorem reachable (σ : Subst d) (irr : Irreducible (ratMatrix σ).charpoly)
    (i j : Fin d) : ∃ k : ℕ, 0 < (matrix σ ^ k) i j := by
  classical
  let v (k : ℕ) (t : Fin d) := ((matrix σ ^ k) t j : ℚ)
  let A := ratMatrix σ
  let V := Submodule.span ℚ (range v)
  have hv (k) : v k ∈ V := Submodule.subset_span ⟨k,rfl⟩
  have next (k) : A.mulVec (v k) = v (k+1) := by
    funext t; simp [v,A,ratMatrix,Matrix.mulVec,dotProduct,pow_succ',Matrix.mul_apply]
  have stable : ∀ x ∈ V, A.mulVec x ∈ V := by
    intro x hx
    apply (show V ≤ V.comap A.mulVecLin from ?_) hx
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change A.mulVec (v k) ∈ V
    rw [next]; exact hv _
  have nz : V ≠ ⊥ := by
    intro eq
    have hh := hv 0
    rw [eq,Submodule.mem_bot] at hh
    have := congrFun hh j
    simp [v] at this
  have full := (invariant_trivial A irr V stable).resolve_left nz
  have nonneg (k : ℕ) (a b : Fin d) : 0 ≤ (matrix σ ^ k) a b := by
    induction k generalizing a with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ k ih => rw [pow_succ',Matrix.mul_apply]; exact Finset.sum_nonneg fun t _ => mul_nonneg (by simp [matrix]) (ih t)
  by_contra! h
  have sub : V ≤ LinearMap.ker (LinearMap.proj i : (Fin d → ℚ) →ₗ[ℚ] ℚ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change ((matrix σ ^ k) i j : ℚ) = 0
    exact_mod_cast le_antisymm (h k) (nonneg k i j)
  have zero := sub (show Pi.single i (1:ℚ) ∈ V by rw [full]; trivial)
  change (Pi.single i (1:ℚ) : Fin d → ℚ) i = 0 at zero
  simp at zero

private theorem pisot_poly (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ) :
    (ratMatrix σ).charpoly = minpoly ℚ ρ :=
  minpoly.eq_of_irreducible_of_monic hp.1 hp.2.1 (Matrix.charpoly_monic _)

private theorem complex_poly (σ : Subst d) :
    ((matrix σ).map fun n => (n:ℂ)).charpoly = (ratMatrix σ).charpoly.map (algebraMap ℚ ℂ) := by
  rw [← Matrix.charpoly_map]
  congr 1

private theorem simple_nonzero_spectrum (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ) :
    (((matrix σ).map fun n => (n:ℂ)).charpoly).Separable ∧ (ratMatrix σ).charpoly.coeff 0 ≠ 0 := by
  have integ : IsIntegral ℚ ρ := ⟨_,(ratMatrix σ).charpoly_monic,hp.2.1⟩
  constructor
  · rw [complex_poly]; exact (PerfectField.separable_of_irreducible hp.1).map
  · rw [pisot_poly σ ρ hp]; exact minpoly.coeff_zero_ne_zero integ (zero_lt_one.trans hp.2.2.1).ne'

/-- Lemma 2.1 [le:primitive], independently of the choice of roof or measure. -/
theorem primitivity [NeZero d] (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ) :
    Primitive σ ∧ IsUnit ((matrix σ).map fun n => (n : ℚ)) ∧ 0 < ρ ∧
    (((matrix σ).map fun n => (n : ℂ)).charpoly).IsRoot ρ ∧
    ∀ z : ℂ, (((matrix σ).map fun n => (n : ℂ)).charpoly).IsRoot z → z ≠ ρ → ‖z‖ < ρ := by
  have pos := zero_lt_one.trans hp.2.2.1
  have eq := pisot_poly σ ρ hp
  have root : (((matrix σ).map fun n => (n:ℂ)).charpoly).IsRoot ρ := by
    rw [complex_poly,Polynomial.IsRoot,Polynomial.eval_map]
    change aeval (ρ:ℂ) (ratMatrix σ).charpoly = 0
    change aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) ρ) (ratMatrix σ).charpoly = 0
    rw [Polynomial.aeval_algHom_apply,hp.2.1,map_zero]
  have dom (z : ℂ) (hz : (((matrix σ).map fun n => (n:ℂ)).charpoly).IsRoot z) (hne : z ≠ ρ) :
      ‖z‖ < ρ := by
    rw [complex_poly,eq,Polynomial.IsRoot,Polynomial.eval_map] at hz
    exact (hp.2.2.2.2 z hz hne).trans hp.2.2.1
  refine ⟨(External.perronFrobenius σ ρ (reachable σ hp.1) pos root dom).1,?_,pos,root,dom⟩
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_eq_sign_charpoly_coeff]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (simple_nonzero_spectrum σ ρ hp).2
variable (S : Setting d)
private def ratForm (v : Fin d → ℝ) : (Fin d → ℚ) →ₗ[ℚ] ℝ where
  toFun q := ∑ i, (q i : ℝ)*v i
  map_add' q r := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t q := by simp [Rat.smul_def,Finset.mul_sum,mul_assoc]

private theorem eigen_indep (A : Matrix (Fin d) (Fin d) ℚ) (irr : Irreducible A.charpoly)
    (ρ : ℝ) (v : Fin d → ℝ) (pos : ∀ i, 0 < v i) (hd : 0 < d)
    (eig : ∀ i, ∑ j, (A i j : ℝ)*v j = ρ*v i) : LinearIndependent ℚ v := by
  classical
  let V := LinearMap.ker (ratForm v)
  have st (q : Fin d → ℚ) (hq : q ∈ V) : A.transpose.mulVec q ∈ V := by
    change ∑ i, ((A.transpose.mulVec q i : ℚ):ℝ)*v i = 0
    change ∑ i, (q i:ℝ)*v i = 0 at hq
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, (q i : ℝ)*(∑ j, (A i j:ℝ)*v j) := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = ρ*∑ i, (q i:ℝ)*v i := by simp only [eig,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [hq,mul_zero]
  have nontop : V ≠ ⊤ := by
    intro he
    let i : Fin d := ⟨0,hd⟩
    have hz : Pi.single i (1:ℚ) ∈ V := he ▸ Submodule.mem_top
    change ∑ j, (((Pi.single i (1:ℚ) : Fin d → ℚ) j : ℚ):ℝ)*v j = 0 at hz
    simp [Pi.single_apply,apply_ite (fun x : ℚ => (x:ℝ)),ite_mul] at hz
    exact (pos i).ne' hz
  have zero := (invariant_trivial A.transpose (by simpa using irr) V st).resolve_right nontop
  apply Fintype.linearIndependent_iff.mpr
  intro q hq i
  have mem : q ∈ V := by simpa [V,ratForm,Rat.smul_def] using hq
  rw [zero,Submodule.mem_bot] at mem
  exact congrFun mem i

private theorem orbit_rational (x : Omega S.σ) (N : ℕ) (hN : 0 < N) (period : shift S.σ (N:ℤ) x = x) :
    ∃ q : Fin d → ℚ, ∀ i, freq S.ν i = q i := by
  classical
  let y (j : ℕ) := shift S.σ (j:ℤ) x
  let μ : Measure (Omega S.σ) := (N:ENNReal)⁻¹ • ∑ j ∈ Finset.range N, Measure.dirac (y j)
  have ne : (N:ENNReal) ≠ 0 := by exact_mod_cast hN.ne'
  have wrap : y N = y 0 := period.trans (by apply Subtype.ext; funext t; simp [y,shift])
  have suc (j) : shift S.σ 1 (y j) = y (j+1) := by
    apply Subtype.ext; funext t
    change x.1 ((t+1)+j) = x.1 (t+(↑(j+1:ℕ):ℤ)); exact congrArg x.1 (by omega)
  have mf := S.hv.2.measurable
  have applyμ (E : Set (Omega S.σ)) (hE : MeasurableSet E) :
      μ E = (N:ENNReal)⁻¹ * ∑ j ∈ Finset.range N, (if y j ∈ E then 1 else 0) := by
    simp [μ,Measure.smul_apply,Measure.finset_sum_apply,Measure.dirac_apply' _ hE,Set.indicator]
  have inv : ShiftProbability S.σ μ := by
    constructor
    · exact ⟨by rw [applyμ _ MeasurableSet.univ]; simp only [Set.mem_univ,if_true,Finset.sum_const,Finset.card_range,nsmul_one]; exact ENNReal.inv_mul_cancel ne (by simp)⟩
    · refine ⟨mf,?_⟩
      ext E hE
      rw [Measure.map_apply mf hE,applyμ _ (mf hE),applyμ _ hE]
      congr 1
      let F (k : ℕ) : ENNReal := if y k ∈ E then 1 else 0
      simp only [Set.mem_preimage,suc]
      change ∑ k ∈ Finset.range N,F (k+1) = ∑ k ∈ Finset.range N,F k
      -- Count in ℕ first, so cancellation does not require finite ENNReal summands.
      let c (k : ℕ) : ℕ := if y k ∈ E then 1 else 0
      have h := (Finset.sum_range_succ' c N).symm.trans (Finset.sum_range_succ c N)
      rw [show c N=c 0 by simp only [c,wrap]] at h
      have H := congrArg (fun z : ℕ => (z:ENNReal)) (Nat.add_right_cancel h)
      simpa only [F,c,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using H
  letI : NeZero d := ⟨by have := S.two; omega⟩
  have uniq := (External.primitiveShift S.σ (primitivity S.σ S.ρ S.hp).1 S.ρ S.h S.hl S.hp.2.2.1).2
  have eq := uniq.unique S.hv inv
  refine ⟨fun i => ((Finset.range N).filter (fun j => (y j).1 0=i)).card / (N:ℚ),fun i => ?_⟩
  have hm : MeasurableSet {z : Omega S.σ | z.1 0=i} := measurableSet_eq_fun
    ((continuous_apply (0:ℤ)).comp continuous_subtype_val).measurable measurable_const
  rw [freq,eq,measureReal_def,applyμ _ hm]
  have count (E : Set (Omega S.σ)) :
      (∑ j ∈ Finset.range N, (if y j ∈ E then (1:ENNReal) else 0)) =
        ((Finset.range N).filter (fun j => y j ∈ E)).card :=
    Finset.sum_boole _ _
  rw [count]
  simp [div_eq_inv_mul]
  left; congr 1; ext j; simp


/-- Lemma 2.2 [le:independent]. Both independent tuples and absence of periodic sequences. -/
theorem independent : LinearIndependent ℚ S.h ∧ LinearIndependent ℚ (freq S.ν) ∧
    ∀ x : Omega S.σ, ∀ n : ℤ, shift S.σ n x = x → n = 0 := by
  letI : NeZero d := ⟨by have := S.two; omega⟩
  have h := eigen_indep (ratMatrix S.σ) S.hp.1 S.ρ S.h S.hl.1 (Nat.pos_of_neZero d) (by simpa [ratMatrix] using S.hl.2)
  have freqData := External.cylinderFrequencies S.σ (primitivity S.σ S.ρ S.hp).1 S.ρ S.h S.hl S.hp.2.2.1 S.ν S.hv
  have f := eigen_indep (ratMatrix S.σ).transpose (by simpa using S.hp.1) S.ρ _ freqData.1
    (Nat.pos_of_neZero d) (by simpa [ratMatrix] using freqData.2.2)
  refine ⟨h,f,fun x n hn => ?_⟩
  by_contra ne
  have period : shift S.σ (n.natAbs:ℤ) x = x := by
    cases n with
    | ofNat m => exact hn
    | negSucc m =>
      have hh := congrArg (shift S.σ (m+1:ℕ)) hn
      apply hh.symm.trans
      apply Subtype.ext; funext t
      change x.1 ((t+(↑(m+1:ℕ):ℤ)) + Int.negSucc m) = x.1 t
      exact congrArg x.1 (by omega)
  obtain ⟨q,hq⟩ := orbit_rational S x n.natAbs (Int.natAbs_pos.mpr ne) period
  have ind : LinearIndependent ℚ q := LinearIndependent.of_comp (Algebra.linearMap ℚ ℝ) (by
    convert f using 1; exact funext fun i => (hq i).symm)
  have dim := ind.fintype_card_le_finrank
  simp at dim
  have := S.two
  omega
/-- §2 before Lemma 2.3 [le:contraction]. Minimum positive tile length. -/
def minTile := (Finset.univ : Finset (Fin d)).inf' (Finset.univ_nonempty_iff.mpr
  ⟨⟨0, by have := S.two; omega⟩⟩) S.h
/-- §2 before Lemma 2.3 [le:contraction]. Counts per unit geometric length. -/
def unitFreq (i : Fin d) := freq S.ν i / meanRoof S.ν S.h
/-- §2 before Lemma 2.3 [le:contraction]. Linear height on real columns. -/
def height (v : Fin d → ℝ) := ∑ i, S.h i * v i
/-- §2 before Lemma 2.3 [le:contraction]. The real frequency line. -/
def frequencyLine := Set.range (fun t : ℝ => t • unitFreq S)
/-- §2 before Lemma 2.3 [le:contraction]. The contracting hyperplane E. -/
def hyperplane : Set (Fin d → ℝ) := {v | height S v = 0}
/-- §2 before Lemma 2.3 [le:contraction]. Projection along the frequency line. -/
def proj (v : Fin d → ℝ) : Fin d → ℝ := v - height S v • unitFreq S
/-- §2, Lemma 2.3 [le:contraction]. Euclidean norm (the function-space norm would be sup). -/
def euclid (v : Fin d → ℝ) := Real.sqrt (∑ i, v i ^ 2)
/-- §2, Lemma 2.3 [le:contraction]. Operator norm estimate in pointwise form. -/
def Contracts (θ : ℝ) := 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, ∀ j : ℕ, ∀ v : Fin d → ℝ,
  euclid ((((matrix S.σ).map fun n => (n : ℝ)).transpose ^ j).mulVec (proj S v))
    ≤ C * θ^j * euclid v
private theorem freq_data : (∀ i, 0 < freq S.ν i) ∧ (∑ i, freq S.ν i) = 1 ∧
    ∀ i, ∑ j, (matrix S.σ j i : ℝ) * freq S.ν j = S.ρ * freq S.ν i := by
  letI : NeZero d := ⟨by have := S.two; omega⟩
  exact External.cylinderFrequencies _ (primitivity _ _ S.hp).1 _ _ S.hl S.hp.2.2.1 _ S.hv

private theorem mean_pos : 0 < meanRoof S.ν S.h := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by have := S.two; omega⟩⟩
  exact Finset.sum_pos (fun i _ => mul_pos (S.hl.1 i) ((freq_data S).1 i)) Finset.univ_nonempty

private theorem h_add (v w : Fin d → ℝ) : height S (v+w) = height S v + height S w := by
  simp [height,mul_add,Finset.sum_add_distrib]
private theorem h_unit : height S (unitFreq S) = 1 := by
  simp only [height,unitFreq,mul_div_assoc',← Finset.sum_div]
  exact div_self (mean_pos S).ne'
private theorem l2_norm (v : Fin d → ℝ) : ‖WithLp.toLp 2 v‖ = euclid v := by
  simp [EuclideanSpace.norm_eq,euclid,Real.norm_eq_abs]
private abbrev matR := ((matrix S.σ).map fun n => (n : ℝ)).transpose

private theorem mat_freq : (matR S).mulVec (unitFreq S) = S.ρ • unitFreq S := by
  funext i
  simpa [Matrix.mulVec,dotProduct,unitFreq,← mul_div_assoc,← Finset.sum_div] using
    congrArg (· / meanRoof S.ν S.h) ((freq_data S).2.2 i)

private theorem mat_height (v : Fin d → ℝ) : height S ((matR S).mulVec v) = S.ρ*height S v := by
  change S.h ⬝ᵥ ((matR S).mulVec v) = _
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  have he : (((matrix S.σ).map fun n => (n : ℝ)).mulVec S.h) = S.ρ • S.h := funext S.hl.2
  rw [he,smul_dotProduct]
  rfl

private theorem mat_proj (v : Fin d → ℝ) :
    (matR S).mulVec (proj S v) = proj S ((matR S).mulVec v) := by
  rw [proj,Matrix.mulVec_sub,Matrix.mulVec_smul,mat_freq,proj,mat_height,smul_smul,mul_comm]

private theorem coord_le (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ euclid v := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private def complexVec (v : Fin d → ℝ) : Fin d → ℂ := fun i => v i

private abbrev complexMat := ((matrix S.σ).map fun n => (n : ℂ)).transpose

private def complexProj : Module.End ℂ (Fin d → ℂ) :=
  LinearMap.id - (∑ i, (S.h i : ℂ) • (LinearMap.proj i : (Fin d → ℂ) →ₗ[ℂ] ℂ)).smulRight (complexVec (unitFreq S))

private theorem complex_proj_real (v : Fin d → ℝ) : complexProj S (complexVec v) = complexVec (proj S v) := by
  funext i
  simp [complexProj,complexVec,proj,height,LinearMap.smulRight_apply,Finset.sum_apply]

private theorem complex_mat_real (v : Fin d → ℝ) :
    (complexMat S).mulVec (complexVec v) = complexVec ((matR S).mulVec v) := by
  funext i; simp [complexVec,complexMat,matR,Matrix.mulVec,dotProduct]

private theorem complex_pow_real (k : ℕ) (v : Fin d → ℝ) :
    ((complexMat S).mulVecLin^k) (complexVec v) = complexVec (((matR S)^k).mulVec v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ',← Matrix.mulVec_mulVec]
    exact complex_mat_real S _

private theorem proj_pow (v : Fin d → ℝ) (k : ℕ) : proj S (((matR S)^k).mulVec v) =
    ((matR S)^k).mulVec (proj S v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← mat_proj,ih]

private theorem norm_complexVec (v : Fin d → ℝ) : ‖complexVec v‖ ≤ euclid v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by simpa [complexVec,Real.norm_eq_abs] using coord_le v i

private theorem euclid_upper (v : Fin d → ℝ) : euclid v ≤ Real.sqrt d * ‖complexVec v‖ := by
  have h (i) : |v i| ≤ ‖complexVec v‖ := by simpa [complexVec,Real.norm_eq_abs] using norm_le_pi_norm (complexVec v) i
  unfold euclid
  rw [← Real.sqrt_sq (norm_nonneg (complexVec v)),← Real.sqrt_mul (Nat.cast_nonneg d)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin d, ‖complexVec v‖^2 := Finset.sum_le_sum fun i _ => by nlinarith [sq_abs (v i),sq_le_sq' (by linarith [(abs_le.mp (h i)).1] : -‖complexVec v‖ ≤ v i) (abs_le.mp (h i)).2]
    _ = _ := by simp

private theorem diagonal_bound {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ (Fin d → ℂ))
    (T Q : Module.End ℂ (Fin d → ℂ)) (z : ι → ℂ) (eig : ∀ i, T.HasEigenvector (z i) (b i))
    (kill : ∀ i, ‖z i‖ < 1 ∨ Q (b i) = 0) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧ ∀ n : ℕ, ∀ v, ‖Q ((T^n) v)‖ ≤ C*θ^n*‖v‖ := by
  classical
  let a (i) := if ‖z i‖ < 1 then ‖z i‖ else 0
  let F := insert (1/2 : ℝ) (Finset.univ.image a)
  have ne : F.Nonempty := ⟨_,Finset.mem_insert_self ..⟩
  let θ := F.max' ne
  have pos : 0 < θ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (F.le_max' _ (Finset.mem_insert_self ..))
  have lt : θ < 1 := by
    have mem := F.max'_mem ne
    rcases Finset.mem_insert.mp mem with h|h
    · change θ=1/2 at h; rw [h]; norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      change a i=θ at hi
      rw [← hi]; dsimp [a]; split <;> first | assumption | norm_num
  let c (i : ι) := (b.coord i).toContinuousLinearMap
  let K (i : ι) := ‖c i‖*‖Q (b i)‖
  refine ⟨θ,∑ i,K i,pos,lt,Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _),?_⟩
  intro n v
  have term (i) : ‖Q ((T^n) (b.repr v i • b i))‖ ≤ K i*θ^n*‖v‖ := by
    rw [map_smul,(eig i).pow_apply,map_smul,map_smul]
    rcases kill i with h|h
    · have hθ : ‖z i‖ ≤ θ := by
        have := F.le_max' (a i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))
        simpa only [a,if_pos h] using this
      have hc : ‖b.repr v i‖ ≤ ‖c i‖*‖v‖ := (c i).le_opNorm v
      rw [norm_smul,norm_smul,norm_pow]
      calc
        _ ≤ (‖c i‖*‖v‖)*(θ^n*‖Q (b i)‖) := by gcongr
        _ = _ := by dsimp [K]; ring
    · rw [h,smul_zero,smul_zero,norm_zero]
      dsimp [K]; positivity
  calc
    _ = ‖∑ i,Q ((T^n) (b.repr v i • b i))‖ := by rw [← map_sum,← map_sum,b.sum_repr]
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ i,K i*θ^n*‖v‖ := Finset.sum_le_sum fun i _ => term i
    _ = _ := by simp only [Finset.sum_mul]

/-- Lemma 2.3 [le:contraction]. Exponential contraction. -/
theorem contraction : ∃ θ, Contracts S θ := by
  classical
  let T : Module.End ℂ (Fin d → ℂ) := (complexMat S).mulVecLin
  let p := (complexMat S).charpoly
  have eq : p = (ratMatrix S.σ).charpoly.map (algebraMap ℚ ℂ) := by
    rw [← complex_poly]; exact Matrix.charpoly_transpose _
  have sep : p.Separable := by
    change ((complexMat S).charpoly).Separable
    rw [complexMat,Matrix.charpoly_transpose]
    exact (simple_nonzero_spectrum S.σ S.ρ S.hp).1
  let F := p.roots.toFinset
  have card : F.card = d := by
    have num : p.natDegree=p.roots.card := by simpa using Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits p)
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),← num]
    exact (Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin _)
  letI : Nonempty F := by
    have ne : F.Nonempty := Finset.card_pos.mp (by rw [card]; have := S.two; omega)
    exact ne.to_subtype
  have roots (i : F) : p.IsRoot i.val :=
    (Polynomial.mem_roots (complexMat S).charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp i.2)
  let U := complexVec (unitFreq S)
  have UF : T.HasEigenvector (S.ρ:ℂ) U := by
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      change (complexMat S).mulVec (complexVec _) = _
      rw [complex_mat_real,mat_freq]
      funext i; simp [U,complexVec]
    · intro he
      let i : Fin d := ⟨0,by have := S.two; omega⟩
      have pos : 0 < unitFreq S i := div_pos ((freq_data S).1 i) (mean_pos S)
      have hh := congrFun he i
      simp [U,complexVec,pos.ne'] at hh
  have chooseVec (i : F) : ∃ v, T.HasEigenvector i.val v ∧ (i.val = S.ρ → v = U) := by
    by_cases h : i.val = S.ρ
    · exact ⟨U,h ▸ UF,fun _ => rfl⟩
    · obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T i.val).mpr
          (by simpa only [T,Matrix.charpoly_mulVecLin] using roots i)).exists_hasEigenvector
      exact ⟨v,hv,fun hh => (h hh).elim⟩
  choose v eig axis using chooseVec
  have lin := T.eigenvectors_linearIndependent' _ Subtype.coe_injective v eig
  let b := basisOfLinearIndependentOfCardEqFinrank lin (by simp [card] : Fintype.card F = Module.finrank ℂ (Fin d → ℂ))
  have bv (i : F) : b i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i
  have killed (i : F) : ‖i.val‖ < 1 ∨ complexProj S (b i) = 0 := by
    by_cases he : i.val = S.ρ
    · right
      rw [bv,axis i he,show U=complexVec (unitFreq S) from rfl,complex_proj_real,proj,h_unit,one_smul,sub_self]
      funext j; simp [complexVec]
    · left
      have h := roots i
      rw [eq,pisot_poly S.σ S.ρ S.hp,Polynomial.IsRoot,Polynomial.eval_map] at h
      exact S.hp.2.2.2.2 _ h he
  obtain ⟨θ,C,hθ,hθ',hC,bound⟩ := diagonal_bound b T (complexProj S) _ (fun i => bv i ▸ eig i) killed
  refine ⟨θ,hθ,hθ',Real.sqrt d*C,fun n w => ?_⟩
  have hh := bound n (complexVec w)
  rw [show (T^n) (complexVec w) = _ from complex_pow_real S n w,complex_proj_real,proj_pow] at hh
  calc
    _ ≤ _ := euclid_upper _
    _ ≤ Real.sqrt d*(C*θ^n*euclid w) := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (norm_complexVec w) (mul_nonneg hC (pow_nonneg hθ.le _)))) (Real.sqrt_nonneg _)
    _ = _ := by ring
private def counts (w : List (Fin d)) : Fin d → ℝ := fun i => ab w i

private theorem counts_append (w v : List (Fin d)) : counts (w++v) = counts w+counts v := by
  funext i; simp [counts,ab]

private theorem counts_subst (w : List (Fin d)) : counts (substWord S.σ w) = (matR S).mulVec (counts w) := by
  induction w with
  | nil => funext i; simp [counts,ab,substWord,Matrix.mulVec,dotProduct]
  | cons i w ih =>
    change counts (S.σ.word i ++ substWord S.σ w) = _
    have add : counts (i::w) = (Pi.single i (1:ℝ)) + counts w := by
      funext j
      by_cases h : i=j <;> simp [h,counts,ab,eq_comm,add_comm]
    rw [counts_append,ih,add,Matrix.mulVec_add]; congr 1
    funext j; simp [counts,ab,matR,Matrix.mulVec,dotProduct,matrix,Pi.single_apply,mul_ite]

private theorem height_counts (w : List (Fin d)) : height S (counts w) = lengthH S.h w := by
  change ∑ i,S.h i * (w.count i:ℝ) = _
  induction w with
  | nil => simp [lengthH]
  | cons a w ih =>
    simp only [List.count_cons,Nat.cast_add,mul_add,Finset.sum_add_distrib,ih]
    simp [lengthH,add_comm,mul_ite]

private theorem total_counts (w : List (Fin d)) : ∑ i, counts w i = w.length := by
  change ∑ i,(w.count i:ℝ) = _
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [List.count_cons,Finset.sum_add_distrib,ih,apply_ite (fun n : ℕ => (n:ℝ))]

private theorem proj_add (v w : Fin d → ℝ) : proj S (v+w) = proj S v + proj S w := by
  simp only [proj,h_add,add_smul]; abel

private def pieceSize (σ : Subst d) := 1 + ∑ i, (σ.word i).length

private theorem prefix_split (σ : Subst d) (w : List (Fin d)) (n : ℕ) :
    ∃ m q, (substWord σ w).take n = substWord σ (w.take m) ++ q ∧ q.length ≤ pieceSize σ := by
  induction w generalizing n with
  | nil => exact ⟨0,[],by simp [substWord],Nat.zero_le _⟩
  | cons i w ih =>
    change ∃ m q, (σ.word i ++ substWord σ w).take n = _ ∧ _
    by_cases h : n ≤ (σ.word i).length
    · refine ⟨0,(σ.word i).take n,by simp [substWord,List.take_append_of_le_length h],?_⟩
      have h' := Finset.single_le_sum (f := fun i => (σ.word i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact (List.length_take_le ..).trans (h.trans (h'.trans (Nat.le_add_left _ _)))
    · obtain ⟨m,q,eq,hq⟩ := ih (n-(σ.word i).length)
      unfold substWord at eq
      exact ⟨m+1,q,by simp only [List.take_append,List.take_of_length_le (Nat.le_of_not_ge h),
        List.take_succ_cons,substWord,List.flatMap_cons,eq,List.append_assoc],hq⟩

private theorem norm_counts {w : List (Fin d)} (h : w.length ≤ pieceSize S.σ) :
    euclid (counts w) ≤ Real.sqrt d * pieceSize S.σ := by
  apply (euclid_upper _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  have H := (List.count_le_length (a := i) (l := w)).trans h
  simpa [complexVec,counts,ab] using (show ((w.count i:ℕ):ℝ) ≤ (pieceSize S.σ:ℝ) by exact_mod_cast H)

private theorem euclid_add_le (v w : Fin d → ℝ) : euclid (v+w) ≤ euclid v + euclid w :=
  (l2_norm (v+w)) ▸ (l2_norm v) ▸ (l2_norm w) ▸ norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

private theorem prefix_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ m a n,
    euclid (proj S (counts (((substWord S.σ)^[m] [a]).take n))) ≤ K := by
  obtain ⟨θ,hθ,hlt,C,contract⟩ := contraction S
  let B := Real.sqrt d * pieceSize S.σ
  let D := max C 0 * B
  have Bpos : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have Dpos : 0 ≤ D := mul_nonneg (le_max_right ..) Bpos
  let K := D/(1-θ)
  have Kpos : 0 ≤ K := div_nonneg Dpos (by linarith)
  have recurrence : K*(1-θ)=D := div_mul_cancel₀ _ (by linarith)
  have piece (q : List (Fin d)) (hq : q.length ≤ pieceSize S.σ) (j : ℕ) :
      euclid (((matR S)^j).mulVec (proj S (counts q))) ≤ D*θ^j := by
    refine (contract j (counts q)).trans ?_
    have nn : 0 ≤ euclid (counts q) := Real.sqrt_nonneg _
    calc
      _ ≤ (max C 0)*θ^j*B := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hθ.le _)) (norm_counts S hq) nn (mul_nonneg (le_max_right ..) (pow_nonneg hθ.le _))
      _ = _ := by dsimp [D]; ring
  have main (m : ℕ) (a : Fin d) (n j : ℕ) :
      euclid (((matR S)^j).mulVec (proj S (counts (((substWord S.σ)^[m] [a]).take n)))) ≤ K*θ^j := by
    induction m generalizing n j with
    | zero =>
      apply (piece _ (by simp [pieceSize]) j).trans
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hθ.le _)
      nlinarith [mul_nonneg Kpos hθ.le]
    | succ m ih =>
      rw [iterate_succ_apply']
      obtain ⟨t,q,eq,hq⟩ := prefix_split S.σ ((substWord S.σ)^[m] [a]) n
      rw [eq,counts_append,counts_subst,proj_add,← mat_proj,Matrix.mulVec_add,
        Matrix.mulVec_mulVec,← pow_succ]
      refine (euclid_add_le _ _).trans ((add_le_add (ih t (j+1)) (piece q hq j)).trans ?_)
      rw [pow_succ,← recurrence]; apply le_of_eq; ring
  exact ⟨K,Kpos,fun m a n => by simpa using main m a n 0⟩

/-- Lemma 2.4 [le:balance]. All three bounds with one uniform constant. -/
theorem balance : ∃ C : ℝ, ∀ w, Legal S.σ w →
    euclid ((fun i => (ab w i : ℝ)) - lengthH S.h w • unitFreq S) ≤ C ∧
    euclid ((fun i => (ab w i : ℝ)) - (w.length : ℝ) • freq S.ν) ≤ C ∧
    |lengthH S.h w - meanRoof S.ν S.h * w.length| ≤ C := by
  classical
  obtain ⟨K,hK,pref⟩ := prefix_bound S
  let D := 2*K
  let L := (d:ℝ)*D
  let M := meanRoof S.ν S.h
  let f := freq S.ν
  refine ⟨max D (max (D+L*euclid f) (M*L)),?_⟩
  intro w hw
  obtain ⟨x,hx,j,eq⟩ := hw
  obtain ⟨m,a,left,right,hfull⟩ := hx j w.length
  rw [eq] at hfull
  let W := (substWord S.σ)^[m] [a]
  have pre (v : List (Fin d)) (h : v <+: W) : euclid (proj S (counts v)) ≤ K := by
    conv_lhs => rw [List.prefix_iff_eq_take.mp h]
    exact pref m a v.length
  have p₁ := pre left ⟨w++right,by simpa [List.append_assoc] using hfull⟩
  have p₂ := pre (left++w) ⟨right,hfull⟩
  rw [counts_append,proj_add] at p₂
  let e := proj S (counts w)
  have diff (v z : Fin d → ℝ) : euclid (v-z) ≤ euclid v + euclid z := by
    rw [← l2_norm,← l2_norm,← l2_norm]
    exact norm_sub_le (WithLp.toLp 2 v) (WithLp.toLp 2 z)
  have eBound : euclid e ≤ D := by
    have h := diff (proj S (counts left)+e) (proj S (counts left))
    rw [add_sub_cancel_left] at h
    change euclid (proj S (counts left)+e) ≤ K at p₂
    dsimp only [D]; linarith
  have form : e = counts w - lengthH S.h w • unitFreq S := by dsimp only [e,proj]; rw [height_counts]
  have sumE : ∑ i,e i = (w.length:ℝ)-lengthH S.h w/M := by
    simp only [form,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,total_counts,← Finset.mul_sum,
      unitFreq,← Finset.sum_div,(freq_data S).2.1,M]; ring
  have sumBound : |∑ i,e i| ≤ L := by
    calc
      _ ≤ ∑ i,|e i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i : Fin d,D := Finset.sum_le_sum fun i _ => (coord_le e i).trans eBound
      _ = _ := by simp [L]
  have pos : 0 < M := mean_pos S
  have lengthEq : lengthH S.h w - M*w.length = -M*(∑ i,e i) := by
    rw [sumE]; field_simp [pos.ne']; ring
  have countEq : counts w - (w.length:ℝ) • f = e - (∑ i,e i) • f := by
    rw [sumE,form]
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unitFreq,M,f]
    ring
  refine ⟨(form ▸ eBound).trans (le_max_left ..),?_,?_⟩
  · change euclid (counts w-(w.length:ℝ) • f) ≤ _
    rw [countEq]
    apply (diff _ _).trans
    have scale (t : ℝ) : euclid (t • f) = |t| * euclid f := by
      rw [← l2_norm,← l2_norm,← Real.norm_eq_abs]
      exact norm_smul t (WithLp.toLp 2 f)
    rw [scale]
    exact (add_le_add eBound (mul_le_mul_of_nonneg_right sumBound (Real.sqrt_nonneg _))).trans
      ((le_max_left ..).trans (le_max_right ..))
  · change |lengthH S.h w-M*w.length| ≤ _
    rw [lengthEq,abs_mul,abs_neg,abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left sumBound pos.le).trans ((le_max_right ..).trans (le_max_right ..))
end Pisot
