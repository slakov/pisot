import Pisot.Sec6_SpanAnnihilator
import Pisot.Statement
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Pisot
open MeasureTheory Set
variable {d : ℕ} (S : Setting d)
open Function
open scoped Classical
open private coeff_sum from Pisot.Sec6_SpanAnnihilator
open private ht_injective ht_expand ht_add ht_step boundary_path boundaryLin iteratePush child_length
  from Pisot.Sec5_LatticeCycles

private theorem finiteMass (v : Laurent d) (T : Finset (Lattice d)) :
    ∑ p ∈ T, |(v p : ℝ)| ≤ polyNorm v := by
  let U := T ∪ v.support
  have eq : polyNorm v = ∑ p ∈ U, |(v p : ℝ)| :=
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp)
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; positivity)

private theorem shiftedMass (v : Laurent d) (T : Finset (Lattice d)) (u : Lattice d) :
    ∑ p ∈ T, |(v (p+u) : ℝ)| ≤ polyNorm v := by
  convert finiteMass v (T.image (·+u)) using 1
  rw [Finset.sum_image (fun _ _ _ _ => add_right_cancel)]

private theorem twistCoeff (σ : Subst d) (k : ℕ) (D v : Laurent d) (p : Lattice d) :
    (twist σ k D * v) p = ∑ q ∈ D.support, D q * v (p - (expand σ)^[k] q) := by
  simp only [twist,Finsupp.sum,Finset.sum_mul]
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact (AddMonoidAlgebra.single_mul_apply v (D q) ((expand σ)^[k] q) p).trans (by rw [sub_eq_neg_add])

private theorem expandedHeight (k : ℕ) (p : Lattice d) :
    ht S ((expand S.σ)^[k] p) = S.ρ^k * ht S p := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply',ht_expand,ih,pow_succ]; ring

private theorem heightShift (p a b : Lattice d) :
    ht S (p + (a-b)) = ht S p + (ht S a - ht S b) := by
  simp [ht,height,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- Successive height strips unroll the finite geometric sum. -/
private def stripConstant (a r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + r * stripConstant a r n) / a

private theorem stripBound (D v : Laurent d) (a : Lattice d) (ha : a ∈ D.support)
    (δ : ℝ) (gap : ∀ q ∈ D.support.erase a, ht S a + δ ≤ ht S q)
    (low : ∀ p, v p ≠ 0 → 0 ≤ ht S p) (k n : ℕ) (T : Finset (Lattice d))
    (top : ∀ p ∈ T, ht S p < S.ρ^k * (n * δ)) :
    ∑ p ∈ T, |(v p : ℝ)| ≤
      stripConstant |(D a : ℝ)| (∑ q ∈ D.support.erase a, |(D q : ℝ)|) n *
        polyNorm (twist S.σ k D * v) := by
  let f := (expand S.σ)^[k]
  let R := D.support.erase a
  let P := twist S.σ k D * v
  have hp := pow_pos (zero_lt_one.trans S.hp.2.2.1) k
  have da : 0 < |(D a : ℝ)| := abs_pos.mpr (by exact_mod_cast Finsupp.mem_support_iff.mp ha)
  induction n generalizing T with
  | zero =>
    have hz (p) (h : p ∈ T) : v p = 0 := by
      by_contra hn
      have := low p hn
      simpa using (not_lt_of_ge this) (by simpa using top p h)
    simp [stripConstant,Finset.sum_congr rfl (fun p (h : p ∈ T) => congrArg (fun z : ℚ => |(z : ℝ)|) (hz p h))]
  | succ n ih =>
    let B := stripConstant |(D a : ℝ)| (∑ q ∈ R, |(D q : ℝ)|) n
    have one (p : Lattice d) : |(D a : ℝ)| * |(v p : ℝ)| ≤ |(P (p+f a) : ℝ)| +
        ∑ q ∈ R, |(D q : ℝ)| * |(v (p+(f a-f q)) : ℝ)| := by
      have eq := twistCoeff S.σ k D v (p+f a)
      rw [← Finset.sum_erase_add _ _ ha] at eq
      change P (p+f a) = (∑ q ∈ R, D q*v (p+f a-f q)) + D a*v (p+f a-f a) at eq
      simp only [add_sub_cancel_right,add_sub_assoc] at eq
      have eq' := congrArg (fun t : ℚ => (t:ℝ)) eq
      push_cast at eq'
      rw [← abs_mul,show (D a : ℝ)*(v p : ℝ) = _ from (eq_sub_of_add_eq' eq'.symm)]
      exact (abs_sub _ _).trans (add_le_add_left (by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun q => (D q : ℝ)*(v (p+(f a-f q)) : ℝ)) R) _)
    have prev (q) (hq : q ∈ R) :
        ∑ p ∈ T, |(v (p+(f a-f q)) : ℝ)| ≤ B*polyNorm P := by
      have bound := ih (T.image (·+(f a-f q))) (by
        rintro _ he
        obtain ⟨p,hpT,rfl⟩ := Finset.mem_image.mp he
        rw [heightShift,expandedHeight,expandedHeight]
        have h1 := top p hpT
        push_cast at h1
        nlinarith [mul_le_mul_of_nonneg_left (gap q hq) hp.le])
      rwa [Finset.sum_image (fun _ _ _ _ => add_right_cancel)] at bound
    rw [stripConstant,div_mul_eq_mul_div,le_div_iff₀ da,mul_comm _ |(D a : ℝ)|,
      Finset.mul_sum]
    calc
      _ ≤ _ := Finset.sum_le_sum (fun p (_ : p ∈ T) => one p)
      _ = _ := Finset.sum_add_distrib
      _ ≤ polyNorm P + ∑ q ∈ R, |(D q : ℝ)| *(B*polyNorm P) := by
        apply add_le_add (shiftedMass P T (f a))
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro q hq
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (prev q hq) (abs_nonneg _)
      _ = _ := by simp only [Finset.sum_mul,add_mul,one_mul,mul_assoc,B,R,P]

/-- Lemma 7.1 [le:denominator]. Uniform in k and all chains in the closed initial height strip. -/
theorem denominator (h : Fin d → ℝ) (D : Laurent d) (hD : D ≠ 0) (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, ∀ S : Setting d, S.h = h → ∀ k : ℕ, ∀ w : Chain d,
      (∀ i p, w i p ≠ 0 → ht S p ∈ Icc 0 (S.ρ^k*L)) →
      edgeNorm w ≤ K*edgeNorm (twist S.σ k D • w) := by
  classical
  by_cases hex : ∃ A : Setting d, A.h = h
  · obtain ⟨A,rfl⟩ := hex
    obtain ⟨a,ha,least⟩ := Finset.exists_min_image D.support (ht A)
      (Finsupp.support_nonempty_iff.mpr hD)
    let R := D.support.erase a
    obtain ⟨δ,m,cutoff,gap⟩ : ∃ (δ : ℝ) (m : ℕ), L < m*δ ∧ ∀ q ∈ R, ht A a + δ ≤ ht A q := by
      by_cases hn : R.Nonempty
      · obtain ⟨b,hb,minb⟩ := Finset.exists_min_image R (ht A) hn
        have hba := Finset.mem_erase.mp hb
        have pos : 0 < ht A b - ht A a := sub_pos.mpr ((least b hba.2).lt_of_ne
          (fun eq => hba.1 (ht_injective A eq.symm)))
        obtain ⟨m,hm⟩ := exists_nat_gt (L/(ht A b-ht A a))
        exact ⟨_,m,(div_lt_iff₀ pos).mp hm,by simpa using minb⟩
      · -- A single strip suffices for a monomial. The recurrence gives 1 / |D a|.
        exact ⟨2*L,1,by simpa using (show L < 2*L by linarith),fun q hq => (hn ⟨q,hq⟩).elim⟩
    refine ⟨stripConstant |(D a : ℝ)| (∑ q ∈ R, |(D q : ℝ)|) m,fun S eq k w hw => ?_⟩
    have H (p : Lattice d) : ht S p = ht A p := by simp [ht,height,eq]
    unfold edgeNorm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply stripBound S D (w i) a ha δ (by simpa only [H] using gap)
      (fun p hp => (hw i p hp).1)
    intro p hp
    exact (hw i p (Finsupp.mem_support_iff.mp hp)).2.trans_lt
      (mul_lt_mul_of_pos_left cutoff (pow_pos (zero_lt_one.trans S.hp.2.2.1) k))
  · exact ⟨0,fun S eq => (hex ⟨S,eq⟩).elim⟩

private theorem polyProduct (D v : Laurent d) : polyNorm (D*v) ≤ polyNorm D * polyNorm v := by
  let T := (D*v).support
  change (∑ p ∈ T, |((D*v) p : ℝ)|) ≤ _
  calc
    _ ≤ ∑ p ∈ T, ∑ q ∈ D.support, |(D q : ℝ)| * |(v (p+ -q) : ℝ)| := by
      apply Finset.sum_le_sum
      intro p _
      rw [AddMonoidAlgebra.mul_apply_left]
      simpa [Finsupp.sum,abs_mul,add_comm] using Finset.abs_sum_le_sum_abs
        (fun q => (D q : ℝ)*(v (p + -q) : ℝ)) D.support
    _ = _ := Finset.sum_comm
    _ ≤ ∑ q ∈ D.support, |(D q : ℝ)| * polyNorm v := by
      apply Finset.sum_le_sum
      intro q _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (shiftedMass v T (-q)) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

private theorem edgeProduct (D : Laurent d) (c : Chain d) :
    edgeNorm (D • c) ≤ polyNorm D * edgeNorm c := by
  unfold edgeNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => polyProduct D (c i)

private theorem edgeSum {ι : Type*} (T : Finset ι) (c : ι → Chain d) :
    edgeNorm (∑ j ∈ T,c j) ≤ ∑ j ∈ T,edgeNorm (c j) := by
  unfold edgeNorm
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_apply]
  let U := (∑ j ∈ T,c j i).support
  change (∑ p ∈ U, |((∑ j ∈ T,c j i) p : ℝ)|) ≤ _
  calc
    _ ≤ ∑ p ∈ U, ∑ j ∈ T, |(c j i p : ℝ)| := by
      apply Finset.sum_le_sum
      intro p _
      rw [coeff_sum,Rat.cast_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ => finiteMass (c j i) U

private theorem clearedSquare (a b : Fin d) :
    ∃ (T : Finset (Chain d)) (_ : ↑T ⊆ differences S) (D : Laurent d) (_ : D ≠ 0)
      (g : T → Laurent d), D • square a b = ∑ i, g i • i.val := by
  let K := RatFuncField d
  let emb := algebraMap (Laurent d) K
  have hb : boundary (square a b) = 0 := by
    change boundaryLin (path 0 [a,b] - path 0 [b,a]) = 0
    rw [map_sub]
    change boundary (path 0 [a,b]) - boundary (path 0 [b,a]) = 0
    have e : ab [a,b] = ab [b,a] := funext fun i => by simp [ab,List.count_cons,add_comm]
    simp [boundary_path,e]
  have hs : rationalize (square a b) ∈ Submodule.span K (rationalize '' differences S) := by
    change rationalize (square a b) ∈ (↑(Submodule.span (RatFuncField d) (rationalize '' differences S)) : Set (Fin d → RatFuncField d))
    rw [spanCycles]
    simpa [rationalize,boundary,pairRow,emb] using congrArg emb hb
  obtain ⟨T,hT,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun K).mp hs
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Laurent d)) Finset.univ c
  choose g hg using fun i => hD i (Finset.mem_univ _)
  refine ⟨T,hT,D,nonZeroDivisors.ne_zero D.property,g,?_⟩
  ext1 j
  apply IsFractionRing.injective (Laurent d) K
  have he (i) : emb (g i) = emb (D : Laurent d) * c i := by
    simpa only [emb,Algebra.smul_def] using hg i
  have hc' := congrFun hc j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hc' ⊢
  change emb ((D : Laurent d) * square a b j) = emb (∑ i, g i * i.val j)
  simp only [map_mul,map_sum,he,mul_assoc,← Finset.mul_sum]
  exact congrArg (emb (D : Laurent d) * ·) hc'.symm

private theorem pushSquare [NeZero d] (a b : Fin d) (k : ℕ) :
    (push S.σ)^[k] (square a b) =
      path 0 ((substWord S.σ)^[k] [a,b]) - path 0 ((substWord S.σ)^[k] [b,a]) := by
  change iteratePush S.σ k (path 0 [a,b] - path 0 [b,a]) = _
  rw [map_sub]
  have hz : (expand S.σ)^[k] 0 = 0 := iterate_fixed (Matrix.mulVec_zero _) k
  exact congrArg₂ (·-·) (by simpa [hz] using (chainAction _ _ S.hp k 0 [a,b] 0 0).1)
    (by simpa [hz] using (chainAction _ _ S.hp k 0 [b,a] 0 0).1)

private theorem iterLength (k : ℕ) (w : List (Fin d)) :
    lengthH S.h ((substWord S.σ)^[k] w) = S.ρ^k * lengthH S.h w := by
  have sub (v : List (Fin d)) : lengthH S.h (substWord S.σ v) = S.ρ * lengthH S.h v := by
    induction v with
    | nil => simp [substWord,lengthH]
    | cons i v ih =>
      change lengthH S.h (S.σ.word i ++ substWord S.σ v) = _
      rw [show ∀ u v, lengthH S.h (u++v) = lengthH S.h u + lengthH S.h v by intros; simp [lengthH],
        child_length,ih]
      change _ = _ * (S.h i + lengthH S.h v)
      ring
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply',sub,ih,pow_succ]; ring

private theorem pathStrip (p : Lattice d) (w : List (Fin d)) (i : Fin d) (q : Lattice d)
    (hn : path p w i q ≠ 0) : ht S p ≤ ht S q ∧ ht S q ≤ ht S p + lengthH S.h w := by
  have pos (v : List (Fin d)) : 0 ≤ lengthH S.h v := by
    induction v with
    | nil => simp [lengthH]
    | cons a v ih => exact add_nonneg (S.hl.1 a).le ih
  induction w generalizing p with
  | nil => simp [path] at hn
  | cons a w ih =>
    by_cases hz : (Pi.single a (mon p) : Chain d) i q = 0
    · have htail : path (p+step a) w i q ≠ 0 := by
        change (Pi.single a (mon p) : Chain d) i q + path (p+step a) w i q ≠ 0 at hn
        simpa [hz] using hn
      obtain ⟨lo,hi⟩ := ih _ htail
      rw [ht_add,ht_step] at lo hi
      change _ ∧ _ ≤ _ + (S.h a + lengthH S.h w)
      exact ⟨by linarith [S.hl.1 a],by linarith⟩
    · have he : i = a := by by_contra hn'; simp [Pi.single_eq_of_ne hn'] at hz
      subst i
      have he : p = q := by by_contra hn'; simp [mon,hn'] at hz
      subst q
      exact ⟨le_rfl,le_add_of_nonneg_right (pos _)⟩

private theorem squareBound [NeZero d] (m : ℕ) (ε C : ℝ) (hm : 1 ≤ m) (he : 0 < ε)
    (hl : ε < 1) (matchEst : MatchingEstimate S m ε C) (a b : Fin d) :
    ∃ K : ℝ, ∀ k : ℕ, edgeNorm ((push S.σ)^[k] (square a b)) ≤ K*S.ρ^((1-ε)*(k:ℝ)) := by
  obtain ⟨T,hT,D,hD,g,eq⟩ := clearedSquare S a b
  choose B hB using fun i : T => decay S m ε C hm he hl matchEst i.val (hT i.property)
  obtain ⟨K,hK⟩ := denominator S.h D hD (S.h a + S.h b) (add_pos (S.hl.1 a) (S.hl.1 b))
  refine ⟨max K 0 * ∑ i, polyNorm (g i)*B i,fun k => ?_⟩
  let w := (push S.σ)^[k] (square a b)
  let r := S.ρ^((1-ε)*(k:ℝ))
  have strip (i p) (h : w i p ≠ 0) : ht S p ∈ Icc 0 (S.ρ^k*(S.h a+S.h b)) := by
    dsimp [w] at h
    rw [pushSquare] at h
    by_cases hn : path 0 ((substWord S.σ)^[k] [a,b]) i p = 0
    · have hn' : path 0 ((substWord S.σ)^[k] [b,a]) i p ≠ 0 := by
        intro hz; apply h; change _ - _ = (0 : ℚ); rw [hn,hz,sub_self]
      have hh := pathStrip S _ _ _ _ hn'
      rw [iterLength] at hh
      simpa [ht,height,lengthH,add_comm] using hh
    · have hh := pathStrip S _ _ _ _ hn
      rw [iterLength] at hh
      simpa [ht,height,lengthH] using hh
  have action (v D) := (chainAction _ _ S.hp k 0 [] v D).2.1
  have bound : edgeNorm (twist S.σ k D • w) ≤ (∑ i, polyNorm (g i)*B i)*r := by
    rw [← action]
    change edgeNorm (iteratePush S.σ k (D • square a b)) ≤ _
    rw [eq,map_sum,Finset.sum_mul]
    apply (edgeSum _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change edgeNorm ((push S.σ)^[k] (g i • i.val)) ≤ _
    rw [action]
    apply (edgeProduct _ _).trans
    rw [(chainAction _ _ S.hp k 0 [] 0 (g i)).2.2.1,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB i k) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  calc
    edgeNorm w ≤ K * _ := hK S rfl k w strip
    _ ≤ max K 0 * _ := mul_le_mul_of_nonneg_right (le_max_left ..)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound (le_max_right ..)).trans_eq (mul_assoc ..).symm

private def edgesFrom (p : Lattice d) : List (Fin d) → List (Fin d × Lattice d)
  | [] => []
  | a::w => (a,p) :: edgesFrom (p+step a) w

private def tagEdge (e : Fin d × Lattice d) : Fin d × ℝ := (e.1,ht S e.2)

private theorem fromLower (p : Lattice d) (w : List (Fin d)) (e) (he : e ∈ edgesFrom p w) :
    ht S p ≤ ht S e.2 := by
  induction w generalizing p with
  | nil => simp [edgesFrom] at he
  | cons a w ih =>
    rcases List.mem_cons.mp he with rfl|h
    · rfl
    · have := ih _ h
      rw [ht_add,ht_step] at this
      linarith [S.hl.1 a]

private theorem fromSorted (p : Lattice d) (w : List (Fin d)) :
    ((edgesFrom p w).map (tagEdge S)).Pairwise (fun e f => e.2 < f.2) := by
  induction w generalizing p with
  | nil => simp [edgesFrom]
  | cons a w ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih _⟩
    intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    have := fromLower S _ _ _ he
    rw [ht_add,ht_step] at this
    change ht S p < ht S e.2
    linarith [S.hl.1 a]

private theorem fromTagged (p : Lattice d) (w : List (Fin d)) :
    (edgesFrom p w).map (tagEdge S) = (tagged S.h w).map (fun t => (t.1,ht S p+t.2)) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [edgesFrom,List.map_cons,tagEdge]
    rw [ih]
    simp [tagged,List.map_map,Function.comp_def,lengthH,ht_add,ht_step,add_assoc]
    rw [show (1:ℕ) = 0+1 by rfl,List.zipIdx_succ,List.map_map]
    rfl

include S in
private theorem pathIndicator (p : Lattice d) (w : List (Fin d)) (i : Fin d) (q : Lattice d) :
    path p w i q = if (i,q) ∈ edgesFrom p w then 1 else 0 := by
  induction w generalizing p with
  | nil => simp [edgesFrom,path]
  | cons a w ih =>
    change (Pi.single a (mon p) : Chain d) i q + path (p+step a) w i q = _
    rw [ih]
    by_cases h : (i,q) = (a,p)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hh : (i,q) ∉ edgesFrom (q+step i) w := fun hh => by
        have := fromLower S _ _ _ hh
        rw [ht_add,ht_step] at this
        dsimp at this
        linarith [S.hl.1 i]
      simp [edgesFrom,hh,mon]
    · by_cases hi : i = a
      · subst i
        simp [edgesFrom,mon,h,show q ≠ p from fun e => h (Prod.ext rfl e)]
      · simp [edgesFrom,Pi.single_eq_of_ne hi,h]

private theorem sortedLcs (u v : List (Fin d × ℝ))
    (hu : u.Pairwise (fun a b => a.2 < b.2)) (hv : v.Pairwise (fun a b => a.2 < b.2)) :
    lcs u v = (u.toFinset ∩ v.toFinset).card := by
  let R (a b : Fin d × ℝ) := a.2 < b.2
  letI : IsAntisymm _ R := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  let W := u.filter (fun t => decide (t ∈ v))
  have sub : W.Sublist u := List.filter_sublist
  have nd : u.Nodup := hu.imp (fun h eq => by subst eq; exact lt_irrefl _ h)
  have ws : W.Sublist v := List.sublist_of_subperm_of_sorted (r := R)
    ((nd.sublist sub).subperm (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2))
    (hu.sublist sub) hv
  have setEq : W.toFinset = u.toFinset ∩ v.toFinset := by ext; simp [W]
  rw [← setEq, List.toFinset_card_of_nodup (nd.sublist sub)]
  unfold lcs
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    split
    · obtain ⟨l,rfl,hl,hr⟩ := ‹∃ _, _›
      rw [← List.toFinset_card_of_nodup (nd.sublist hl),
        ← List.toFinset_card_of_nodup (nd.sublist sub),setEq]
      exact Finset.card_le_card (fun x hx => by
        have hm := List.mem_toFinset.mp hx
        simp [hl.subset hm,hr.subset hm])
    · exact Nat.zero_le _
  · have H := Finset.le_sup (f := fun n => if ∃ t : List (Fin d × ℝ), t.length = n ∧
        t.Sublist u ∧ t.Sublist v then n else 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le sub.length_le))
    simpa only [if_pos (show ∃ t : List (Fin d × ℝ), t.length = W.length ∧
        t.Sublist u ∧ t.Sublist v from ⟨W,rfl,sub,ws⟩)] using H

private theorem pathEdit (u v : List (Fin d)) :
    2 * edit (tagged S.h u) (tagged S.h v) = edgeNorm (path 0 u - path 0 v) := by
  let U := (edgesFrom 0 u).toFinset
  let V := (edgesFrom 0 v).toFinset
  let T := (U ∪ V).image Prod.snd
  let A := (Finset.univ : Finset (Fin d)) ×ˢ T
  have inj : Injective (tagEdge S) := fun x y h =>
    Prod.ext (congrArg (fun t : Fin d × ℝ => t.1) h) (ht_injective S (congrArg Prod.snd h))
  have tag (w : List (Fin d)) : tagged S.h w = (edgesFrom 0 w).map (tagEdge S) := by
    simpa [ht,height] using (fromTagged S 0 w).symm
  have nd (w : List (Fin d)) : (tagged S.h w).Nodup := by
    rw [tag]
    exact (fromSorted S 0 w).imp (fun h eq => by subst eq; exact lt_irrefl _ h)
  have imageEq (l : List (Fin d × Lattice d)) : (l.map (tagEdge S)).toFinset = l.toFinset.image (tagEdge S) := by
    ext; simp
  have counts (w : List (Fin d)) : (tagged S.h w).length = (edgesFrom 0 w).toFinset.card := by
    rw [← List.toFinset_card_of_nodup (nd w),tag,imageEq,Finset.card_image_of_injective _ inj]
  have common : lcs (tagged S.h u) (tagged S.h v) = (U ∩ V).card := by
    rw [tag,tag,sortedLcs _ _ (fromSorted S 0 u) (fromSorted S 0 v)]
    simp only [imageEq,← Finset.image_inter _ _ inj,
      Finset.card_image_of_injective _ inj,U,V]
  let c := path (0 : Lattice d) u - path 0 v
  have coeff (i p) : (c i p : ℝ) =
      (if (i,p) ∈ U then 1 else 0) - (if (i,p) ∈ V then 1 else 0) := by
    change ((path 0 u i p - path 0 v i p : ℚ) : ℝ) = _
    simp [pathIndicator S,U,V,apply_ite (fun x : ℚ => (x:ℝ))]
  have incl (i) : (c i).support ⊆ T := by
    intro p hp
    by_contra hn
    have h : (i,p) ∉ U ∪ V := fun hx => hn (Finset.mem_image_of_mem _ hx)
    simp only [Finset.mem_union,not_or] at h
    have eq := coeff i p
    simp [h.1,h.2] at eq
    exact Finsupp.mem_support_iff.mp hp eq
  have su (i) : polyNorm (c i) = ∑ p ∈ T, |(c i p : ℝ)| :=
    Finsupp.sum_of_support_subset _ (incl i) _ (by simp)
  have contain : U ∪ V ⊆ A := fun x hx => Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_image_of_mem _ hx⟩
  have indicator (B : Finset (Fin d × Lattice d)) (hB : B ⊆ A) :
      ∑ e ∈ A, (if e ∈ B then (1:ℝ) else 0) = B.card := by
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hB]
  change 2 * edit _ _ = edgeNorm c
  rw [edit,counts,counts,common]
  unfold edgeNorm
  simp_rw [su]
  rw [← Finset.sum_product']
  change _ = ∑ e ∈ A, |(c e.1 e.2 : ℝ)|
  have one (e : Fin d × Lattice d) : |(c e.1 e.2 : ℝ)| =
      ((if e ∈ U then 1 else 0) + (if e ∈ V then 1 else 0)) -
        2*(if e ∈ U ∩ V then 1 else 0) := by
    rw [coeff]
    by_cases hu : e ∈ U <;> by_cases hv : e ∈ V <;> norm_num [hu,hv]
  simp_rw [one]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    indicator U (Finset.subset_union_left.trans contain),indicator V (Finset.subset_union_right.trans contain),
    indicator _ (Finset.inter_subset_left.trans (Finset.subset_union_left.trans contain))]
  change 2*((U.card + (V.card : ℝ))/2-(U ∩ V).card) = _
  ring

/-- Theorem 2 [th:cycle, eq:goal]. Proof obligation for the referee-facing statement. -/
theorem transposedLetters : TransposedEstimate := by
  intro d inst σ ρ hp h hl
  by_cases two : 2 ≤ d
  · obtain ⟨ν,hv,_⟩ := (External.primitiveShift σ (primitivity σ ρ hp).1 ρ h hl hp.2.2.1).2
    let S : Setting d := ⟨two,σ,ρ,hp,h,hl,ν,hv⟩
    obtain ⟨m,ε,C,hm,he,hlt,matchEst⟩ := matching S
    choose K hK using squareBound S m ε C hm he hlt matchEst
    let M := (Finset.univ : Finset (Fin d × Fin d)).sup' Finset.univ_nonempty (fun p => K p.1 p.2)
    refine ⟨M,ε,he,hlt,fun a b _ k => ⟨?_,?_⟩⟩
    · change 2 * edit _ _ = edgeNorm ((push S.σ)^[k] (square a b))
      rw [pushSquare]
      exact pathEdit S _ _
    · exact (hK a b k).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun p : Fin d × Fin d => K p.1 p.2) (Finset.mem_univ (a,b)))
        (Real.rpow_pos_of_pos (zero_lt_one.trans hp.2.2.1) _).le)
  · refine ⟨0,1/2,by norm_num,by norm_num,fun a b hab => ?_⟩
    exact (hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))).elim

/-! Lemma 7.2 [le:bsw] is External.periodicTilingCriterion. -/
open Filter Topology
open private wordTiles word_tag from Pisot.Sec5_LatticeCycles

private theorem tilesAppend (s : ℝ) (u v : List (Fin d)) :
    wordTiles S s (u++v) = wordTiles S s u ∪ wordTiles S (s+lengthH S.h u) v := by
  induction u generalizing s with
  | nil => simp [wordTiles,lengthH]
  | cons a u ih => simp [wordTiles,ih,lengthH,add_assoc]

private theorem substitutePatch {P : Tiles d} (s : ℝ) (w : List (Fin d))
    (hw : ↑(wordTiles S s w) ⊆ P) :
    ↑(wordTiles S (S.ρ*s) (substWord S.σ w)) ⊆ inflate S.σ S.ρ S.h P := by
  induction w generalizing s with
  | nil => simp [substWord,wordTiles]
  | cons a w ih =>
    rw [show substWord S.σ (a::w) = S.σ.word a ++ substWord S.σ w from rfl]
    rw [tilesAppend]
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · obtain ⟨t,ht,eq⟩ := (word_tag S _ _ _).mp h
      exact ⟨(s,a),hw (Finset.mem_insert_self ..),t,ht,eq⟩
    · rw [child_length,← mul_add] at h
      exact ih _ (fun x hx => hw (Finset.mem_insert_of_mem hx)) h

private theorem iterPatch {P : Tiles d} (s : ℝ) (w : List (Fin d))
    (hw : ↑(wordTiles S s w) ⊆ P) (k : ℕ) :
    ↑(wordTiles S (S.ρ^k*s) ((substWord S.σ)^[k] w)) ⊆ (inflate S.σ S.ρ S.h)^[k] P := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    exact substitutePatch S _ _ ih

private theorem coversWord (s x : ℝ) (w : List (Fin d)) (h : x ∈ Ico s (s+lengthH S.h w)) :
    ∃ e ∈ wordTiles S s w, x ∈ Ico e.1 (e.1+S.h e.2) := by
  induction w generalizing s with
  | nil => simp [lengthH] at h
  | cons a w ih =>
    by_cases ha : x < s+S.h a
    · exact ⟨(s,a),Finset.mem_insert_self ..,h.1,ha⟩
    · obtain ⟨e,he,hx⟩ := ih (s+S.h a) ⟨le_of_not_gt ha,by
        change x < s + S.h a + lengthH S.h w
        rw [add_assoc]; exact h.2⟩
      exact ⟨e,Finset.mem_insert_of_mem he,hx⟩

private theorem missingCount (s : ℝ) (u v : List (Fin d)) :
    ((wordTiles S s u \ wordTiles S s v).card : ℝ) ≤ 2*edit (tagged S.h u) (tagged S.h v) := by
  let f (t : Fin d × ℝ) := (s+t.2,t.1)
  have inj : Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    exact Prod.ext (show a = b from congrArg Prod.snd h) (add_left_cancel (a := s) (congrArg Prod.fst h))
  have imageEq (w : List (Fin d)) : wordTiles S s w = (tagged S.h w).toFinset.image f := by
    ext e
    simpa [f,eq_comm] using word_tag S s w e
  have sort (w : List (Fin d)) : (tagged S.h w).Pairwise (fun a b => a.2 < b.2) := by
    have eq := fromTagged S 0 w
    simp [ht,height] at eq
    rw [← eq]
    exact fromSorted S 0 w
  have card (w : List (Fin d)) : (tagged S.h w).toFinset.card = (tagged S.h w).length :=
    List.toFinset_card_of_nodup ((sort w).imp (fun h eq => by subst eq; exact lt_irrefl _ h))
  rw [imageEq,imageEq,← Finset.image_sdiff _ _ inj,Finset.card_image_of_injective _ inj,edit,
    sortedLcs _ _ (sort u) (sort v),← card,← card]
  set U := (tagged S.h u).toFinset
  set V := (tagged S.h v).toFinset
  have eq := Finset.card_sdiff_add_card_inter U V
  have le := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := V))
  linarith [show ((U \ V).card : ℝ) + (U ∩ V).card = U.card by exact_mod_cast eq,
    show ((U ∩ V).card : ℝ) ≤ V.card by exact_mod_cast le]

/-- A window without a common interior is covered by unmatched closed tiles and finitely many starts. -/
private theorem windowLoss (s l r : ℝ) (u v : List (Fin d)) (hl : s ≤ l)
    (hr : r ≤ s+lengthH S.h u) (hlt : l < r)
    (miss : ∀ e ∈ wordTiles S s u ∩ wordTiles S s v, Disjoint (Ioo l r) (Ioo e.1 (e.1+S.h e.2))) :
    r-l ≤ (∑ i, S.h i) * (2*edit (tagged S.h u) (tagged S.h v)) := by
  let U := wordTiles S s u
  let V := wordTiles S s v
  let E := (↑(U.image Prod.fst) : Set ℝ)
  let W := ⋃ e ∈ U \ V, Icc e.1 (e.1+S.h e.2)
  have sub : Ioo l r ⊆ E ∪ W := by
    intro x hx
    obtain ⟨e,he,hx'⟩ := coversWord S s x u ⟨hl.trans hx.1.le,hx.2.trans_le hr⟩
    by_cases heq : x = e.1
    · exact Or.inl (heq ▸ Finset.mem_image_of_mem _ he)
    · have hnot : e ∉ V := fun hv => Set.disjoint_left.mp (miss e (Finset.mem_inter.mpr ⟨he,hv⟩))
          hx ⟨lt_of_le_of_ne hx'.1 (Ne.symm heq),hx'.2⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,hnot⟩,hx'.1,hx'.2.le⟩)
  have null : volume E = 0 := (U.image Prod.fst).finite_toSet.measure_zero _
  have fin : volume W ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_biUnion_finset_le (μ := volume) (U \ V) (fun e => Icc e.1 (e.1+S.h e.2))).trans_lt
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp [Real.volume_Icc]
  have h := measureReal_mono (μ := volume) sub ((measure_union_le _ _).trans_lt (by simp [null,fin.lt_top])).ne
  have equ : volume (E ∪ W) = volume W := le_antisymm (by simpa [null] using measure_union_le (μ := volume) E W) (measure_mono subset_union_right)
  rw [Real.volume_real_Ioo_of_le hlt.le,measureReal_def,equ] at h
  apply h.trans
  change volume.real W ≤ _
  calc
    _ ≤ _ := measureReal_biUnion_finset_le (μ := volume) (U \ V) (fun e => Icc e.1 (e.1+S.h e.2))
    _ ≤ ∑ _e ∈ U \ V, ∑ i, S.h i := Finset.sum_le_sum (fun e _ => by
      rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right (S.hl.1 _).le),add_sub_cancel_left]
      exact Finset.single_le_sum (fun i _ => (S.hl.1 i).le) (Finset.mem_univ _))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (missingCount S s u v) (Finset.sum_nonneg fun i _ => (S.hl.1 i).le)

private theorem legalPair : ∃ a b : Fin d, a ≠ b ∧ Legal S.σ [a,b] := by
  letI := S.hv.1
  obtain ⟨x⟩ := (nonempty_of_measure_ne_zero (μ := S.ν) (by simp : S.ν univ ≠ 0))
  obtain ⟨n,hn⟩ : ∃ n : ℤ, x.1 n ≠ x.1 (n+1) := by
    by_contra! h
    have he : shift S.σ 1 x = x := Subtype.ext (funext fun n => (h n).symm)
    exact one_ne_zero ((independent S).2.2 x 1 he)
  exact ⟨_,_,hn,x.1,x.property,n,by simp [block,List.range_succ]⟩

private theorem irrationalFraction (a b : Fin d) (hab : a ≠ b) (q : ℚ) :
    (q:ℝ) ≠ S.h a / (S.h a+S.h b) := by
  intro eq
  have he := (eq_div_iff (add_pos (S.hl.1 a) (S.hl.1 b)).ne').mp eq
  let v : Fin d → ℚ := Pi.single a (q-1) + Pi.single b q
  have lin := Fintype.linearIndependent_iff.mp (independent S).1 v (by
    simp [v,add_smul,Pi.single_apply,ite_smul,Finset.sum_add_distrib,Rat.smul_def]
    linarith)
  have h1 := lin a
  have h2 := lin b
  simp [v,hab,Ne.symm hab] at h1 h2
  linarith

private theorem periodicCoincidence [NeZero d] (a b : Fin d) (hab : a ≠ b) :
    DenselyEventually S.σ S.ρ S.h (repeatPatch S.h [a,b]) (move (S.h a) (repeatPatch S.h [a,b])) := by
  obtain ⟨C,ε,he,_,bound⟩ := transposedLetters _ _ S.hp _ S.hl
  let L := S.h a+S.h b
  have hL : 0 < L := add_pos (S.hl.1 a) (S.hl.1 b)
  let H := ∑ i, S.h i
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => (S.hl.1 i).le
  intro l r hlr
  let n := ⌊l/L⌋
  let z := n*L
  have lower : z ≤ l := (le_div_iff₀ hL).mp (Int.floor_le _)
  have upper : l < z+L := by
    have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (l/L))
    dsimp [z,n]; linarith
  let t := min r (z+L)
  have hlt : l < t := lt_min hlr upper
  have rho := zero_lt_one.trans S.hp.2.2.1
  have limit : Tendsto (fun k : ℕ => H*C*(S.ρ^k)^(-ε)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop he |>.comp
      (tendsto_pow_atTop_atTop_of_one_lt S.hp.2.2.1)).const_mul (H*C)
  obtain ⟨k,hk,hsmall⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (limit.eventually_lt_const (sub_pos.mpr hlt))).exists
  let R := S.ρ^k
  have hR : 0 < R := pow_pos rho _
  let u := (substWord S.σ)^[k] [a,b]
  let v := (substWord S.σ)^[k] [b,a]
  have loss : H*(2*edit (tagged S.h u) (tagged S.h v)) < R*t-R*l := by
    have hb := (bound a b hab k).1.trans_le (bound a b hab k).2
    have eq : S.ρ^((1-ε)*(k:ℝ)) = R * R^(-ε) := by
      rw [mul_comm,Real.rpow_natCast_mul rho.le,sub_eq_add_neg,Real.rpow_add hR,Real.rpow_one]
    rw [eq] at hb
    change 2*edit (tagged S.h u) (tagged S.h v) ≤ _ at hb
    change H*C*R^(-ε) < t-l at hsmall
    nlinarith [mul_le_mul_of_nonneg_left hb hH,mul_lt_mul_of_pos_left hsmall hR]
  obtain ⟨e,he',y,hy,hy'⟩ : ∃ e ∈ wordTiles S (R*z) u ∩ wordTiles S (R*z) v,
      ∃ y ∈ Ioo (R*l) (R*t), y ∈ Ioo e.1 (e.1+S.h e.2) := by
    by_contra! hm
    apply loss.not_ge
    apply windowLoss S _ _ _ _ _ (mul_le_mul_of_nonneg_left lower hR.le) _ (mul_lt_mul_of_pos_left hlt hR)
    · intro e he'
      exact Set.disjoint_left.mpr fun y hy => hm e he' y hy
    · have hh := mul_le_mul_of_nonneg_left (min_le_right r (z+L)) hR.le
      dsimp only [u]; rw [iterLength]; simpa [t,R,L,lengthH,mul_add] using hh
  have base : ↑(wordTiles S z [a,b]) ⊆ repeatPatch S.h [a,b] := by
    intro e he
    obtain ⟨t,ht,eq⟩ := (word_tag S _ _ _).mp he
    exact ⟨t,ht,n,by simpa [z,L,lengthH,add_comm] using eq⟩
  have moved : ↑(wordTiles S z [b,a]) ⊆ move (S.h a) (repeatPatch S.h [a,b]) := by
    intro e he
    change e ∈ wordTiles S z [b,a] at he
    simp [wordTiles] at he
    rcases he with rfl|rfl
    · exact ⟨(b,S.h a),by simp [tagged,lengthH,List.zipIdx],n,by simp [z,L,lengthH]; ring_nf⟩
    · exact ⟨(a,0),by simp [tagged,lengthH,List.zipIdx],n+1,by simp [z,L,lengthH]; ring_nf⟩
  refine ⟨y/R,⟨(lt_div_iff₀ hR).mpr (by linarith [hy.1]),(div_lt_iff₀ hR).mpr (by
    nlinarith [hy.2,mul_le_mul_of_nonneg_left (min_le_left r (z+L)) hR.le])⟩,k,hk,e,
    ⟨iterPatch S _ _ base k (Finset.mem_inter.mp he').1,iterPatch S _ _ moved k (Finset.mem_inter.mp he').2⟩,?_⟩
  simpa only [show S.ρ^k*(y/R) = y by change R*(y/R) = y; field_simp] using hy'

private theorem flowOnRep (σ : Subst d) (h : Fin d → ℝ) (t : ℝ) (x : Omega σ) (s : ℝ) :
    flow t (suspend σ h (x,s)) = suspend σ h (x,s+t) := by
  apply Subtype.ext
  ext ⟨u,i⟩
  change (∃ n : ℤ, (u+t,i) = (_,x.1 n)) ↔ ∃ n : ℤ, (u,i) = (_,x.1 n)
  simp only [Prod.mk.injEq]
  constructor <;> rintro ⟨n,hn,hi⟩ <;> exact ⟨n,by linarith,hi⟩

private theorem startConst (b : ℝ) (x : ℤ → Fin d) (n : ℤ) : start (fun _ => b) x n = n*b := by
  cases n <;> simp [start,lengthH,block,List.map_map,Function.comp_def,nsmul_eq_mul]
  ring

private theorem constReindex (σ : Subst d) (b : ℝ) (x : Omega σ) (s : ℝ) (k : ℤ) :
    suspend σ (fun _ => b) (shift σ k x,s-k*b) = suspend σ (fun _ => b) (x,s) := by
  apply Subtype.ext
  ext e
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n+k,Prod.ext (by simp [startConst]; ring) rfl⟩
  · rintro ⟨n,rfl⟩
    refine ⟨n-k,Prod.ext (by simp [startConst]; ring) ?_⟩
    change x.1 n = x.1 (n-k+k); rw [sub_add_cancel]

private theorem constNormal (σ : Subst d) {b : ℝ} (hb : 0 < b) (P : Hull σ (fun _ => b)) :
    ∃ z : Omega σ × ℝ, z.2 ∈ Ico 0 b ∧ suspend σ (fun _ => b) z = P := by
  obtain ⟨x,s,eq⟩ := P.property
  let k := ⌊s/b⌋
  have lo := (le_div_iff₀ hb).mp (Int.floor_le (s/b))
  have hi := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one (s/b))
  exact ⟨(shift σ k x,s-k*b),⟨by dsimp [k]; linarith,by dsimp [k]; linarith⟩,
    (constReindex σ b x s k).trans (Subtype.ext eq.symm)⟩

private def constRep (σ : Subst d) {b : ℝ} (hb : 0 < b) (P : Hull σ (fun _ => b)) :=
  (constNormal σ hb P).choose

private theorem circleTime_eq (σ : Subst d) (b : ℝ) (x y : Omega σ) (s t : ℝ)
    (eq : suspend σ (fun _ => b) (x,s) = suspend σ (fun _ => b) (y,t)) :
    (s : AddCircle b) = (t : AddCircle b) := by
  have he : (-s,x.1 0) ∈ (suspend σ (fun _ => b) (y,t)).val := by
    rw [← eq]; exact ⟨0,by simp [startConst]⟩
  obtain ⟨n,hn⟩ := he
  have h := congrArg Prod.fst hn
  simp only [startConst] at h
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  exact ⟨-n,by simp [zsmul_eq_mul]; linarith⟩

private theorem constUnique (σ : Subst d) {b : ℝ} (hb : 0 < b)
    {z w : Omega σ × ℝ} (hz : z.2 ∈ Ico 0 b) (hw : w.2 ∈ Ico 0 b)
    (eq : suspend σ (fun _ => b) z = suspend σ (fun _ => b) w) : z = w := by
  letI : Fact (0 < b) := ⟨hb⟩
  have same := circleTime_eq σ b z.1 w.1 z.2 w.2 eq
  have off : z.2 = w.2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (by simpa using hz : z.2 ∈ Ico 0 (0+b)) (by simpa using hw)).mp same
  refine Prod.ext (Subtype.ext (funext fun n => ?_)) off
  have he : (n*b-z.2,z.1.1 n) ∈ (suspend σ (fun _ => b) w).1 := by
    rw [← eq]; exact ⟨n,by simp [startConst]⟩
  obtain ⟨m,hm⟩ := he
  have h := congrArg Prod.fst hm
  simp only [startConst,off,sub_left_inj,mul_left_inj' hb.ne',Int.cast_inj] at h
  subst m
  exact congrArg Prod.snd hm

private theorem constRep_spec (σ : Subst d) {b : ℝ} (hb : 0 < b) (P : Hull σ (fun _ => b)) :
    (constRep σ hb P).2 ∈ Ico 0 b ∧ suspend σ (fun _ => b) (constRep σ hb P) = P :=
  (constNormal σ hb P).choose_spec

private theorem constTime_cont (σ : Subst d) {b : ℝ} (hb : 0 < b) :
    Continuous (fun P => ((constRep σ hb P).2 : AddCircle b)) := by
  apply continuous_coinduced_dom.mpr
  have eq (z : Omega σ × ℝ) := circleTime_eq σ b _ z.1 _ z.2 (constRep_spec σ hb
    (suspend σ (fun _ => b) z)).2
  change Continuous (fun z : Omega σ × ℝ => ((constRep σ hb (suspend σ (fun _ => b) z)).2 : AddCircle b))
  convert (AddCircle.continuous_mk' b).comp (continuous_snd (X := Omega σ)) using 1
  exact funext eq

private theorem constRep_meas (σ : Subst d) {b : ℝ} (hb : 0 < b) : Measurable (constRep σ hb) := by
  letI : Fact (0 < b) := ⟨hb⟩
  let Z := constRep σ hb
  have off : Measurable (fun P => (Z P).2) := by
    let F := AddCircle.measurableEquivIco b 0
    have eq (P) : (F ((Z P).2 : AddCircle b)).1 = (Z P).2 :=
      congrArg Subtype.val (F.apply_symm_apply ⟨_,by simpa using (constRep_spec σ hb P).1⟩)
    simp_rw [← funext eq]
    exact measurable_subtype_coe.comp (F.measurable.comp (constTime_cont σ hb).measurable)
  have hits (l r : ℝ) (i : Fin d) : IsOpen {P : Hull σ (fun _ => b) | ∃ t ∈ Ioo l r, (t,i) ∈ P.val} := by
    change IsOpen ((suspend σ (fun _ => b)) ⁻¹' _)
    have eq : (suspend σ (fun _ => b)) ⁻¹' {P | ∃ t ∈ Ioo l r, (t,i) ∈ P.val} =
        ⋃ n : ℤ, {z : Omega σ × ℝ | (n*b-z.2) ∈ Ioo l r ∧ z.1.1 n = i} := by
      ext z
      constructor
      · rintro ⟨t,ht,n,he⟩
        obtain ⟨h1,h2⟩ := Prod.mk.inj he
        exact mem_iUnion.mpr ⟨n,by simpa [h1,startConst] using ht,h2.symm⟩
      · intro h
        obtain ⟨n,h1,h2⟩ := mem_iUnion.mp h
        exact ⟨_,h1,n,by simp [startConst,h2]⟩
    rw [eq]
    exact isOpen_iUnion fun n => (isOpen_Ioo.preimage (continuous_const.sub continuous_snd)).inter
      (show IsOpen (((fun z : Omega σ × ℝ => z.1.1 n) ⁻¹' ({i} : Set (Fin d)))) from
        (isOpen_discrete _).preimage ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)))
  refine Measurable.prodMk (Measurable.subtype_mk (measurable_pi_lambda _ fun n => ?_)) off
  apply measurable_to_countable'
  intro i
  let cut := {P : Hull σ (fun _ => b) | (Z P).2 = 0}
  have eq : (fun P => (Z P).1.1 n) ⁻¹' {i} =
      (cut ∩ {P | ∃ t ∈ Ioo (n*b-b/2) (n*b+b/2), (t,i) ∈ P.val}) ∪
      (cutᶜ ∩ {P | ∃ t ∈ Ioo (n*b-b) (n*b), (t,i) ∈ P.val}) := by
    ext P
    let z := Z P
    obtain ⟨hs,rep⟩ := constRep_spec σ hb P
    have tile (j : ℤ) : (j*b-z.2,z.1.1 j) ∈ P.val := by rw [← rep]; exact ⟨j,by simp [startConst,z,Z]⟩
    have index (m : ℤ) (hm : (n-1 : ℝ)*b < m*b ∧ (m:ℝ)*b < (n+1)*b) : m = n := by
      have lo := (mul_lt_mul_iff_left₀ hb).mp hm.1
      have hi := (mul_lt_mul_iff_left₀ hb).mp hm.2
      have h1 : n-1 < m := by exact_mod_cast lo
      have h2 : m < n+1 := by exact_mod_cast hi
      omega
    by_cases h0 : z.2 = 0
    · have hcut : P ∈ cut := h0
      simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_compl_iff,hcut,
        true_and,not_true_eq_false,false_and,or_false,mem_setOf_eq]
      constructor
      · intro he; exact ⟨_,⟨by linarith,by linarith⟩,he ▸ tile n⟩
      · rintro ⟨t,⟨lo,hi⟩,ht⟩
        rw [← rep] at ht
        obtain ⟨m,hm⟩ := ht
        obtain ⟨h1,h2⟩ := Prod.mk.inj hm
        change t = start _ _ m - z.2 at h1
        rw [startConst,h0] at h1
        exact (index m ⟨by linarith,by linarith⟩) ▸ h2.symm
    · have hcut : P ∉ cut := h0
      have hz : 0 < z.2 := lt_of_le_of_ne hs.1 (Ne.symm h0)
      have hu : z.2 < b := hs.2
      simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_compl_iff,hcut,
        false_and,not_false_eq_true,true_and,false_or,mem_setOf_eq]
      constructor
      · intro he; exact ⟨_,⟨by linarith,by linarith⟩,he ▸ tile n⟩
      · rintro ⟨t,⟨lo,hi⟩,ht⟩
        rw [← rep] at ht
        obtain ⟨m,hm⟩ := ht
        obtain ⟨h1,h2⟩ := Prod.mk.inj hm
        change t = start _ _ m - z.2 at h1
        rw [startConst] at h1
        exact (index m ⟨by linarith,by linarith⟩) ▸ h2.symm
  change MeasurableSet ((fun P => (Z P).1.1 n) ⁻¹' {i})
  rw [eq]
  have hc : MeasurableSet cut := measurableSet_eq_fun off measurable_const
  exact (hc.inter (hits _ _ _).measurableSet).union (hc.compl.inter (hits _ _ _).measurableSet)

private def singletonCircle (σ : Subst 1) (x : Omega σ) {b : ℝ} (hb : 0 < b) :
    Hull σ (fun _ => b) ≃ᵐ AddCircle b := by
  letI : Fact (0 < b) := ⟨hb⟩
  let R := AddCircle.measurableEquivIco b 0
  let E : Hull σ (fun _ => b) ≃ AddCircle b :=
    { toFun := fun P => (constRep σ hb P).2
      invFun := fun t => suspend σ (fun _ => b) (x,(R t).1)
      left_inv := fun P => by
        obtain ⟨hs,rep⟩ := constRep_spec σ hb P
        have eq := congrArg Subtype.val (R.apply_symm_apply ⟨_,by simpa using hs⟩)
        apply Eq.trans _ rep
        exact congrArg (suspend σ (fun _ => b)) (Prod.ext (Subsingleton.elim ..) eq)
      right_inv := fun t => (circleTime_eq σ b _ x _ (R t).1 (constRep_spec σ hb _).2).trans
        (R.symm_apply_apply t) }
  let homeo : Hull σ (fun _ => b) ≃ₜ AddCircle b :=
    { toEquiv := E
      continuous_toFun := constTime_cont σ hb
      continuous_invFun := by
        apply continuous_coinduced_dom.mpr
        have eq : E.symm ∘ ((↑) : ℝ → AddCircle b) = fun s => suspend σ (fun _ => b) (x,s) := by
          funext s
          apply E.injective
          exact (E.apply_symm_apply _).trans (circleTime_eq σ b _ x _ s (constRep_spec σ hb _).2).symm
        change Continuous (E.symm ∘ ((↑) : ℝ → AddCircle b))
        rw [eq]
        exact (continuous_coinduced_rng : Continuous (suspend σ (fun _ => b))).comp
          (continuous_const.prodMk continuous_id) }
  exact homeo.toMeasurableEquiv

private theorem singletonPhase (σ : Subst 1) (x y : Omega σ) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    singletonCircle σ x hb (suspend σ (fun _ => b) (y,s)) = (s : AddCircle b) :=
  circleTime_eq σ b _ y _ s (constRep_spec σ hb _).2

private theorem singletonLaw (σ : Subst 1) (x : Omega σ) {b : ℝ} (hb : 0 < b)
    (ν : Measure (Omega σ)) (hv : ShiftProbability σ ν) :
    letI : Fact (0 < b) := ⟨hb⟩
    MeasurePreserving (singletonCircle σ x hb) (suspMeasure ν (fun _ => b)) (@AddCircle.haarAddCircle b _) := by
  letI : Fact (0 < b) := ⟨hb⟩
  letI := hv.1
  let E := singletonCircle σ x hb
  have hν : ν = Measure.dirac x := by
    ext A _
    rcases A.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · simp
    · rw [show A = univ from eq_univ_of_forall (fun z => Subsingleton.elim y z ▸ hy)]
      simp
  have freqOne : freq ν (0 : Fin 1) = 1 := by
    simp [freq,show {y : Omega σ | y.1 0 = 0} = univ from eq_univ_of_forall (fun y => Subsingleton.elim _ _)]
  have mean : meanRoof ν (fun _ => b) = b := by simp [meanRoof,freqOne]
  have proj : Measure.map (fun s : ℝ => (s : AddCircle b)) (volume.restrict (Ico 0 b)) = volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using (AddCircle.measurePreserving_mk b 0).map_eq
  have meas : Measurable (suspend σ (fun _ => b)) := continuous_coinduced_rng.measurable
  have domainMeas : MeasurableSet {z : Omega σ × ℝ | 0 ≤ z.2 ∧ z.2 < b} := measurable_snd measurableSet_Ico
  refine ⟨E.measurable,?_⟩
  rw [suspMeasure,mean,Measure.map_smul,Measure.map_map E.measurable meas,hν,Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left domainMeas,Measure.map_map (E.measurable.comp meas) measurable_prodMk_left]
  change (ENNReal.ofReal b)⁻¹ • Measure.map (fun s => E (suspend σ (fun _ => b) (x,s)))
    (volume.restrict (Ico 0 b)) = _
  simp_rw [show ∀ s, E (suspend σ (fun _ => b) (x,s)) = (s : AddCircle b) from singletonPhase σ x x hb]
  rw [proj,AddCircle.volume_eq_smul_haarAddCircle,smul_smul,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr hb) ENNReal.ofReal_ne_top,one_smul]

private theorem pullSurj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (E : X ≃ᵐ Y) (pres : MeasurePreserving E μ ν) :
    Surjective (Lp.compMeasurePreserving E pres : Lp ℂ 2 ν → Lp ℂ 2 μ) := by
  intro g
  let inv := MeasurePreserving.symm E pres
  refine ⟨Lp.compMeasurePreserving E.symm inv g,Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving E.symm inv g) pres,
    pres.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g inv)] with x h₁ h₂
  exact h₁.trans (h₂.trans (congrArg (fun x => g x) (E.symm_apply_apply x)))

private theorem singletonFlow (σ : Subst 1) (ρ : ℝ) (h : Fin 1 → ℝ) (hl : Lengths σ ρ h)
    (ν : Measure (Omega σ)) (hv : ShiftProbability σ ν) :
    FlowProbability (suspMeasure ν h) ∧ FlowSpectrum (suspMeasure ν h) := by
  letI := hv.1
  obtain ⟨x⟩ := nonempty_of_measure_ne_zero (μ := ν) (by simp : ν univ ≠ 0)
  let b := h 0
  have hb : 0 < b := hl.1 0
  letI : Fact (0 < b) := ⟨hb⟩
  have heq : h = fun _ => b := funext fun i => congrArg h (Subsingleton.elim i 0)
  rw [heq]
  let μ := suspMeasure ν (fun _ => b)
  let η := @AddCircle.haarAddCircle b _
  let E := singletonCircle σ x hb
  have law : MeasurePreserving E μ η := singletonLaw σ x hb ν hv
  have time (P) (t : ℝ) : E (flow t P) = E P + (t : AddCircle b) := by
    obtain ⟨y,s,hr⟩ := P.property
    obtain rfl : P = suspend σ (fun _ => b) (y,s) := Subtype.ext hr
    rw [flowOnRep,singletonPhase,singletonPhase,AddCircle.coe_add]
  have prob : FlowProbability μ := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff law.aemeasurable).mp (law.map_eq ▸ inferInstance),fun t => ?_⟩
    apply law.comp_left_iff.mp
    simpa only [Function.comp_def,time] using (measurePreserving_add_right η (t : AddCircle b)).comp law
  refine ⟨prob,?_⟩
  let J := (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ E law).toContinuousLinearMap
  have dr : DenseRange J := (pullSurj E law).denseRange
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← dr.topologicalClosure_map_submodule (span_fourierLp_closure_eq_top (T := b) (p := 2) (by simp))]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  apply Submodule.subset_span
  have nz : J (fourierLp 2 n) ≠ 0 := by
    exact (map_ne_zero_iff _ (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ E law).injective).mpr
      (orthonormal_fourier.ne_zero n)
  refine ⟨nz,(n:ℝ)/b,fun t => ?_⟩
  have rep : (fun P => J (fourierLp 2 n) P) =ᵐ[μ] fun P => fourier n (E P) :=
    (Lp.coeFn_compMeasurePreserving _ law).trans (law.quasiMeasurePreserving.ae (coeFn_fourierLp 2 n))
  filter_upwards [rep,(prob.2 t).quasiMeasurePreserving.ae rep] with P hP hT
  change J (fourierLp 2 n) (flow t P) = _ * J (fourierLp 2 n) P
  rw [hT,hP,time]
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective (E P)
  rw [← hs,← AddCircle.coe_add,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Proposition 7.3 [pr:flow], including the one-letter case. -/
theorem pureTiling [NeZero d] (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ)
    (h : Fin d → ℝ) (hl : Lengths σ ρ h) (ν : Measure (Omega σ)) (hv : ShiftProbability σ ν) :
    FlowSpectrum (suspMeasure ν h) := by
  by_cases two : 2 ≤ d
  · let S : Setting d := ⟨two,σ,ρ,hp,h,hl,ν,hv⟩
    obtain ⟨a,b,hab,leg⟩ := legalPair S
    obtain ⟨_,_,_,flc,ap,_⟩ := hullData S
    exact External.periodicTilingCriterion σ ρ h (primitivity σ ρ hp).1 hl hp.2.2 ap flc [a,b]
      leg (by simpa [lengthH] using add_pos (hl.1 a) (hl.1 b)) (h a)
      (by simpa [lengthH] using irrationalFraction S a b hab) (periodicCoincidence S a b hab) ν hv
  · obtain rfl : d = 1 := by have := NeZero.ne d; omega
    exact (singletonFlow σ ρ h hl ν hv).2
/-- §7, Lemma 7.4 [le:roof]. Signed Birkhoff sums for every integer, including negative times. -/
def roofSum (x : Omega S.σ) (n : ℤ) := start S.h x n - n*meanRoof S.ν S.h
/-- §7, Lemma 7.4 [le:roof]. Transfer function; boundedness and its coboundary equation are asserted below. -/
def transfer (x : Omega S.σ) := -sSup (range (roofSum S x))
open private start_shift start_cont reindex same_rep changeMark sectionRep section_meas section_right
  from Pisot.Sec3_TilingsPhases

private theorem roofBound : ∃ C : ℝ, ∀ x n, |roofSum S x n| ≤ C := by
  obtain ⟨C,hC⟩ := balance S
  refine ⟨C,fun x n => ?_⟩
  have bound (j : ℤ) (m : ℕ) := (hC (block x j m)
    ⟨x.1,x.property,j,by simp [block]⟩).2.2
  have len (j : ℤ) (n : ℕ) : (block x.1 j n).length = n := by simp [block]
  cases n with
  | ofNat m => simpa [roofSum,start,len,mul_comm] using bound 0 m
  | negSucc m =>
    have hh := bound (-(m+1)) (m+1)
    simp only [len] at hh
    change |-lengthH S.h (block x (-(↑m+1)) (m+1)) - (Int.negSucc m : ℝ)*meanRoof S.ν S.h| ≤ C
    rw [Int.cast_negSucc]
    push_cast
    push_cast at hh
    rw [show -lengthH S.h (block x (-(↑m+1)) (m+1)) - _ = -(lengthH S.h (block x (-(↑m+1)) (m+1)) -
        meanRoof S.ν S.h * ((m:ℝ)+1)) by ring,abs_neg]
    exact hh

private theorem transferMeas : Measurable (transfer S) := by
  change Measurable (fun x => -(⨆ n : ℤ, roofSum S x n))
  exact (Measurable.iSup fun n => (((start_cont S n).comp continuous_subtype_val).measurable.sub
    (measurable_const (a := (n:ℝ)*meanRoof S.ν S.h)))).neg

private theorem transferShift (x : Omega S.σ) (k : ℤ) :
    transfer S (shift S.σ k x) - transfer S x = roofSum S x k := by
  obtain ⟨C,hC⟩ := roofBound S
  have bd (y) : BddAbove (range (roofSum S y)) := ⟨C,by
    rintro _ ⟨n,rfl⟩
    exact (le_abs_self _).trans (hC y n)⟩
  have coc (n : ℤ) : roofSum S (shift S.σ k x) n = roofSum S x (n+k) - roofSum S x k := by
    simp [roofSum,start_shift,add_mul]; ring
  have upper (n) := le_ciSup (bd x) n
  have lower (n) := le_ciSup (bd (shift S.σ k x)) n
  have h₁ : (⨆ n, roofSum S (shift S.σ k x) n) ≤ (⨆ n, roofSum S x n) - roofSum S x k :=
    ciSup_le fun n => by rw [coc]; exact sub_le_sub_right (upper _) _
  have h₂ : (⨆ n, roofSum S x n) ≤ (⨆ n, roofSum S (shift S.σ k x) n) + roofSum S x k := by
    apply ciSup_le
    intro n
    have hh := lower (n-k)
    rw [coc,sub_add_cancel] at hh
    linarith
  change -(⨆ n, roofSum S (shift S.σ k x) n) - -(⨆ n, roofSum S x n) = _
  linarith

/-- Lemma 7.4 [le:roof]. Explicit Borel conjugacy for all times and its transported probability. -/
theorem changeRoof :
    let b := meanRoof S.ν S.h
    let h' : Fin d → ℝ := fun _ => b
    (∃ C : ℝ, ∀ x n, |roofSum S x n| ≤ C) ∧ Measurable (transfer S) ∧
    (∀ x, transfer S (shift S.σ 1 x) - transfer S x = S.h (x.1 0) - b) ∧
    ∃ F : Hull S.σ S.h ≃ᵐ Hull S.σ h',
      (∀ x s, F (suspend S.σ S.h (x,s)) = suspend S.σ h' (x,s+transfer S x)) ∧
      (∀ P t, F (flow t P) = flow t (F P)) ∧
      FlowProbability (Measure.map F (suspMeasure S.ν S.h)) := by
  let b := meanRoof S.ν S.h
  let h' : Fin d → ℝ := fun _ => b
  obtain ⟨_,_,_,_,_,hb,hprob,_⟩ := hullData S
  refine ⟨roofBound S,transferMeas S,fun x => ?_,?_⟩
  · simpa [roofSum,start,block,lengthH] using transferShift S x 1
  let Z := sectionRep S
  let Z' := constRep S.σ hb
  let f (P) := suspend S.σ h' ((Z P).1,(Z P).2+transfer S (Z P).1)
  let g (P) := suspend S.σ S.h ((Z' P).1,(Z' P).2-transfer S (Z' P).1)
  have fRep (x : Omega S.σ) (s : ℝ) :
      f (suspend _ S.h (x,s)) = suspend _ h' (x,s+transfer S x) := by
    let P := suspend _ S.h (x,s)
    obtain ⟨k,hk⟩ := (same_rep S (x,s) (Z P)).mp (section_right S P).symm
    change suspend _ h' ((Z P).1,(Z P).2 + _) = _
    rw [hk]
    change suspend _ h' (shift S.σ k x,s-start S.h x k+transfer S (shift S.σ k x)) = _
    have hh := transferShift S x k
    unfold roofSum at hh
    rw [show s-start S.h x k+transfer S (shift S.σ k x) = s+transfer S x-k*b by dsimp [b]; linarith]
    exact constReindex S.σ b x _ k
  have gRep (x : Omega S.σ) (s : ℝ) :
      g (suspend _ h' (x,s)) = suspend _ S.h (x,s-transfer S x) := by
    let P := suspend _ h' (x,s)
    let k := ⌊s/b⌋
    have hlo := (le_div_iff₀ hb).mp (Int.floor_le (s/b))
    have hhi := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one (s/b))
    have hk : Z' P = (shift S.σ k x,s-k*b) := constUnique _ hb (constRep_spec _ hb P).1
      ⟨by dsimp [k]; linarith,by dsimp [k]; linarith⟩
      ((constRep_spec _ hb P).2.trans (constReindex _ b x s k).symm)
    change suspend _ S.h ((Z' P).1,(Z' P).2-_) = _
    rw [hk]
    change suspend _ S.h (shift S.σ k x,s-k*b-transfer S (shift S.σ k x)) = _
    have hh := transferShift S x k
    unfold roofSum at hh
    rw [show s-k*b-transfer S (shift S.σ k x) = s-transfer S x-start S.h x k by dsimp [b]; linarith]
    exact reindex S x _ k
  have mz := section_meas S
  have mz' := constRep_meas S.σ hb
  let E : Hull S.σ S.h ≃ᵐ Hull S.σ h' :=
    { toFun := f, invFun := g
      left_inv := fun P => by
        obtain ⟨x,s,hP⟩ := P.property
        obtain rfl : P = suspend _ S.h (x,s) := Subtype.ext hP
        rw [fRep,gRep,add_sub_cancel_right]
      right_inv := fun P => by
        obtain ⟨x,s,hP⟩ := P.property
        obtain rfl : P = suspend _ h' (x,s) := Subtype.ext hP
        rw [gRep,fRep,sub_add_cancel]
      measurable_toFun := (continuous_coinduced_rng : Continuous (suspend _ h')).measurable.comp
        (mz.fst.prodMk (mz.snd.add ((transferMeas S).comp mz.fst)))
      measurable_invFun := (continuous_coinduced_rng : Continuous (suspend _ S.h)).measurable.comp
        (mz'.fst.prodMk (mz'.snd.sub ((transferMeas S).comp mz'.fst))) }
  have time (P) (t : ℝ) : E (flow t P) = flow t (E P) := by
    obtain ⟨x,s,hP⟩ := P.property
    obtain rfl : P = suspend _ S.h (x,s) := Subtype.ext hP
    change f _ = flow _ (f _)
    rw [flowOnRep,fRep,fRep,flowOnRep,add_right_comm]
  refine ⟨E,fRep,time,?_,fun t => ?_⟩
  · letI := hprob.1
    exact Measure.isProbabilityMeasure_map E.measurable.aemeasurable
  · let law := E.measurable.measurePreserving (suspMeasure S.ν S.h)
    apply law.comp_right_iff.mp
    simpa only [Function.comp_def,time] using law.comp (hprob.2 t)
private theorem spectrumTransport {σ : Subst d} {h h' : Fin d → ℝ}
    (E : Hull σ h ≃ᵐ Hull σ h') {μ : Measure (Hull σ h)} {ν : Measure (Hull σ h')}
    (law : MeasurePreserving E μ ν) (time : ∀ P t, E (flow t P) = flow t (E P))
    (prob : FlowProbability ν) (spec : FlowSpectrum μ) : FlowSpectrum ν := by
  let inv := MeasurePreserving.symm E law
  let J := (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ E.symm inv).toContinuousLinearMap
  have dr : DenseRange J := (pullSurj E.symm inv).denseRange
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← dr.topologicalClosure_map_submodule (Submodule.dense_iff_topologicalClosure_eq_top.mp spec)]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,⟨hg,ξ,hξ⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨(map_ne_zero_iff _ (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ E.symm inv).injective).mpr hg,
    ξ,fun t => ?_⟩
  have rep := Lp.coeFn_compMeasurePreserving g inv
  filter_upwards [rep,(prob.2 t).quasiMeasurePreserving.ae rep,inv.quasiMeasurePreserving.ae (hξ t)]
    with P hP hT he
  have eq : E.symm (flow t P) = flow t (E.symm P) := E.injective (by simp [time])
  change Lp.compMeasurePreserving E.symm inv g (flow t P) = _ * Lp.compMeasurePreserving E.symm inv g P
  change _ = g (E.symm P) at hP
  change _ = g (E.symm (flow t P)) at hT
  rw [hT,hP,eq]
  exact he

private def shiftEquiv (σ : Subst d) : Omega σ ≃ᵐ Omega σ where
  toFun := shift σ 1
  invFun := shift σ (-1)
  left_inv x := Subtype.ext (funext fun n => congrArg x.1 (show (n + -1)+1 = n by ring))
  right_inv x := Subtype.ext (funext fun n => congrArg x.1 (show (n+1) + -1 = n by ring))
  measurable_toFun := by
    change Measurable (shift σ 1)
    exact (measurable_pi_lambda (fun x : Omega σ => (shift σ 1 x).1) fun n =>
      (measurable_pi_apply (n+1)).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := by
    change Measurable (shift σ (-1))
    exact (measurable_pi_lambda (fun x : Omega σ => (shift σ (-1) x).1) fun n =>
      (measurable_pi_apply (n+(-1 : ℤ))).comp measurable_subtype_coe).subtype_mk

open scoped InnerProductSpace
/-- The adjoint of the pullback is the orthogonal projection onto functions of the
base, expressed in the base Hilbert space. -/
private theorem spectrumFactor {σ : Subst d} {h : Fin d → ℝ} (t : ℝ)
    (μ : Measure (Hull σ h)) (ν : Measure (Omega σ)) (p : Hull σ h → Omega σ)
    (hp : MeasurePreserving p μ ν) (hu : MeasurePreserving (flow t) μ μ)
    (hv : ShiftProbability σ ν) (factor : ∀ P, p (flow t P) = shift σ 1 (p P))
    (spec : FlowSpectrum μ) : ShiftSpectrum σ ν := by
  let U := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ (flow t) hu
  let V := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ (shift σ 1) hv.2
  let J := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ p hp
  let A := J.toContinuousLinearMap.adjoint
  have intertwine (f) : U (J f) = J (V f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (J f) hu,
      hu.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hp),
      Lp.coeFn_compMeasurePreserving (V f) hp,
      hp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hv.2)] with P h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans ((congrArg (fun x => f x) (factor P)).trans (h₃.trans h₄).symm))
  have vpres : MeasurePreserving (shiftEquiv σ) ν ν := hv.2
  have onto : Surjective V := pullSurj (shiftEquiv σ) vpres
  have commute (g) : A (U g) = V (A g) := by
    apply ext_inner_left ℂ
    intro w
    obtain ⟨v,rfl⟩ := onto w
    change inner ℂ (V v) (J.toContinuousLinearMap.adjoint (U g)) = _
    rw [ContinuousLinearMap.adjoint_inner_right,V.inner_map_map]
    change inner ℂ (J (V v)) (U g) = inner ℂ v (J.toContinuousLinearMap.adjoint g)
    rw [← intertwine,U.inner_map_map,ContinuousLinearMap.adjoint_inner_right]
    rfl
  have dr : DenseRange A := by
    apply Surjective.denseRange
    intro v
    exact ⟨J v,congrArg (fun (f : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) => f v)
      (J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map)⟩
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← dr.topologicalClosure_map_submodule (Submodule.dense_iff_topologicalClosure_eq_top.mp spec)]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,⟨_,ξ,hξ⟩,rfl⟩
  change A g ∈ _
  by_cases hz : A g = 0
  · rw [hz]; exact Submodule.zero_mem _
  apply Submodule.subset_span
  let z := Complex.exp (2*Real.pi*Complex.I*ξ*t)
  have he : U g = z • g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g hu,hξ t,Lp.coeFn_smul z g] with P h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have he' : V (A g) = z • A g := by rw [← commute,he,map_smul]
  refine ⟨hz,z,by simp [z,Complex.norm_exp,Complex.mul_re,Complex.mul_im],?_⟩
  calc
    _ =ᵐ[ν] (fun x => V (A g) x) := (Lp.coeFn_compMeasurePreserving _ hv.2).symm
    _ =ᵐ[ν] _ := he' ▸ Lp.coeFn_smul z (A g)

private theorem constantBase (σ : Subst d) {b : ℝ} (hb : 0 < b) (P : Hull σ (fun _ => b)) :
    (constRep σ hb (flow b P)).1 = shift σ 1 (constRep σ hb P).1 := by
  let z := constRep σ hb P
  have spec := constRep_spec σ hb P
  have hr : flow b P = suspend σ (fun _ => b) (shift σ 1 z.1,z.2) := by
    conv_lhs => rw [← spec.2]
    rw [flowOnRep]
    simpa [z] using (constReindex σ b z.1 (z.2+b) 1).symm
  have uz := constUnique σ hb (z := constRep σ hb (flow b P)) (w := (shift σ 1 z.1,z.2))
    (constRep_spec σ hb _).1 spec.1 ((constRep_spec σ hb _).2.trans hr)
  exact congrArg Prod.fst uz

private theorem shiftFromFlow [NeZero d] : ShiftSpectrum S.σ S.ν := by
  let b := meanRoof S.ν S.h
  let h' : Fin d → ℝ := fun _ => b
  obtain ⟨_,_,_,_,_,hb,_,_⟩ := hullData S
  obtain ⟨_,_,_,E,_,time,prob⟩ := changeRoof S
  let μ := Measure.map E (suspMeasure S.ν S.h)
  let p (P : Hull S.σ h') := (constRep S.σ hb P).1
  have mp : Measurable p := (constRep_meas S.σ hb).fst
  have law := mp.measurePreserving μ
  have fact (P) : p (flow b P) = shift S.σ 1 (p P) := constantBase S.σ hb P
  have sh : ShiftProbability S.σ (Measure.map p μ) := by
    refine ⟨?_,⟨S.hv.2.measurable,?_⟩⟩
    · letI := prob.1
      exact Measure.isProbabilityMeasure_map mp.aemeasurable
    · rw [Measure.map_map S.hv.2.measurable mp,show shift S.σ 1 ∘ p = p ∘ flow b from funext (fun P => (fact P).symm),
        ← Measure.map_map mp (prob.2 b).measurable,(prob.2 b).map_eq]
  have uniq := (External.primitiveShift _ (primitivity _ _ S.hp).1 _ _ S.hl S.hp.2.2.1).2.unique sh S.hv
  rw [uniq] at law
  exact spectrumFactor b μ S.ν p law (prob.2 b) S.hv fact
    (spectrumTransport E (E.measurable.measurePreserving _) time prob (pureTiling _ _ S.hp _ S.hl _ S.hv))

/-- Theorem 1 [th:pisot]. Proof obligation for the referee-facing statement. -/
theorem pisot : PisotConjecture := by
  intro d inst σ ρ hp
  obtain ⟨prim,_,pos,root,dom⟩ := primitivity σ ρ hp
  obtain ⟨k,hk,reach⟩ := prim
  obtain ⟨_,h,hl⟩ := External.perronFrobenius σ ρ (fun i j => ⟨k,reach i j⟩) pos root dom
  refine ⟨⟨h,hl⟩,(External.primitiveShift σ ⟨k,hk,reach⟩ ρ h hl hp.2.2.1).2,fun ν hv => ?_⟩
  by_cases two : 2 ≤ d
  · refine ⟨shiftFromFlow (S := ⟨two,σ,ρ,hp,h,hl,ν,hv⟩),fun h' hl' => ?_⟩
    let S : Setting d := ⟨two,σ,ρ,hp,h',hl',ν,hv⟩
    exact ⟨(hullData S).2.2.2.2.2.2.1,pureTiling σ ρ hp h' hl' ν hv⟩
  · obtain rfl : d = 1 := by have := NeZero.ne d; omega
    refine ⟨?_,fun h' hl' => singletonFlow σ ρ h' hl' ν hv⟩
    unfold ShiftSpectrum
    suffices eq : Submodule.span ℂ {g : Lp ℂ 2 ν | g ≠ 0 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧
        ∀ᵐ x ∂ν, g (shift σ 1 x) = z*g x} = ⊤ by rw [eq]; exact dense_univ
    apply top_unique
    intro g _
    by_cases hz : g = 0
    · rw [hz]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨hz,1,norm_one,Filter.Eventually.of_forall fun x => by
      rw [one_mul,Subsingleton.elim (shift σ 1 x) x]⟩
end Pisot
