import Pisot.Sec2_PerronBalance
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.List.Enum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Pisot
open Set Filter Topology Function
variable {d : ℕ} (S : Setting d)
private theorem start_succ (x : ℤ → Fin d) (n : ℤ) :
    start S.h x (n+1) = start S.h x n + S.h (x n) := by
  cases n with
  | ofNat n =>
    change lengthH _ (block x 0 (n+1)) = lengthH _ (block x 0 n) + _
    simp [block,lengthH,List.range_succ]
  | negSucc n =>
    cases n with
    | zero => simp [start,block,lengthH]
    | succ n =>
      change -lengthH _ (block x _ (n+1)) = -lengthH _ (block x _ ((n+1)+1)) + _
      rw [show block x (-(↑(n+1)+1)) ((n+1)+1) =
          x (-(↑(n+1)+1)) :: block x (-(↑n+1)) (n+1) by
        unfold block
        rw [List.range_succ_eq_map (n := n+1)]
        simp only [bind_pure_comp, Functor.map, List.map_cons,List.map_map,Nat.cast_zero,add_zero]
        congr 1
        apply List.map_congr_left
        intro k _
        dsimp
        congr 1
        omega]
      simp [lengthH,show Int.negSucc (n+1) = -(↑(n+1)+1 : ℤ) by omega]

private theorem start_mono (x : ℤ → Fin d) : StrictMono (start S.h x) :=
  strictMono_int_of_lt_succ fun n => by rw [start_succ]; linarith [S.hl.1 (x n)]

private theorem start_cont (n : ℤ) : Continuous (fun x : ℤ → Fin d => start S.h x n) := by
  have aux (I : List ℕ) (j : ℤ) : Continuous (fun x : ℤ → Fin d =>
      (I.map (fun k : ℕ => S.h (x (j+(k:ℤ))))).sum) := by
    induction I with
    | nil => exact continuous_const
    | cons k ks ih =>
      exact ((continuous_of_discreteTopology (f := S.h)).comp (continuous_apply (j+(k:ℤ)))).add ih
  cases n with
  | ofNat n => exact (by simpa only [start,block,lengthH,bind_pure_comp,Functor.map,List.map_map,Function.comp_def] using aux (List.range n) 0)
  | negSucc n => exact (by simpa only [start,block,lengthH,bind_pure_comp,Functor.map,List.map_map,Function.comp_def] using (aux (List.range (n+1)) (-(n+1 : ℤ))).neg)

private theorem start_escape (B : ℝ) :
    ∃ N : ℕ, ∀ (x : ℤ → Fin d) (n : ℤ), |start S.h x n| ≤ B → n ∈ Finset.Icc (-(N:ℤ)) N := by
  classical
  let m := minTile S
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => S.hl.1 i
  have hmin (i) : m ≤ S.h i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨N,hN⟩ := exists_nat_gt (B/m)
  refine ⟨N,fun x n hn => ?_⟩
  have hmono : Monotone (fun k : ℤ => start S.h x k - (k:ℝ)*m) :=
    monotone_int_of_le_succ fun k => by rw [start_succ]; push_cast; nlinarith [hmin (x k)]
  have hzero : start S.h x 0 = 0 := rfl
  have hB := (div_lt_iff₀ hm).mp hN
  simp only [Finset.mem_Icc]
  by_contra! h
  by_cases hn' : 0 ≤ n
  · have hh := hmono hn'
    simp [hzero] at hh
    have hu : (N : ℤ) < n := h (by omega)
    have hu' : (N:ℝ) < n := by exact_mod_cast hu
    nlinarith [mul_lt_mul_of_pos_right hu' hm, (abs_le.mp hn).2]
  · have hh := hmono (le_of_not_ge hn')
    simp [hzero] at hh
    have hl : n < -(N : ℤ) := by omega
    have hl' : (n:ℝ) < -(N:ℝ) := by exact_mod_cast hl
    nlinarith [mul_lt_mul_of_pos_right hl' hm, (abs_le.mp hn).1]

private theorem rho_pos : 0 < S.ρ := lt_trans zero_lt_one S.hp.2.2.1

private theorem freq_data : (∀ i, 0 < freq S.ν i) ∧ (∑ i, freq S.ν i) = 1 ∧
    ∀ i, ∑ j, (matrix S.σ j i : ℝ) * freq S.ν j = S.ρ * freq S.ν i := by
  letI : NeZero d := ⟨by have := S.two; omega⟩
  exact External.cylinderFrequencies _ (primitivity _ _ S.hp).1 _ _ S.hl S.hp.2.2.1 _ S.hv

private theorem mean_pos : 0 < meanRoof S.ν S.h := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by have := S.two; omega⟩⟩
  exact Finset.sum_pos (fun i _ => mul_pos (S.hl.1 i) ((freq_data S).1 i)) Finset.univ_nonempty

private theorem start_cover (x : ℤ → Fin d) (u : ℝ) :
    ∃ n : ℤ, start S.h x n ≤ u ∧ u < start S.h x (n+1) := by
  let m := minTile S
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => S.hl.1 i
  have hmin (i) : m ≤ S.h i := Finset.inf'_le _ (Finset.mem_univ i)
  have mono : Monotone (fun k : ℤ => start S.h x k - (k:ℝ)*m) :=
    monotone_int_of_le_succ fun k => by rw [start_succ]; push_cast; nlinarith [hmin (x k)]
  obtain ⟨N,hN⟩ := exists_nat_gt (|u| / m)
  have hB := (div_lt_iff₀ hm).mp hN
  have hp := mono (show (0:ℤ) ≤ N by omega)
  have hn := mono (show -(N:ℤ) ≤ 0 by omega)
  have hz : start S.h x 0 = 0 := rfl
  simp [hz] at hp hn
  obtain ⟨k,hk,hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => start S.h x z ≤ u)
    ⟨N, fun z h => (start_mono S x).le_iff_le.mp (by linarith [le_abs_self u])⟩
    ⟨-(N:ℤ),by linarith [neg_abs_le u]⟩
  exact ⟨k,hk,lt_of_not_ge fun h => by have := hmax (k+1) h; omega⟩

private theorem start_shift (x : Omega S.σ) (k n : ℤ) :
    start S.h (shift S.σ k x) n = start S.h x (n+k) - start S.h x k := by
  induction n using Int.induction_on with
  | zero => simp [start,block,lengthH]
  | succ n ih =>
    rw [start_succ, show n+1+k = (n+k)+1 by omega, start_succ, ih]
    change _ + S.h (x.1 (n+k)) = _
    ring
  | pred n ih =>
    have h := start_succ S (shift S.σ k x) (-(n:ℤ)-1)
    have h' := start_succ S x ((-(n:ℤ)-1)+k)
    rw [show -(n:ℤ)-1+1=-(n:ℤ) by omega] at h
    rw [show -(n:ℤ)-1+k+1=-(n:ℤ)+k by omega] at h'
    change _ = _ + S.h (x.1 (-(n:ℤ)-1+k)) at h
    linarith

private theorem reindex (x : Omega S.σ) (s : ℝ) (k : ℤ) :
    suspend _ S.h (shift S.σ k x, s-start S.h x k) = suspend _ S.h (x,s) := by
  apply Subtype.ext
  ext e
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n+k, Prod.ext (by dsimp; rw [start_shift]; ring) rfl⟩
  · rintro ⟨n,rfl⟩
    refine ⟨n-k, Prod.ext ?_ ?_⟩
    · dsimp
      rw [start_shift, sub_add_cancel]
      ring
    · change x.1 n = x.1 (n-k+k)
      rw [sub_add_cancel]

private theorem suspend_surj : Surjective (suspend S.σ S.h) := by
  intro P
  obtain ⟨x,s,h⟩ := P.2
  exact ⟨(x,s),Subtype.ext h.symm⟩

private theorem suspend_cont : Continuous (suspend S.σ S.h) := continuous_coinduced_rng

private theorem flow_rep (t : ℝ) (x : Omega S.σ) (s : ℝ) :
    flow t (suspend _ S.h (x,s)) = suspend _ S.h (x,s+t) := by
  apply Subtype.ext
  ext ⟨u,i⟩
  change (∃ n : ℤ, (u+t,i) = (_,x.1 n)) ↔ ∃ n : ℤ, (u,i) = (_,x.1 n)
  simp only [Prod.mk.injEq]
  constructor <;> rintro ⟨n,hn,hi⟩ <;> exact ⟨n, by linarith, hi⟩

private theorem block_ofFn (x : ℤ → Fin d) (j : ℤ) (n : ℕ) :
    block x j n = List.ofFn (fun i : Fin n => x (j+i)) := by
  apply List.ext_getElem
  · simp only [block,bind_pure_comp,Functor.map,List.length_map,List.length_range,List.length_ofFn]
  · intro i hi hj
    simp only [block,bind_pure_comp,Functor.map,List.getElem_map,List.getElem_range,List.getElem_ofFn]

private theorem omega_compact : CompactSpace (Omega S.σ) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {x : ℤ → Fin d | ∀ j n, ∃ k a, (block x j n).IsInfix _}
  simp only [setOf_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun n => ?_
  have h : Continuous (fun x : ℤ → Fin d => fun i : Fin n => x (j+i)) :=
    continuous_pi fun i => continuous_apply _
  let good := {w : Fin n → Fin d | ∃ k a, (List.ofFn w).IsInfix ((substWord S.σ)^[k] [a])}
  convert (isClosed_discrete good).preimage h using 1
  ext x
  simp only [good,mem_setOf_eq,mem_preimage,block_ofFn]

private theorem hull_compact : CompactSpace (Hull S.σ S.h) := by
  letI := omega_compact S
  let H := ∑ i, S.h i
  have hK := (isCompact_univ (X := Omega S.σ)).prod (isCompact_Icc (a := 0) (b := H))
  apply isCompact_univ_iff.mp
  convert hK.image (suspend_cont S) using 1
  symm
  apply eq_univ_of_forall
  intro P
  obtain ⟨⟨x,s⟩,rfl⟩ := suspend_surj S P
  obtain ⟨n,hn,hnext⟩ := start_cover S x s
  rw [start_succ] at hnext
  refine ⟨(shift S.σ n x,s-start S.h x n), ⟨trivial, sub_nonneg.mpr hn, ?_⟩, reindex S x s n⟩
  have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => (S.hl.1 i).le)
    (Finset.mem_univ (x.1 n))
  dsimp [H]
  linarith

private theorem hull_dense (P : Hull S.σ S.h) : DenseRange (fun t : ℝ => flow t P) := by
  letI : NeZero d := ⟨by have := S.two; omega⟩
  obtain ⟨⟨x,s⟩,rfl⟩ := suspend_surj S P
  have hd := (External.primitiveShift _ (primitivity _ _ S.hp).1 _ _ S.hl S.hp.2.2.1).1 x
  intro Q
  obtain ⟨⟨y,r⟩,rfl⟩ := suspend_surj S Q
  have c : Continuous (fun z : Omega S.σ => suspend _ S.h (z,r)) :=
    (suspend_cont S).comp (continuous_id.prodMk continuous_const)
  apply closure_mono _ (mem_closure_image c.continuousAt (hd y))
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  refine ⟨r+start S.h x n-s,?_⟩
  dsimp only
  rw [flow_rep, ← reindex S x _ n]
  congr 2
  ring

private def changeMark (n : ℤ) (z : Omega S.σ × ℝ) : Omega S.σ × ℝ :=
  (shift S.σ n z.1,z.2 - start S.h z.1 n)

private theorem mark_cont (n : ℤ) : Continuous (changeMark S n) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (i+n)).comp (continuous_subtype_val.comp continuous_fst)
  · exact continuous_snd.sub ((start_cont S n).comp (continuous_subtype_val.comp continuous_fst))

/-- Equality of tile sets identifies their two increasing enumerations up to one index shift. -/
private theorem same_rep (z w : Omega S.σ × ℝ) :
    suspend _ S.h z = suspend _ S.h w ↔ ∃ k, w = changeMark S k z := by
  obtain ⟨x,s⟩ := z
  obtain ⟨y,r⟩ := w
  constructor
  · intro he
    have eqL : layout S.h x s = layout S.h y r := congrArg Subtype.val he
    have hit (n : ℤ) : ∃ k : ℤ,
        (start S.h y n-r,y.1 n) = (start S.h x k-s,x.1 k) := by
      change _ ∈ layout S.h x s
      rw [eqL]
      exact ⟨n,rfl⟩
    choose f hf using hit
    have pos (n) := congrArg Prod.fst (hf n)
    dsimp at pos
    have mono : StrictMono f := by
      intro a b hab
      apply (start_mono S x).lt_iff_lt.mp
      linarith [(start_mono S y) hab,pos a,pos b]
    have sur : Surjective f := by
      intro k
      have hk : (start S.h x k-s,x.1 k) ∈ layout S.h y r := eqL ▸ ⟨k,rfl⟩
      obtain ⟨n,hn⟩ := hk
      refine ⟨n,(start_mono S x).injective ?_⟩
      linarith [pos n,congrArg Prod.fst hn]
    have succF (n : ℤ) : f (n+1) = f n+1 := by
      obtain ⟨a,ha⟩ := sur (f n+1)
      have := mono (show n < n+1 by omega)
      by_contra! h
      have ha' := mono.lt_iff_lt.mp (show f n < f a by omega)
      have hb' := mono.lt_iff_lt.mp (show f a < f (n+1) by omega)
      omega
    have form (n : ℤ) : f n = n+f 0 := by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [succF,ih]; ring
      | pred n ih => have h := succF (-(n:ℤ)-1); rw [sub_add_cancel] at h; omega
    refine ⟨f 0,Prod.ext (Subtype.ext (funext fun n => ?_)) ?_⟩
    · change y.1 n = x.1 (n+f 0)
      rw [← form]
      exact congrArg Prod.snd (hf n)
    · change r = s - start S.h x (f 0)
      have h := pos 0
      change 0-r = _ at h
      linarith
  · rintro ⟨k,h⟩
    exact h ▸ (reindex S x s k).symm

private theorem suspend_open : IsOpenMap (suspend S.σ S.h) := by
  intro U hU
  change IsOpen (suspend S.σ S.h ⁻¹' (suspend S.σ S.h '' U))
  have he : suspend S.σ S.h ⁻¹' (suspend S.σ S.h '' U) = ⋃ n : ℤ, changeMark S n ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨k,rfl⟩ := (same_rep S z w).mp he.symm
      exact mem_iUnion.mpr ⟨k,hw⟩
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      exact ⟨_,hk,reindex S z.1 z.2 k⟩
  rw [he]
  exact isOpen_iUnion fun n => hU.preimage (mark_cont S n)

/-- In a bounded offset neighborhood only finitely many graphs of changes of mark meet
the kernel relation. This proves that the diagonal of the open quotient is closed. -/
private theorem hull_metric : TopologicalSpace.MetrizableSpace (Hull S.σ S.h) := by
  classical
  let q := suspend S.σ S.h
  have qmap := (suspend_open S).isQuotientMap (suspend_cont S) (suspend_surj S)
  letI := qmap.secondCountableTopology (suspend_open S)
  have qq := ((suspend_open S).prodMap (suspend_open S)).isQuotientMap
    ((suspend_cont S).prodMap (suspend_cont S)) ((suspend_surj S).prodMap (suspend_surj S))
  letI : T2Space (Hull S.σ S.h) := by
    apply t2_iff_isClosed_diagonal.mpr
    apply qq.isClosed_preimage.mp
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    change q z.1 ≠ q z.2 at hz
    obtain ⟨N,hN⟩ := start_escape S (|z.1.2-z.2.2|+1)
    have hfin : ∀ᶠ w in 𝓝 z, ∀ n ∈ Finset.Icc (-(N:ℤ)) N, w.2 ≠ changeMark S n w.1 := by
      apply (Finset.eventually_all _).mpr
      intro n _
      exact (isOpen_ne_fun continuous_snd ((mark_cont S n).comp continuous_fst)).mem_nhds
        fun he => hz ((same_rep S _ _).mpr ⟨n,he⟩)
    have c : Continuous (fun w : (Omega S.σ × ℝ) × (Omega S.σ × ℝ) => |w.1.2-w.2.2|) :=
      ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).abs
    filter_upwards [hfin,(isOpen_lt c continuous_const).mem_nhds (show |z.1.2-z.2.2| < |z.1.2-z.2.2|+1 by linarith)] with w hw hb
    change q w.1 ≠ q w.2
    intro he
    obtain ⟨k,hk⟩ := (same_rep S _ _).mp he
    have hs : w.2.2 = w.1.2-start S.h w.1.1 k := congrArg Prod.snd hk
    exact hw k (hN _ _ (by rw [show start S.h w.1.1 k = w.1.2-w.2.2 by linarith]; exact hb.le)) hk
  letI := hull_compact S
  infer_instance

private theorem hull_aperiodic : AperiodicHull S.σ S.h := by
  intro P t ht
  obtain ⟨⟨x,s⟩,rfl⟩ := suspend_surj S P
  have he := (flow_rep S t x s).symm.trans (Subtype.ext ht)
  obtain ⟨k,hk⟩ := (same_rep S _ _).mp he
  have h0 := (independent S).2.2 x k (congrArg Prod.fst hk).symm
  subst k
  have hr : s = s+t-start S.h x 0 := congrArg Prod.snd hk
  change s = s+t-0 at hr
  linarith

private theorem finite_starts (n : ℤ) : (range (fun x : ℤ → Fin d => start S.h x n)).Finite := by
  cases n with
  | ofNat n =>
    apply (finite_range (fun w : Fin n → Fin d => lengthH S.h (List.ofFn w))).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨_,congrArg (lengthH S.h) (block_ofFn x 0 n).symm⟩
  | negSucc n =>
    apply (finite_range (fun w : Fin (n+1) → Fin d => -lengthH S.h (List.ofFn w))).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨_,congrArg (fun w => -lengthH S.h w) (block_ofFn x (-(n+1)) (n+1)).symm⟩

private theorem hull_flc : FLC S.σ S.h := by
  classical
  intro R hR
  let H := ∑ i, S.h i
  have maxh i : S.h i ≤ H := Finset.single_le_sum (fun j _ => (S.hl.1 j).le) (Finset.mem_univ i)
  obtain ⟨N,hN⟩ := start_escape S (H+R)
  let A := ⋃ n ∈ (Finset.Icc (-(N:ℤ)) N : Finset ℤ), range (fun x : ℤ → Fin d => start S.h x n)
  have fA : A.Finite := (Finset.finite_toSet _).biUnion fun n _ => finite_starts S n
  let allP := (fA.prod (finite_univ : (univ : Set (Fin d)).Finite)).powerset
  refine ⟨allP.toFinset,?_⟩
  intro P u
  obtain ⟨⟨x,s⟩,rfl⟩ := suspend_surj S P
  obtain ⟨k,hk,hk'⟩ := start_cover S x (u+s)
  rw [start_succ] at hk'
  let y := shift S.σ k x
  let t := s-start S.h x k
  let pat := patchOn S.h (layout S.h y 0) (Icc (u+t) (u+t+R))
  refine ⟨pat,allP.mem_toFinset.mpr ?_,t,?_⟩
  · rintro ⟨a,i⟩ ⟨⟨n,hn⟩,b,⟨hlo,hhi⟩,hl,hr⟩
    have ha : a = start S.h y n := by simpa using congrArg Prod.fst hn
    refine ⟨mem_iUnion₂.mpr ⟨n,hN y.1 n ?_,y.1,ha.symm⟩,trivial⟩
    rw [← ha,abs_le]
    dsimp [t] at hlo hhi
    constructor <;> linarith [maxh i,maxh (x.1 k)]
  · have eqL := congrArg Subtype.val (reindex S x s k)
    change layout S.h y t = layout S.h x s at eqL
    change patchOn S.h (layout S.h x s) _ = _
    rw [← eqL]
    ext ⟨a,i⟩
    change ((∃ n : ℤ, (a,i) = (_,y.1 n)) ∧ _) ↔ ((∃ n : ℤ, (a+t,i) = (_,y.1 n)) ∧ _)
    simp only [Prod.mk.injEq,sub_zero]
    constructor
    · rintro ⟨⟨n,hn,hi⟩,b,⟨hb,hb'⟩,hb₁,hb₂⟩
      exact ⟨⟨n,by linarith,hi⟩,b+t,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨⟨n,hn,hi⟩,b,⟨hb,hb'⟩,hb₁,hb₂⟩
      exact ⟨⟨n,by linarith,hi⟩,b-t,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem flow_cont (t : ℝ) : Continuous (flow (σ := S.σ) (h := S.h) t) := by
  apply continuous_coinduced_dom.mpr
  have he : flow t ∘ suspend S.σ S.h = fun z => suspend _ S.h (z.1,z.2+t) :=
    funext fun ⟨x,s⟩ => flow_rep S t x s
  rw [he]
  exact (suspend_cont S).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))

private theorem susp_probability : MeasureTheory.IsProbabilityMeasure (suspMeasure S.ν S.h) := by
  classical
  letI := S.hv.1
  let D := {z : Omega S.σ × ℝ | 0 ≤ z.2 ∧ z.2 < S.h (z.1.1 0)}
  let B := fun i : Fin d => {x : Omega S.σ | x.1 0 = i}
  have hB (i) : MeasurableSet (B i) :=
    (isClosed_singleton.preimage ((continuous_apply (0:ℤ)).comp continuous_subtype_val)).measurableSet
  have split : D = ⋃ i, B i ×ˢ Ico 0 (S.h i) := by
    ext ⟨x,s⟩
    simp only [D,B,mem_setOf_eq,mem_iUnion,mem_prod,mem_Ico]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨i,hi,h⟩ => hi ▸ h⟩
  have mass : (S.ν.prod MeasureTheory.volume) D = ENNReal.ofReal (meanRoof S.ν S.h) := by
    rw [split,MeasureTheory.measure_iUnion]
    · rw [tsum_fintype,meanRoof,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (S.hl.1 i).le (freq_data S |>.1 i).le)]
      apply Finset.sum_congr rfl
      intro i _
      rw [MeasureTheory.Measure.prod_prod,Real.volume_Ico,sub_zero,ENNReal.ofReal_mul (S.hl.1 i).le,
        mul_comm]
      simp [B,freq,MeasureTheory.measureReal_def]
    · intro i j hij
      exact Set.disjoint_left.mpr fun z h₁ h₂ => hij (h₁.1.symm.trans h₂.1)
    · exact fun i => (hB i).prod measurableSet_Ico
  constructor
  rw [suspMeasure,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.map_apply (suspend_cont S).measurable MeasurableSet.univ]
  simp only [preimage_univ,MeasureTheory.Measure.restrict_apply_univ,smul_eq_mul]
  change _ * (S.ν.prod MeasureTheory.volume) D = 1
  rw [mass,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (mean_pos S)) ENNReal.ofReal_ne_top]

section SuspensionMeasure
open MeasureTheory
open scoped ENNReal

private def roof (x : Omega S.σ) := S.h (x.1 0)
private theorem roof_cont : Continuous (roof S) :=
  (continuous_of_discreteTopology (f := S.h)).comp ((continuous_apply (0:ℤ)).comp continuous_subtype_val)

private def domain := {z : Omega S.σ × ℝ | z.2 ∈ Ico 0 (roof S z.1)}
private theorem domain_meas : MeasurableSet (domain S) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((roof_cont S).measurable.comp measurable_fst))

private def fiberMass (E : Set (Hull S.σ S.h)) (x : Omega S.σ) (a b : ℝ) :=
  volume (Ico a b ∩ (fun u => suspend _ S.h (x,u)) ⁻¹' E)

private theorem fiber_meas {E : Set (Hull S.σ S.h)} (hE : MeasurableSet E) {a b : Omega S.σ → ℝ}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x => fiberMass S E x (a x) (b x)) := by
  let U := {z : Omega S.σ × ℝ | a z.1 ≤ z.2 ∧ z.2 < b z.1} ∩ suspend S.σ S.h ⁻¹' E
  have hm : MeasurableSet U := ((measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (hb.comp measurable_fst))).inter ((suspend_cont S).measurable hE)
  exact measurable_measure_prodMk_left (ν := volume) hm

private theorem raw_apply {ν : Measure (Omega S.σ)} {E : Set (Hull S.σ S.h)} (hE : MeasurableSet E) :
    (Measure.map (suspend _ S.h) ((ν.prod volume).restrict (domain S))) E =
      ∫⁻ x, fiberMass S E x 0 (roof S x) ∂ν := by
  rw [Measure.map_apply (suspend_cont S).measurable hE,
    Measure.restrict_apply ((suspend_cont S).measurable hE),inter_comm,
    Measure.prod_apply ((domain_meas S).inter ((suspend_cont S).measurable hE))]
  rfl

private theorem fiber_translate (E : Set (Hull S.σ S.h)) (x : Omega S.σ) (t a b : ℝ) :
    fiberMass S (flow t ⁻¹' E) x a b = fiberMass S E x (a+t) (b+t) := by
  unfold fiberMass
  rw [← measure_preimage_add_right volume t (Ico (a+t) (b+t) ∩ _)]
  congr 1
  ext s
  change (s ∈ Ico a b ∧ flow t (suspend _ S.h (x,s)) ∈ E) ↔
    (s+t ∈ Ico (a+t) (b+t) ∧ suspend _ S.h (x,s+t) ∈ E)
  simp [flow_rep,Ico]

private theorem fiber_return (E : Set (Hull S.σ S.h)) (x : Omega S.σ) (t : ℝ) :
    fiberMass S E x (roof S x) (roof S x+t) = fiberMass S E (shift S.σ 1 x) 0 t := by
  unfold fiberMass
  rw [← measure_preimage_add_right volume (roof S x) (Ico (roof S x) _ ∩ _)]
  congr 1
  ext s
  have he := reindex S x (s+roof S x) 1
  have h : start S.h x 1 = roof S x := by simp [start,block,lengthH,roof]
  rw [h,add_sub_cancel_right] at he
  change (s+roof S x ∈ Ico (roof S x) (roof S x+t) ∧ suspend _ S.h (x,s+roof S x) ∈ E) ↔ _
  rw [← he]
  simp [Ico,add_comm]

private theorem fiber_append {E : Set (Hull S.σ S.h)} (hE : MeasurableSet E) (x : Omega S.σ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    fiberMass S E x a b + fiberMass S E x b c = fiberMass S E x a c := by
  unfold fiberMass
  rw [← measure_union,← union_inter_distrib_right,Ico_union_Ico_eq_Ico hab hbc]
  · exact disjoint_left.mpr fun r hr hs => (not_lt_of_ge hs.1.1) hr.1.2
  · exact measurableSet_Ico.inter (((suspend_cont S).comp (continuous_const.prodMk continuous_id)).measurable hE)

/-- The extra interval at the upper end of a translated fiber is the lower interval
of the shifted word. Shift invariance cancels its finite integrated mass. -/
private theorem raw_invariant_nonneg (t : ℝ) (ht : 0 ≤ t) (E : Set (Hull S.σ S.h)) (hE : MeasurableSet E) :
    (∫⁻ x, fiberMass S (flow t ⁻¹' E) x 0 (roof S x) ∂S.ν) =
    ∫⁻ x, fiberMass S E x 0 (roof S x) ∂S.ν := by
  letI := S.hv.1
  let g := fun x => fiberMass S E x 0 t
  have gm : Measurable g := fiber_meas S hE measurable_const measurable_const
  have gfinite : (∫⁻ x, g x ∂S.ν) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := volume (Ico 0 t)) (by simp)
    simpa using (lintegral_mono (μ := S.ν) (g := fun _ => volume (Ico 0 t))
      (fun x => measure_mono (inter_subset_left (s := Ico 0 t) (t := (fun u => suspend _ S.h (x,u)) ⁻¹' E))) :
        (∫⁻ x, g x ∂S.ν) ≤ _)
  have he (x : Omega S.σ) : g x + fiberMass S (flow t ⁻¹' E) x 0 (roof S x) =
      fiberMass S E x 0 (roof S x) + g (shift S.σ 1 x) := by
    rw [fiber_translate,zero_add]
    change fiberMass S E x 0 t + _ = _ + fiberMass S E (shift _ 1 x) 0 t
    rw [← fiber_return,fiber_append S hE x ht (by linarith [(show 0 < roof S x from S.hl.1 _)]),
      fiber_append S hE x (show 0 ≤ roof S x from (S.hl.1 _).le) (by linarith)]
  have sumEq := lintegral_congr (μ := S.ν) he
  rw [lintegral_add_left gm,lintegral_add_left (fiber_meas S hE measurable_const (roof_cont S).measurable),
    S.hv.2.lintegral_comp gm,add_comm (∫⁻ x, g x ∂S.ν)] at sumEq
  exact (ENNReal.add_left_inj gfinite).mp sumEq

private theorem susp_invariant (t : ℝ) : Measure.map (flow t) (suspMeasure S.ν S.h) = suspMeasure S.ν S.h := by
  have pos (u : ℝ) (hu : 0 ≤ u) : Measure.map (flow u) (suspMeasure S.ν S.h) = suspMeasure S.ν S.h := by
    ext E hE
    rw [Measure.map_apply (flow_cont S u).measurable hE]
    change ((_ : ℝ≥0∞) • Measure.map _ ((S.ν.prod volume).restrict (domain S))) _ = _
    simp only [suspMeasure,Measure.smul_apply,smul_eq_mul]
    congr 1
    rw [raw_apply S ((flow_cont S u).measurable hE)]
    exact (raw_invariant_nonneg S u hu E hE).trans (raw_apply S hE).symm
  rcases le_total 0 t with ht|ht
  · exact pos t ht
  · have h := congrArg (Measure.map (flow (σ := S.σ) (h := S.h) t)) (pos (-t) (by linarith))
    rw [Measure.map_map (flow_cont S t).measurable (flow_cont S (-t)).measurable] at h
    have e : (flow (σ := S.σ) (h := S.h) t) ∘ flow (-t) = id := by
      funext P
      obtain ⟨⟨x,s⟩,rfl⟩ := suspend_surj S P
      simp [flow_rep]
    rwa [e,Measure.map_id,eq_comm] at h

private theorem normalize_rep (z : Omega S.σ × ℝ) :
    ∃ k, changeMark S k z ∈ domain S := by
  obtain ⟨k,hl,hr⟩ := start_cover S z.1 z.2
  rw [start_succ] at hr
  exact ⟨k,sub_nonneg.mpr hl,by change z.2-start S.h z.1 k < S.h (z.1.1 (0+k)); simpa using sub_lt_iff_lt_add'.mpr hr⟩

private theorem domain_inj : InjOn (suspend _ S.h) (domain S) := by
  rintro ⟨x,s⟩ hs _ hw he
  obtain ⟨k,rfl⟩ := (same_rep S _ _).mp he
  change 0 ≤ s ∧ s < S.h (x.1 0) at hs
  change 0 ≤ s-start S.h x k ∧ s-start S.h x k < S.h (x.1 (0+k)) at hw
  rw [zero_add] at hw
  have ha := (start_mono S x).lt_iff_lt.mp (show start S.h x k < start S.h x (0+1) by
    rw [start_succ]; change _ < 0+_; linarith [hw.1,hs.2])
  have hb := (start_mono S x).lt_iff_lt.mp (show start S.h x 0 < start S.h x (k+1) by
    rw [start_succ]; change 0 < _; linarith [hs.1,hw.2])
  have : k = 0 := by omega
  subst k
  apply Prod.ext
  · apply Subtype.ext; funext i; exact congrArg x.1 (add_zero i).symm
  · change s = s-0; simp

private theorem chart_image {A : Set (Omega S.σ × ℝ)} (hA : MeasurableSet A)
    (hi : InjOn (suspend _ S.h) A) : MeasurableSet (suspend S.σ S.h '' A) := by
  letI := omega_compact S
  letI := hull_metric S
  letI := hull_compact S
  letI := TopologicalSpace.metrizableSpaceMetric (Omega S.σ)
  exact hA.image_of_continuousOn_injOn (suspend_cont S).continuousOn hi

private theorem section_exists (P : Hull S.σ S.h) : ∃ z ∈ domain S, suspend _ S.h z = P := by
  obtain ⟨z,rfl⟩ := suspend_surj S P
  obtain ⟨k,hk⟩ := normalize_rep S z
  exact ⟨_,hk,reindex S z.1 z.2 k⟩

private def sectionRep (P : Hull S.σ S.h) := (section_exists S P).choose
private theorem section_mem (P : Hull S.σ S.h) : sectionRep S P ∈ domain S := (section_exists S P).choose_spec.1
private theorem section_right (P : Hull S.σ S.h) : suspend _ S.h (sectionRep S P) = P := (section_exists S P).choose_spec.2

private theorem section_meas : Measurable (sectionRep S) := by
  intro U hU
  have he : sectionRep S ⁻¹' U = suspend S.σ S.h '' (U ∩ domain S) := by
    ext P
    constructor
    · intro h
      exact ⟨_,⟨h,section_mem S P⟩,section_right S P⟩
    · rintro ⟨z,⟨hz,hd⟩,he⟩
      have hh := domain_inj S (section_mem S P) hd ((section_right S P).trans he.symm)
      change sectionRep S P ∈ U
      rwa [hh]
  rw [he]
  exact chart_image S (hU.inter (domain_meas S)) ((domain_inj S).mono inter_subset_right)

private def sheet (n : ℤ) := changeMark S n ∘ sectionRep S
private theorem sheet_meas (n : ℤ) : Measurable (sheet S n) := (mark_cont S n).measurable.comp (section_meas S)
private theorem sheet_right (n : ℤ) (P : Hull S.σ S.h) : suspend _ S.h (sheet S n P) = P :=
  (reindex S _ _ n).trans (section_right S P)

/-- Count each representative of a suspension point once across the integer sheets. -/
private def unfolded (μ : Measure (Hull S.σ S.h)) := Measure.sum fun n : ℤ => Measure.map (sheet S n) μ

/-- On an injective chart, counting all representatives charges its image exactly once. -/
private theorem unfolded_chart (μ : Measure (Hull S.σ S.h)) {U : Set (Omega S.σ × ℝ)}
    (hU : MeasurableSet U) (hi : InjOn (suspend _ S.h) U) :
    unfolded S μ U = μ (suspend _ S.h '' U) := by
  have eqU : suspend S.σ S.h '' U = ⋃ n : ℤ, sheet S n ⁻¹' U := by
    ext P
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨k,hk⟩ := (same_rep S (sectionRep S P) z).mp ((section_right S P).trans he.symm)
      exact mem_iUnion.mpr ⟨k,show changeMark S k (sectionRep S P) ∈ U from hk ▸ hz⟩
    · intro hp
      obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      exact ⟨_,hk,sheet_right S k P⟩
  have dis : Pairwise fun i j : ℤ => Disjoint (sheet S i ⁻¹' U) (sheet S j ⁻¹' U) := by
    intro i j hij
    apply disjoint_left.mpr
    intro P hP hQ
    have e := hi hP hQ ((sheet_right S i P).trans (sheet_right S j P).symm)
    have h := congrArg Prod.snd e
    change (sectionRep S P).2-start S.h (sectionRep S P).1 i =
      (sectionRep S P).2-start S.h (sectionRep S P).1 j at h
    exact hij ((start_mono S _).injective (sub_right_inj.mp h))
  rw [eqU,measure_iUnion dis (fun n => sheet_meas S n hU), unfolded,Measure.sum_apply _ hU]
  simp only [Measure.map_apply (sheet_meas S _) hU]

private def slide (t : ℝ) (z : Omega S.σ × ℝ) := (z.1,z.2+t)
private theorem slide_cont (t : ℝ) : Continuous (slide S t) := continuous_fst.prodMk (continuous_snd.add continuous_const)
private theorem slide_flow (t : ℝ) (z : Omega S.σ × ℝ) :
    suspend _ S.h (slide S t z) = flow t (suspend _ S.h z) := (flow_rep S t z.1 z.2).symm

private theorem flow_inj (t : ℝ) : Injective (flow (σ := S.σ) (h := S.h) t) := by
  apply LeftInverse.injective (g := flow (-t))
  intro P
  obtain ⟨⟨x,s⟩,rfl⟩ := suspend_surj S P
  simp [flow_rep]

private theorem chart_ext {μ ν : Measure (Omega S.σ × ℝ)}
    (h : ∀ U, MeasurableSet U → InjOn (suspend _ S.h) U → μ U = ν U) : μ = ν := by
  let A := fun n => changeMark S n ⁻¹' domain S
  have cov : ⋃ n : ℤ, A n = univ := eq_univ_of_forall fun z => mem_iUnion.mpr (normalize_rep S z)
  apply Measure.ext_of_iUnion_eq_univ cov
  intro n
  ext U hU
  rw [Measure.restrict_apply hU,Measure.restrict_apply hU]
  apply h _ (hU.inter ((mark_cont S n).measurable (domain_meas S)))
  intro z hz w hw he
  have e := domain_inj S hz.2 hw.2 ((reindex S z.1 z.2 n).trans (he.trans (reindex S w.1 w.2 n).symm))
  have xx := congrArg Prod.fst e
  have h₁ : z.1 = w.1 := by
    apply Subtype.ext
    funext j
    have hh := congrArg (fun x : Omega S.σ => x.1 (j-n)) xx
    simpa [changeMark,shift] using hh
  apply Prod.ext h₁
  have hh := congrArg Prod.snd e
  change z.2-start S.h z.1 n = w.2-start S.h w.1 n at hh
  rwa [h₁,sub_left_inj] at hh

private theorem unfolded_slide (μ : Measure (Hull S.σ S.h)) (hμ : FlowProbability μ) (t : ℝ) :
    Measure.map (slide S t) (unfolded S μ) = unfolded S μ := by
  apply chart_ext S
  intro U hU hi
  rw [Measure.map_apply (slide_cont S t).measurable hU,unfolded_chart S μ ((slide_cont S t).measurable hU),
    unfolded_chart S μ hU hi]
  · have eqU : suspend _ S.h '' (slide S t ⁻¹' U) = flow t ⁻¹' (suspend _ S.h '' U) := by
      ext P
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,hz,slide_flow S t z⟩
      · rintro ⟨⟨x,s⟩,hz,he⟩
        refine ⟨(x,s-t),by simpa [slide] using hz,flow_inj S t ?_⟩
        simpa [flow_rep] using he
    rw [eqU]
    exact (hμ.2 t).measure_preimage (chart_image S hU hi).nullMeasurableSet
  · intro z hz w hw he
    have e := hi hz hw ((slide_flow S t z).trans ((congrArg (flow t) he).trans (slide_flow S t w).symm))
    have e₁ := congrArg Prod.fst e
    have e₂ : z.2+t = w.2+t := congrArg Prod.snd e
    exact Prod.ext e₁ (add_right_cancel e₂)

private def verticalLaw (L : Measure (Omega S.σ × ℝ)) (A : Set (Omega S.σ)) :=
  Measure.map Prod.snd (L.restrict (Prod.fst ⁻¹' A))

private theorem vertical_apply (L : Measure (Omega S.σ × ℝ)) (A : Set (Omega S.σ)) {U : Set ℝ}
    (hU : MeasurableSet U) : verticalLaw S L A U = L (A ×ˢ U) := by
  rw [verticalLaw,Measure.map_apply measurable_snd hU,Measure.restrict_apply (measurable_snd hU)]
  congr 1; ext z; exact and_comm

/-- The vertical marginal over any Borel base set is translation invariant. A strip
shorter than the minimum roof gives local finiteness, so Haar uniqueness applies. -/
private theorem vertical_haar (μ : Measure (Hull S.σ S.h)) (hμ : FlowProbability μ)
    (A : Set (Omega S.σ)) (hA : MeasurableSet A) :
    ∃ c : NNReal, verticalLaw S (unfolded S μ) A = c • volume := by
  let L := unfolded S μ
  let marg := verticalLaw S L A
  letI := hμ.1
  letI : Measure.IsAddLeftInvariant marg := ⟨fun t => by
    ext B hB
    have mt : Measurable (fun u : ℝ => t+u) := measurable_const.add measurable_id
    rw [Measure.map_apply mt hB]
    change verticalLaw S L A _ = verticalLaw S L A _
    rw [vertical_apply S L A (mt hB),vertical_apply S L A hB]
    have eqL := congrArg (fun m : Measure (Omega S.σ × ℝ) => m (A ×ˢ B)) (unfolded_slide S μ hμ t)
    simp only [Measure.map_apply (slide_cont S t).measurable (hA.prod hB)] at eqL
    simpa [slide,preimage,prod,add_comm t] using eqL⟩
  let δ := minTile S
  have hd : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => S.hl.1 i
  have hi : InjOn (suspend _ S.h) (A ×ˢ Ioo 0 δ) :=
    (domain_inj S).mono (show A ×ˢ Ioo 0 δ ⊆ domain S from fun z hz =>
      ⟨hz.2.1.le,hz.2.2.trans_le (Finset.inf'_le S.h (Finset.mem_univ (z.1.1 0)))⟩)
  have finite : marg (Ioo 0 δ) < ⊤ := by
    rw [show marg (Ioo 0 δ) = L (A ×ˢ Ioo 0 δ) from vertical_apply S L A measurableSet_Ioo,
      unfolded_chart S μ (hA.prod measurableSet_Ioo) hi]
    exact measure_lt_top _ _
  letI : IsLocallyFiniteMeasure marg := ⟨fun x => by
    let t := δ/2-x
    refine ⟨(fun u => t+u) ⁻¹' Ioo 0 δ,
      (isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds
        (show t+x ∈ Ioo 0 δ from ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩),?_⟩
    rwa [measure_preimage_add]⟩
  exact ⟨_,Measure.isAddLeftInvariant_eq_smul marg volume⟩

private def transverseLaw (L : Measure (Omega S.σ × ℝ)) :=
  Measure.map Prod.fst (L.restrict (Prod.snd ⁻¹' Ico (0:ℝ) 1))

private theorem transverse_apply (L : Measure (Omega S.σ × ℝ)) {A : Set (Omega S.σ)} (hA : MeasurableSet A) :
    transverseLaw S L A = L (A ×ˢ Ico 0 1) := by
  rw [transverseLaw,Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA)]
  rfl

private theorem unfolded_product (μ : Measure (Hull S.σ S.h)) (hμ : FlowProbability μ) :
    let L := unfolded S μ
    let κ := transverseLaw S L
    IsFiniteMeasure κ ∧ κ.prod volume = L := by
  let L := unfolded S μ
  let κ := transverseLaw S L
  have rect {A : Set (Omega S.σ)} {B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∃ c : NNReal, κ A = c ∧ L (A ×ˢ B) = (c:ℝ≥0∞)*volume B := by
    obtain ⟨c,hc⟩ := vertical_haar S μ hμ A hA
    refine ⟨c,?_,?_⟩
    · change transverseLaw S L A = _
      rw [transverse_apply S L hA,← vertical_apply S L A measurableSet_Ico]
      change verticalLaw S (unfolded S μ) A _ = _
      rw [hc,Measure.smul_apply]
      simp [ENNReal.smul_def]
    · rw [← vertical_apply S L A hB]
      change verticalLaw S (unfolded S μ) A B = _
      rw [hc,Measure.smul_apply]; rfl
  obtain ⟨c,hc,_⟩ := rect (B := univ) MeasurableSet.univ MeasurableSet.univ
  letI : IsFiniteMeasure κ := ⟨by rw [hc]; exact ENNReal.coe_lt_top⟩
  refine ⟨this,Measure.prod_eq fun A B hA hB => ?_⟩
  obtain ⟨c,hc,hr⟩ := rect hA hB
  exact hr.trans (by rw [hc])

private theorem unfolded_return (μ : Measure (Hull S.σ S.h)) :
    Measure.map (changeMark S 1) (unfolded S μ) = unfolded S μ := by
  have addmark (n : ℤ) (z : Omega S.σ × ℝ) : changeMark S 1 (changeMark S n z) = changeMark S (n+1) z := by
    apply Prod.ext
    · apply Subtype.ext; funext i
      change z.1.1 (i+1+n) = z.1.1 (i+(n+1)); rw [show i+1+n=i+(n+1) by omega]
    · change z.2-start S.h z.1 n-start S.h (shift S.σ n z.1) 1 = _
      rw [start_shift,show (1:ℤ)+n = n+1 by omega,changeMark]; dsimp; ring
  ext U hU
  simp only [Measure.map_apply (mark_cont S 1).measurable hU,unfolded,Measure.sum_apply _ hU,
    Measure.sum_apply _ ((mark_cont S 1).measurable hU),Measure.map_apply (sheet_meas S _) hU,
    Measure.map_apply (sheet_meas S _) ((mark_cont S 1).measurable hU)]
  have he (n : ℤ) : sheet S n ⁻¹' (changeMark S 1 ⁻¹' U) = sheet S (n+1) ⁻¹' U := by
    ext P; exact iff_of_eq (congrArg (· ∈ U) (addmark n (sectionRep S P)))
  simp_rw [he]
  exact (Equiv.addRight (1:ℤ)).tsum_eq (fun n => μ (sheet S n ⁻¹' U))

private theorem recover_measure (μ : Measure (Hull S.σ S.h)) :
    Measure.map (suspend _ S.h) ((unfolded S μ).restrict (domain S)) = μ := by
  ext U hU
  rw [Measure.map_apply (suspend_cont S).measurable hU,Measure.restrict_apply ((suspend_cont S).measurable hU),
    unfolded_chart S μ (((suspend_cont S).measurable hU).inter (domain_meas S)) ((domain_inj S).mono inter_subset_right)]
  congr 1
  ext P
  exact ⟨fun ⟨_,⟨h,_⟩,he⟩ => he ▸ h,fun h => ⟨_,⟨show suspend _ S.h (sectionRep S P) ∈ U by rwa [section_right], section_mem S P⟩,section_right S P⟩⟩

private theorem transverse_invariant (κ : Measure (Omega S.σ)) (L : Measure (Omega S.σ × ℝ))
    (hL : κ.prod volume = L) (hr : Measure.map (changeMark S 1) L = L) :
    MeasurePreserving (shift S.σ 1) κ κ := by
  have cm : Measurable (shift S.σ 1) := by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (i+1)).comp continuous_subtype_val
  refine ⟨cm,?_⟩
  ext A hA
  rw [Measure.map_apply cm hA]
  let B := Ico (0:ℝ) 1
  have hAB : MeasurableSet (A ×ˢ B) := hA.prod measurableSet_Ico
  have hm := congrArg (fun μ' : Measure (Omega S.σ × ℝ) => μ' (A ×ˢ B)) hr
  simp only [Measure.map_apply (mark_cont S 1).measurable hAB,← hL,
    Measure.prod_prod] at hm
  rw [Measure.prod_apply ((mark_cont S 1).measurable hAB)] at hm
  have sectionEq (x : Omega S.σ) : volume (Prod.mk x ⁻¹' (changeMark S 1 ⁻¹' (A ×ˢ B))) =
      (shift S.σ 1 ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞)) x := by
    classical
    by_cases h : shift S.σ 1 x ∈ A
    · rw [indicator_of_mem (show x ∈ shift S.σ 1 ⁻¹' A from h)]
      have he : Prod.mk x ⁻¹' (changeMark S 1 ⁻¹' (A ×ˢ B)) = (fun s => s+(-start S.h x 1)) ⁻¹' B := by
        ext s; simp [changeMark,h,sub_eq_add_neg]
      rw [he,measure_preimage_add_right]; simp [B]
    · rw [indicator_of_notMem (show x ∉ shift S.σ 1 ⁻¹' A from h)]
      have he : Prod.mk x ⁻¹' (changeMark S 1 ⁻¹' (A ×ˢ B)) = ∅ := by ext s; simp [changeMark,h]
      simp [he]
  simp_rw [sectionEq] at hm
  simpa [B,lintegral_indicator (cm hA)] using hm

private theorem susp_unique (μ : Measure (Hull S.σ S.h)) (hμ : FlowProbability μ) :
    μ = suspMeasure S.ν S.h := by
  let L := unfolded S μ
  let κ := transverseLaw S L
  letI := hμ.1
  letI := susp_probability S
  obtain ⟨hfin,hprod⟩ := unfolded_product S μ hμ
  change IsFiniteMeasure κ at hfin
  change κ.prod volume = L at hprod
  letI := hfin
  have recover := recover_measure S μ
  change Measure.map _ (L.restrict (domain S)) = μ at recover
  rw [← hprod] at recover
  have hne : NeZero κ := ⟨by
    intro hz
    rw [hz] at recover
    simp only [Measure.zero_prod, Measure.restrict_zero,Measure.map_zero] at recover
    exact (NeZero.ne μ) recover.symm⟩
  letI := hne
  let η := (κ univ)⁻¹ • κ
  have hinv := transverse_invariant S κ L hprod (unfolded_return S μ)
  have heta : ShiftProbability S.σ η := ⟨inferInstance,⟨hinv.measurable,by
    rw [show η = (κ univ)⁻¹ • κ from rfl, Measure.map_smul,hinv.map_eq]⟩⟩
  letI : NeZero d := ⟨by have := S.two; omega⟩
  have same := (External.primitiveShift _ (primitivity _ _ S.hp).1 _ _ S.hl S.hp.2.2.1).2.unique heta S.hv
  have κeq : κ = κ univ • S.ν := by
    rw [← same,show η = (κ univ)⁻¹ • κ from rfl,smul_smul,
      ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top κ _),one_smul]
  let m := ENNReal.ofReal (meanRoof S.ν S.h)
  have mh : m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (mean_pos S)
  have eqμ : μ = (κ univ*m) • suspMeasure S.ν S.h := by
    rw [← recover]
    conv_lhs => rw [κeq]
    rw [Measure.prod_smul_left,Measure.restrict_smul,Measure.map_smul]
    change _ = (_*m) • (m⁻¹ • Measure.map _ _)
    rw [smul_smul,mul_assoc, ENNReal.mul_inv_cancel mh ENNReal.ofReal_ne_top,mul_one]
    rfl
  have mass := congrArg (fun ν : Measure (Hull S.σ S.h) => ν univ) eqμ
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at mass
  rwa [← mass,one_smul] at eqμ

end SuspensionMeasure

/-- §3 before Lemma 3.1 [le:parents]. Structural facts about the legal suspension.
In particular its specified normalized product measure is a genuine probability. -/
theorem hullData : CompactSpace (Hull S.σ S.h) ∧ TopologicalSpace.MetrizableSpace (Hull S.σ S.h) ∧
    (∀ P : Hull S.σ S.h, DenseRange fun t : ℝ => flow t P) ∧ FLC S.σ S.h ∧ AperiodicHull S.σ S.h ∧
    0 < meanRoof S.ν S.h ∧ FlowProbability (suspMeasure S.ν S.h) ∧
    ∀ μ, FlowProbability μ → μ = suspMeasure S.ν S.h := by
  exact ⟨hull_compact S, hull_metric S, hull_dense S, hull_flc S, hull_aperiodic S, mean_pos S,
    ⟨susp_probability S, fun t => ⟨(flow_cont S t).measurable, susp_invariant S t⟩⟩, susp_unique S⟩
private def childIndex (x : ℤ → Fin d) : ℤ → ℤ :=
  fun z => Int.inductionOn' (motive := fun _ => ℤ) z 0 0 (fun n _ a => a + (S.σ.word (x n)).length)
    (fun n _ a => a - (S.σ.word (x (n-1))).length)

private theorem child_succ (x : ℤ → Fin d) (n : ℤ) :
    childIndex S x (n+1) = childIndex S x n + (S.σ.word (x n)).length := by
  by_cases hn : 0 ≤ n
  · simp [childIndex,Int.inductionOn'_add_one,hn]
  · have hh : n+1 ≤ 0 := by omega
    have := Int.inductionOn'_sub_one (motive := fun _ => ℤ) hh (zero := 0)
      (b := (0:ℤ)) (succ := fun n _ a => a + ((S.σ.word (x n)).length:ℤ))
      (pred := fun n _ a => a - ((S.σ.word (x (n-1))).length:ℤ))
    simp only [add_sub_cancel_right] at this
    unfold childIndex
    omega

private theorem child_strict (x : ℤ → Fin d) : StrictMono (childIndex S x) :=
  strictMono_int_of_lt_succ fun n => by
    rw [child_succ]
    have := List.length_pos_iff.mpr (S.σ.nonempty (x n))
    omega

private theorem child_cover (x : ℤ → Fin d) (m : ℤ) :
    ∃ n : ℤ, childIndex S x n ≤ m ∧ m < childIndex S x (n+1) := by
  have mono : Monotone (fun k : ℤ => childIndex S x k - k) :=
    monotone_int_of_le_succ fun k => by have := child_strict S x (show k < k+1 by omega); omega
  have hz : childIndex S x 0 = 0 := by simp [childIndex,Int.inductionOn'_self]
  have hp := mono (le_max_right m 0)
  have hn := mono (min_le_right m 0)
  dsimp only at hn hp
  rw [hz] at hp hn
  obtain ⟨k,hk,hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => childIndex S x z ≤ m)
    ⟨max m 0, fun z h => (child_strict S x).le_iff_le.mp (by omega)⟩ ⟨min m 0,by omega⟩
  exact ⟨k,hk,lt_of_not_ge fun h => by have := hmax (k+1) h; omega⟩

private def childSeq (x : ℤ → Fin d) (m : ℤ) : Fin d :=
  let n := (child_cover S x m).choose
  (S.σ.word (x n))[(m-childIndex S x n).toNat]'(by
    obtain ⟨hl,hu⟩ := (child_cover S x m).choose_spec
    rw [child_succ] at hu
    dsimp [n]
    omega)

private theorem child_letter (x : ℤ → Fin d) (n : ℤ) (i : ℕ) (hi : i < (S.σ.word (x n)).length) :
    childSeq S x (childIndex S x n+i) = (S.σ.word (x n))[i] := by
  let m := childIndex S x n+i
  let a := (child_cover S x m).choose
  obtain ⟨hl,hu⟩ := (child_cover S x m).choose_spec
  change childIndex S x a ≤ m at hl
  change m < childIndex S x (a+1) at hu
  have ha : a = n := by
    apply le_antisymm
    · have h := (child_strict S x).lt_iff_lt.mp (show childIndex S x a < childIndex S x (n+1) by
        rw [child_succ]; dsimp [m] at hl; omega)
      omega
    · have h := (child_strict S x).lt_iff_lt.mp (show childIndex S x n < childIndex S x (a+1) by
        dsimp [m] at hu; omega)
      omega
  unfold childSeq
  dsimp only
  generalize_proofs hp
  change (S.σ.word (x a))[(m-childIndex S x a).toNat]'_ = _
  simp only [ha,m,add_sub_cancel_left,Int.toNat_natCast]

private theorem block_append (x : ℤ → Fin d) (m : ℤ) (a b : ℕ) :
    block x m (a+b) = block x m a ++ block x (m+a) b := by
  induction b with
  | zero => simp [block]
  | succ b ih =>
    have snoc (j : ℤ) (k : ℕ) : block x j (k+1) = block x j k ++ [x (j+k)] := by
      simp [block,List.range_succ]
    rw [← Nat.add_assoc,snoc,ih,snoc]
    simp [add_assoc]

private theorem child_block (x : ℤ → Fin d) (n : ℤ) (k : ℕ) :
    let w := substWord S.σ (block x n k)
    block (childSeq S x) (childIndex S x n) w.length = w ∧
      childIndex S x (n+k) = childIndex S x n + w.length := by
  induction k with
  | zero => simp [block,substWord]
  | succ k ih =>
    dsimp only at ih ⊢
    let j := n+(k:ℤ)
    have one : block (childSeq S x) (childIndex S x j) (S.σ.word (x j)).length = S.σ.word (x j) := by
      rw [block_ofFn]
      apply List.ext_getElem <;> simp [child_letter]
    have hs : block x n (k+1) = block x n k ++ [x j] := by simp [j,block,List.range_succ]
    simp only [hs,substWord,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append, Nat.cast_add] at *
    constructor
    · rw [block_append,ih.1,← ih.2]
      exact congrArg _ one
    · rw [show n+((k:ℤ)+(↑(1:ℕ):ℤ)) = (n+↑k)+1 by omega,child_succ,ih.2]
      simp [j,add_assoc]

private theorem children_legal (x : Omega S.σ) : childSeq S x ∈ Omega S.σ := by
  intro m k
  obtain ⟨a,hal,har⟩ := child_cover S x m
  obtain ⟨b,hbl,hbr⟩ := child_cover S x (m+k)
  have hab := (child_strict S x).lt_iff_lt.mp (show childIndex S x a < childIndex S x (b+1) by omega)
  let N := (b+1-a).toNat
  have hN : a+N = b+1 := by dsimp [N]; omega
  obtain ⟨hword,hlen⟩ := child_block S x a N
  rw [hN] at hlen
  obtain ⟨l,c,hlegal⟩ := x.2 a N
  refine ⟨l+1,c,?_⟩
  rw [Function.iterate_succ_apply']
  apply List.IsInfix.trans _ (hlegal.flatMap S.σ.word)
  change _ <:+: substWord S.σ (block x a N)
  rw [← hword]
  let off := (m-childIndex S x a).toNat
  let tail := (substWord S.σ (block x a N)).length-(off+k)
  have hoff : childIndex S x a + off = m := by dsimp [off]; omega
  have htot : (substWord S.σ (block x a N)).length = off+k+tail := by dsimp [tail]; omega
  nth_rw 1 [htot]
  rw [block_append,block_append,hoff]
  exact ⟨_,_,rfl⟩

private theorem child_index_cont (n : ℤ) : Continuous (fun x : ℤ → Fin d => childIndex S x n) := by
  induction n using Int.induction_on with
  | zero => exact continuous_const
  | succ n ih =>
    simp_rw [child_succ]
    exact ih.add ((continuous_of_discreteTopology (f := fun i => ((S.σ.word i).length:ℤ))).comp (continuous_apply _))
  | pred n ih =>
    have he (x : ℤ → Fin d) : childIndex S x (-(n:ℤ)-1) =
        childIndex S x (-(n:ℤ)) - (S.σ.word (x (-(n:ℤ)-1))).length := by
      have hh := child_succ S x (-(n:ℤ)-1)
      rw [sub_add_cancel] at hh
      omega
    simp_rw [he]
    exact ih.sub ((continuous_of_discreteTopology (f := fun i => ((S.σ.word i).length:ℤ))).comp (continuous_apply _))

private theorem child_cont : Continuous (fun x : ℤ → Fin d => childSeq S x) := by
  apply continuous_pi
  intro m
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨a,hl,hu⟩ := child_cover S x m
  rw [child_succ] at hu
  let i := (m-childIndex S x a).toNat
  have hi : i < (S.σ.word (x a)).length := by dsimp [i]; omega
  have hm : m = childIndex S x a + i := by dsimp [i]; omega
  apply continuousAt_const.congr
  filter_upwards [((isOpen_discrete {childIndex S x a}).preimage (child_index_cont S a)).mem_nhds (Set.mem_singleton _), ((isOpen_discrete {x a}).preimage (continuous_apply a)).mem_nhds (Set.mem_singleton _)] with y hy hya
  change childIndex S y a = childIndex S x a at hy
  change y a = x a at hya
  change childSeq S x m = childSeq S y m
  rw [hm,← hy,child_letter S y a i (by rwa [hya]),hy,child_letter S x a i hi]
  simp [hya]

private theorem start_prefix (x : ℤ → Fin d) (m : ℤ) (n : ℕ) :
    start S.h x (m+n) = start S.h x m + lengthH S.h (block x m n) := by
  induction n with
  | zero => simp [block,lengthH]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,start_succ,ih,block_append]
    simp [block,lengthH,add_assoc]

private theorem counts_length (w : List (Fin d)) :
    ∑ i, S.h i * (w.count i : ℝ) = lengthH S.h w := by
  induction w with
  | nil => simp [lengthH]
  | cons a w ih =>
    simp only [List.count_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib,ih]
    simp [lengthH,add_comm,mul_ite]

private theorem child_length (i : Fin d) : lengthH S.h (S.σ.word i) = S.ρ*S.h i := by
  rw [← counts_length]
  simpa [matrix,mul_comm] using S.hl.2 i

private theorem child_start (x : ℤ → Fin d) (n : ℤ) (i : ℕ) (hi : i ≤ (S.σ.word (x n)).length) :
    start S.h (childSeq S x) (childIndex S x n+i) =
      start S.h (childSeq S x) (childIndex S x n) + lengthH S.h ((S.σ.word (x n)).take i) := by
  rw [start_prefix]
  congr 2
  rw [block_ofFn]
  apply List.ext_getElem
  · simp [Nat.min_eq_left hi]
  · intro j h h'
    simp only [List.getElem_ofFn,List.getElem_take]
    apply child_letter

private theorem child_base (x : ℤ → Fin d) (n : ℤ) :
    start S.h (childSeq S x) (childIndex S x n) = S.ρ * start S.h x n := by
  have step' (n : ℤ) : start S.h (childSeq S x) (childIndex S x (n+1)) =
      start S.h (childSeq S x) (childIndex S x n) + S.ρ*S.h (x n) := by
    rw [child_succ, child_start S x n _ le_rfl, List.take_length,child_length]
  induction n using Int.induction_on with
  | zero => simp [childIndex,Int.inductionOn'_self,start,block,lengthH]
  | succ n ih => rw [step',ih,start_succ]; ring
  | pred n ih =>
    have h := step' (-(n:ℤ)-1)
    have h' := start_succ S x (-(n:ℤ)-1)
    rw [sub_add_cancel] at h h'
    rw [ih,h'] at h
    linarith

private theorem tagged_iff (w : List (Fin d)) (t : Fin d × ℝ) :
    t ∈ tagged S.h w ↔ ∃ (i : ℕ) (hi : i < w.length), t = (w[i],lengthH S.h (w.take i)) := by
  unfold tagged
  rw [List.mem_map]
  simp only [List.exists_mem_zipIdx',eq_comm]

private theorem inflate_layout (x : ℤ → Fin d) (s : ℝ) :
    inflate S.σ S.ρ S.h (layout S.h x s) = layout S.h (childSeq S x) (S.ρ*s) := by
  ext e
  constructor
  · rintro ⟨_,⟨n,rfl⟩,t,ht,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (tagged_iff S _ _).mp ht
    refine ⟨childIndex S x n+i,Prod.ext ?_ (child_letter S x n i hi).symm⟩
    dsimp
    rw [child_start S x n i hi.le, child_base]
    ring
  · rintro ⟨m,rfl⟩
    obtain ⟨n,hl,hr⟩ := child_cover S x m
    rw [child_succ] at hr
    let i := (m-childIndex S x n).toNat
    have hi : i < (S.σ.word (x n)).length := by dsimp [i]; omega
    have hm : m = childIndex S x n+i := by dsimp [i]; omega
    refine ⟨_,⟨n,rfl⟩,_,(tagged_iff S _ _).mpr ⟨i,hi,rfl⟩,Prod.ext ?_ ?_⟩
    · dsimp; rw [hm,child_start S x n i hi.le,child_base]; ring
    · rw [hm]; exact child_letter S x n i hi

private theorem hull_nonempty : Nonempty (Hull S.σ S.h) := by
  letI := S.hv.1
  haveI : Nonempty (Omega S.σ) := by
    by_contra! h
    have he : (univ : Set (Omega S.σ)) = ∅ := Set.eq_empty_of_isEmpty _
    have hh := MeasureTheory.measure_univ (μ := S.ν)
    rw [he,MeasureTheory.measure_empty] at hh
    exact zero_ne_one hh
  exact ⟨suspend _ _ (Classical.arbitrary _,0)⟩

private def inflateHull (P : Hull S.σ S.h) : Hull S.σ S.h :=
  ⟨inflate S.σ S.ρ S.h P.1, by
    obtain ⟨x,s,he⟩ := P.2
    exact ⟨⟨_,children_legal S x⟩,S.ρ*s,he ▸ inflate_layout S x s⟩⟩

private theorem inflate_rep (x : Omega S.σ) (s : ℝ) : inflateHull S (suspend _ S.h (x,s)) =
    suspend _ S.h (⟨_,children_legal S x⟩,S.ρ*s) := Subtype.ext (inflate_layout S x s)

/-- Lemma 3.1 [le:parents]. A continuous surjective lift of the explicit tile rule. -/
theorem parents : ∃ I : Hull S.σ S.h → Hull S.σ S.h,
    (∀ P, (I P).1 = inflate S.σ S.ρ S.h P.1) ∧ Continuous I ∧ Surjective I ∧
    ∀ P t, I (flow t P) = flow (S.ρ*t) (I P) := by
  have c : Continuous (inflateHull S) := by
    apply continuous_coinduced_dom.mpr
    have he : inflateHull S ∘ suspend S.σ S.h = fun z =>
        suspend _ S.h (⟨_,children_legal S z.1⟩,S.ρ*z.2) := funext fun ⟨x,s⟩ => inflate_rep S x s
    rw [he]
    exact (suspend_cont S).comp ((((child_cont S).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk (continuous_const.mul continuous_snd))
  have eqv (P : Hull S.σ S.h) (t : ℝ) : inflateHull S (flow t P) = flow (S.ρ*t) (inflateHull S P) := by
    obtain ⟨⟨x,s⟩,rfl⟩ := suspend_surj S P
    rw [flow_rep, inflate_rep,inflate_rep,flow_rep,mul_add]
  refine ⟨inflateHull S,fun _ => rfl,c,?_,eqv⟩
  letI := hull_compact S
  letI := hull_metric S
  obtain ⟨P⟩ := hull_nonempty S
  intro Q
  apply (isCompact_range c).isClosed.closure_subset
  apply closure_mono _ (hull_dense S (inflateHull S P) Q)
  rintro _ ⟨t,rfl⟩
  exact ⟨flow (t/S.ρ) P,by rw [eqv,show S.ρ*(t/S.ρ) = t by field_simp [(rho_pos S).ne']]⟩
/-- §3, Lemma 3.1 [le:parents]. The lift is unique because its underlying tile set is specified. -/
def infl := (parents S).choose
/-- §3 after Lemma 3.1 [le:parents]. The indexed inverse limit, with inherited product topology. -/
abbrev History := {P : ℕ → Hull S.σ S.h // ∀ j, infl S (P (j+1)) = P j}
/-- §3, Lemma 3.5 [le:phase]. Inflate and prepend the new ground tiling. -/
def forward (P : History S) : History S :=
  ⟨fun n => match n with | 0 => infl S (P.1 0) | j+1 => P.1 j,
    fun j => by cases j with | zero => rfl | succ j => exact P.2 j⟩
/-- §3, Lemma 3.5 [le:phase]. Delete the ground tiling. -/
def parentH (P : History S) : History S := ⟨fun j => P.1 (j+1), fun j => P.2 (j+1)⟩
/-- §3 after Lemma 3.1 [le:parents]. Compactness of the inverse limit and the two-sided inflation homeomorphism. -/
theorem historyData : CompactSpace (History S) ∧ Continuous (forward S) ∧ Continuous (parentH S) ∧
    LeftInverse (parentH S) (forward S) ∧ RightInverse (parentH S) (forward S) := by
  letI := hull_compact S
  letI := hull_metric S
  have c : Continuous (infl S) := (parents S).choose_spec.2.1
  refine ⟨?_,?_,?_,fun _ => rfl,?_⟩
  · apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    change IsClosed {P : ℕ → Hull S.σ S.h | ∀ j, infl S (P (j+1)) = P j}
    simp only [setOf_forall]
    exact isClosed_iInter fun j => isClosed_eq (c.comp (continuous_apply (j+1))) (continuous_apply j)
  · apply Continuous.subtype_mk
    apply continuous_pi
    rintro (_|j)
    · exact c.comp ((continuous_apply 0).comp continuous_subtype_val)
    · exact (continuous_apply j).comp continuous_subtype_val
  · apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (j+1)).comp continuous_subtype_val
  · intro P
    apply Subtype.ext
    funext j
    cases j with
    | zero => exact P.2 0
    | succ j => rfl
/-- §3, Lemma 3.6 [le:samephase](ii). Signed hierarchy inflation depth. -/
def atDepth : ℤ → History S → History S
  | .ofNat n => (forward S)^[n]
  | .negSucc n => (parentH S)^[n+1]
/-- §3, Lemma 3.4 [le:torus-phase]. Scale displacement at each parent level. -/
def moveH (t : ℝ) (P : History S) : History S :=
  ⟨fun j => flow (t/S.ρ^j) (P.1 j), fun j => by
    change infl S (flow _ _) = _
    have he : ∀ Q u, infl S (flow u Q) = flow (S.ρ*u) (infl S Q) :=
      (parents S).choose_spec.2.2.2
    rw [he, P.2 j]
    have hn : S.ρ ≠ 0 := ne_of_gt (lt_trans zero_lt_one S.hp.2.2.1)
    congr 1
    field_simp [hn]
    rw [pow_succ]
    ring⟩
/-- §3, Lemma 3.3 [le:vertex-change]. Starts of ground tiles. -/
def vertices (P : Tiles d) : Set ℝ := {s | ∃ i, (s,i) ∈ P}
/-- §3, Lemma 3.2 [le:transverse]. The half-open tile predicate. -/
def covers (h : Fin d → ℝ) (e : ℝ × Fin d) (x : ℝ) := e.1 ≤ x ∧ x < e.1+h e.2
/-- §3, Lemma 3.3 [le:vertex-change]. Counts of each label at starts in [a,b). -/
def intervalCounts (P : Tiles d) (a b : ℝ) (i : Fin d) : ℝ :=
  ({x | (x,i) ∈ P ∧ x ∈ Ico a b} : Set ℝ).ncard
/-- §3 before Lemma 3.2 [le:transverse]. Unique ancestor containing the scaled mark.
The range contains exactly its scaled start for a legal hierarchy. -/
def superStarts (P : History S) (v : ℝ) (j : ℕ) : Set ℝ :=
  {s | ∃ e ∈ (P.1 j).1, covers S.h e (v/S.ρ^j) ∧ s = S.ρ^j*e.1}
/-- §3, Lemma 3.2 [le:transverse]. Ground prefix counts, using the ancestor start at depth j. -/
def prefixCounts (P : History S) (v : ℝ) (j : ℕ) :=
  intervalCounts (P.1 0).1 (sSup (superStarts S P v j)) v
/-- §3, Lemma 3.2 [le:transverse]. Limit of projected counts. The lemma below asserts convergence explicitly. -/
def beta (P : History S) (v : ℝ) := limUnder atTop (fun j => proj S (prefixCounts S P v j))
/-- §3, Lemma 3.2 [le:transverse]. Geometric error and bound for all marked vertices. -/
def TransverseBound (θ C : ℝ) :=
  ∀ (P : History S) v, v ∈ vertices (P.1 0).1 →
    height S (beta S P v) = 0 ∧ Tendsto (fun j => proj S (prefixCounts S P v j)) atTop
      (𝓝 (beta S P v)) ∧ (∀ j, euclid (beta S P v - proj S (prefixCounts S P v j)) ≤ C*θ^j) ∧
      euclid (beta S P v) ≤ C
/-- §3 construction preceding Lemma 3.2 [le:transverse]. Coverage and local finiteness
obligations underlying supremum and cardinality in the prefix counts. -/
theorem markedData (P : History S) (v : ℝ) (j : ℕ) :
    (∃ s, superStarts S P v j = {s}) ∧ ∀ a b i,
      ({x | (x,i) ∈ (P.1 0).1 ∧ x ∈ Ico a b} : Set ℝ).Finite := by
  constructor
  · obtain ⟨x,r,he⟩ := (P.1 j).2
    obtain ⟨n,hl,hr⟩ := start_cover S x (v/S.ρ^j+r)
    refine ⟨S.ρ^j*(start S.h x n-r),?_⟩
    ext s
    constructor
    · rintro ⟨e,hm,hlr,rfl⟩
      rw [he] at hm
      obtain ⟨k,rfl⟩ := hm
      obtain ⟨h₁,h₂⟩ := hlr
      dsimp at h₁ h₂
      have ha := (start_mono S x).lt_iff_lt.mp (show start S.h x k < start S.h x (n+1) by linarith)
      have hb := (start_mono S x).lt_iff_lt.mp (show start S.h x n < start S.h x (k+1) by rw [start_succ]; linarith)
      rw [show k=n by omega]
      rfl
    · rintro rfl
      refine ⟨(start S.h x n-r,x.1 n),by rw [he]; exact ⟨n,rfl⟩,?_,rfl⟩
      rw [start_succ] at hr
      exact ⟨by dsimp; linarith,by dsimp; linarith⟩
  · intro a b i
    obtain ⟨x,r,he⟩ := (P.1 0).2
    obtain ⟨N,hN⟩ := start_escape S (|a|+|b|+|r|)
    apply ((Finset.finite_toSet (Finset.Icc (-(N:ℤ)) N)).image (fun n => start S.h x n-r)).subset
    rintro s ⟨hs,ha,hb⟩
    rw [he] at hs
    obtain ⟨n,hn⟩ := hs
    have h : s = start S.h x n-r := congrArg Prod.fst hn
    refine ⟨n,hN x.1 n (abs_le.mpr ⟨?_,?_⟩),h.symm⟩ <;>
      linarith [le_abs_self a,neg_abs_le a,le_abs_self b,neg_abs_le b,le_abs_self r,neg_abs_le r,
        abs_nonneg a,abs_nonneg b]
private abbrev rv (z : Lattice d) : Fin d → ℝ := fun i => (z i : ℝ)
private abbrev liftHeight (z : Lattice d) := height S (rv z)
private theorem height_inj : Injective (liftHeight S) := by
  intro p q he
  have h := Fintype.linearIndependent_iffₛ.mp (independent S).1
    (fun i => (p i : ℚ)) (fun i => (q i : ℚ))
    (by simpa [height,Rat.smul_def,mul_comm] using he)
  funext i
  have hi : (p i : ℚ) = q i := h i
  exact_mod_cast hi

private theorem h_add (v w : Fin d → ℝ) : height S (v+w) = height S v + height S w := by
  simp [height,mul_add,Finset.sum_add_distrib]
private theorem h_sub (v w : Fin d → ℝ) : height S (v-w) = height S v - height S w := by
  simp [height,mul_sub,Finset.sum_sub_distrib]
private theorem h_smul (t : ℝ) (v : Fin d → ℝ) : height S (t • v) = t*height S v := by
  simp [height,Finset.mul_sum,mul_left_comm]
private theorem h_unit : height S (unitFreq S) = 1 := by
  simp only [height,unitFreq,mul_div_assoc',← Finset.sum_div]
  exact div_self (mean_pos S).ne'
private theorem h_proj (v : Fin d → ℝ) : height S (proj S v) = 0 := by
  rw [proj,h_sub,h_smul,h_unit,mul_one,sub_self]
private theorem proj_sub (v w : Fin d → ℝ) : proj S (v-w) = proj S v - proj S w := by
  simp only [proj,h_sub,sub_smul]
  abel
private theorem l2_norm (v : Fin d → ℝ) : ‖WithLp.toLp 2 v‖ = euclid v := by
  simp [EuclideanSpace.norm_eq,euclid,Real.norm_eq_abs]
private theorem l2_dist (v w : Fin d → ℝ) :
    dist (WithLp.toLp 2 v) (WithLp.toLp 2 w) = euclid (v-w) := by
  rw [dist_eq_norm,← l2_norm]
  rfl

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

private theorem power_lift (j : ℕ) (z : Lattice d) :
    ∃ a : Lattice d, rv a = ((matR S)^j).mulVec (rv z) ∧
      height S (rv a) = S.ρ^j*height S (rv z) ∧
      proj S (rv a) = ((matR S)^j).mulVec (proj S (rv z)) := by
  induction j with
  | zero => exact ⟨z,by simp,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨a,ha,hh,hp⟩ := ih
    have e : rv (expand S.σ a) = (matR S).mulVec (rv a) := by
      funext i
      simp [rv,expand,Matrix.mulVec,dotProduct]
    refine ⟨expand S.σ a,?_,?_,?_⟩
    · rw [e,ha,pow_succ',← Matrix.mulVec_mulVec]
    · rw [e,mat_height,hh,pow_succ]; ring
    · rw [e,← mat_proj,hp,pow_succ',← Matrix.mulVec_mulVec]

private theorem interval_word (P : Hull S.σ S.h) {a b : ℝ}
    (ha : a ∈ vertices P.1) (hb : b ∈ vertices P.1) (hab : a ≤ b) :
    ∃ w, Legal S.σ w ∧ intervalCounts P.1 a b = rv (ab w) ∧ lengthH S.h w = b-a := by
  classical
  obtain ⟨x,s,he⟩ := P.2
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rw [he] at hi hj ⊢
  obtain ⟨m,hm⟩ := hi
  obtain ⟨n,hn⟩ := hj
  have h₁ : a = start S.h x m-s := congrArg Prod.fst hm
  have h₂ : b = start S.h x n-s := congrArg Prod.fst hn
  have hmn := (start_mono S x).le_iff_le.mp (show start S.h x m ≤ start S.h x n by linarith)
  let k := (n-m).toNat
  have hk : m+k = n := by dsimp [k]; omega
  let w := block x.1 m k
  have len : w.length = k := by simp [w,block]
  refine ⟨w,⟨x.1,x.2,m,by simp [len,w]⟩,?_,?_⟩
  · funext l
    let V := List.Vector.ofFn (fun t : Fin k => x.1 (m+t))
    let ids := Finset.univ.filter (fun t : Fin k => x.1 (m+t) = l)
    let loc := fun t : Fin k => start S.h x (m+t)-s
    have eqSet : {u | (u,l) ∈ layout S.h x s ∧ u ∈ Ico a b} = loc '' (ids : Set (Fin k)) := by
      ext u
      constructor
      · rintro ⟨⟨r,hr⟩,hl,hu⟩
        have hpos : u = start S.h x r-s := congrArg Prod.fst hr
        have lo := (start_mono S x).le_iff_le.mp (show start S.h x m ≤ start S.h x r by linarith)
        have hi := (start_mono S x).lt_iff_lt.mp (show start S.h x r < start S.h x n by linarith)
        let t : Fin k := ⟨(r-m).toNat,by dsimp [k]; omega⟩
        have ht : m+(t:ℕ) = r := by dsimp [t]; omega
        exact ⟨t,by simpa [ids,ht] using (congrArg Prod.snd hr).symm,by simp [loc,ht,hpos]⟩
      · rintro ⟨t,ht,rfl⟩
        have hlabel : x.1 (m+t) = l := (Finset.mem_filter.mp ht).2
        have lt' := (start_mono S x) (show m+(t:ℤ) < n by have := t.isLt; omega)
        have le' := (start_mono S x).monotone (show m ≤ m+(t:ℤ) by omega)
        exact ⟨⟨_,Prod.ext rfl hlabel.symm⟩,by dsimp [loc]; linarith,by dsimp [loc]; linarith⟩
    have inj : Injective loc := by
      intro i j h
      have hh := (start_mono S x).injective (sub_left_inj.mp h)
      exact Fin.ext (by omega)
    have hc := Fin.card_filter_univ_eq_vector_get_eq_count l V
    have hw : V.toList = w := by simp [V,w,block_ofFn]
    rw [hw] at hc
    change (({u | (u,l) ∈ layout S.h x s ∧ u ∈ Ico a b} : Set ℝ).ncard : ℝ) = (↑(w.count l):ℝ)
    rw [eqSet,ncard_image_of_injective _ inj,Set.ncard_coe_finset]
    exact_mod_cast (by simpa [V,ids] using hc : ids.card = w.count l)
  · have h := start_prefix S x m k
    rw [hk] at h
    dsimp [w]; linarith

private def integralVec (u : Fin d → ℝ) := ∃ z : Lattice d, u = rv z

private theorem integral_sub {u v : Fin d → ℝ} (hu : integralVec u) (hv : integralVec v) :
    integralVec (u-v) := by
  obtain ⟨z,rfl⟩ := hu
  obtain ⟨w,rfl⟩ := hv
  exact ⟨z-w,by funext i; simp [rv]⟩

private theorem vec_unique {u v : Fin d → ℝ} (hu : integralVec u) (hv : integralVec v)
    (he : height S u = height S v) : u = v := by
  obtain ⟨z,rfl⟩ := hu
  obtain ⟨w,rfl⟩ := hv
  rw [height_inj S he]

private theorem counts_int (T : Tiles d) (a b : ℝ) : integralVec (intervalCounts T a b) :=
  ⟨fun i => (({x | (x,i) ∈ T ∧ x ∈ Ico a b} : Set ℝ).ncard:ℤ),by funext i; simp [intervalCounts,rv]⟩

private theorem counts_height (P : Hull S.σ S.h) {a b : ℝ} (ha : a ∈ vertices P.1)
    (hb : b ∈ vertices P.1) (hab : a ≤ b) : height S (intervalCounts P.1 a b) = b-a := by
  obtain ⟨w,_,he,hw⟩ := interval_word S P ha hb hab
  rw [he,← hw,← counts_length]
  simp [height,ab,rv]

/-- Balance bounds the projected displacement between any two parent vertices. Height
injectivity identifies its inflated lattice vector, even across a persistent boundary. -/
private theorem scaled_discrepancy {θ : ℝ} (hc : Contracts S θ) :
    ∃ K : ℝ, ∀ (T : Hull S.σ S.h) (a b : ℝ), a ∈ vertices T.1 → b ∈ vertices T.1 →
      ∀ j (u : Fin d → ℝ), integralVec u → height S u = S.ρ^j*(b-a) →
        euclid (proj S u) ≤ K*θ^j := by
  obtain ⟨A,hA⟩ := hc.2.2
  obtain ⟨B,hB⟩ := balance S
  refine ⟨|A| * |B|,?_⟩
  have ordered (T : Hull S.σ S.h) {a b} (ha : a ∈ vertices T.1) (hb : b ∈ vertices T.1)
      (hab : a ≤ b) (j : ℕ) (u : Fin d → ℝ) (hu : integralVec u) (hh : height S u = S.ρ^j*(b-a)) :
      euclid (proj S u) ≤ |A| * |B| * θ^j := by
    obtain ⟨w,hw,_,hl⟩ := interval_word S T ha hb hab
    obtain ⟨z,_,hz,hp⟩ := power_lift S j (ab w)
    have hlen : height S (rv (ab w)) = lengthH S.h w := by
      rw [← counts_length]; simp [height,ab,rv]
    have he := vec_unique S hu (show integralVec (rv z) from ⟨z,rfl⟩) (by rw [hh,hz,hlen,hl])
    rw [he,hp]
    let p := proj S (rv (ab w))
    have pp : proj S p = p := by rw [proj, show height S p = 0 from h_proj S _,zero_smul,sub_zero]
    have est := hA j p
    rw [pp] at est
    have bound : euclid p ≤ |B| := by
      apply le_trans _ (le_abs_self B)
      simpa only [p,proj,hlen] using (hB w hw).1
    calc
      _ ≤ A*θ^j*euclid p := est
      _ ≤ |A| * θ^j*|B| := by
        apply mul_le_mul _ bound (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg hc.1.le _))
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hc.1.le _)
      _ = _ := by ring
  intro T a b ha hb j u hu hh
  rcases le_total a b with hab|hba
  · exact ordered T ha hb hab j u hu hh
  · have hn : integralVec (-u) := by obtain ⟨z,rfl⟩ := hu; exact ⟨-z,by funext i; simp [rv]⟩
    have he : height S (-u) = -height S u := by simp [height,Finset.sum_neg_distrib]
    have h := ordered T hb ha hba j (-u) hn (by rw [he,hh]; ring)
    have hp : proj S (-u) = -proj S u := by rw [proj,he,neg_smul,proj]; abel
    simpa [hp,euclid] using h

private abbrev ancestor (P : History S) (v : ℝ) (j : ℕ) :=
  sSup (superStarts S P v j) / S.ρ^j

private theorem ancestor_spec (P : History S) (v : ℝ) (j : ℕ) :
    ancestor S P v j ∈ vertices (P.1 j).1 ∧ S.ρ^j*ancestor S P v j ≤ v := by
  obtain ⟨a,ha⟩ := (markedData S P v j).1
  have h : a ∈ superStarts S P v j := ha ▸ mem_singleton _
  obtain ⟨⟨b,i⟩,hi,hl,rfl⟩ := h
  have hp := pow_pos (rho_pos S) j
  simp only [ancestor,ha,csSup_singleton, mul_div_cancel_left₀ _ hp.ne']
  exact ⟨⟨i,hi⟩, (le_div_iff₀ hp).mp hl.1 |> fun h => by linarith⟩

private theorem child_vertex {T : Hull S.σ S.h} {a : ℝ} (h : a ∈ vertices T.1) :
    S.ρ*a ∈ vertices (infl S T).1 := by
  obtain ⟨i,hi⟩ := h
  have hn := List.length_pos_iff.mpr (S.σ.nonempty i)
  refine ⟨(S.σ.word i)[0],?_⟩
  unfold infl
  rw [(parents S).choose_spec.1 T]
  refine ⟨(a,i),hi,_,(tagged_iff S _ _).mpr ⟨0,hn,rfl⟩,?_⟩
  simp [lengthH]

private theorem down_vertex (P : History S) (j : ℕ) {a : ℝ} (ha : a ∈ vertices (P.1 j).1) :
    S.ρ^j*a ∈ vertices (P.1 0).1 := by
  induction j generalizing a with
  | zero => simpa using ha
  | succ j ih =>
    have h := child_vertex S ha
    rw [P.2 j] at h
    simpa [pow_succ,mul_assoc] using ih h

private theorem prefix_height (P : History S) {v : ℝ} (hv : v ∈ vertices (P.1 0).1) (j : ℕ) :
    height S (prefixCounts S P v j) = v-S.ρ^j*ancestor S P v j := by
  have hh := ancestor_spec S P v j
  have he : S.ρ^j*ancestor S P v j = sSup (superStarts S P v j) := by
    dsimp [ancestor]; field_simp [(rho_pos S).ne']
  unfold prefixCounts
  rw [← he]
  apply counts_height S (P.1 0) _ hv hh.2
  exact down_vertex S P j hh.1

private theorem prefix_at_start (P : History S) (j : ℕ) {a : ℝ} (ha : a ∈ vertices (P.1 j).1) :
    prefixCounts S P (S.ρ^j*a) j = 0 := by
  obtain ⟨i,hi⟩ := ha
  have h : S.ρ^j*a ∈ superStarts S P (S.ρ^j*a) j := by
    refine ⟨(a,i),hi,?_,rfl⟩
    simp [covers,(rho_pos S).ne',S.hl.1]
  obtain ⟨b,hb⟩ := (markedData S P (S.ρ^j*a) j).1
  rw [hb,mem_singleton_iff] at h
  funext i
  simp [prefixCounts,hb,← h,intervalCounts]

/-- Lemma 3.2 [le:transverse]. Uniform in both the mark and the hierarchy. -/
theorem transverse (θ : ℝ) (hc : Contracts S θ) : ∃ C, TransverseBound S θ C := by
  obtain ⟨K,hK⟩ := scaled_discrepancy S hc
  refine ⟨K/(1-θ),fun P v hv => ?_⟩
  let f := fun j => WithLp.toLp 2 (proj S (prefixCounts S P v j))
  have step' (j : ℕ) : dist (f j) (f (j+1)) ≤ K*θ^j := by
    have ha := (ancestor_spec S P v j).1
    have hb := child_vertex S (ancestor_spec S P v (j+1)).1
    rw [P.2 j] at hb
    dsimp only [f]
    rw [l2_dist,← proj_sub]
    apply hK (P.1 j) _ _ ha hb j _ (integral_sub (counts_int ..) (counts_int ..))
    change height S (prefixCounts S P v j - prefixCounts S P v (j+1)) = _
    rw [h_sub,prefix_height S P hv,prefix_height S P hv,pow_succ]
    ring
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ K hc.2.1 step')
  have conv : Tendsto (fun j => proj S (prefixCounts S P v j)) atTop (𝓝 (WithLp.ofLp z)) :=
    ((PiLp.continuous_ofLp 2 _).tendsto z).comp hz
  have he : beta S P v = WithLp.ofLp z := conv.limUnder_eq
  have hzero : prefixCounts S P v 0 = 0 := by simpa using prefix_at_start S P 0 hv
  have est (j) := dist_le_of_le_geometric_of_tendsto θ K hc.2.1 step' hz j
  rw [he]
  refine ⟨?_,conv,?_,?_⟩
  · have c : Continuous (height S) := continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))
    apply tendsto_nhds_unique ((c.tendsto _).comp conv)
    simpa only [Function.comp_def,h_proj] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  · intro j
    have h := est j
    change dist (WithLp.toLp 2 _) (WithLp.toLp 2 (WithLp.ofLp z)) ≤ _ at h
    rw [dist_comm,l2_dist] at h
    linarith only [h,show K*θ^j/(1-θ) = K/(1-θ)*θ^j by ring]
  · have h := est 0
    simpa [f,hzero,proj,height,← l2_norm] using h
/-- Lemma 3.3 [le:vertex-change]. Independence of a chosen supertile boundary. -/
theorem vertexChange (P : History S) (v w : ℝ) (hv : v ∈ vertices (P.1 0).1)
    (hw : w ∈ vertices (P.1 0).1) (hlt : v < w) :
    beta S P w - beta S P v = proj S (intervalCounts (P.1 0).1 v w) := by
  obtain ⟨θ,hθ⟩ := contraction S
  obtain ⟨C,hC⟩ := transverse S θ hθ
  obtain ⟨K,hK⟩ := scaled_discrepancy S hθ
  let q := intervalCounts (P.1 0).1 v w
  let D := fun j => (prefixCounts S P w j - prefixCounts S P v j) - q
  have est (j) : euclid (proj S (D j)) ≤ K*θ^j := by
    apply hK (P.1 j) _ _ (ancestor_spec S P w j).1 (ancestor_spec S P v j).1 j _
      (integral_sub (integral_sub (counts_int ..) (counts_int ..)) (counts_int ..))
    change height S (D j) = _
    simp only [D,q,h_sub,prefix_height S P hv,prefix_height S P hw,counts_height S _ hv hw hlt.le]
    ring
  have h := ((hC P w hw).2.1.sub (hC P v hv).2.1).sub (tendsto_const_nhds (x := proj S q))
  have hc : Continuous (euclid (d := d)) := by
    unfold euclid; fun_prop
  have ht := (hc.tendsto _).comp h
  have lim := (tendsto_const_nhds (x := K)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2.1)
  have hz := le_of_tendsto_of_tendsto' ht lim (fun j => by simpa only [Function.comp_def,D,proj_sub] using est j)
  simp only [mul_zero] at hz
  rw [← l2_norm] at hz
  have e := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  exact sub_eq_zero.mp (congrArg WithLp.ofLp e)
/-- §3 before Lemma 3.4 [le:torus-phase]. Torus as coordinate circles. -/
abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
/-- §3, Lemma 3.4 [le:torus-phase]. Reduction modulo the integer lattice. -/
def modZ (v : Fin d → ℝ) : Torus d := fun i => v i
/-- §3, Lemma 3.4 [le:torus-phase]. Phase computed with an explicit vertex. -/
def phaseAt (P : History S) (v : ℝ) := modZ (beta S P v + v • unitFreq S)
/-- §3, Lemma 3.4 [le:torus-phase]. The zeroth vertex of a representing layout is at minus its offset. -/
def phase0 (P : History S) := phaseAt S P (-((P.1 0).2.choose_spec.choose))
/-- §3, Lemma 3.5 [le:phase]. The integer transpose acts on the torus. -/
def torusM (y : Torus d) : Torus d := fun i => ∑ j, matrix S.σ j i • y j
private theorem mod_int {u : Fin d → ℝ} (hu : integralVec u) : modZ u = 0 := by
  obtain ⟨z,rfl⟩ := hu
  funext i
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨z i,by simp [rv]⟩

private theorem phase_vertex (P : History S) {v w : ℝ} (hv : v ∈ vertices (P.1 0).1)
    (hw : w ∈ vertices (P.1 0).1) : phaseAt S P v = phaseAt S P w := by
  have ordered {a b : ℝ} (ha : a ∈ vertices (P.1 0).1) (hb : b ∈ vertices (P.1 0).1) (hlt : a < b) :
      phaseAt S P b = phaseAt S P a := by
    let q := intervalCounts (P.1 0).1 a b
    have e : (beta S P b+b • unitFreq S) - (beta S P a+a • unitFreq S) = q := by
      rw [add_sub_add_comm,vertexChange S P a b ha hb hlt,← sub_smul,proj,counts_height S _ ha hb hlt.le]
      abel
    apply sub_eq_zero.mp
    change modZ ((beta S P b+b • unitFreq S) - (beta S P a+a • unitFreq S)) = 0
    rw [e]
    exact mod_int (counts_int ..)
  rcases lt_trichotomy v w with h|rfl|h
  · exact (ordered hv hw h).symm
  · rfl
  · exact ordered hw hv h

private theorem mark_phase (P : History S) {v : ℝ} (hv : v ∈ vertices (P.1 0).1) :
    phaseAt S P v = phase0 S P := by
  apply phase_vertex S P hv
  let x := (P.1 0).2.choose
  let s := (P.1 0).2.choose_spec.choose
  have h : (P.1 0).1 = layout S.h x s := (P.1 0).2.choose_spec.choose_spec
  refine ⟨x.1 0,?_⟩
  change (-s,x.1 0) ∈ (P.1 0).1
  rw [h]
  exact ⟨0,Prod.ext (by change -s = 0-s; ring) rfl⟩

private theorem coord_le (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ euclid v := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private def line (t : ℝ) := modZ (t • unitFreq S)
private theorem line_cont : Continuous (line S) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.mul (continuous_const (y := unitFreq S i)))

/-- At the inflated start itself the half-open ancestor prefix is empty. The resulting
approximation is uniform over all depth-j starts, with no choice of a fixed mark. -/
private theorem mark_approx {θ C : ℝ} (hc : TransverseBound S θ C)
    (P : History S) (j : ℕ) {a : ℝ} (ha : a ∈ vertices (P.1 j).1) :
    dist (phase0 S P) (line S (S.ρ^j*a)) ≤ C*θ^j := by
  let v := S.ρ^j*a
  have hv := down_vertex S P j ha
  have h := (hc P v hv).2.2.1 j
  rw [prefix_at_start S P j ha] at h
  simp [proj,height] at h
  rw [← mark_phase S P hv]
  apply (dist_pi_le_iff (le_trans (Real.sqrt_nonneg _) h)).mpr
  intro i
  change dist (((beta S P v i + v*unitFreq S i : ℝ)) : UnitAddCircle) ((v*unitFreq S i : ℝ) : UnitAddCircle) ≤ _
  rw [AddCircle.coe_add,dist_add_self_left]
  exact (QuotientAddGroup.norm_mk_le_norm.trans (coord_le (beta S P v) i)).trans h

private theorem vertex_some (T : Hull S.σ S.h) : (vertices T.1).Nonempty := by
  obtain ⟨x,s,h⟩ := T.2
  rw [h]
  exact ⟨_,x.1 0,0,rfl⟩

private theorem open_hit (U : Set ℝ) (hU : IsOpen U) (l : Fin d) :
    IsOpen {T : Hull S.σ S.h | ∃ a ∈ U, (a,l) ∈ T.1} := by
  change IsOpen (suspend S.σ S.h ⁻¹' _)
  let pos := fun n (z : Omega S.σ × ℝ) => start S.h z.1 n-z.2
  have eqU : suspend S.σ S.h ⁻¹' {T | ∃ a ∈ U, (a,l) ∈ T.1} =
      ⋃ n : ℤ, (pos n ⁻¹' U) ∩ {z | z.1.1 n = l} := by
    ext z
    constructor
    · rintro ⟨a,ha,n,hn⟩
      exact mem_iUnion.mpr ⟨n,(show pos n z ∈ U by rw [← show a = pos n z from congrArg Prod.fst hn]; exact ha),(congrArg Prod.snd hn).symm⟩
    · intro hz
      obtain ⟨n,ha,hl⟩ := mem_iUnion.mp hz
      exact ⟨_,ha,n,Prod.ext rfl hl.symm⟩
  rw [eqU]
  apply isOpen_iUnion
  intro n
  exact (hU.preimage (((start_cont S n).comp (continuous_subtype_val.comp continuous_fst)).sub continuous_snd)).inter
    (show IsOpen ((fun z : Omega S.σ × ℝ => z.1.1 n) ⁻¹' {l}) from (isOpen_discrete {l}).preimage ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)))

private theorem torusM_cont : Continuous (torusM S) :=
  continuous_pi fun i => continuous_finset_sum _ fun j _ => (continuous_apply j).const_smul (matrix S.σ j i)

private theorem mat_line (a : ℝ) : torusM S (line S a) = line S (S.ρ*a) := by
  have he := Matrix.mulVec_smul (matR S) a (unitFreq S)
  rw [mat_freq,smul_smul,mul_comm] at he
  funext i
  change ∑ j, matrix S.σ j i • (((a*unitFreq S j:ℝ)):UnitAddCircle) = _
  simp_rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  change ∑ j, (QuotientAddGroup.mk' _ : ℝ →+ UnitAddCircle) _ = _
  rw [← map_sum]
  exact congrArg (fun r : ℝ => (r : UnitAddCircle)) (congrFun he i)

private theorem torus_cont {θ C : ℝ} (hc : TransverseBound S θ C) (hθ : Contracts S θ) :
    Continuous (phase0 S) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2.1)
  simp only [mul_zero] at ht
  obtain ⟨j,hj⟩ := ((tendsto_order.mp ht).2 (ε/3) (by linarith)).exists
  obtain ⟨a,l,ha⟩ := vertex_some S (P.1 j)
  let U := (fun b => line S (S.ρ^j*b)) ⁻¹' Metric.ball (line S (S.ρ^j*a)) (ε/3)
  have hopen : IsOpen U := Metric.isOpen_ball.preimage ((line_cont S).comp (continuous_const.mul continuous_id))
  have mem : P.1 j ∈ {T : Hull S.σ S.h | ∃ b ∈ U, (b,l) ∈ T.1} :=
    ⟨a,Metric.mem_ball_self (by linarith),ha⟩
  have near := (open_hit S U hopen l).mem_nhds mem
  filter_upwards [((continuous_apply j).comp continuous_subtype_val).continuousAt near] with Q hQ
  obtain ⟨b,hb,hb'⟩ := hQ
  have h₁ := mark_approx S hc Q j (show b ∈ vertices _ from ⟨l,hb'⟩)
  have h₂ := mark_approx S hc P j (show a ∈ vertices _ from ⟨l,ha⟩)
  change dist (line S (S.ρ^j*b)) (line S (S.ρ^j*a)) < ε/3 at hb
  calc
    _ ≤ _ := dist_triangle4 _ (line S (S.ρ^j*b)) (line S (S.ρ^j*a)) _
    _ < ε := by rw [dist_comm _ (phase0 S P)]; linarith

private theorem anchors_limit {θ C : ℝ} (hc : TransverseBound S θ C) (hθ : Contracts S θ)
    (P : History S) (J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) (a : ℕ → ℝ)
    (ha : ∀ j, a j ∈ vertices (P.1 (J j)).1) :
    Tendsto (fun j => line S (S.ρ^(J j)*a j)) atTop (𝓝 (phase0 S P)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => (dist_comm _ _).le.trans (mark_approx S hc P _ (ha j))) ?_
  simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2.1).comp hJ)

/-- Lemma 3.4 [le:torus-phase], including the preceding well-definedness assertion. -/
theorem torusPhase : (∀ (P : History S) v, v ∈ vertices (P.1 0).1 → phaseAt S P v = phase0 S P)
    ∧ Continuous (phase0 S) ∧ (∀ P t, phase0 S (moveH S t P) = phase0 S P - modZ (t • unitFreq S))
    ∧ ∀ P, phase0 S (forward S P) = torusM S (phase0 S P) := by
  obtain ⟨θ,hθ⟩ := contraction S
  obtain ⟨C,hC⟩ := transverse S θ hθ
  refine ⟨fun P _ => mark_phase S P,torus_cont S hC hθ,?_,?_⟩
  · intro P t
    choose a ha using fun j => vertex_some S (P.1 j)
    let b := fun j => a j-t/S.ρ^j
    have hb (j) : b j ∈ vertices ((moveH S t P).1 j).1 := by
      obtain ⟨i,hi⟩ := ha j
      refine ⟨i,?_⟩
      change ((a j-t/S.ρ^j)+t/S.ρ^j,i) ∈ (P.1 j).1
      rwa [sub_add_cancel]
    have h₁ := anchors_limit S hC hθ (moveH S t P) id tendsto_id b hb
    have h₂ := (anchors_limit S hC hθ P id tendsto_id a ha).sub (tendsto_const_nhds (x := line S t))
    apply tendsto_nhds_unique h₁
    convert h₂ using 1
    funext j i
    apply congrArg (fun r : ℝ => (r : UnitAddCircle))
    change S.ρ^j*(a j-t/S.ρ^j)*_ = S.ρ^j*a j*_-t*_
    field_simp [(rho_pos S).ne']
  · intro P
    choose a ha using fun j => vertex_some S (P.1 j)
    have h₁ := anchors_limit S hC hθ (forward S P) (·+1) (tendsto_add_atTop_nat 1) a ha
    have h₂ := ((torusM_cont S).tendsto _).comp (anchors_limit S hC hθ P id tendsto_id a ha)
    apply tendsto_nhds_unique h₁
    simpa only [Function.comp_def,id_eq,mat_line,pow_succ',mul_assoc] using h₂
/-- §3, Lemma 3.5 [le:phase]. Closed inverse-limit subset of the product. -/
def solenoid : AddSubgroup (ℕ → Torus d) where
  carrier := {y | ∀ j, torusM S (y (j+1)) = y j}
  zero_mem' := by intro j; ext i; simp [torusM]
  add_mem' := by
    intro x y hx hy j
    change torusM S (x (j+1) + y (j+1)) = x j + y j
    rw [← hx j, ← hy j]
    ext i
    simp [torusM, Finset.sum_add_distrib]
  neg_mem' := by
    intro x hx j
    change torusM S (-x (j+1)) = -x j
    rw [← hx j]
    ext i
    simp [torusM, Finset.sum_neg_distrib]
/-- §3, Lemma 3.5 [le:phase]. Product-valued map; its exact range is asserted below. -/
def phase (P : History S) (j : ℕ) := phase0 S ((parentH S)^[j] P)
/-- §3, Lemma 3.5 [le:phase]. The translating one-parameter subgroup. -/
def flowline (t : ℝ) (j : ℕ) := modZ ((t/S.ρ^j) • unitFreq S)
/-- §3, Lemma 3.5 [le:phase]. Solenoid inflation. -/
def advance (y : ℕ → Torus d) : ℕ → Torus d
  | 0 => torusM S (y 0)
  | j+1 => y j
private theorem sol_closed : IsClosed (solenoid S : Set (ℕ → Torus d)) := by
  change IsClosed {y : ℕ → Torus d | ∀ j, torusM S (y (j+1)) = y j}
  simp only [setOf_forall]
  exact isClosed_iInter fun j => isClosed_eq ((torusM_cont S).comp (continuous_apply (j+1))) (continuous_apply j)

private def solAdvance : (solenoid S) ≃+ (solenoid S) where
  toFun y := ⟨advance S y.1,fun j => by cases j with | zero => rfl | succ j => exact y.2 j⟩
  invFun y := ⟨fun j => y.1 (j+1),fun j => y.2 (j+1)⟩
  left_inv _ := rfl
  right_inv y := by apply Subtype.ext; funext j; cases j with | zero => exact y.2 0 | succ j => rfl
  map_add' x y := by
    apply Subtype.ext
    funext j
    cases j with
    | zero => funext i; simp [advance,torusM,Finset.sum_add_distrib]
    | succ j => rfl

/-- §3 immediately before Lemma 3.5 [le:phase]. Solenoid group and flowline structure. -/
theorem solenoidData : CompactSpace (solenoid S) ∧ TopologicalSpace.MetrizableSpace (solenoid S) ∧
    Continuous (flowline S) ∧ (∀ t, flowline S t ∈ solenoid S) ∧
    (∀ t u, flowline S (t+u) = flowline S t + flowline S u) ∧
    ∃ A : (solenoid S) ≃+ (solenoid S), Continuous A ∧ Continuous A.symm ∧
      ∀ y, (A y).1 = advance S y.1 := by
  refine ⟨isCompact_iff_compactSpace.mp (sol_closed S).isCompact,Topology.IsEmbedding.subtypeVal.metrizableSpace,?_,?_,?_,solAdvance S,?_,?_,fun _ => rfl⟩
  · exact continuous_pi fun j => (line_cont S).comp (continuous_id.div_const _)
  · intro t j
    change torusM S (line S _) = line S _
    rw [mat_line]
    congr 1
    rw [pow_succ]; field_simp [(rho_pos S).ne']
  · intro t u
    funext j i
    apply congrArg (fun r : ℝ => (r : UnitAddCircle))
    change (t+u)/_*_ = t/_*_+u/_*_
    ring
  · apply Continuous.subtype_mk
    apply continuous_pi
    rintro (_|j)
    · exact (torusM_cont S).comp ((continuous_apply 0).comp continuous_subtype_val)
    · exact (continuous_apply j).comp continuous_subtype_val
  · apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (j+1)).comp continuous_subtype_val
private theorem history_some : Nonempty (History S) := by
  obtain ⟨p⟩ := hull_nonempty S
  let f := surjInv ((parents S).choose_spec.2.2.1)
  exact ⟨⟨fun j => f^[j] p,fun j => by dsimp only; rw [iterate_succ_apply']; exact rightInverse_surjInv _ _⟩⟩

private theorem parent_move (P : History S) (t : ℝ) :
    parentH S (moveH S t P) = moveH S (t/S.ρ) (parentH S P) := by
  apply Subtype.ext
  funext j
  change flow (t/S.ρ^(j+1)) _ = flow (t/S.ρ/S.ρ^j) _
  rw [div_div,pow_succ']; rfl

private theorem phase_moves (P : History S) (t : ℝ) (j : ℕ) :
    phase S (moveH S t P) j = phase S P j-flowline S t j := by
  induction j generalizing P t with
  | zero => simpa [phase,flowline] using (torusPhase S).2.2.1 P t
  | succ j ih =>
    change phase S (parentH S (moveH S t P)) j = phase S (parentH S P) j - _
    rw [parent_move,ih]
    simp [flowline,div_div,pow_succ']

private theorem phase_forwards (P : History S) : phase S (forward S P) = advance S (phase S P) := by
  funext j
  cases j with
  | zero => exact (torusPhase S).2.2.2 P
  | succ j => rfl

private theorem phase_mem (P : History S) : phase S P ∈ solenoid S := by
  intro j
  let Q := (parentH S)^[j] P
  have he := (torusPhase S).2.2.2 (parentH S Q)
  rw [(historyData S).2.2.2.2 Q] at he
  simpa only [phase,iterate_succ_apply'] using he.symm

private theorem lower_coord {x : ℕ → Torus d} (hx : x ∈ solenoid S) (j k : ℕ) :
    (torusM S)^[k] (x (j+k)) = x j := by
  induction k with
  | zero => simp
  | succ k ih => rw [show j+(k+1)=(j+k)+1 by omega,iterate_succ_apply,hx,ih]

private theorem orbit_dense {y : ℕ → Torus d} (hy : y ∈ solenoid S) :
    closure (range fun t => y-flowline S t) = solenoid S := by
  letI : NeZero d := ⟨by have := S.two; omega⟩
  have mem (t : ℝ) : y-flowline S t ∈ solenoid S := (solenoid S).sub_mem hy ((solenoidData S).2.2.2.1 t)
  refine Subset.antisymm (closure_minimal (range_subset_iff.mpr mem) (sol_closed S)) ?_
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU hxu
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x hxu
  let J := I.sup id
  let W := ⋂ j ∈ I, ((torusM S)^[J-j]) ⁻¹' V j
  have wopen : IsOpen W := I.finite_toSet.isOpen_biInter fun j hj =>
    (hV j hj).1.preimage ((torusM_cont S).iterate _)
  have coord {z : ℕ → Torus d} (hz : z ∈ solenoid S) {j : ℕ} (hj : j ∈ I) :
      (torusM S)^[J-j] (z J) = z j := by
    have le' : j ≤ J := Finset.le_sup (f := id) hj
    simpa [Nat.add_sub_of_le le'] using lower_coord S hz j (J-j)
  have inW : x J ∈ W := mem_iInter₂.mpr fun j hj => by change _ ∈ V j; simpa only [coord hx hj] using (show x j ∈ V j from (hV j hj).2)
  let T := fun z : Torus d => y J-z
  have cT : Continuous T := continuous_const.sub continuous_id
  have hm : y J-x J ∈ T ⁻¹' W := by simpa [T] using inW
  have hd := External.kronecker (freq S.ν) (independent S).2.1
  obtain ⟨t,ht⟩ := hd.exists_mem_open (wopen.preimage cT) ⟨_,hm⟩
  let u := t*meanRoof S.ν S.h*S.ρ^J
  have last : (y-flowline S u) J ∈ W := by
    have el : flowline S u J = fun i => ((t*freq S.ν i : ℝ) : UnitAddCircle) := by
      funext i
      apply congrArg (fun r : ℝ => (r:UnitAddCircle))
      change u/S.ρ^J*(freq S.ν i/meanRoof S.ν S.h) = _
      dsimp [u]; field_simp [(rho_pos S).ne',(mean_pos S).ne']
    change y J-flowline S u J ∈ W
    rw [el]
    exact ht
  refine ⟨_,hsub (fun j hj => ?_),⟨u,rfl⟩⟩
  change (y-flowline S u) j ∈ V j
  rw [← coord (mem u) hj]
  exact mem_iInter₂.mp last j hj

/-- Lemma 3.5 [le:phase]. Continuity, exact range, equivariance and minimality. -/
theorem phaseMap : Continuous (phase S) ∧ range (phase S) = solenoid S ∧
    (∀ P t, phase S (moveH S t P) = phase S P - flowline S t) ∧
    (∀ P, phase S (forward S P) = advance S (phase S P)) ∧
    ∀ y ∈ solenoid S, closure (range fun t => y - flowline S t) = solenoid S := by
  have c : Continuous (phase S) := continuous_pi fun j =>
    (torusPhase S).2.1.comp ((historyData S).2.2.1.iterate j)
  refine ⟨c,Subset.antisymm (range_subset_iff.mpr (phase_mem S)) ?_,fun P t => funext (phase_moves S P t),
    phase_forwards S,fun _ => orbit_dense S⟩
  letI := (historyData S).1
  obtain ⟨P⟩ := history_some S
  rw [← orbit_dense S (phase_mem S P)]
  apply closure_minimal _ (isCompact_range c).isClosed
  rintro _ ⟨t,rfl⟩
  exact ⟨moveH S t P,funext (phase_moves S P t)⟩
private theorem offset_spec {θ C : ℝ} (hc : TransverseBound S θ C)
    (P Q : History S) (he : phase0 S P = phase0 S Q) {v w : ℝ}
    (hv : v ∈ vertices (P.1 0).1) (hw : w ∈ vertices (Q.1 0).1) :
    ∃ z : Lattice d, height S (rv z) = v-w ∧ euclid (rv z-(v-w) • unitFreq S) ≤ 2*C := by
  let u := beta S P v - beta S Q w + (v-w) • unitFreq S
  have hm := (mark_phase S P hv).trans (he.trans (mark_phase S Q hw).symm)
  have heq : u = (beta S P v+v • unitFreq S) - (beta S Q w+w • unitFreq S) := by
    dsimp [u]; rw [sub_smul]; abel
  have hz : modZ u = 0 := by rw [heq]; exact sub_eq_zero.mpr hm
  have hint (i) : ∃ n : ℤ, (n:ℝ) = u i := by
    have hh := (AddCircle.coe_eq_zero_iff 1).mp (congrFun hz i)
    simpa [zsmul_eq_mul] using hh
  choose z h using hint
  have hu : rv z = u := funext h
  refine ⟨z,?_,?_⟩
  · rw [hu,h_add,h_sub,h_smul,(hc P v hv).1,(hc Q w hw).1,h_unit]; ring
  · rw [hu,add_sub_cancel_right,← l2_norm]
    have hn := norm_sub_le (WithLp.toLp 2 (beta S P v)) (WithLp.toLp 2 (beta S Q w))
    rw [l2_norm,l2_norm] at hn
    exact hn.trans (by linarith [(hc P v hv).2.2.2,(hc Q w hw).2.2.2])

private theorem offsets_finite {θ C : ℝ} (hc : TransverseBound S θ C) (R : ℝ) :
    ∃ F : Finset ℝ, ∀ P Q, phase0 S P = phase0 S Q →
      ∀ v ∈ vertices (P.1 0).1, ∀ w ∈ vertices (Q.1 0).1, |v-w| ≤ R → v-w ∈ F := by
  classical
  let N := fun i => ⌈2*C + R*|unitFreq S i|⌉
  refine ⟨(Finset.Icc (-N) N).image (liftHeight S),?_⟩
  intro P Q he v hv w hw hr
  obtain ⟨z,hz,hbound⟩ := offset_spec S hc P Q he hv hw
  refine Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr ⟨?_,?_⟩,hz⟩ <;> intro i
  all_goals
    have hd := (coord_le (rv z-(v-w) • unitFreq S) i).trans hbound
    change |(z i:ℝ)-(v-w)*unitFreq S i| ≤ 2*C at hd
    have hm := mul_le_mul_of_nonneg_right hr (abs_nonneg (unitFreq S i))
    rw [← abs_mul] at hm
    have hceil := Int.le_ceil (2*C + R*|unitFreq S i|)
    change _ ≤ (N i : ℝ) at hceil
  · change -(N i) ≤ z i
    exact_mod_cast (show -(N i:ℝ) ≤ (z i:ℝ) by linarith [(abs_le.mp hd).1,(abs_le.mp hm).1])
  · exact_mod_cast (show (z i:ℝ) ≤ (N i:ℝ) by linarith [(abs_le.mp hd).2,(abs_le.mp hm).2])

private theorem tile_recovery (P : ℕ → History S) (p : History S) (hp : Tendsto P atTop (𝓝 p))
    {a : ℝ} {l : Fin d} (he : (a,l) ∈ (p.1 0).1) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) ∧ ∀ᶠ n in atTop, (s n,l) ∈ ((P n).1 0).1 := by
  classical
  let A := fun n => {x | (x,l) ∈ ((P n).1 0).1 ∧ x ∈ Ico (a-1) (a+1)}
  have fin n : (A n).Finite := (markedData S (P n) a 0).2 _ _ _
  let pick := fun n (h : (A n).Nonempty) => (Set.exists_min_image _ (fun x => dist x a) (fin n) h).choose
  let s := fun n => if h : (A n).Nonempty then pick n h else a
  have near (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ b ∈ A n, dist b a < ε := by
    let δ := min 1 ε
    have hd : 0 < δ := lt_min zero_lt_one hε
    have h := (open_hit S (Metric.ball a δ) Metric.isOpen_ball l).mem_nhds
      (show p.1 0 ∈ {T : Hull S.σ S.h | ∃ b ∈ Metric.ball a δ, (b,l) ∈ T.1} from ⟨a,Metric.mem_ball_self hd,he⟩)
    filter_upwards [(((continuous_apply 0).comp continuous_subtype_val).tendsto p |>.comp hp) h] with n hn
    obtain ⟨b,hb,hb'⟩ := hn
    change dist b a < δ at hb
    have h₁ := hb.trans_le (min_le_left 1 ε)
    have h₂ := abs_lt.mp (show |b-a| < 1 from h₁)
    exact ⟨b,⟨hb',by linarith [h₂.1],by linarith [h₂.2]⟩,hb.trans_le (min_le_right 1 ε)⟩
  refine ⟨s,Metric.tendsto_nhds.mpr (fun ε hε => ?_),?_⟩
  · filter_upwards [near ε hε] with n hn
    obtain ⟨b,hb,hd⟩ := hn
    have hex : (A n).Nonempty := ⟨b,hb⟩
    simp only [s,dif_pos hex]
    exact ((Set.exists_min_image _ (fun x => dist x a) (fin n) hex).choose_spec.2 b hb).trans_lt hd
  · filter_upwards [near 1 zero_lt_one] with n hn
    obtain ⟨b,hb,_⟩ := hn
    have hex : (A n).Nonempty := ⟨b,hb⟩
    simp only [s,dif_pos hex]
    exact ((Set.exists_min_image _ (fun x => dist x a) (fin n) hex).choose_spec.1).1

private theorem depth_cont (k : ℤ) : Continuous (atDepth S k) := by
  cases k with
  | ofNat n => exact (historyData S).2.1.iterate n
  | negSucc n => exact (historyData S).2.2.1.iterate (n+1)

private theorem depth_equal (k : ℤ) {P Q : History S} (h : phase S P = phase S Q) :
    phase0 S (atDepth S k P) = phase0 S (atDepth S k Q) := by
  cases k with
  | negSucc n => exact congrFun h (n+1)
  | ofNat n =>
    change phase0 S ((forward S)^[n] P) = phase0 S ((forward S)^[n] Q)
    induction n with
    | zero => exact congrFun h 0
    | succ n ih => simp only [iterate_succ_apply', (torusPhase S).2.2.2,ih]

/-- Lemma 3.6 [le:samephase], both parts. Offset uniqueness concerns height alone. -/
theorem samePhase (θ C : ℝ) (hc : TransverseBound S θ C) :
    (∀ (P Q : History S), phase0 S P = phase0 S Q →
      ∀ v ∈ vertices (P.1 0).1, ∀ w ∈ vertices (Q.1 0).1,
      (∃! z : Lattice d, height S (fun i => z i) = v-w) ∧
      ∀ z : Lattice d, height S (fun i => z i) = v-w →
        euclid ((fun i => (z i : ℝ)) - (v-w) • unitFreq S) ≤ 2*C) ∧
    (∀ R : ℝ, 0 < R → ∃ F : Finset ℝ, ∀ P Q, phase0 S P = phase0 S Q →
      ∀ v ∈ vertices (P.1 0).1, ∀ w ∈ vertices (Q.1 0).1, |v-w| ≤ R → v-w ∈ F) ∧
    ∀ (P Q : ℕ → History S) (p q : History S), Tendsto P atTop (𝓝 p) →
      Tendsto Q atTop (𝓝 q) → (∀ n, phase S (P n) = phase S (Q n)) →
      ∀ k : ℤ, ∀ e ∈ ((atDepth S k p).1 0).1 ∩ ((atDepth S k q).1 0).1,
      ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 e.1) ∧ ∀ᶠ n in atTop,
        (s n,e.2) ∈ ((atDepth S k (P n)).1 0).1 ∩ ((atDepth S k (Q n)).1 0).1 := by
  refine ⟨?_,fun R _ => offsets_finite S hc R,?_⟩
  · intro P Q he v hv w hw
    obtain ⟨z,hz,hbound⟩ := offset_spec S hc P Q he hv hw
    have uniq (y : Lattice d) (hy : height S (rv y) = v-w) : y = z :=
      height_inj S (hy.trans hz.symm)
    exact ⟨⟨z,hz,uniq⟩,fun y hy => uniq y hy ▸ hbound⟩
  · intro P Q p q hp hq he k e htile
    obtain ⟨s,hs,hsp⟩ := tile_recovery S _ _ (((depth_cont S k).tendsto p).comp hp) htile.1
    obtain ⟨t,ht,htq⟩ := tile_recovery S _ _ (((depth_cont S k).tendsto q).comp hq) htile.2
    have lim : Tendsto (fun n => s n-t n) atTop (𝓝 0) := by simpa using hs.sub ht
    obtain ⟨F,hF⟩ := offsets_finite S hc 1
    have sep := ((F.finite_toSet.diff (t := {0})).isClosed.isOpen_compl).mem_nhds
      (show (0:ℝ) ∈ (((F : Set ℝ) \ {0})ᶜ) by simp)
    refine ⟨s,hs,?_⟩
    filter_upwards [hsp,htq,lim sep,lim (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn hm hout hsmall
    have hin := hF _ _ (depth_equal S k (he n)) _ ⟨e.2,hn⟩ _ ⟨e.2,hm⟩ (by simpa [Real.dist_eq] using (show dist (s n-t n) 0 < 1 from hsmall).le)
    have eq : s n = t n := sub_eq_zero.mp (by simpa using (not_and.mp hout hin))
    exact ⟨hn,eq ▸ hm⟩
end Pisot
