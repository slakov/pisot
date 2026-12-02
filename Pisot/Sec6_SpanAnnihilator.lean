import Pisot.Sec5_LatticeCycles
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma

noncomputable section
namespace Pisot
open Set Function Topology
open scoped Classical
variable {d : ℕ} (S : Setting d)
/-- §5–6, Lemma 6.1 [le:span]. Rational function field of the lattice group algebra. -/
abbrev RatFuncField (d : ℕ) := FractionRing (Laurent d)
/-- §6, Lemma 6.1 [le:span]. Coordinatewise inclusion in the fraction field. -/
def rationalize (c : Chain d) : Fin d → RatFuncField d := fun i => algebraMap _ _ (c i)
/-- §6 after Lemma 6.1 [le:span]. Full fraction-field annihilator. -/
def annihilator : Set (Fin d → RatFuncField d) :=
  {η | ∀ c ∈ differences S, ∑ i, η i * rationalize c i = 0}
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
private theorem ht_add (p q : Lattice d) : ht S (p+q) = ht S p + ht S q := by
  simp [ht, height, mul_add, Finset.sum_add_distrib]

private theorem ht_sub (p q : Lattice d) : ht S (p-q) = ht S p - ht S q := by
  simp [ht, height, mul_sub, Finset.sum_sub_distrib]

private theorem ht_injective : Injective (ht S) := by
  intro p q he
  have h := Fintype.linearIndependent_iffₛ.mp (independent S).1
    (fun i => (p i : ℚ)) (fun i => (q i : ℚ))
    (by simpa [ht,height,Rat.smul_def,mul_comm] using he)
  funext i
  have hi : (p i : ℚ) = q i := h i
  exact_mod_cast hi

private theorem radius_bound {η : Chain d} {i : Fin d} {q : Lattice d}
    (hq : q ∈ (η i).support) : |ht S q| ≤ shiftRadius S η :=
  Finset.le_sup' (fun q => |ht S q|) (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))

private abbrev MassIndex (η : Chain d) :=
  Fin (rank S) × (Σ i : Fin d, {q // q ∈ (η i).support})

private def contributes (η : Chain d) (F : Family S) (x : ℝ) (j : MassIndex S η) :=
  (x-ht S j.2.2.1,j.2.1) ∈ ((F.1 j.1).1 0).1

private def sumWeights (η : Chain d) (mask : MassIndex S η → Bool) : ℝ :=
  ∑ j, if mask j then ((η j.2.1 j.2.2.1 : ℚ) : ℝ) else 0

private theorem mass_weights (η : Chain d) (F : Family S) (x : ℝ) :
    mass S η F x = sumWeights S η (fun j => @decide (contributes S η F x j) (Classical.propDecidable _)) := by
  classical
  simp only [sumWeights, Fintype.sum_prod_type, Fintype.sum_sigma, decide_eq_true_eq,
    contributes, mass, Finsupp.sum]
  congr! 2 with r i
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

private theorem atom_source {η : Chain d} {F : Family S} {x : ℝ}
    (hn : mass S η F x ≠ 0) : ∃ j, contributes S η F x j := by
  classical
  by_contra! h
  apply hn
  rw [mass_weights]
  simp [sumWeights,h]

private theorem mass_locallyFinite (η : Chain d) (F : Family S) (a b : ℝ) :
    {x ∈ Icc a b | mass S η F x ≠ 0}.Finite := by
  classical
  let starts (j : MassIndex S η) := {v | (v,j.2.1) ∈ ((F.1 j.1).1 0).1 ∧
    v ∈ Ico (a-ht S j.2.2.1) (b-ht S j.2.2.1+1)}
  have hs (j) : (starts j).Finite := (markedData S (F.1 j.1) 0 0).2 _ _ _
  apply (finite_iUnion (fun j => (hs j).image (fun v => v + ht S j.2.2.1))).subset
  rintro x ⟨hx,hn⟩
  obtain ⟨j,hj⟩ := atom_source S hn
  exact mem_iUnion.mpr ⟨j,_,⟨hj,by linarith [hx.1],by linarith [hx.2]⟩,sub_add_cancel _ _⟩

private def familyMass (η : Chain d) (F : Family S) : PointMeasure :=
  ⟨mass S η F,mass_locallyFinite S η F⟩

private theorem mass_records (η : Chain d) : FiniteRecords (familyMass S η) := by
  classical
  intro R hR
  obtain ⟨θ,hθ⟩ := contraction S
  obtain ⟨C,hC⟩ := transverse S θ hθ
  let D := shiftRadius S η
  have hD : 0 ≤ D := (abs_nonneg _).trans (Finset.le_sup' (fun p => |ht S p|) (Finset.mem_insert_self _ _))
  obtain ⟨offsets, hoff⟩ := (samePhase S θ C hC).2.1 (R+2*D) (by linarith)
  let pos := fun t : MassIndex S η × MassIndex S η × offsets =>
    t.2.2.1 + ht S t.2.1.2.2.1 - ht S t.1.2.2.1
  let P := range pos
  let W := range (sumWeights S η)
  letI : Finite P := Set.finite_range pos
  letI : Finite W := Set.finite_range _
  let encode := fun m : P → W => fun z : ℝ => if hz : z ∈ P then (m ⟨z,hz⟩).1 else 0
  apply (Set.finite_range encode).subset
  rintro _ ⟨F,x,hx,rfl⟩
  obtain ⟨j,hj⟩ := atom_source S hx
  let w := (Icc (-R) R).indicator (fun z => mass S η F (z+x))
  have hw (z : ℝ) : w z ∈ W := by
    by_cases hz : z ∈ Icc (-R) R
    · simpa only [w,indicator_of_mem hz] using (show mass S η F (z+x) ∈ W from ⟨_,(mass_weights S η F (z+x)).symm⟩)
    · exact ⟨fun _ => false, by simp [sumWeights,w,hz]⟩
  refine ⟨fun z => ⟨_,hw z⟩,funext fun z => ?_⟩
  change (if hz : z ∈ P then w z else 0) = w z
  split_ifs with hz
  · rfl
  by_contra hn
  apply hz
  have hin : z ∈ Icc (-R) R := by by_contra h; exact hn (indicator_of_notMem h _).symm
  obtain ⟨k,hk⟩ := atom_source S (F := F) (η := η) (x := z+x)
    (by simpa only [w,indicator_of_mem hin,ne_comm] using hn)
  let a := x-ht S j.2.2.1
  let b := z+x-ht S k.2.2.1
  have hphase : phase0 S (F.1 k.1) = phase0 S (F.1 j.1) := congrFun (F.2.1 k.1 j.1) 0
  have hdif : b-a ∈ offsets := hoff _ _ hphase b ⟨_,hk⟩ a ⟨_,hj⟩ (by
    have hj' := abs_le.mp (radius_bound S j.2.2.2)
    have hk' := abs_le.mp (radius_bound S k.2.2.2)
    dsimp [a,b,D] at *
    rw [abs_le]
    constructor <;> linarith [hin.1,hin.2])
  exact ⟨(j,k,⟨b-a,hdif⟩),by dsimp [pos,a,b]; ring⟩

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

private def tileTerm (T : Tiles d) (i : Fin d) (u a : ℝ) (f : C(ℝ,ℝ)) (x : ℝ) : ℝ := by
  classical exact if (x-u,i) ∈ T then a * f x else 0

private theorem layout_sum (x : ℤ → Fin d) (s u a : ℝ) (i : Fin d) (f : C(ℝ,ℝ))
    (I : Finset ℤ) (hI : ∀ n, f (start S.h x n-s+u) ≠ 0 → n ∈ I) :
    ∑ᶠ z, tileTerm (layout S.h x s) i u a f z =
      ∑ n ∈ I, if x n = i then a*f (start S.h x n-s+u) else 0 := by
  classical
  let loc := fun n => start S.h x n-s+u
  have hinj : Injective loc := fun n m h => (start_mono S x).injective (by dsimp [loc] at h; linarith)
  rw [finsum_eq_sum_of_support_subset _ (s := I.image loc) (by
    intro z hz
    change tileTerm _ _ _ _ _ z ≠ 0 at hz
    simp only [tileTerm,ne_eq,ite_eq_right_iff,not_forall] at hz
    obtain ⟨⟨n,hn⟩,hne⟩ := hz
    have he : z = loc n := by dsimp [loc]; linarith [congrArg Prod.fst hn]
    subst z
    exact Finset.mem_image.mpr ⟨n,hI n (right_ne_zero_of_mul hne),rfl⟩)]
  rw [Finset.sum_image hinj.injOn]
  apply Finset.sum_congr rfl
  intro n hn
  have iff' : (loc n-u,i) ∈ layout S.h x s ↔ x n = i := by
    constructor
    · rintro ⟨m,hm⟩
      have he : loc n = loc m := by dsimp [loc] at *; linarith [congrArg Prod.fst hm]
      simpa [hinj he] using (congrArg Prod.snd hm).symm
    · intro he
      exact ⟨n,Prod.ext (by dsimp [loc]; ring) he.symm⟩
  simp only [tileTerm,iff']
  rfl

private theorem tileSum_continuous (i : Fin d) (u a : ℝ) (f : C(ℝ,ℝ))
    (hf : HasCompactSupport (⇑f)) :
    Continuous (fun P : Hull S.σ S.h => ∑ᶠ x, tileTerm P.1 i u a f x) := by
  classical
  apply continuous_coinduced_dom.mpr
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨lo,hlo⟩ := hf.bddBelow
  obtain ⟨hi,hhi⟩ := hf.bddAbove
  obtain ⟨N,hN⟩ := start_escape S (|lo|+|hi|+|u|+|z.2|+2)
  let I := Finset.Icc (-(N:ℤ)) N
  let finiteSum := fun w : Omega S.σ × ℝ => ∑ n ∈ I,
    if w.1.1 n = i then a*f (start S.h w.1.1 n-w.2+u) else 0
  have hcont : Continuous finiteSum := by
    apply continuous_finset_sum
    intro n _
    have hlabel : Continuous (fun w : Omega S.σ × ℝ => w.1.1 n) :=
      (continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)
    have hw := (continuous_of_discreteTopology (f := fun j : Fin d => if j = i then a else 0)).comp hlabel
    have hs : Continuous (fun w : Omega S.σ × ℝ => start S.h w.1.1 n) := (start_cont S n).comp (continuous_subtype_val.comp (continuous_fst (Y := ℝ)))
    simpa only [Function.comp_def,ite_mul,zero_mul] using
      hw.mul (f.continuous.comp ((hs.sub continuous_snd).add continuous_const))
  apply hcont.continuousAt.congr
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
    (show z.2 ∈ Ioo (z.2-1) (z.2+1) from ⟨by linarith,by linarith⟩)] with w hw
  change _ = ∑ᶠ x, tileTerm (layout S.h w.1.1 w.2) i u a f x
  symm
  apply layout_sum
  intro n hn
  apply hN
  have hmem : start S.h w.1.1 n-w.2+u ∈ tsupport (⇑f) := subset_closure hn
  rw [abs_le]
  constructor <;> linarith [hlo hmem,hhi hmem,hw.1,hw.2,le_abs_self lo,neg_abs_le lo,
    le_abs_self hi,neg_abs_le hi,le_abs_self u,neg_abs_le u,le_abs_self z.2,neg_abs_le z.2]

private theorem vertex_exists (P : Hull S.σ S.h) : (vertices P.1).Nonempty := by
  obtain ⟨x,s,h⟩ := P.2
  rw [h]
  exact ⟨_,x.1 0,0,rfl⟩

private theorem coeff_sum {ι : Type*} (I : Finset ι) (D : ι → Laurent d) (p : Lattice d) :
    (∑ j ∈ I, D j) p = ∑ j ∈ I, D j p := Finsupp.finset_sum_apply _ _ _

private theorem path_coefficient (B : FamilyPair S) {o : ℝ}
    (ho : ∃ r, o ∈ vertices (rowTiles S B 0 r)) (r : Row S) (l u : ℝ)
    (i : Fin d) (p : Lattice d) :
    rowPath S (rowTiles S B 0 r) o l u i p =
      (if (o+ht S p,i) ∈ selected S (rowTiles S B 0 r) l u then (1:ℚ) else 0) := by
  classical
  let T := selected S (rowTiles S B 0 r) l u
  letI : Fintype T := ((liftData S B o ho).2 r l u).fintype
  have he (e : T) : ht S (liftAt S o e.1.1) = e.1.1-o :=
    (liftData S B o ho).1 r _ ⟨_,e.2.1⟩
  have hterm (e : T) : ((Pi.single e.1.2 (mon (liftAt S o e.1.1)) : Chain d) i) p =
      if e.1 = (o+ht S p,i) then 1 else 0 := by
    have hpos : liftAt S o e.1.1 = p ↔ e.1.1 = o+ht S p := by
      rw [← (ht_injective S).eq_iff,he]
      constructor <;> intro h <;> linarith
    by_cases hi : i = e.1.2
    · simp [Pi.single_apply,hi,mon,Finsupp.single_apply,hpos,Prod.ext_iff]
    · simp [hi,Prod.ext_iff,Ne.symm hi]
  change ((∑ᶠ e : T, (Pi.single e.1.2 (mon (liftAt S o e.1.1)) : Chain d)) i) p = _
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,coeff_sum]
  simp_rw [hterm]
  by_cases h : (o+ht S p,i) ∈ T
  · rw [if_pos h,Finset.sum_eq_single (⟨_,h⟩ : T)]
    · simp
    · intro e _ he
      simp [show e.1 ≠ (o+ht S p,i) from fun he' => he (Subtype.ext he')]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e _
    have hn : e.1 ≠ (o+ht S p,i) := fun he => h (he ▸ e.2)
    simp only [if_neg hn]

private theorem mass_fiber (η : Chain d) (ha : Annihilates S η) (F G : Family S)
    (heq : familyPhase S F = familyPhase S G) : mass S η F = mass S η G := by
  classical
  let B : FamilyPair S := ⟨F,G,heq⟩
  let r₀ : Fin (rank S) := ⟨0,(rankExists S).choose_spec.1⟩
  obtain ⟨o,ho⟩ := vertex_exists S ((F.1 r₀).1 0)
  have hbase : ∃ r, o ∈ vertices (rowTiles S B 0 r) := ⟨(false,r₀),ho⟩
  obtain ⟨m,ε,C,_,_,_,_,hm⟩ := matching S
  let W := 2*S.ρ^m*maxTile S
  let D := shiftRadius S η
  funext x
  have hD : 0 ≤ D := (abs_nonneg _).trans (Finset.le_sup' (fun p => |ht S p|) (Finset.mem_insert_self _ _))
  obtain ⟨a,b,hab,_,hb,hmatch₁⟩ := (hm B).2.1 (x-D-W-1)
  obtain ⟨c,e,hce,hc,_,hmatch₂⟩ := (hm B).2.1 (x+D+1)
  let l := (a+b)/2
  let u := (c+e)/2
  have h₁ : l ∈ Ioo a b := ⟨by dsimp [l]; linarith [hab.1],by dsimp [l]; linarith [hab.1]⟩
  have h₂ : u ∈ Ioo c e := ⟨by dsimp [u]; linarith [hce.1],by dsimp [u]; linarith [hce.1]⟩
  change b ≤ x-D-W-1+W at hb
  have hcuts : l < x-D ∧ x+D < u := ⟨by linarith [h₁.2],by linarith [h₂.1]⟩
  let paths (side : Bool) := ∑ r, rowPath S (rowTiles S B 0 (side,r)) o l u
  have hdiff : paths false - paths true ∈ differences S :=
    ⟨B,o,l,u,hbase,by linarith [hcuts.1,hcuts.2],by
      intro z hz
      rcases (by simpa using hz : z=l ∨ z=u) with rfl | rfl
      · exact ⟨a,b,hab,hmatch₁,h₁⟩
      · exact ⟨c,e,hce,hmatch₂,h₂⟩,rfl⟩
  have hpair : pairRow η (paths false) = pairRow η (paths true) := by
    apply sub_eq_zero.mp
    simpa [pairRow,mul_sub,Finset.sum_sub_distrib] using ha _ hdiff
  by_cases him : ∃ p, ht S p = x-o
  · obtain ⟨p,hp⟩ := him
    have calcSide (s : Bool) :
        (pairRow η (paths s) p : ℝ) = mass S η (if s then G else F) x := by
      unfold pairRow paths mass
      simp only [Finset.sum_apply,Finset.mul_sum,coeff_sum,AddMonoidAlgebra.mul_apply_left,Finsupp.sum]
      push_cast
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro q hq
      rw [path_coefficient S B hbase]
      have hpq : o+ht S (-q+p) = x-ht S q := by
        rw [show -q+p = p-q by abel,ht_sub]; linarith
      rw [hpq]
      have hr := abs_le.mp (radius_bound S hq)
      have hsel : (x-ht S q,i) ∈ selected S (rowTiles S B 0 (s,r)) l u ↔
          (x-ht S q,i) ∈ rowTiles S B 0 (s,r) := by
        refine ⟨fun h => h.1,fun h => ⟨h,x-ht S q,⟨?_,?_⟩,le_rfl,?_⟩⟩
        · linarith [hcuts.1,hr.2]
        · linarith [hcuts.2,hr.1]
        · linarith [S.hl.1 i]
      simp only [hsel]
      cases s <;> dsimp only [B,rowTiles,rowHist,Function.iterate_zero, id_eq, Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> norm_num
    exact (calcSide false).symm.trans ((congrArg (fun z : Laurent d => (z p : ℝ)) hpair).trans (calcSide true))
  · have zero (s : Bool) : mass S η (if s then G else F) x = 0 := by
      by_contra hn
      obtain ⟨j,hj⟩ := atom_source S hn
      have hv : x-ht S j.2.2.1 ∈ vertices (rowTiles S B 0 (s,j.1)) := by
        cases s <;> exact ⟨_,hj⟩
      have he := (liftData S B o hbase).1 _ _ hv
      apply him ⟨liftAt S o (x-ht S j.2.2.1) + j.2.2.1,?_⟩
      rw [ht_add,he]; ring
    exact (zero false).trans (zero true).symm

private theorem familyMass_continuous (η : Chain d) : Continuous (familyMass S η) := by
  classical
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  let term (j : MassIndex S η) (F : Family S) :=
    tileTerm ((F.1 j.1).1 0).1 j.2.1 (ht S j.2.2.1) (η j.2.1 j.2.2.1) f.1
  have he (F : Family S) :
      ∑ᶠ x, mass S η F x * f.1 x = ∑ j, ∑ᶠ x, term j F x := by
    calc
      _ = ∑ᶠ x, ∑ j, term j F x := by
        apply finsum_congr
        intro x
        rw [mass_weights,sumWeights,Finset.sum_mul]
        simp only [decide_eq_true_eq,ite_mul,zero_mul,term,tileTerm,contributes]
      _ = _ := by
        apply finsum_sum_comm
        intro j _
        obtain ⟨lo,hlo⟩ := f.2.bddBelow
        obtain ⟨hi,hhi⟩ := f.2.bddAbove
        let u := ht S j.2.2.1
        apply (((markedData S (F.1 j.1) 0 0).2 (lo-u) (hi-u+1) j.2.1).image
          (fun v => v+u)).subset
        intro x hx
        change (if (x-u,j.2.1) ∈ ((F.1 j.1).1 0).1 then _ else 0) ≠ 0 at hx
        split_ifs at hx with h
        · have hm : x ∈ tsupport (⇑f.1) := subset_closure (right_ne_zero_of_mul hx)
          exact ⟨x-u,⟨h,by linarith [hlo hm],by linarith [hhi hm]⟩,sub_add_cancel _ _⟩
        · exact (hx rfl).elim
  change Continuous (fun F => ∑ᶠ x, mass S η F x * f.1 x)
  simp_rw [he]
  apply continuous_finset_sum
  intro j _
  exact (tileSum_continuous S _ _ _ _ f.2).comp ((continuous_apply 0).comp
    (continuous_subtype_val.comp ((continuous_apply j.1).comp continuous_subtype_val)))

private def phaseValue (F : Family S) : solenoid S :=
  ⟨familyPhase S F,by change familyPhase S F ∈ (↑(solenoid S) : Set (ℕ → Torus d)); rw [← (families S).2.2]; exact mem_range_self F⟩

private theorem phase_onto : Surjective (phaseValue S) := by
  intro y
  obtain ⟨F,hF⟩ := (show y.1 ∈ range (familyPhase S) by rw [(families S).2.2]; exact y.2)
  exact ⟨F,Subtype.ext hF⟩

/-- Lemma 6.2 [le:weighted-factor]. Continuous equivariant factor on the actual solenoid. -/
theorem weightedFactor (η : Chain d) (ha : Annihilates S η) :
    ∃ Q : solenoid S → PointMeasure, Continuous Q ∧
      (∀ (F : Family S) (y : solenoid S), familyPhase S F = y.1 → mass S η F = (Q y).1) ∧
      (∀ (y z : solenoid S) t, z.1 = y.1-flowline S t → ∀ x, (Q z).1 x = (Q y).1 (x+t)) ∧
      FiniteRecords Q := by
  classical
  choose rep hrep using phase_onto S
  let Q := fun y => familyMass S η (rep y)
  have heq (F : Family S) (y : solenoid S) (h : familyPhase S F = y.1) :
      mass S η F = (Q y).1 :=
    mass_fiber S η ha _ _ (h.trans (congrArg Subtype.val (hrep y)).symm)
  refine ⟨Q,?_,heq,?_,?_⟩
  · letI : CompactSpace (Family S) := isCompact_iff_compactSpace.mp (families S).1
    have hc : Continuous (phaseValue S) := Continuous.subtype_mk
      ((phaseMap S).1.comp ((continuous_apply (⟨0,(rankExists S).choose_spec.1⟩ : Fin (rank S))).comp continuous_subtype_val)) _
    apply (hc.isClosedMap.isQuotientMap hc (phase_onto S)).continuous_iff.mpr
    have hcomp : Q ∘ phaseValue S = familyMass S η :=
      funext fun F => Subtype.ext (heq F _ rfl).symm
    rw [hcomp]
    exact familyMass_continuous S η
  · intro y z t hz x
    let F := rep y
    let Mt : Family S := ⟨_,((families S).2.1 F).1 t⟩
    have hMt : familyPhase S Mt = z.1 := by
      rw [hz,← hrep y]
      exact (phaseMap S).2.2.1 _ _
    rw [← heq Mt z hMt]
    change mass S η Mt x = mass S η F (x+t)
    simp only [mass,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro q _
    change (if ((x-ht S q+t/(S.ρ^0)),i) ∈ ((F.1 r).1 0).1 then _ else _) = _
    simp [add_sub_right_comm]
  · intro R hR
    apply ((mass_records S η) R hR).subset
    rintro w ⟨y,x,hx,he⟩
    exact ⟨rep y,x,hx,he⟩

open Filter

private abbrev MassTest := {f : C(ℝ, ℝ) // HasCompactSupport (⇑f)}

private def observe (f : MassTest) (w : ℝ → ℝ) := ∑ᶠ x, w x * f.1 x

private theorem continuous_observe (f : MassTest) :
    Continuous (fun w : PointMeasure => observe f w.1) :=
  continuous_iInf_dom (i := f) continuous_induced_dom

/-- A compactly supported test reading one coefficient in a finite window. -/
private theorem windowTest {a b x : ℝ} (hx : x ∈ Ioo a b)
    {s : Set ℝ} (hs : s.Finite) :
    ∃ f : MassTest, support (⇑f.1) ⊆ Ioo a b ∧ f.1 x = 1 ∧
      ∀ z ∈ s, z ≠ x → f.1 z = 0 := by
  let U := Ioo a b \ (s \ {x})
  have hU : IsOpen U := isOpen_Ioo.sdiff (hs.diff.isClosed)
  have hc : IsCompact (closure U) := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hz => Ioo_subset_Icc_self hz.1) isClosed_Icc)
  obtain ⟨f, hf, hone, _⟩ := exists_tsupport_one_of_isOpen_isClosed hU hc
    (isClosed_singleton (X := ℝ) (x := x)) (singleton_subset_iff.mpr ⟨hx, by simp⟩)
  have hsup : support (⇑f) ⊆ U := subset_closure.trans hf
  refine ⟨⟨f, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun z hz => Ioo_subset_Icc_self (hsup hz).1)⟩, fun z hz => (hsup hz).1,
    hone (mem_singleton x), ?_⟩
  intro z hz hne
  by_contra hn
  exact (hsup hn).2 ⟨hz, hne⟩

private theorem atom_test (w : PointMeasure) (x : ℝ) :
    ∃ f : MassTest, support (⇑f.1) ⊆ Ioo (x-1) (x+1) ∧ observe f w.1 = w.1 x := by
  obtain ⟨f, hs, ho, hz⟩ := windowTest (x := x) (a := x-1) (b := x+1) (by constructor <;> linarith)
    (w.2 (x-1) (x+1))
  refine ⟨f, hs, ?_⟩
  rw [observe, finsum_eq_single _ x, ho, mul_one]
  intro z hne
  by_contra hn
  obtain ⟨hw, htest⟩ := mul_ne_zero_iff.mp hn
  exact htest (hz z ⟨Ioo_subset_Icc_self (hs htest), hw⟩ hne)

section PeriodProof
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
  {ξ : ℝ →+ G} {Q : G → PointMeasure}

omit [TopologicalSpace.MetrizableSpace G] in
private theorem boundedAtomGaps (hc : Continuous ξ) (hd : DenseRange ξ) (hq : Continuous Q)
    (he : ∀ y t x, (Q (y-ξ t)).1 x = (Q y).1 (x+t))
    {y₀ : G} {x₀ : ℝ} (hn : (Q y₀).1 x₀ ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ y c, ∃ x, |x-c| ≤ L ∧ (Q y).1 x ≠ 0 := by
  classical
  obtain ⟨f, hs, hval⟩ := atom_test (Q y₀) x₀
  let U := {y : G | observe f (Q y).1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun ((continuous_observe f).comp hq) continuous_const
  have hnU : U.Nonempty := ⟨y₀, hval.trans_ne hn⟩
  let V := fun t : ℝ => (fun y : G => y - ξ t) ⁻¹' U
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover V
    (fun t => (hU.preimage (continuous_fst.sub (hc.comp continuous_snd))).preimage
      (continuous_id.prodMk (continuous_const (y := t)))) (by
      intro y _
      have hden := (Homeomorph.subLeft y).surjective.denseRange.comp hd
        (Homeomorph.subLeft y).continuous
      obtain ⟨t, ht⟩ := hden.exists_mem_open hU hnU
      exact mem_iUnion.mpr ⟨t, ht⟩)
  obtain ⟨M, hM⟩ := (T.finite_toSet.image abs).exists_le
  refine ⟨|M| + |x₀| + 2, by positivity, ?_⟩
  intro y c
  obtain ⟨t, ht, h⟩ := mem_iUnion₂.mp (hT (mem_univ (y - ξ c)))
  change observe f (Q (y - ξ c - ξ t)).1 ≠ 0 at h
  have ex : ∃ z, (Q (y - ξ c - ξ t)).1 z * f.1 z ≠ 0 := by
    by_contra! hzero
    exact h (finsum_eq_zero_of_forall_eq_zero hzero)
  obtain ⟨z, hz⟩ := ex
  obtain ⟨hw, hf⟩ := mul_ne_zero_iff.mp hz
  rw [he, he] at hw
  refine ⟨z+t+c, ?_, hw⟩
  have ht' := (abs_le.mp ((hM _ ⟨t, ht, rfl⟩).trans (le_abs_self M)))
  have hz' := hs hf
  rw [abs_le]
  constructor <;> linarith [hz'.1, hz'.2, le_abs_self x₀, neg_abs_le x₀]

private def record (R : ℝ) (w : ℝ → ℝ) := (Icc (-R) R).indicator w

/-- Even at a cut endpoint, distinct inner records are separated by a continuous
test supported strictly inside a larger window. -/
private theorem separateRecords {R : ℝ} {w v : PointMeasure}
    (hne : ¬ EqOn w.1 v.1 (Icc (-R) R)) :
    ∃ f : MassTest, support (⇑f.1) ⊆ Icc (-(R+1)) (R+1) ∧
      observe f w.1 ≠ observe f v.1 := by
  classical
  simp only [EqOn, not_forall] at hne
  obtain ⟨x, hx, hne⟩ := hne
  let a := -(R+1)
  let b := R+1
  obtain ⟨f, hf, hone, hkill⟩ := windowTest (x := x) (a := a) (b := b)
    (by constructor <;> dsimp [a,b] <;> linarith [hx.1,hx.2])
    ((w.2 a b).union (v.2 a b))
  have eval (m : PointMeasure) (hm : m = w ∨ m = v) : observe f m.1 = m.1 x := by
    rw [observe, finsum_eq_single _ x, hone, mul_one]
    intro z hne
    by_contra hn
    obtain ⟨hw, ht⟩ := mul_ne_zero_iff.mp hn
    apply ht (hkill z _ hne)
    rcases hm with rfl | rfl
    · exact Or.inl ⟨Ioo_subset_Icc_self (hf ht), hw⟩
    · exact Or.inr ⟨Ioo_subset_Icc_self (hf ht), hw⟩
  exact ⟨f, hf.trans Ioo_subset_Icc_self, by rwa [eval w (Or.inl rfl), eval v (Or.inr rfl)]⟩

private theorem observe_record {R : ℝ} {f : MassTest}
    (hf : support (⇑f.1) ⊆ Icc (-R) R) (w : ℝ → ℝ) :
    observe f (record R w) = observe f w := by
  apply finsum_congr
  intro x
  by_cases hx : x ∈ Icc (-R) R
  · simp [record, hx]
  · have hzero : f.1 x = 0 := by_contra fun hn => hx (hf hn)
    simp [hzero]

private theorem uniformRecords (hq : Continuous Q) (hf : FiniteRecords Q)
    {R : ℝ} (hR : 0 < R) : ∀ᶠ u in 𝓝 (0 : G), ∀ y z : G,
    y-z = u → (Q y).1 0 ≠ 0 → (Q z).1 0 ≠ 0 → EqOn (Q y).1 (Q z).1 (Icc (-R) R) := by
  classical
  let D := {w : ℝ → ℝ | ∃ y : G, (Q y).1 0 ≠ 0 ∧ w = record (R+1) (Q y).1}
  have hD : D.Finite := (hf (R+1) (by linarith)).subset (by
    rintro w ⟨y, hy, rfl⟩
    exact ⟨y,0,hy,by simp [record]⟩)
  letI : Finite D := hD
  let fiber := fun w : D => {y : G | record (R+1) (Q y).1 = w.1}
  have pair (w v : D) : ∀ᶠ u in 𝓝 (0 : G), ∀ y ∈ fiber w, ∀ z ∈ fiber v,
      y-z = u → EqOn (Q y).1 (Q z).1 (Icc (-R) R) := by
    obtain ⟨a, _, ha⟩ := w.2
    obtain ⟨b, _, hb⟩ := v.2
    have same {y a : G} (h : record (R+1) (Q y).1 = record (R+1) (Q a).1) :
        EqOn (Q y).1 (Q a).1 (Icc (-R) R) := by
      intro x hx
      have hx' : x ∈ Icc (-(R+1)) (R+1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa only [record,indicator_of_mem hx'] using congrFun h x
    by_cases hab : EqOn (Q a).1 (Q b).1 (Icc (-R) R)
    · exact Eventually.of_forall fun _ y hy z hz _ =>
        (same (hy.trans ha)).trans (hab.trans (same (hz.trans hb)).symm)
    obtain ⟨f, hsup, hne⟩ := separateRecords hab
    let E := fun y : G => observe f (Q y).1
    have hE : Continuous E := (continuous_observe f).comp hq
    let K := {p : G × G | E p.1 = E a ∧ E p.2 = E b}
    have hK : IsClosed K := (isClosed_eq (hE.comp continuous_fst) continuous_const).inter
      (isClosed_eq (hE.comp continuous_snd) continuous_const)
    let B := (fun p : G × G => p.1-p.2) '' K
    have hB : IsClosed B := (hK.isCompact.image (continuous_fst.sub continuous_snd)).isClosed
    have h0 : (0 : G) ∈ Bᶜ := by
      rintro ⟨⟨y,z⟩, ⟨hy,hz⟩, heq⟩
      change y-z = 0 at heq
      obtain rfl := sub_eq_zero.mp heq
      exact hne (hy.symm.trans hz)
    filter_upwards [hB.isOpen_compl.mem_nhds h0] with u hu y hy z hz heq
    exfalso
    apply hu ⟨(y,z), ⟨?_, ?_⟩, heq⟩
    · exact ((observe_record hsup _).symm.trans (congrArg (observe f) (hy.trans ha))).trans
        (observe_record hsup _)
    · exact ((observe_record hsup _).symm.trans (congrArg (observe f) (hz.trans hb))).trans
        (observe_record hsup _)
  filter_upwards [eventually_all.mpr fun w => eventually_all.mpr (pair w)] with u hu y z heq hy hz
  exact hu ⟨_,y,hy,rfl⟩ ⟨_,z,hz,rfl⟩ y rfl z rfl heq

/-- Propagate equality from one common atom along a chain of overlapping
windows. A nearby atom at each integer suffices in both directions. -/
private theorem propagate {p q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hgap : ∀ c, ∃ x, |x-c| ≤ L ∧ p x ≠ 0) (hp : p 0 ≠ 0) (hq : q 0 ≠ 0)
    (hlocal : ∀ v, p v ≠ 0 → q v ≠ 0 → ∀ x, |x-v| ≤ 2*L+2 → p x = q x) :
    p = q := by
  choose v hv ha using fun i : ℤ => hgap (i : ℝ)
  have near (i j : ℤ) (hij : |(j : ℝ) - i| ≤ 1) : |v j - v i| ≤ 2*L+2 := by
    have hi := abs_le.mp (hv i)
    have hj := abs_le.mp (hv j)
    have h := abs_le.mp hij
    rw [abs_le]
    constructor <;> linarith
  have step' (i j : ℤ) (hij : |(j : ℝ)-i| ≤ 1) (hi : q (v i) ≠ 0) : q (v j) ≠ 0 := by
    rw [← hlocal (v i) (ha i) hi _ (near i j hij)]
    exact ha j
  have hall (i : ℤ) : q (v i) ≠ 0 := by
    induction i using Int.induction_on with
    | zero =>
      rw [← hlocal 0 hp hq _ (by simpa using (hv 0).trans (by linarith : L ≤ 2*L+2))]
      exact ha 0
    | succ i ih => exact step' _ _ (by push_cast; simp) ih
    | pred i ih => exact step' _ _ (by push_cast; rw [abs_le]; constructor <;> linarith) ih
  funext x
  apply hlocal (v ⌊x⌋) (ha _) (hall _)
  have h := abs_le.mp (hv ⌊x⌋)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

end PeriodProof

/-- Lemma 6.3 [le:periodic]. Arbitrary compact metrizable abelian group and real signed weights. -/
theorem periodic {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] (ξ : ℝ →+ G) (hc : Continuous ξ) (hd : DenseRange ξ)
    (Q : G → PointMeasure) (hq : Continuous Q)
    (he : ∀ y t x, (Q (y-ξ t)).1 x = (Q y).1 (x+t)) (hf : FiniteRecords Q) :
    (∀ y, (Q y).1 = 0) ∨ ∀ y, ∃ t : ℝ, t ≠ 0 ∧ ∀ x, (Q y).1 (x+t) = (Q y).1 x := by
  classical
  by_cases hall : ∀ y, (Q y).1 = 0
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨y₀, hn⟩ := hall
  obtain ⟨x₀, hx⟩ : ∃ x, (Q y₀).1 x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨L, hL, hgap⟩ := boundedAtomGaps hc hd hq he hx
  intro y
  let R := 2*L+2
  have hU := uniformRecords hq hf (R := R) (by dsimp [R]; positivity)
  choose a ha hatom using fun n : ℕ => hgap y ((n : ℝ)*(2*L+1))
  let phaseN := fun n => y - ξ (a n)
  obtain ⟨z, k, hk, hlim⟩ := CompactSpace.tendsto_subseq phaseN
  have hlim' := hlim.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n => phaseN (k n) - phaseN (k (n+1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlim.sub hlim'
  obtain ⟨n, hu⟩ := (hdiff.eventually hU).exists
  let i := k n
  let j := k (n+1)
  have hij : (i : ℝ)+1 ≤ j := by exact_mod_cast hk (Nat.lt_succ_self n)
  have hlt : a i < a j := by
    have hi := abs_le.mp (ha i)
    have hj := abs_le.mp (ha j)
    nlinarith [mul_le_mul_of_nonneg_right hij (by positivity : 0 ≤ 2*L+1)]
  have heq : (Q (phaseN i)).1 = (Q (phaseN j)).1 := by
    apply propagate hL (hgap (phaseN i))
    · simpa [phaseN,he] using hatom i
    · simpa [phaseN,he] using hatom j
    intro v hv hw x hdist
    have hrec := hu (phaseN i - ξ v) (phaseN j - ξ v) (by change _ = phaseN i - phaseN j; abel)
      (by simpa [he] using hv) (by simpa [he] using hw)
    have h := hrec (show x-v ∈ Icc (-R) R from abs_le.mp hdist)
    simpa only [he, sub_add_cancel] using h
  refine ⟨a j - a i, sub_ne_zero.mpr hlt.ne', fun x => ?_⟩
  have hh := congrFun heq (x-a i)
  simpa only [phaseN,he,sub_add_cancel,show x - a i + a j = x + (a j-a i) by ring] using hh.symm

private theorem ht_zsmul (k : ℤ) (p : Lattice d) : ht S (k • p) = (k:ℝ)*ht S p := by
  simp [ht,height,Finset.mul_sum,mul_left_comm]

private theorem coordinate_bound (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ euclid v := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

/-- A nonzero scalar multiple of the frequency vector cannot be an integer vector. -/
private theorem not_integer_frequency (p : Lattice d) {s : ℝ} (hs : s ≠ 0)
    (h : ∀ i, (p i : ℝ) = s * freq S.ν i) : False := by
  let i : Fin d := ⟨0,by have := S.two; omega⟩
  let j : Fin d := ⟨1,by have := S.two; omega⟩
  have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  let a := fun k : Fin d => (if k=i then (p j : ℚ) else 0) - (if k=j then (p i : ℚ) else 0)
  have he : ∑ k, a k • freq S.ν k = 0 := by
    simp [a,sub_smul,Finset.sum_sub_distrib,ite_smul,Rat.smul_def,h,mul_comm,mul_left_comm]
  have hz := Fintype.linearIndependent_iff.mp (independent S).2.1 a he i
  have hp : (p j : ℚ) = 0 := by simpa [a,hij] using hz
  have hp' : (p j : ℝ) = 0 := by exact_mod_cast hp
  exact (mul_ne_zero hs ((independent S).2.1.ne_zero j)) ((h j).symm.trans hp')

private theorem period_forces_zero (η : Chain d) (F : Family S) {t : ℝ} (ht' : t ≠ 0)
    (hper : ∀ x, mass S η F (x+t) = mass S η F x) : mass S η F = 0 := by
  classical
  funext x
  change mass S η F x = 0
  by_contra hx
  have hatom (n : ℕ) : mass S η F (x+(n:ℝ)*t) ≠ 0 := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [Nat.cast_succ,add_mul,← add_assoc,hper] using ih
  choose idx hits using fun n => atom_source S (hatom n)
  obtain ⟨j,hj⟩ := Finite.exists_infinite_fiber idx
  obtain ⟨k,hk,hfix⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hj))
  let v (n : ℕ) := x+(k n:ℝ)*t-ht S j.2.2.1
  have hv (n) : v n ∈ vertices (((F.1 j.1).1 0).1) := by
    have hh := hits (k n)
    rw [show idx (k n) = j from hfix n] at hh
    exact ⟨_,hh⟩
  obtain ⟨θ,hθ⟩ := contraction S
  obtain ⟨C,hC⟩ := transverse S θ hθ
  have hdata (n) := (samePhase S θ C hC).1 _ _ rfl _ (hv n) _ (hv 0)
  choose z hz using fun n => (hdata n).1.exists
  let N (n : ℕ) : ℤ := (k n : ℤ) - k 0
  have hN (n) : 0 ≤ N n := by
    apply sub_nonneg.mpr
    exact_mod_cast hk.monotone (Nat.zero_le n)
  have hN₁ : 0 < N 1 := by dsimp [N]; exact sub_pos.mpr (by exact_mod_cast hk (by decide : 0 < 1))
  have hdif (n) : v n - v 0 = (N n : ℝ)*t := by simp [v,N]; ring
  have hheight (n) : ht S (z n) = (N n : ℝ)*t := (hz n).trans (hdif n)
  have cross (n) : N 1 • z n = N n • z 1 := (ht_injective S) (by rw [ht_zsmul,ht_zsmul,hheight,hheight]; ring)
  have hpar (i : Fin d) : (z 1 i : ℝ) = (N 1 : ℝ)*t*unitFreq S i := by
    let e := (z 1 i : ℝ) - (N 1 : ℝ)*t*unitFreq S i
    have hbound (n) : (N n : ℝ)*|e| ≤ (N 1 : ℝ)*(2*C) := by
      have hh := (coordinate_bound _ i).trans ((hdata n).2 _ (hz n))
      change |(z n i : ℝ) - (v n-v 0)*unitFreq S i| ≤ 2*C at hh
      rw [hdif] at hh
      have hc : (N 1 : ℝ)*(z n i : ℝ) = (N n : ℝ)*(z 1 i : ℝ) := by
        exact_mod_cast (show N 1 * z n i = N n * z 1 i by simpa [zsmul_eq_mul] using congrFun (cross n) i)
      have hn : (0:ℝ) ≤ N n := by exact_mod_cast hN n
      have h1 : (0:ℝ) ≤ N 1 := by exact_mod_cast hN 1
      calc
        _ = |(N n:ℝ)*e| := by rw [abs_mul,abs_of_nonneg hn]
        _ = |(N 1:ℝ)*((z n i:ℝ)-(N n:ℝ)*t*unitFreq S i)| := by congr 1; dsimp [e]; linear_combination -hc
        _ ≤ _ := by rw [abs_mul,abs_of_nonneg h1]; exact mul_le_mul_of_nonneg_left hh h1
    by_contra hne
    have he : 0 < |e| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt ((N 1 : ℝ)*(2*C)/|e| + k 0)
    have hkn : (n : ℝ) ≤ k n := by exact_mod_cast hk.id_le n
    have hlarge : (N 1 : ℝ)*(2*C)/|e| < N n := by dsimp [N] at *; push_cast at *; linarith
    exact (not_lt_of_ge (hbound n)) ((div_lt_iff₀ he).mp hlarge)
  have hm := (hullData S).2.2.2.2.2.1
  refine not_integer_frequency S (z 1) (s := (N 1 : ℝ)*t / meanRoof S.ν S.h)
    (div_ne_zero (mul_ne_zero (by exact_mod_cast hN₁.ne') ht') hm.ne') (fun i => ?_)
  rw [hpar,unitFreq]; ring

/-- Lemma 6.4 [le:descent]. Every weight vanishes in every family. -/
theorem descent (η : Chain d) (ha : Annihilates S η) (F : Family S) : mass S η F = 0 := by
  obtain ⟨Q,hc,hval,he,hrec⟩ := weightedFactor S η ha
  obtain ⟨hcpt,hmet,hline,hmem,hadd,_⟩ := solenoidData S
  letI := hcpt
  letI := hmet
  let ξ : ℝ →+ solenoid S := AddMonoidHom.mk' (fun t => ⟨flowline S t,hmem t⟩)
    (fun t u => Subtype.ext (hadd t u))
  have hd : DenseRange ξ := by
    intro y
    rw [closure_subtype,← range_comp]
    have hr : range (Subtype.val ∘ ξ) = range (fun t => (0 : ℕ → Torus d) - flowline S t) := by
      ext w
      constructor <;> rintro ⟨t,rfl⟩ <;> refine ⟨-t,?_⟩
      · change 0 - (ξ (-t)).1 = (ξ t).1
        simp
      · change (ξ (-t)).1 = 0 - (ξ t).1
        simp
    rw [hr,(phaseMap S).2.2.2.2 _ (solenoid S).zero_mem]
    exact y.2
  have h := periodic ξ (hline.subtype_mk hmem) hd Q hc (fun y t => he y (y-ξ t) t rfl) hrec
  have hF := hval F (phaseValue S F) rfl
  rcases h with hz | hp
  · exact hF.trans (hz _)
  · obtain ⟨t,ht,hp⟩ := hp (phaseValue S F)
    apply period_forces_zero S η F ht
    simpa only [hF] using hp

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
    {p | ht S p ≤ b ∧ halfSeries S F A i p ≠ 0}.Finite := by
  classical
  let loc (p : Lattice d) := A.base + ht S p
  have hi : Injective loc := fun p q h => ht_injective S (by dsimp [loc] at h; linarith)
  apply (Set.Finite.preimage (f := loc) hi.injOn (finite_iUnion (fun r =>
    (markedData S (F.1 r) 0 0).2 (A.cut r) (A.base+b+1) i))).subset
  rintro p ⟨hb,hp⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  change (if A.cut r ≤ loc p ∧ (loc p,i) ∈ ((F.1 r).1 0).1 then (1:ℚ) else 0) ≠ 0 at hr
  split_ifs at hr with h
  · exact mem_iUnion.mpr ⟨r,h.2,h.1,by dsimp [loc]; linarith⟩
  · exact (hr rfl).elim

private def conv (D : Laurent d) (f : Lattice d → ℚ) (p : Lattice d) :=
  D.sum fun q a => a * f (p-q)

private theorem conv_add (D E : Laurent d) (f : Lattice d → ℚ) (p : Lattice d) :
    conv (D+E) f p = conv D f p + conv E f p :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem conv_sub (D E : Laurent d) (f : Lattice d → ℚ) (p : Lattice d) :
    conv (D-E) f p = conv D f p - conv E f p := by
  apply eq_sub_of_add_eq
  rw [← conv_add,sub_add_cancel]

private theorem conv_single (q : Lattice d) (a : ℚ) (f : Lattice d → ℚ) (p) :
    conv (AddMonoidAlgebra.single q a) f p = a*f (p-q) :=
  Finsupp.sum_single_index (zero_mul _)

private theorem conv_assoc (D E : Laurent d) (f : Lattice d → ℚ) (p) :
    conv (D*E) f p = conv D (conv E f) p := by
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp [conv]
  | add D E hD hE => rw [add_mul,conv_add,conv_add,hD,hE]
  | single q a =>
    rw [conv_single]
    induction E using AddMonoidAlgebra.induction_linear with
    | zero => simp [conv]
    | add D E hD hE => rw [mul_add,conv_add,conv_add,mul_add,hD,hE]
    | single r b =>
      rw [AddMonoidAlgebra.single_mul_single,conv_single,conv_single,mul_assoc]
      congr 2
      abel_nf

private theorem series_smul (D : Laurent d) (V : Chain d) (H : Fin d → Lattice d → ℚ) (p) :
    applySeries (D • V) H p = conv D (applySeries V H) p := by
  classical
  change ∑ i, conv (D*V i) (H i) p = _
  simp_rw [conv_assoc]
  unfold conv applySeries
  simp only [Finsupp.sum,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem finite_weighted_half (η : Chain d) (F : Family S) (A : Cuts S F)
    (hz : mass S η F = 0) : (support (applySeries η (halfSeries S F A))).Finite := by
  classical
  obtain ⟨M,hM⟩ := (Set.finite_range A.cut).exists_le
  let b := M + shiftRadius S η - A.base
  have below {p : Lattice d} (hp : applySeries η (halfSeries S F A) p ≠ 0) : ht S p ≤ b := by
    by_contra! h
    have hmass := congrFun hz (A.base+ht S p)
    apply hp
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [← show mass S η F (A.base+ht S p) = (0:ℝ) from hmass]
    unfold applySeries halfSeries mass
    simp only [Finsupp.sum,Rat.cast_sum,Finset.mul_sum,Rat.cast_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro r _
    have hcut : A.cut r ≤ A.base + ht S (p-q) := by
      have hh := abs_le.mp (radius_bound S hq)
      dsimp [b] at h
      rw [ht_sub]
      linarith [hM _ (mem_range_self r),hh.2]
    rw [ht_sub,← add_sub_assoc] at hcut
    simp only [ht_sub,← add_sub_assoc,hcut,true_and]
    split_ifs <;> norm_num
  apply (finite_iUnion fun i => (η i).support.finite_toSet.biUnion fun q _ =>
    (halfSeriesFinite S F A i (b-ht S q)).image (fun z => z+q)).subset
  intro p hp
  have hb := below hp
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨q,hq,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨q,hq,p-q,⟨by rw [ht_sub]; linarith,
    right_ne_zero_of_mul hn⟩,sub_add_cancel _ _⟩⟩

private theorem ht_step (i : Fin d) : ht S (step i) = S.h i := by
  simp [ht,height,step,Pi.single_apply,mul_ite]

private theorem row_flux (P : Hull S.σ S.h) (c s : ℝ) (hc : c ∈ vertices P.1) :
    (∑ i, if c ≤ s-S.h i ∧ (s-S.h i,i) ∈ P.1 then (1:ℚ) else 0) -
    (∑ i, if c ≤ s ∧ (s,i) ∈ P.1 then (1:ℚ) else 0) = if s=c then -1 else 0 := by
  classical
  obtain ⟨x,o,hl⟩ := P.2
  rw [hl] at hc ⊢
  let v (k : ℤ) := start S.h x.1 k-o
  have hm : StrictMono v := fun _ _ h => sub_lt_sub_right (start_mono S x.1 h) o
  have hsuc (k : ℤ) : v (k+1) = v k + S.h (x.1 k) := by dsimp [v]; rw [start_succ]; ring
  obtain ⟨_,m,hc⟩ := hc
  change (c,_) = (v m,_) at hc
  have hc' := congrArg Prod.fst hc
  change c = v m at hc'
  subst c
  by_cases hv : ∃ n, s = v n
  · obtain ⟨n,rfl⟩ := hv
    have same (i : Fin d) : (v n,i) ∈ layout S.h x.1 o ↔ i = x.1 n := by
      refine ⟨?_,fun h => ⟨n,Prod.ext rfl h⟩⟩
      rintro ⟨k,hk⟩
      have hk' : n=k := hm.injective (congrArg Prod.fst hk)
      simpa [hk'] using congrArg Prod.snd hk
    have prev (i : Fin d) :
        v m ≤ v n-S.h i ∧ (v n-S.h i,i) ∈ layout S.h x.1 o ↔ i = x.1 (n-1) ∧ m < n := by
      constructor
      · rintro ⟨hle,k,hk⟩
        have h₁ : v n-S.h i = v k := congrArg Prod.fst hk
        have h₂ : i = x.1 k := congrArg Prod.snd hk
        have hh : n=k+1 := hm.injective (by rw [hsuc,← h₂]; linarith)
        have hmk := hm.le_iff_le.mp (hle.trans_eq h₁)
        exact ⟨by simpa [hh] using h₂,by omega⟩
      · rintro ⟨rfl,hmn⟩
        have he : v n-S.h (x.1 (n-1)) = v (n-1) := by
          have hh := hsuc (n-1); rw [sub_add_cancel] at hh; linarith
        exact ⟨he ▸ hm.monotone (by omega),n-1,Prod.ext he rfl⟩
    simp_rw [prev,same,hm.le_iff_le]
    simp only [hm.injective.eq_iff]
    rcases lt_trichotomy n m with hn | rfl | hn <;> simp [*,le_of_lt, not_le_of_gt,ne_of_gt,ne_of_lt]
  · have noend (i : Fin d) : (s-S.h i,i) ∉ layout S.h x.1 o := by
      rintro ⟨k,hk⟩
      have h₁ : s-S.h i = v k := congrArg Prod.fst hk
      have h₂ : i = x.1 k := congrArg Prod.snd hk
      apply hv ⟨k+1,?_⟩
      rw [hsuc,← h₂]; linarith
    have nostart (i : Fin d) : (s,i) ∉ layout S.h x.1 o := fun ⟨k,hk⟩ => hv ⟨k,congrArg Prod.fst hk⟩
    simp [noend,nostart,show s ≠ v m from fun h => hv ⟨m,h⟩]

private theorem boundary_half (F : Family S) (A : Cuts S F) (p : Lattice d) :
    applySeries boundaryRow (halfSeries S F A) p =
      (-(∑ r, mon (liftAt S A.base (A.cut r))) : Laurent d) p := by
  classical
  let B : FamilyPair S := ⟨F,F,rfl⟩
  have ho : ∃ r, A.base ∈ vertices (rowTiles S B 0 r) := by
    obtain ⟨r,hr⟩ := A.isBase
    exact ⟨(false,r),hr⟩
  have he (r) : ht S (liftAt S A.base (A.cut r)) = A.cut r-A.base :=
    (liftData S B _ ho).1 (false,r) _ (A.isVertex r)
  have hc (r) : liftAt S A.base (A.cut r) = p ↔ A.base+ht S p = A.cut r := by
    rw [← (ht_injective S).eq_iff,he]
    constructor <;> intro h <;> linarith
  change ∑ i, conv (mon (step i)-1) (halfSeries S F A i) p = _
  simp_rw [conv_sub]
  have hmon (q : Lattice d) (f : Lattice d → ℚ) : conv (mon q) f p = f (p-q) := by
    rw [show mon q = AddMonoidAlgebra.single q 1 by rfl,conv_single,one_mul]
  simp_rw [show (1 : Laurent d) = mon 0 by rfl,hmon,sub_zero]
  unfold halfSeries
  simp_rw [ht_sub,ht_step,← add_sub_assoc,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  change _ = -(∑ r, mon (liftAt S A.base (A.cut r)) : Laurent d) p
  rw [coeff_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_sub_distrib,row_flux S _ _ _ (A.isVertex r)]
  simp [mon,Finsupp.single_apply,hc,apply_ite]

/-- Lemma 6.5 [le:boundary-terms]. Both finite boundary terms, sign, nonvanishing and final identity. -/
theorem boundaryTerms (η : Chain d) (F : Family S) (A : Cuts S F) (hz : mass S η F = 0) :
    let H := halfSeries S F A
    let Z : Laurent d := -(∑ r, mon (liftAt S A.base (A.cut r)))
    ∃ Y : Laurent d, (∀ p, applySeries η H p = Y p) ∧
      (∀ p, applySeries boundaryRow H p = Z p) ∧ Z ≠ 0 ∧
      applySeries (Z • η - Y • boundaryRow) H = 0 := by
  classical
  let H := halfSeries S F A
  let Z : Laurent d := -(∑ r, mon (liftAt S A.base (A.cut r)))
  let Y : Laurent d := Finsupp.ofSupportFinite _ (finite_weighted_half S η F A hz)
  have hy : ∀ p, applySeries η H p = Y p := fun _ => rfl
  have hb : ∀ p, applySeries boundaryRow H p = Z p := boundary_half S F A
  refine ⟨Y,hy,hb,?_,?_⟩
  · let r : Fin (rank S) := ⟨0,(rankExists S).choose_spec.1⟩
    let q := liftAt S A.base (A.cut r)
    intro he
    have he' := congrArg (fun D : Laurent d => D q) he
    change -(∑ j, mon (liftAt S A.base (A.cut j)) : Laurent d) q = 0 at he'
    rw [coeff_sum,neg_eq_zero] at he'
    have hpos : (0:ℚ) < ∑ j, mon (liftAt S A.base (A.cut j)) q := by
      apply Finset.sum_pos'
      · intro j _; simp [mon,Finsupp.single_apply]; split <;> norm_num
      · exact ⟨r,Finset.mem_univ _,by simp [q,mon]⟩
    exact hpos.ne' he'
  · funext p
    change ∑ i, conv ((Z • η) i - (Y • boundaryRow) i) (H i) p = 0
    simp_rw [conv_sub]
    rw [Finset.sum_sub_distrib]
    change applySeries (Z • η) H p - applySeries (Y • boundaryRow) H p = 0
    rw [series_smul,series_smul,funext hy,funext hb]
    have hconv (D E : Laurent d) : conv D (⇑E) p = (D*E) p := by
      simp only [conv,AddMonoidAlgebra.mul_apply_left,sub_eq_add_neg,add_comm]
    rw [hconv,hconv,mul_comm,sub_self]

private theorem block_snoc (x : ℤ → Fin d) (m : ℤ) (n : ℕ) :
    block x m (n+1) = block x m n ++ [x (m+n)] := by
  simp [block,List.range_succ]

private theorem block_length (x : ℤ → Fin d) (m : ℤ) (n : ℕ) : (block x m n).length = n := by
  simp [block]

private theorem ht_counts (w : List (Fin d)) : ht S (ab w) = lengthH S.h w := by
  induction w with
  | nil => simp [ht,height,ab,lengthH]
  | cons i w ih =>
    have he : ab (i::w) = ab w + step i := by
      funext j
      by_cases he : i=j <;> simp [ab,step,he,Ne.symm]
    rw [he,ht_add,ht_step,ih]
    simp [lengthH,add_comm]

private theorem start_prefix (x : ℤ → Fin d) (m : ℤ) (n : ℕ) :
    start S.h x (m+n) = start S.h x m + lengthH S.h (block x m n) := by
  induction n with
  | zero => simp [block,lengthH]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,start_succ,ih,block_snoc]
    simp [lengthH,add_assoc]

private structure Ray (S : Setting d) where
  seq : Omega S.σ
  first : ℤ
  origin : Lattice d

private def rayWord (r : Ray S) (n : ℕ) := block r.seq.1 r.first n
private def rayLabel (r : Ray S) (n : ℕ) := r.seq.1 (r.first+n)
private def rayPoint (r : Ray S) (n : ℕ) := r.origin + ab (rayWord S r n)

private theorem rays (F : Family S) (A : Cuts S F) :
    ∃ r : Fin (rank S) → Ray S, ∀ a i p,
      (A.cut a ≤ A.base+ht S p ∧ (A.base+ht S p,i) ∈ ((F.1 a).1 0).1) ↔
        ∃ n, p = rayPoint S (r a) n ∧ i = rayLabel S (r a) n := by
  classical
  choose x off layout_eq using fun a => ((F.1 a).1 0).2
  have hm (a) : ∃ m : ℤ, A.cut a = start S.h (x a).1 m-off a := by
    obtain ⟨i,hi⟩ := A.isVertex a
    rw [layout_eq] at hi
    obtain ⟨m,hm⟩ := hi
    exact ⟨m,congrArg Prod.fst hm⟩
  choose m hm using hm
  let B : FamilyPair S := ⟨F,F,rfl⟩
  have ho : ∃ r, A.base ∈ vertices (rowTiles S B 0 r) := by
    obtain ⟨a,ha⟩ := A.isBase
    exact ⟨(false,a),ha⟩
  let r := fun a => (⟨x a,m a,liftAt S A.base (A.cut a)⟩ : Ray S)
  have he (a n) : A.base+ht S (rayPoint S (r a) n) = start S.h (x a).1 (m a+n)-off a := by
    rw [rayPoint,ht_add,ht_counts,start_prefix]
    have h := (liftData S B _ ho).1 (false,a) _ (A.isVertex a)
    dsimp [r,rayWord]
    rw [h,hm]; ring
  refine ⟨r,?_⟩
  intro a i p
  rw [layout_eq]
  constructor
  · rintro ⟨hc,k,hk⟩
    have hs : A.base+ht S p = start S.h (x a).1 k-off a := congrArg Prod.fst hk
    have hmk : m a ≤ k := (start_mono S _).le_iff_le.mp (by linarith [hm a])
    let n := (k-m a).toNat
    have hkn : m a + (n:ℤ) = k := by dsimp [n]; omega
    refine ⟨n,ht_injective S (by linarith [show A.base+ht S (rayPoint S (r a) n) = _ from (he a n).trans (by rw [hkn])]),?_⟩
    change i = (x a).1 (m a+n)
    rw [hkn]; exact congrArg Prod.snd hk
  · rintro ⟨n,rfl,rfl⟩
    rw [he]
    exact ⟨by rw [hm]; exact sub_le_sub_right ((start_mono S _).monotone (by omega)) _,_,rfl⟩

private def grade (u : Fin d → ℤ) : Lattice d →+ ℤ where
  toFun p := ∑ i, u i*p i
  map_zero' := by simp
  map_add' p q := by simp [mul_add,Finset.sum_add_distrib]

private theorem positive_grade (D : Laurent d) :
    ∃ u : Fin d → ℤ, (∀ i, 0 < u i) ∧ Set.InjOn (grade u) D.support := by
  classical
  let enc := fun p : Lattice d => ∑ i : Fin d, Polynomial.monomial i.val (p i)
  have hcoeff (p : Lattice d) (i : Fin d) : (enc p).coeff i = p i := by
    simp [enc,Polynomial.coeff_monomial,Fin.val_inj]
  have avoid (p q : D.support) : ∀ᶠ B : ℤ in atTop, p ≠ q → (enc p).eval B ≠ (enc q).eval B := by
    by_cases h : p=q
    · simp [h]
    have hne : enc p - enc q ≠ 0 := by
      intro he
      apply h
      exact Subtype.ext (funext fun i => (hcoeff _ i).symm.trans
        ((congrArg (fun P : Polynomial ℤ => P.coeff i) (sub_eq_zero.mp he)).trans (hcoeff _ i)))
    obtain ⟨M,hM⟩ := (Polynomial.finite_setOf_isRoot hne).exists_le
    filter_upwards [eventually_gt_atTop M] with B hB _
    intro he
    exact (not_le_of_gt hB) (hM B (by simpa [Polynomial.IsRoot,Polynomial.eval_sub] using sub_eq_zero.mpr he))
  obtain ⟨B,hB,hsep⟩ := ((eventually_gt_atTop (0:ℤ)).and
    (eventually_all.mpr fun p => eventually_all.mpr (avoid p))).exists
  refine ⟨fun i => B^i.val, fun _ => pow_pos hB _, ?_⟩
  intro p hp q hq h
  by_contra hn
  apply hsep ⟨p,hp⟩ ⟨q,hq⟩ (fun he => hn (congrArg Subtype.val he))
  simpa [enc,Polynomial.eval_finset_sum,grade,mul_comm] using h

private theorem grade_succ (u : Fin d → ℤ) (r : Ray S) (n : ℕ) :
    grade u (rayPoint S r (n+1)) = grade u (rayPoint S r n) + u (rayLabel S r n) := by
  have h : ab (rayWord S r (n+1)) = ab (rayWord S r n) + step (rayLabel S r n) := by
    funext j
    simp [rayWord,rayLabel,block_snoc,ab,step,Pi.single_apply,List.count_cons,eq_comm (a := r.seq.1 _) (b := j)]
  rw [rayPoint,h,← add_assoc,map_add]
  simp [rayPoint,grade,step,Pi.single_apply,mul_ite]

private theorem grade_mono {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) (r : Ray S) :
    StrictMono fun n => grade u (rayPoint S r n) :=
  strictMono_nat_of_lt_succ fun n => by rw [grade_succ]; linarith [hu (rayLabel S r n)]

private theorem grade_unbounded {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) (r : Ray S) (N : ℤ) :
    ∃ n, N < grade u (rayPoint S r n) := by
  have h (n : ℕ) : grade u (rayPoint S r 0)+n ≤ grade u (rayPoint S r n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [grade_succ,Nat.cast_succ]; linarith [hu (rayLabel S r n)]
  exact ⟨(N-grade u (rayPoint S r 0)+1).toNat,by have := h (N-grade u (rayPoint S r 0)+1).toNat; omega⟩

private def stop {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) (r : Ray S) (N : ℤ) :=
  Nat.find (grade_unbounded S hu r N)

private theorem before_stop {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) (r : Ray S) (N : ℤ) (n : ℕ) :
    grade u (rayPoint S r n) ≤ N ↔ n < stop S hu r N := by
  constructor
  · intro hn
    by_contra! h
    exact (not_lt_of_ge hn) ((Nat.find_spec (grade_unbounded S hu r N)).trans_le
      ((grade_mono S hu r).monotone h))
  · intro hn
    exact le_of_not_gt (Nat.find_min (grade_unbounded S hu r N) hn)

private def countTo {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) (r : Fin (rank S) → Ray S)
    (i : Fin d) (N : ℤ) : ℚ := ∑ a, ab (rayWord S (r a) (stop S hu (r a) N)) i

private theorem count_prefix (r : Ray S) (i : Fin d) (n : ℕ) :
    (ab (rayWord S r n) i : ℚ) = ∑ k ∈ Finset.range n, if i=rayLabel S r k then 1 else 0 := by
  induction n with
  | zero => simp [rayWord,block,ab]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    simp [rayWord,rayLabel,block_snoc,ab,List.count_cons,eq_comm (a := r.seq.1 _) (b := i)]

private theorem specialized_counts (F : Family S) (A : Cuts S F) (V : Chain d)
    (hv : applySeries V (halfSeries S F A) = 0)
    {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) :
    ∃ r : Fin (rank S) → Ray S, ∀ N : ℤ,
      ∑ i, (V i).sum (fun q a => a * countTo S hu r i (N-grade u q)) = 0 := by
  classical
  obtain ⟨r,hr⟩ := rays S F A
  refine ⟨r,fun N => ?_⟩
  let loc (a : Fin (rank S)) (q : Lattice d) (n : ℕ) := rayPoint S (r a) n + q
  let I (a : Fin (rank S)) (q : Lattice d) := Finset.range (stop S hu (r a) (N-grade u q))
  let T := Finset.univ.biUnion fun i => (V i).support.biUnion fun q =>
    Finset.univ.biUnion fun a => (I a q).image (loc a q)
  have incl (i) (q) (hq : q ∈ (V i).support) (a) : (I a q).image (loc a q) ⊆ T := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨q,hq,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hp⟩⟩⟩
  have bound {p} (hp : p ∈ T) : grade u p ≤ N := by
    obtain ⟨i,_,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q,_,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a,_,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hp
    exact (by dsimp only [loc]; rw [map_add]; linarith [(before_stop S hu (r a) _ n).mpr (Finset.mem_range.mp hn)])
  have coeff (i) (q) (hq : q ∈ (V i).support) :
      ∑ p ∈ T, halfSeries S F A i (p-q) = countTo S hu r i (N-grade u q) := by
    simp only [halfSeries,countTo]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [hr]
    rw [count_prefix]
    let term := fun p : Lattice d => if ∃ n, p-q = rayPoint S (r a) n ∧ i = rayLabel S (r a) n
      then (1:ℚ) else 0
    change ∑ p ∈ T, term p = _
    rw [← Finset.sum_subset (incl i q hq a) (by
      intro p hp hout
      apply if_neg
      rintro ⟨n,hpos,_⟩
      apply hout
      have he : loc a q n = p := by dsimp [loc]; rw [← hpos]; abel
      exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr ((before_stop S hu _ _ _).mp
        (by rw [← hpos,map_sub]; linarith [bound hp])),he⟩)]
    have hinj : Injective (rayPoint S (r a)) := fun _ _ h =>
      (grade_mono S hu (r a)).injective (congrArg (grade u) h)
    rw [Finset.sum_image (show InjOn (loc a q) _ from fun _ _ _ _ h => hinj (add_right_cancel h))]
    apply Finset.sum_congr rfl
    intro n _
    simp [term,loc,hinj.eq_iff]
  calc
    _ = ∑ i, ∑ q ∈ (V i).support, ∑ p ∈ T, V i q * halfSeries S F A i (p-q) := by
      unfold Finsupp.sum
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro q hq
      dsimp only
      rw [← coeff i q hq,Finset.mul_sum]
    _ = ∑ p ∈ T, applySeries V (halfSeries S F A) p := by
      unfold applySeries Finsupp.sum
      conv_lhs => enter [2,i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hv]

/-- Action of a polynomial on cumulative counts by backward integer shifts. -/
private def shifts (f : ℤ → ℚ) (N : ℤ) : Polynomial ℚ →+ ℚ where
  toFun P := P.sum fun k a => a*f (N-k)
  map_zero' := by simp
  map_add' P Q := Polynomial.sum_add_index _ _ _ (by simp) (by intros; rw [add_mul])

private theorem shifts_monomial (f : ℤ → ℚ) (N : ℤ) (k : ℕ) (a : ℚ) :
    shifts f N (Polynomial.monomial k a) = a*f (N-k) :=
  Polynomial.sum_monomial_index a (fun k a => a*f (N-k)) (zero_mul _)

private def shiftRow (P : Fin d → Polynomial ℚ) (f : Fin d → ℤ → ℚ) (N : ℤ) :=
  ∑ i, shifts (f i) N (P i)

private theorem shifted_polynomials (V : Chain d) {i₀ : Fin d} (hV : V i₀ ≠ 0)
    {u : Fin d → ℤ} (hinj : InjOn (grade u) (V i₀).support)
    {f : Fin d → ℤ → ℚ}
    (hv : ∀ N : ℤ, ∑ i, (V i).sum (fun q a => a * f i (N-grade u q)) = 0) :
    ∃ P : Fin d → Polynomial ℚ, P i₀ ≠ 0 ∧ ∀ N, shiftRow P f N = 0 := by
  classical
  obtain ⟨L,hL⟩ := ((Finset.univ.biUnion (fun i => (V i).support)).finite_toSet.image (grade u)).exists_ge
  have hb (i q) (hq : q ∈ (V i).support) : L ≤ grade u q :=
    hL _ ⟨q,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩,rfl⟩
  let e := fun q => (grade u q-L).toNat
  have he (i q) (hq : q ∈ (V i).support) : (e q : ℤ) = grade u q-L := Int.toNat_of_nonneg (sub_nonneg.mpr (hb _ _ hq))
  let P (i) := ∑ q ∈ (V i).support, Polynomial.monomial (e q) (V i q)
  refine ⟨P,?_,fun N => ?_⟩
  · obtain ⟨q,hq⟩ := Finsupp.support_nonempty_iff.mpr hV
    intro hzero
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff (e q)) hzero
    simp only [P,Polynomial.finset_sum_coeff,Polynomial.coeff_zero,Polynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single q] at hc
    · exact (Finsupp.mem_support_iff.mp hq) (by simpa using hc)
    · intro p hp hne
      exact if_neg fun h => hne (hinj hp hq (by have hh := congrArg (fun n : ℕ => (n:ℤ)) h; simpa [he _ _ hp,he _ _ hq] using hh))
    · simp [hq]
  · rw [← hv (N+L)]
    simp only [shiftRow,P,map_sum,shifts_monomial,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro q hq
    rw [he i q hq]; ring_nf

private theorem shifts_X_mul (P : Polynomial ℚ) (f : ℤ → ℚ) (N : ℤ) :
    shifts f N (Polynomial.X * P) = shifts f (N-1) P := by
  conv_lhs => rw [P.as_sum_support,Finset.mul_sum,map_sum]
  conv_rhs => rw [P.as_sum_support,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.X_mul_monomial,shifts_monomial,shifts_monomial]
  push_cast; ring_nf

private theorem cancel_shifts (P : Fin d → Polynomial ℚ) {i₀ : Fin d} (hne : P i₀ ≠ 0)
    {f : Fin d → ℤ → ℚ} (low : ∃ L, ∀ i n, n < L → f i n = 0)
    (hz : ∀ N, shiftRow P f N = 0) :
    ∃ U : Fin d → Polynomial ℚ, (∃ i, (U i).eval 1 ≠ 0) ∧ ∀ N, shiftRow U f N = 0 := by
  classical
  by_cases hn : ∃ i, (P i).eval 1 ≠ 0
  · exact ⟨P,hn,hz⟩
  push_neg at hn
  choose D hD using fun i => Polynomial.dvd_iff_isRoot.mpr (hn i)
  have hD₀ : D i₀ ≠ 0 := by intro h; exact hne (by simp [hD i₀,h])
  have decrease : (D i₀).natDegree < (P i₀).natDegree := by
    rw [hD,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hD₀,Polynomial.natDegree_X_sub_C]
    omega
  apply cancel_shifts D hD₀ low
  have diff (N : ℤ) : shiftRow D f (N-1) = shiftRow D f N := by
    apply sub_eq_zero.mp
    simpa only [shiftRow,hD,sub_mul,map_sub,Polynomial.C_1,one_mul,shifts_X_mul,Finset.sum_sub_distrib] using hz N
  obtain ⟨L,hL⟩ := low
  have zero {N : ℤ} (hN : N < L) : shiftRow D f N = 0 := by
    unfold shiftRow
    apply Finset.sum_eq_zero
    intro i _
    change (D i).sum (fun k a => a*f i (N-k)) = 0
    apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [hL i (N-k) (by omega),mul_zero]
  intro N
  have induction' (k : ℕ) : shiftRow D f (L-1+k) = 0 := by
    induction k with
    | zero => exact zero (by simp)
    | succ k ih =>
      rw [← diff]
      simpa only [Nat.cast_succ,show L-1+((k:ℤ)+1)-1 = L-1+k by ring] using ih
  by_cases hN : N < L
  · exact zero hN
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ N-(L-1)),add_sub_cancel] using induction' (N-(L-1)).toNat
termination_by (P i₀).natDegree

private def meanGrade (u : Fin d → ℤ) := ∑ i, (u i : ℝ)*freq S.ν i

private theorem meanGrade_pos {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) : 0 < meanGrade S u := by
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (by exact_mod_cast hu i) (lt_of_le_of_ne (ENNReal.toReal_nonneg)
      ((independent S).2.1.ne_zero i).symm)
  · exact ⟨⟨0,by have := S.two; omega⟩,Finset.mem_univ _⟩

private theorem ray_balance (r : Ray S) :
    ∃ B : ℝ, ∀ n i, |(ab (rayWord S r n) i : ℝ) - n*freq S.ν i| ≤ B := by
  obtain ⟨B,hB⟩ := balance S
  refine ⟨B,fun n i => ?_⟩
  have hw : (rayWord S r n).length = n := block_length _ _ _
  have legal : Legal S.σ (rayWord S r n) := ⟨_,r.seq.2,r.first,by rw [hw]; rfl⟩
  have h := (coordinate_bound _ i).trans ((hB _ legal).2.1)
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hw] using h

private theorem grade_error (u : Fin d → ℤ) (r : Ray S) :
    ∃ E : ℝ, ∀ n, |(grade u (rayPoint S r n) : ℝ) - n*meanGrade S u| ≤ E := by
  obtain ⟨B,hB⟩ := ray_balance S r
  refine ⟨|(grade u r.origin : ℝ)| + ∑ i, |(u i:ℝ)| * B,fun n => ?_⟩
  have he : (grade u (rayPoint S r n) : ℝ) - n*meanGrade S u =
      (grade u r.origin : ℝ) + ∑ i, (u i : ℝ)*((ab (rayWord S r n) i : ℝ)-n*freq S.ν i) := by
    simp [rayPoint,grade,meanGrade,Finset.mul_sum,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_add,mul_left_comm]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB n i) (abs_nonneg _)

private theorem bounded_ratio {f : ℕ → ℝ} {a B : ℝ} (h : ∀ n, |f n-(n:ℝ)*a| ≤ B) :
    Tendsto (fun n : ℕ => f n/n) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat B)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [norm_norm,Real.norm_eq_abs,show f n/n-a = (f n-n*a)/n by field_simp,
    abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h n) hp.le

private theorem ray_density {u : Fin d → ℤ} (hu : ∀ i, 0 < u i)
    (r : Ray S) (i : Fin d) (k : ℕ) :
    Tendsto (fun n : ℕ => (ab (rayWord S r (stop S hu r ((n:ℤ)-k))) i : ℝ)/n)
      atTop (𝓝 (freq S.ν i/meanGrade S u)) := by
  let α := meanGrade S u
  have hα : 0 < α := meanGrade_pos S hu
  obtain ⟨E,hE⟩ := grade_error S u r
  obtain ⟨B,hB⟩ := ray_balance S r
  obtain ⟨M,hM⟩ := (Set.finite_range u).exists_le
  let s (n : ℕ) := stop S hu r ((n:ℤ)-k)
  let K := |E| + |(M:ℝ)| + |(grade u (rayPoint S r 0) : ℝ)| + k + 1
  have hstop (n : ℕ) : |(s n:ℝ)*α-n| ≤ K := by
    have hh := abs_le.mp (hE (s n))
    have hlo : (n:ℤ)-k < grade u (rayPoint S r (s n)) := Nat.find_spec (grade_unbounded S hu r ((n:ℤ)-k))
    have hhi : grade u (rayPoint S r (s n)) ≤ max (grade u (rayPoint S r 0)) ((n:ℤ)-k+M) := by
      cases h : s n with
      | zero => exact le_max_left _ _
      | succ m =>
        have hb := (before_stop S hu r ((n:ℤ)-k) m).mpr (show m < s n by omega)
        rw [grade_succ]
        exact (add_le_add hb (hM _ (mem_range_self _))).trans (le_max_right _ _)
    change |(s n:ℝ)*meanGrade S u-n| ≤ _
    dsimp only [K]
    rw [abs_le]
    have hlow : (n:ℝ)-k < (grade u (rayPoint S r (s n)):ℝ) := by exact_mod_cast hlo
    rcases le_max_iff.mp hhi with hb | hb
    · have hhigh : (grade u (rayPoint S r (s n)):ℝ) ≤ grade u (rayPoint S r 0) := by exact_mod_cast hb
      constructor <;> linarith [le_abs_self E,le_abs_self (grade u (rayPoint S r 0):ℝ),
        abs_nonneg (M:ℝ), abs_nonneg (grade u (rayPoint S r 0):ℝ), Nat.cast_nonneg (α := ℝ) n]
    · have hhigh : (grade u (rayPoint S r (s n)):ℝ) ≤ (n:ℝ)-k+M := by exact_mod_cast hb
      constructor <;> linarith [le_abs_self E,le_abs_self (M:ℝ),abs_nonneg (M:ℝ),
        abs_nonneg (grade u (rayPoint S r 0):ℝ)]
  apply bounded_ratio (B := B + K*|freq S.ν i/α|)
  intro n
  let f := freq S.ν i
  have he : (ab (rayWord S r (s n)) i : ℝ) - n*(f/α) =
      ((ab (rayWord S r (s n)) i : ℝ)-s n*f) + ((s n:ℝ)*α-n)*(f/α) := by field_simp; ring
  rw [show (ab (rayWord S r (stop S hu r ((n:ℤ)-k))) i : ℝ)-n*(freq S.ν i/meanGrade S u) = _ from he]
  exact (abs_add_le _ _).trans (add_le_add (hB _ _) (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hstop n) (abs_nonneg _)))

private theorem count_density {u : Fin d → ℤ} (hu : ∀ i, 0 < u i) (r : Fin (rank S) → Ray S)
    (i : Fin d) (k : ℕ) :
    Tendsto (fun n : ℕ => (countTo S hu r i ((n:ℤ)-k) : ℝ)/n)
      atTop (𝓝 ((rank S : ℝ)*(freq S.ν i/meanGrade S u))) := by
  simpa [countTo,Finset.sum_div] using
    (tendsto_finset_sum Finset.univ fun a _ => ray_density S hu (r a) i k)

/-- Lemma 6.6 [le:onesided]. No nonzero Laurent-polynomial row relation. -/
theorem oneSided (F : Family S) (A : Cuts S F) (V : Chain d)
    (hv : applySeries V (halfSeries S F A) = 0) : V = 0 := by
  classical
  by_contra hn
  obtain ⟨i₀,hi₀⟩ : ∃ i, V i ≠ 0 := by by_contra! h; exact hn (funext h)
  obtain ⟨u,hu,hinj⟩ := positive_grade (V i₀)
  obtain ⟨r,hr⟩ := specialized_counts S F A V hv hu
  let f := countTo S hu r
  obtain ⟨P,hP,hz⟩ := shifted_polynomials V hi₀ hinj hr
  have low : ∃ L, ∀ i n, n < L → f i n = 0 := by
    obtain ⟨L,hL⟩ := (Set.finite_range (fun a => grade u (rayPoint S (r a) 0))).exists_ge
    refine ⟨L,fun i n hn => ?_⟩
    unfold f countTo
    apply Finset.sum_eq_zero
    intro a _
    have he : stop S hu (r a) n = 0 := (Nat.find_eq_zero (grade_unbounded S hu (r a) n)).mpr (hn.trans_le (hL _ (mem_range_self a)))
    simp [he,rayWord,ab,block]
  obtain ⟨U,⟨j,hj⟩,hU⟩ := cancel_shifts P hP low hz
  let c := (rank S : ℝ)/meanGrade S u
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (rankExists S).choose_spec.1.ne') (meanGrade_pos S hu).ne'
  let term (i : Fin d) (k : ℕ) (n : ℕ) := ((U i).coeff k : ℝ)*((f i ((n:ℤ)-k):ℝ)/n)
  have lim (i k) : Tendsto (term i k) atTop (𝓝 (((U i).coeff k : ℝ)*(c*freq S.ν i))) := by
    have h := (count_density S hu r i k).const_mul ((U i).coeff k : ℝ)
    convert h using 2
    dsimp [c,term,f]
    ring
  have allLim := tendsto_finset_sum Finset.univ (fun i _ =>
    tendsto_finset_sum (U i).support (fun k _ => lim i k))
  have hzsum (n : ℕ) : ∑ i, ∑ k ∈ (U i).support, term i k n = 0 := by
    have he := congrArg (fun z : ℚ => (z:ℝ)/(n:ℝ)) (hU n)
    simpa [shiftRow,shifts,Polynomial.sum,f,Finset.sum_div,term,mul_div_assoc] using he
  simp_rw [hzsum] at allLim
  have ht := tendsto_nhds_unique allLim (tendsto_const_nhds (x := (0:ℝ)))
  have eval (i : Fin d) : (((U i).eval (1 : ℚ) : ℚ) : ℝ) = ∑ k ∈ (U i).support, ((U i).coeff k : ℝ) := by
    simp [Polynomial.eval_eq_sum,Polynomial.sum]
  have hrel : ∑ i, (U i).eval 1 • freq S.ν i = 0 := by
    apply (mul_eq_zero.mp (show c * (∑ i, (U i).eval 1 • freq S.ν i) = 0 from ?_)).resolve_left hc
    rw [← ht]
    simp only [Rat.smul_def,eval,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact hj (Fintype.linearIndependent_iff.mp (independent S).2.1 _ hrel j)

private theorem polynomial_relation (η : Chain d) (ha : Annihilates S η) :
    ∃ Z Y : Laurent d, Z ≠ 0 ∧ Z • η = Y • boundaryRow := by
  obtain ⟨F,_⟩ := phase_onto S 0
  choose v hv using fun r => vertex_exists S ((F.1 r).1 0)
  let r : Fin (rank S) := ⟨0,(rankExists S).choose_spec.1⟩
  let A : Cuts S F := ⟨v r,⟨r,hv r⟩,v,hv⟩
  obtain ⟨Y,_,_,hZ,hrel⟩ := boundaryTerms S η F A (descent S η ha F)
  exact ⟨_,Y,hZ,sub_eq_zero.mp (oneSided S F A _ hrel)⟩

private def rowForm (g : Fin d → RatFuncField d) :
    (Fin d → RatFuncField d) →ₗ[RatFuncField d] RatFuncField d where
  toFun x := ∑ i, g i*x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum,mul_left_comm]

private theorem coordinate_form (f : (Fin d → RatFuncField d) →ₗ[RatFuncField d] RatFuncField d)
    (x : Fin d → RatFuncField d) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  classical
  calc
    _ = ∑ i, f (Pi.single i (x i)) := by rw [← map_sum,Finset.univ_sum_single]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (x i) = x i • (1 : RatFuncField d) by simp,Pi.single_smul,map_smul]
      simp [mul_comm]

/-- Lemma 6.1 [le:span]. Equality over the fraction field, with the full boundary kernel. -/
theorem spanCycles :
    (↑(Submodule.span (RatFuncField d) (rationalize '' differences S)) :
      Set (Fin d → RatFuncField d)) = {c | ∑ i, rationalize boundaryRow i * c i = 0} := by
  classical
  let K := RatFuncField d
  let emb := algebraMap (Laurent d) K
  have inj : Injective emb := IsFractionRing.injective _ _
  let W := Submodule.span K (rationalize '' differences S)
  have incl : W ≤ LinearMap.ker (rowForm (rationalize (boundaryRow (d := d)))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    change ∑ i, emb (boundaryRow i) * emb (v i) = 0
    simpa only [boundary,pairRow,map_sum,map_mul,map_zero] using congrArg emb (differenceBoundary S v hv)
  ext x
  constructor
  · exact fun hx => incl hx
  intro hx
  change ∑ i, emb (boundaryRow i)*x i = 0 at hx
  by_contra hout
  obtain ⟨f,hfx,hker⟩ := Submodule.exists_le_ker_of_notMem (p := W) hout
  let g := fun i : Fin d => f (Pi.single i 1)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Laurent d)) Finset.univ g
  choose η hη using fun i => hb i (Finset.mem_univ _)
  have he (i) : emb (η i) = emb (b : Laurent d)*g i := by simpa only [emb,Algebra.smul_def] using hη i
  have ha : Annihilates S η := by
    intro v hv
    apply inj
    have hz : f (rationalize v) = 0 := hker (Submodule.subset_span ⟨v,hv,rfl⟩)
    rw [coordinate_form] at hz
    change ∑ i, g i*emb (v i) = 0 at hz
    simp only [pairRow,map_sum,map_mul,he,mul_assoc,← Finset.mul_sum,hz,mul_zero,map_zero]
  obtain ⟨Z,Y,hZ,hr⟩ := polynomial_relation S η ha
  have coeff (i) : emb Z * (emb (b : Laurent d)*g i) = emb Y * emb (boundaryRow i) := by
    rw [← he]
    exact (map_mul emb _ _).symm.trans ((congrArg emb (congrFun hr i)).trans (map_mul emb _ _))
  have hz : emb Z * (emb (b : Laurent d)*f x) = 0 := by
    rw [coordinate_form]
    change emb Z * (emb (b : Laurent d) * ∑ i, g i * x i) = 0
    calc
      _ = ∑ i, (emb Z * (emb (b : Laurent d)*g i))*x i := by rw [Finset.mul_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = emb Y * (∑ i, emb (boundaryRow i)*x i) := by rw [Finset.mul_sum]; simp only [coeff,mul_assoc]
      _ = 0 := by rw [hx,mul_zero]
  exact (mul_ne_zero ((map_ne_zero_iff emb inj).mpr hZ)
    (mul_ne_zero ((map_ne_zero_iff emb inj).mpr (nonZeroDivisors.ne_zero b.2)) hfx)) hz

end Pisot
