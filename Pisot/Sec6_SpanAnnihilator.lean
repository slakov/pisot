import Pisot.Sec5_LatticeCycles
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma

noncomputable section
namespace Pisot
open Set Function Topology
variable {d : ℕ} (S : Setting d)
/-- §5–6, Lemma 6.1 [le:span]. Rational function field of the lattice group algebra. -/
abbrev RatFuncField (d : ℕ) := FractionRing (Laurent d)
/-- §6, Lemma 6.1 [le:span]. Coordinatewise inclusion in the fraction field. -/
def rationalize (c : Chain d) : Fin d → RatFuncField d := fun i => algebraMap _ _ (c i)
/-- §6 after Lemma 6.1 [le:span]. Full fraction-field annihilator. -/
def annihilator : Set (Fin d → RatFuncField d) :=
  {η | ∀ c ∈ differences S, ∑ i, η i * rationalize c i = 0}
/-- Lemma 6.1 [le:span]. Equality over the fraction field, with the full boundary kernel. -/
theorem spanCycles :
    (↑(Submodule.span (RatFuncField d) (rationalize '' differences S)) :
      Set (Fin d → RatFuncField d)) = {c | ∑ i, rationalize boundaryRow i * c i = 0} := by sorry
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
/-- Lemma 6.2 [le:weighted-factor]. Continuous equivariant factor on the actual solenoid. -/
theorem weightedFactor (η : Chain d) (ha : Annihilates S η) :
    ∃ Q : solenoid S → PointMeasure, Continuous Q ∧
      (∀ (F : Family S) (y : solenoid S), familyPhase S F = y.1 → mass S η F = (Q y).1) ∧
      (∀ (y z : solenoid S) t, z.1 = y.1-flowline S t → ∀ x, (Q z).1 x = (Q y).1 (x+t)) ∧
      FiniteRecords Q := by sorry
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

private theorem boundedAtomGaps (hd : DenseRange ξ) (hq : Continuous Q)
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
    (fun t => hU.preimage (continuous_id.sub continuous_const)) (by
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
  clear hc -- Only density and the translation identity are needed.
  by_cases hall : ∀ y, (Q y).1 = 0
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨y₀, hn⟩ := hall
  obtain ⟨x₀, hx⟩ : ∃ x, (Q y₀).1 x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨L, hL, hgap⟩ := boundedAtomGaps hd hq he hx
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

/-- Lemma 6.4 [le:descent]. Every weight vanishes in every family. -/
theorem descent (η : Chain d) (ha : Annihilates S η) (F : Family S) : mass S η F = 0 := by sorry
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
    {p | ht S p ≤ b ∧ halfSeries S F A i p ≠ 0}.Finite := by sorry
/-- Lemma 6.5 [le:boundary-terms]. Both finite boundary terms, sign, nonvanishing and final identity. -/
theorem boundaryTerms (η : Chain d) (F : Family S) (A : Cuts S F) (hz : mass S η F = 0) :
    let H := halfSeries S F A
    let Z : Laurent d := -(∑ r, mon (liftAt S A.base (A.cut r)))
    ∃ Y : Laurent d, (∀ p, applySeries η H p = Y p) ∧
      (∀ p, applySeries boundaryRow H p = Z p) ∧ Z ≠ 0 ∧
      applySeries (Z • η - Y • boundaryRow) H = 0 := by sorry
/-- Lemma 6.6 [le:onesided]. No nonzero Laurent-polynomial row relation. -/
theorem oneSided (F : Family S) (A : Cuts S F) (V : Chain d)
    (hv : applySeries V (halfSeries S F A) = 0) : V = 0 := by sorry
end Pisot
