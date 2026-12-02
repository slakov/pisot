import Pisot.Sec3_TilingsPhases

noncomputable section
namespace Pisot
open Set MeasureTheory Filter Function Topology
variable {d : ℕ} (S : Setting d)
/-- §4, Lemma 4.1 [le:families]. No shared ground tile at any forward depth. -/
def DisjointHist (P Q : History S) := ∀ k : ℕ,
  Disjoint (((forward S)^[k] P).1 0).1 (((forward S)^[k] Q).1 0).1
/-- §4, Lemma 4.1 [le:families]. A candidate tuple before maximizing the common-phase multiplicity. -/
def Eligible {n : ℕ} (F : Fin n → History S) :=
  (∀ a b, phase S (F a) = phase S (F b)) ∧ ∀ a b, a ≠ b → DisjointHist S (F a) (F b)
private theorem cover_exists (P : History S) (x : ℝ) :
    ∃ e ∈ (P.1 0).1, covers S.h e x := by
  obtain ⟨s,hs⟩ := (markedData S P x 0).1
  obtain ⟨e,he,h,_⟩ := (show s ∈ superStarts S P x 0 by rw [hs]; exact mem_singleton _)
  exact ⟨e,he,by simpa using h⟩

private theorem finite_offsets :
    ∀ R : ℝ, 0 < R → ∃ F : Finset ℝ, ∀ P Q, phase0 S P = phase0 S Q →
    ∀ v ∈ vertices (P.1 0).1, ∀ w ∈ vertices (Q.1 0).1, |v-w| ≤ R → v-w ∈ F := by
  obtain ⟨θ,hθ⟩ := contraction S
  obtain ⟨C,hC⟩ := transverse S θ hθ
  exact (samePhase S θ C hC).2.1

/-- §4 paragraph before Lemma 4.1 [le:families]. The global maximum is positive and attained. -/
theorem rankExists : ∃ r : ℕ, 0 < r ∧ IsGreatest {n | ∃ F : Fin n → History S, Eligible S F} r := by
  classical
  let L := ∑ i, S.h i
  have bound (i : Fin d) : S.h i ≤ L :=
    Finset.single_le_sum (f := S.h) (fun j _ => (S.hl.1 j).le) (Finset.mem_univ i)
  have hL : 0 < L := (S.hl.1 ⟨0,by have := S.two; omega⟩).trans_le (bound _)
  obtain ⟨A,hA⟩ := finite_offsets S L hL
  let sizes := {n | ∃ F : Fin n → History S, Eligible S F}
  have one : 1 ∈ sizes := by
    obtain ⟨P,hP⟩ := (show (0 : ℕ → Torus d) ∈ range (phase S) by rw [(phaseMap S).2.1]; exact (solenoid S).zero_mem)
    exact ⟨fun _ => P,fun _ _ => rfl,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have hb : BddAbove sizes := by
    refine ⟨A.card*d,?_⟩
    rintro n ⟨F,hF⟩
    by_cases hn : n = 0
    · simp [hn]
    let j : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    choose e he hc using fun i => cover_exists S (F i) 0
    have mem (i) : (e i).1 - (e j).1 ∈ A := by
      apply hA _ _ (congrFun (hF.1 i j) 0) _ ⟨_,he i⟩ _ ⟨_,he j⟩
      have ⟨hi,hi'⟩ := hc i
      have ⟨hj,hj'⟩ := hc j
      rw [abs_le]
      constructor <;> linarith [bound (e i).2,bound (e j).2]
    let code (i : Fin n) : A × Fin d := (⟨_,mem i⟩,(e i).2)
    have inj : Function.Injective code := by
      intro i k h
      by_contra hik
      have heq : e i = e k := Prod.ext (sub_left_inj.mp (congrArg (fun z : A × Fin d => z.1.val) h))
        (congrArg (fun z : A × Fin d => z.2) h)
      exact Set.disjoint_left.mp (hF.2 i k hik 0) (he i) (heq ▸ he k)
    simpa using Fintype.card_le_of_injective code inj
  obtain ⟨r,hr⟩ := hb.exists_isGreatest_of_nonempty ⟨_,one⟩
  exact ⟨r,hr.2 one,hr⟩
/-- §4, Lemma 4.1 [le:families]. Global rank; a witnessed maximum, independent of phase. -/
def rank := (rankExists S).choose
/-- §4, Lemma 4.1 [le:families]. Ordered maximal tuple with the product subspace topology. -/
abbrev Family := {F : Fin (rank S) → History S // Eligible S F}
/-- §4, Lemma 4.1 [le:families]. Common phase, evaluated at the first row of the nonempty tuple. -/
def familyPhase (F : Family S) := phase S (F.1 ⟨0,(rankExists S).choose_spec.1⟩)
private theorem eligible_closed (n : ℕ) : IsClosed {F : Fin n → History S | Eligible S F} := by
  letI := (hullData S).2.1
  letI := (hullData S).1
  letI : SecondCountableTopology (Hull S.σ S.h) := inferInstance
  letI : SecondCountableTopology (ℕ → Hull S.σ S.h) := inferInstance
  letI : SecondCountableTopology (History S) := Topology.IsInducing.subtypeVal.secondCountableTopology
  apply isSeqClosed_iff_isClosed.mp
  intro F G hF hG
  have lim (i : Fin n) := (tendsto_pi_nhds.mp hG) i
  constructor
  · intro i j
    exact tendsto_nhds_unique_of_eventuallyEq (((phaseMap S).1.tendsto _).comp (lim i))
      (((phaseMap S).1.tendsto _).comp (lim j)) (.of_forall fun n => (hF n).1 i j)
  · intro i j hij k
    apply Set.disjoint_left.mpr
    intro e hi hj
    obtain ⟨θ,hθ⟩ := contraction S
    obtain ⟨C,hC⟩ := transverse S θ hθ
    obtain ⟨s,_,hs⟩ := (samePhase S θ C hC).2.2 _ _ _ _ (lim i) (lim j)
      (fun n => (hF n).1 i j) (.ofNat k) e ⟨hi,hj⟩
    obtain ⟨n,hn⟩ := hs.exists
    exact Set.disjoint_left.mp ((hF n).2 i j hij k) hn.1 hn.2

private theorem forward_move_ground (P : History S) (t : ℝ) (k : ℕ) :
    (((forward S)^[k] (moveH S t P)).1 0) = flow (S.ρ^k*t) ((((forward S)^[k] P).1 0)) := by
  induction k with
  | zero => simp [moveH]
  | succ k ih =>
    simp only [iterate_succ_apply']
    change infl S _ = flow _ (infl S _)
    rw [ih]
    unfold infl
    rw [(parents S).choose_spec.2.2.2]
    congr 1
    rw [pow_succ]; ring

private theorem eligible_move {n} {F : Fin n → History S} (h : Eligible S F) (t : ℝ) :
    Eligible S (fun i => moveH S t (F i)) := by
  refine ⟨fun i j => by simp only [(phaseMap S).2.2.1,h.1 i j],?_⟩
  intro i j hij k
  rw [forward_move_ground,forward_move_ground]
  exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (h.2 i j hij k) hi hj

private theorem eligible_forward {n} {F : Fin n → History S} (h : Eligible S F) :
    Eligible S (fun i => forward S (F i)) :=
  ⟨fun i j => by simp only [(phaseMap S).2.2.2.1,h.1 i j], fun i j hij k => h.2 i j hij (k+1)⟩

private theorem eligible_parent {n} {F : Fin n → History S} (h : Eligible S F) :
    Eligible S (fun i => parentH S (F i)) := by
  constructor
  · intro i j
    funext k
    exact congrFun (h.1 i j) (k+1)
  · intro i j hij k
    cases k with
    | succ k => simpa only [iterate_succ_apply,(historyData S).2.2.2.2 _] using h.2 i j hij k
    | zero =>
      apply Set.disjoint_left.mpr
      intro e hi hj
      have child (P : History S) (he : e ∈ (P.1 1).1) {t} (ht : t ∈ tagged S.h (S.σ.word e.2)) :
          (S.ρ*e.1+t.2,t.1) ∈ (P.1 0).1 := by
        rw [← P.2 0]
        rw [show (infl S (P.1 1)).1 = _ from (parents S).choose_spec.1 _]
        exact ⟨e,he,t,ht,rfl⟩
      obtain ⟨a,w,hw⟩ := List.exists_cons_of_ne_nil (S.σ.nonempty e.2)
      have ht : (a,0) ∈ tagged S.h (S.σ.word e.2) := by
        rw [hw]; simp [tagged,List.zipIdx_cons,lengthH]
      exact Set.disjoint_left.mp (h.2 i j hij 0) (child _ hi ht) (child _ hj ht)

private theorem eligible_iter {n} (f : History S → History S)
    (hf : ∀ F : Fin n → History S, Eligible S F → Eligible S (fun i => f (F i)))
    (F : Fin n → History S) (h : Eligible S F) (k : ℕ) :
    Eligible S (fun i => f^[k] (F i)) := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [iterate_succ_apply'] using hf _ ih

/-- Lemma 4.1 [le:families]. Compactness, invariance in both directions, and full phase range. -/
theorem families : IsCompact {F : Fin (rank S) → History S | Eligible S F} ∧
    (∀ F : Family S, (∀ t, Eligible S (fun i => moveH S t (F.1 i))) ∧
      ∀ k : ℤ, Eligible S (fun i => atDepth S k (F.1 i))) ∧
    range (familyPhase S) = solenoid S := by
  letI := (historyData S).1
  have hc := (eligible_closed S (rank S)).isCompact
  letI : CompactSpace (Family S) := isCompact_iff_compactSpace.mp hc
  refine ⟨hc,fun F => ⟨eligible_move S F.2,?_⟩,?_⟩
  · intro k
    cases k with
    | ofNat k => exact eligible_iter S _ (fun _ => eligible_forward S) _ F.2 k
    | negSucc k => exact eligible_iter S _ (fun _ => eligible_parent S) _ F.2 (k+1)
  · have c : Continuous (familyPhase S) := (phaseMap S).1.comp ((continuous_apply _).comp continuous_subtype_val)
    have mem (F : Family S) : familyPhase S F ∈ solenoid S := by
      change familyPhase S F ∈ (solenoid S : Set _)
      rw [← (phaseMap S).2.1]; exact ⟨_,rfl⟩
    apply Subset.antisymm (range_subset_iff.mpr mem)
    obtain ⟨G,hG⟩ := (rankExists S).choose_spec.2.1
    let F : Family S := ⟨G,hG⟩
    rw [← (phaseMap S).2.2.2.2 _ (mem F)]
    apply closure_minimal _ (isCompact_range c).isClosed
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨_,eligible_move S F.2 t⟩,(phaseMap S).2.2.1 _ t⟩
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


private theorem tile_geometry (P : Hull S.σ S.h) {e : ℝ × Fin d} (he : e ∈ P.1) :
    e.1 + S.h e.2 ∈ vertices P.1 ∧
    ∀ f ∈ P.1, f = e ∨ f.1 + S.h f.2 ≤ e.1 ∨ e.1 + S.h e.2 ≤ f.1 := by
  obtain ⟨x,r,hP⟩ := P.2
  rw [hP] at he ⊢
  obtain ⟨i,rfl⟩ := he
  constructor
  · exact ⟨x.1 (i+1),i+1,Prod.ext (by dsimp; rw [start_succ]; ring) rfl⟩
  · rintro f ⟨j,rfl⟩
    rcases lt_trichotomy j i with h|rfl|h
    · right; left
      have := (start_mono S x).monotone (show j+1 ≤ i by omega)
      rw [start_succ] at this
      dsimp; linarith
    · exact Or.inl rfl
    · right; right
      have := (start_mono S x).monotone (show i+1 ≤ j by omega)
      rw [start_succ] at this
      dsimp; linarith

private theorem row_phase (B : FamilyPair S) (i : Row S) :
    phase S (rowHist S B i) = familyPhase S B.left := by
  rcases i with ⟨_|_,i⟩
  · exact B.left.2.1 _ _
  · exact (B.right.2.1 _ _).trans B.same.symm

private theorem cell_cover {B : FamilyPair S} {k} {l u : ℝ} (hc : Cell S B k l u)
    (i : Row S) {x} (hx : x ∈ Ioo l u) :
    ∃ e ∈ rowTiles S B k i, e.1 ≤ l ∧ u ≤ e.1+S.h e.2 ∧ seen S B k i x = {e} := by
  obtain ⟨e,he,hx₁,hx₂⟩ := cover_exists S ((forward S)^[k] (rowHist S B i)) x
  have geom := tile_geometry S _ he
  have ex (v : ℝ) (hv : v ∈ vertices (rowTiles S B k i)) : v ∉ Ioo l u :=
    fun h => Set.disjoint_left.mp hc.2.2.2 h (mem_iUnion.mpr ⟨i,hv⟩)
  have hl : e.1 ≤ l := le_of_not_gt fun h => ex _ ⟨_,he⟩ ⟨h,hx₁.trans_lt hx.2⟩
  have hu : u ≤ e.1+S.h e.2 := le_of_not_gt fun h => ex _ geom.1 ⟨hx.1.trans hx₂,h⟩
  refine ⟨e,he,hl,hu,?_⟩
  ext f
  constructor
  · rintro ⟨hf,ha,hb⟩
    rcases geom.2 _ hf with H|H|H
    · exact H
    · linarith
    · linarith
  · rintro rfl
    exact ⟨he,hx₁,hx₂⟩

private theorem max_bound (i : Fin d) : S.h i ≤ maxTile S :=
  Finset.le_sup' S.h (Finset.mem_univ i)

private theorem cell_length_bound {B : FamilyPair S} {k l u} (hc : Cell S B k l u) :
    u-l ≤ maxTile S := by
  let i : Fin (rank S) := ⟨0,(rankExists S).choose_spec.1⟩
  obtain ⟨e,_,h₁,h₂,_⟩ := cell_cover S hc (false,i) (show (l+u)/2 ∈ Ioo l u from ⟨by linarith [hc.1],by linarith [hc.1]⟩)
  linarith [max_bound S e.2]

private theorem cell_offsets {B : FamilyPair S} {l u} (hc : Cell S B 0 l u)
    {A : Finset ℝ} (hA : ∀ P Q, phase0 S P = phase0 S Q →
    ∀ v ∈ vertices (P.1 0).1, ∀ w ∈ vertices (Q.1 0).1,
    |v-w| ≤ maxTile S → v-w ∈ A) :
    u-l ∈ A ∧ ∀ i, ∃ t ∈ A, ∃ a : Fin d, (config S B 0 l u).2 i = {(t,a)} := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc.2.1
  obtain ⟨j,hj⟩ := mem_iUnion.mp hc.2.2.1
  have eqp (v w : Row S) : phase0 S (rowHist S B v) = phase0 S (rowHist S B w) :=
    congrFun ((row_phase S B v).trans (row_phase S B w).symm) 0
  constructor
  · exact hA _ _ (eqp j i) _ hj _ hi (by rw [abs_of_pos (sub_pos.mpr hc.1)]; exact cell_length_bound S hc)
  · intro j
    have mid : (l+u)/2 ∈ Ioo l u := ⟨by linarith [hc.1],by linarith [hc.1]⟩
    obtain ⟨e,he,hl,hu,hseen⟩ := cell_cover S hc j mid
    refine ⟨e.1-l,hA _ _ (eqp j i) _ ⟨_,he⟩ _ hi ?_,e.2,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)]; linarith [hc.1,max_bound S e.2]
    · change move l _ = _
      rw [hseen]
      ext ⟨v,a⟩
      change ((v+l,a) = e) ↔ (v,a) = (e.1-l,e.2)
      rw [Prod.ext_iff,Prod.ext_iff]
      simp only
      exact and_congr_left fun _ => ⟨fun h => by linarith,fun h => by linarith⟩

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

private theorem tagged_iff (w : List (Fin d)) (t : Fin d × ℝ) :
    t ∈ tagged S.h w ↔ ∃ (i : ℕ) (hi : i < w.length), t = (w[i],lengthH S.h (w.take i)) := by
  unfold tagged
  rw [List.mem_map]
  simp only [List.exists_mem_zipIdx',eq_comm]

private theorem child_vertex {T : Hull S.σ S.h} {a : ℝ} (h : a ∈ vertices T.1) :
    S.ρ*a ∈ vertices (infl S T).1 := by
  obtain ⟨i,hi⟩ := h
  have hn := List.length_pos_iff.mpr (S.σ.nonempty i)
  refine ⟨(S.σ.word i)[0],?_⟩
  unfold infl
  rw [(parents S).choose_spec.1 T]
  refine ⟨(a,i),hi,_,(tagged_iff S _ _).mpr ⟨0,hn,rfl⟩,?_⟩
  simp [lengthH]

private theorem cell_records :
    (∃ b : ℝ, 0 < b ∧ ∀ B l u, Cell S B 0 l u → b ≤ u-l ∧ u-l ≤ maxTile S) ∧
    {z | ∃ B l u, Cell S B 0 l u ∧ z = config S B 0 l u}.Finite := by
  classical
  have pos := (S.hl.1 ⟨0,by have := S.two; omega⟩).trans_le (max_bound S _)
  obtain ⟨A,hA⟩ := finite_offsets S _ pos
  let U := insert 1 (A.filter (0 < ·))
  have ne : U.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  constructor
  · refine ⟨U.min' ne,?_,fun B l u hc => ⟨Finset.min'_le _ _ ?_,cell_length_bound S hc⟩⟩
    · have h := U.min'_mem ne
      simp only [U,Finset.mem_insert,Finset.mem_filter] at h
      rcases h with h|h
      · rw [h]; norm_num
      · exact h.2
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(cell_offsets S hc hA).1,sub_pos.mpr hc.1⟩)
  · let encode (z : A × (Row S → A × Fin d)) :=
      (z.1.val,fun i => ({((z.2 i).1.val,(z.2 i).2)} : Tiles d))
    apply (Set.finite_range encode).subset
    rintro _ ⟨B,l,u,hc,rfl⟩
    obtain ⟨hlen,hrow⟩ := cell_offsets S hc hA
    choose t ht a ha using hrow
    exact ⟨(⟨_,hlen⟩,fun i => (⟨t i,ht i⟩,a i)),Prod.ext rfl (funext fun i => (ha i).symm)⟩

private theorem tag_bounds {i : Fin d} {t} (ht : t ∈ tagged S.h (S.σ.word i)) :
    0 ≤ t.2 ∧ t.2 + S.h t.1 ≤ S.ρ*S.h i := by
  obtain ⟨j,hj,rfl⟩ := (tagged_iff S _ _).mp ht
  have pos (w : List (Fin d)) : 0 ≤ lengthH S.h w := by
    induction w with
    | nil => simp [lengthH]
    | cons a w ih => exact add_nonneg (S.hl.1 a).le ih
  refine ⟨pos _,?_⟩
  have eq := congrArg (lengthH S.h) (List.take_append_drop (j+1) (S.σ.word i))
  rw [List.take_succ_eq_append_getElem hj] at eq
  simp only [lengthH,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at eq
  rw [← child_length]
  dsimp
  have h := pos ((S.σ.word i).drop (j+1))
  unfold lengthH at h ⊢
  linarith

private theorem patch_restrict {P Q : Tiles d} {I J : Set ℝ} (h : patchOn S.h P I = patchOn S.h Q I)
    (sub : J ⊆ I) : patchOn S.h P J = patchOn S.h Q J := by
  have incl {T U : Tiles d} (eq : patchOn S.h T I = patchOn S.h U I) :
      patchOn S.h T J ⊆ patchOn S.h U J := by
    rintro e ⟨he,x,hx,hcov⟩
    exact ⟨(show e ∈ patchOn S.h U I from eq ▸ ⟨he,x,sub hx,hcov⟩).1,x,hx,hcov⟩
  exact Subset.antisymm (incl h) (incl h.symm)

private theorem patch_inflate {P Q : Tiles d} {a b} (h : patchOn S.h P (Ioo a b) = patchOn S.h Q (Ioo a b)) :
    patchOn S.h (inflate S.σ S.ρ S.h P) (Ioo (S.ρ*a) (S.ρ*b)) =
    patchOn S.h (inflate S.σ S.ρ S.h Q) (Ioo (S.ρ*a) (S.ρ*b)) := by
  have pos := zero_lt_one.trans S.hp.2.2.1
  have incl {T U : Tiles d} (eq : patchOn S.h T (Ioo a b) = patchOn S.h U (Ioo a b)) :
      patchOn S.h (inflate S.σ S.ρ S.h T) (Ioo (S.ρ*a) (S.ρ*b)) ⊆
      patchOn S.h (inflate S.σ S.ρ S.h U) (Ioo (S.ρ*a) (S.ρ*b)) := by
    rintro e ⟨⟨p,hp,t,ht,rfl⟩,x,hx,hc⟩
    have ⟨h₁,h₂⟩ := tag_bounds S ht
    have px : p ∈ patchOn S.h T (Ioo a b) := by
      refine ⟨hp,x/S.ρ,⟨(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩,
        (le_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩
      all_goals dsimp at hc; nlinarith [hx.1,hx.2,hc.1,hc.2]
    exact ⟨⟨p,(show p ∈ patchOn S.h U (Ioo a b) from eq ▸ px).1,t,ht,rfl⟩,x,hx,hc⟩
  exact Subset.antisymm (incl h) (incl h.symm)

private theorem row_succ (B : FamilyPair S) (k) (i) :
    rowTiles S B (k+1) i = inflate S.σ S.ρ S.h (rowTiles S B k i) := by
  simp only [rowTiles,iterate_succ_apply']
  exact (parents S).choose_spec.1 _

private theorem patch_iter {B D : FamilyPair S} {k} {i j : Row S} {l u}
    (h : patchOn S.h (rowTiles S B k i) (Ioo l u) = patchOn S.h (rowTiles S D k j) (Ioo l u))
    (n : ℕ) :
    patchOn S.h (rowTiles S B (k+n) i) (Ioo (S.ρ^n*l) (S.ρ^n*u)) =
    patchOn S.h (rowTiles S D (k+n) j) (Ioo (S.ρ^n*l) (S.ρ^n*u)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [Nat.add_succ,row_succ,pow_succ',mul_assoc] using patch_inflate S ih

private theorem patch_single {P : Hull S.σ S.h} {e : ℝ × Fin d} (he : e ∈ P.1)
    {a b} (hab : a < b) (ha : e.1 ≤ a) (hb : b ≤ e.1+S.h e.2) :
    patchOn S.h P.1 (Ioo a b) = {e} := by
  ext f
  constructor
  · rintro ⟨hf,x,hx,hc⟩
    rcases (tile_geometry S P he).2 f hf with h|h|h
    · exact h
    · linarith [hx.1,hc.2]
    · linarith [hx.2,hc.1]
  · rintro rfl
    exact ⟨he,(a+b)/2,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

private def view (P : Tiles d) (x : ℝ) : Tiles d := {e ∈ P | covers S.h e x}

private theorem view_subset (P : Hull S.σ S.h) {x} {e} (he : e ∈ view S P.1 x) :
    view S P.1 x = {e} := by
  ext f
  constructor
  · intro hf
    rcases (tile_geometry S P he.1).2 f hf.1 with h|h|h
    · exact h
    · linarith [hf.2.2,he.2.1]
    · linarith [hf.2.1,he.2.2]
  · rintro rfl; exact he

private theorem view_on_cell {B : FamilyPair S} {k l u} (hc : Cell S B k l u)
    (i : Row S) {x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u) :
    seen S B k i x = seen S B k i y := by
  obtain ⟨e,he,hl,hu,eq⟩ := cell_cover S hc i hx
  exact eq.trans (view_subset S _ (show e ∈ view S (rowTiles S B k i) y from
    ⟨he,hl.trans hy.1.le,hy.2.trans_le hu⟩)).symm

private theorem relative_succ {P Q : Tiles d} {t s x : ℝ}
    (eq : move t (view S P (t+x)) = move s (view S Q (s+x))) :
    move (S.ρ*t) (view S (inflate S.σ S.ρ S.h P) (S.ρ*(t+x))) =
    move (S.ρ*s) (view S (inflate S.σ S.ρ S.h Q) (S.ρ*(s+x))) := by
  have pos := zero_lt_one.trans S.hp.2.2.1
  have incl {P Q : Tiles d} {t s : ℝ} (eq : move t (view S P (t+x)) = move s (view S Q (s+x))) :
      move (S.ρ*t) (view S (inflate S.σ S.ρ S.h P) (S.ρ*(t+x))) ⊆
      move (S.ρ*s) (view S (inflate S.σ S.ρ S.h Q) (S.ρ*(s+x))) := by
    rintro ⟨v,a⟩ ⟨⟨p,hp,b,hb,hpos⟩,hx,hy⟩
    obtain ⟨hv,ha⟩ := Prod.ext_iff.mp hpos
    dsimp at hx hy hv ha
    obtain ⟨h₁,h₂⟩ := tag_bounds S hb
    have mem : (p.1-t,p.2) ∈ move t (view S P (t+x)) := by
      change ((p.1-t+t,p.2) ∈ P ∧ covers _ _ _)
      simp only [sub_add_cancel,Prod.mk.eta]
      refine ⟨hp,?_,?_⟩
      · apply (mul_le_mul_iff_right₀ pos).mp
        nlinarith
      · apply (mul_lt_mul_iff_right₀ pos).mp
        rw [ha] at hy
        nlinarith
    rw [eq] at mem
    refine ⟨⟨(p.1-t+s,p.2),mem.1,b,hb,Prod.ext ?_ ha⟩,?_,?_⟩ <;> dsimp <;> nlinarith
  exact Subset.antisymm (incl eq) (incl eq.symm)

private theorem relative_iter {B D : FamilyPair S} {i j : Row S} {t s x : ℝ}
    (eq : move t (seen S B 0 i (t+x)) = move s (seen S D 0 j (s+x))) (k : ℕ) :
    move (S.ρ^k*t) (seen S B k i (S.ρ^k*(t+x))) =
    move (S.ρ^k*s) (seen S D k j (S.ρ^k*(s+x))) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [mul_add] at ih
    simpa only [seen,view, row_succ,pow_succ',mul_add,mul_assoc] using
      relative_succ S (P := rowTiles S B k i) (Q := rowTiles S D k j)
        (t := S.ρ^k*t) (s := S.ρ^k*s) (x := S.ρ^k*x) ih

private def allVertices (B : FamilyPair S) (k : ℕ) := ⋃ i, vertices (rowTiles S B k i)

private theorem vertex_iter {B : FamilyPair S} {v} (h : v ∈ allVertices S B 0) (k : ℕ) :
    S.ρ^k*v ∈ allVertices S B k := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    simpa only [pow_succ',mul_assoc,rowTiles,iterate_succ_apply'] using child_vertex S ih

private theorem right_cell {B : FamilyPair S} {k : ℕ} (x : ℝ) :
    ∃ a b, Cell S B k a b ∧ x ∈ Ico a b := by
  classical
  letI : Nonempty (Fin (rank S)) := ⟨⟨0,(rankExists S).choose_spec.1⟩⟩
  choose e he hc using fun i => cover_exists S ((forward S)^[k] (rowHist S B i)) x
  let A := Finset.univ.image fun i : Row S => (e i).1
  let U := Finset.univ.image fun i : Row S => (e i).1+S.h (e i).2
  have hA : A.Nonempty := Finset.univ_nonempty.image _
  have hU : U.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (A.max'_mem hA)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (U.min'_mem hU)
  have va : A.max' hA ∈ allVertices S B k := hi ▸ mem_iUnion.mpr ⟨i,_,he i⟩
  have vb : U.min' hU ∈ allVertices S B k := hj ▸ mem_iUnion.mpr ⟨j,(tile_geometry S _ (he j)).1⟩
  have ha : A.max' hA ≤ x := hi ▸ (hc i).1
  have hb : x < U.min' hU := hj ▸ (hc j).2
  refine ⟨_,_,⟨ha.trans_lt hb,va,vb,Set.disjoint_left.mpr ?_⟩,ha,hb⟩
  rintro v hv h
  obtain ⟨i,a,hm⟩ := mem_iUnion.mp h
  have low := A.le_max' _ (Finset.mem_image_of_mem (fun i : Row S => (e i).1) (Finset.mem_univ i))
  have high := U.min'_le _ (Finset.mem_image_of_mem (fun i : Row S => (e i).1+S.h (e i).2) (Finset.mem_univ i))
  rcases (tile_geometry S _ (he i)).2 (v,a) hm with eq|h|h
  · have := congrArg Prod.fst eq
    dsimp at this; linarith [hv.1]
  · dsimp at h; linarith [S.hl.1 a,hv.1]
  · dsimp at h; linarith [hv.2]

private theorem sandwich_cell {B : FamilyPair S} {k : ℕ} {x} (hx : x ∉ allVertices S B k) :
    ∃ a b, Cell S B k a b ∧ x ∈ Ioo a b := by
  obtain ⟨a,b,hc,hy⟩ := right_cell S (B := B) (k := k) x
  exact ⟨a,b,hc,lt_of_le_of_ne hy.1 (fun h => hx (h ▸ hc.2.1)),hy.2⟩

private theorem cell_within {B : FamilyPair S} {k a b l u x} (hc : Cell S B k a b)
    (hx : x ∈ Ioo a b) (h : x ∈ Ioo l u) (hl : l ∈ allVertices S B k)
    (hu : u ∈ allVertices S B k) : l ≤ a ∧ b ≤ u :=
  ⟨le_of_not_gt fun hh => Set.disjoint_left.mp hc.2.2.2 ⟨hh,h.1.trans hx.2⟩ hl,
   le_of_not_gt fun hh => Set.disjoint_left.mp hc.2.2.2 ⟨hx.1.trans h.2,hh⟩ hu⟩

private theorem scaled_views {B D : FamilyPair S} {l u v w}
    (hc : Cell S B 0 l u) (hd : Cell S D 0 v w) (eq : config S B 0 l u = config S D 0 v w)
    (k : ℕ) {y} (hy : y ∈ Ioo (S.ρ^k*l) (S.ρ^k*u)) (i : Row S) :
    move (S.ρ^k*l) (seen S B k i y) =
      move (S.ρ^k*v) (seen S D k i (y+(S.ρ^k*v-S.ρ^k*l))) := by
  let R := S.ρ^k
  have pos : 0 < R := pow_pos (zero_lt_one.trans S.hp.2.2.1) _
  let x := y/R-l
  have hx : l+x ∈ Ioo l u := by
    rw [show l+x=y/R by dsimp [x]; ring]
    constructor
    · exact (lt_div_iff₀ pos).mpr (by simpa [R,mul_comm] using hy.1)
    · exact (div_lt_iff₀ pos).mpr (by simpa [R,mul_comm] using hy.2)
  have len : u-l = w-v := congrArg Prod.fst eq
  have hv : v+x ∈ Ioo v w := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have eq₀ := congrArg (fun z : ℝ × (Row S → Tiles d) => z.2 i) eq
  change move l (seen S B 0 i ((l+u)/2)) = move v (seen S D 0 i ((v+w)/2)) at eq₀
  rw [view_on_cell S hc i (show (l+u)/2 ∈ Ioo l u from ⟨by linarith [hc.1],by linarith [hc.1]⟩) hx,
      view_on_cell S hd i (show (v+w)/2 ∈ Ioo v w from ⟨by linarith [hd.1],by linarith [hd.1]⟩) hv] at eq₀
  have h := relative_iter S eq₀ k
  change move (R*l) (seen S B k i (R*(l+x))) = move (R*v) (seen S D k i (R*(v+x))) at h
  have cancel : R*(y/R) = y := mul_div_cancel₀ _ pos.ne'
  rw [show R*(l+x)=y by dsimp [x]; linarith only [cancel,show R*(l+(y/R-l))=R*(y/R) by ring],
    show R*(v+x)=y+(R*v-R*l) by dsimp [x]; linarith only [cancel,show R*(v+(y/R-l))=R*(y/R)+(R*v-R*l) by ring]] at h
  exact h

private theorem subdivision_incl {B D : FamilyPair S} {l u v w}
    (hc : Cell S B 0 l u) (hd : Cell S D 0 v w) (eq : config S B 0 l u = config S D 0 v w) (k : ℕ) :
    subdivision S B k l u ⊆ subdivision S D k v w := by
  let R := S.ρ^k
  let t := R*v-R*l
  have len : u-l = w-v := congrArg Prod.fst eq
  have ends : R*u+t = R*w := by dsimp [t]; nlinarith only [congrArg (R*·) len]
  have starts : R*l+t = R*v := by dsimp [t]; ring
  have vertices_eq {y} (hy : y ∈ Ioo (R*l) (R*u)) :
      y ∈ allVertices S B k ↔ y+t ∈ allVertices S D k := by
    have row (i : Row S) (a : Fin d) : (y,a) ∈ rowTiles S B k i ↔ (y+t,a) ∈ rowTiles S D k i := by
      have hh := Set.ext_iff.mp (scaled_views S hc hd eq k hy i) (y-R*l,a)
      change ((y-R*l+R*l,a) ∈ rowTiles S B k i ∧ covers S.h (y-R*l+R*l,a) y) ↔
        ((y-R*l+R*v,a) ∈ rowTiles S D k i ∧ covers S.h (y-R*l+R*v,a) (y+t)) at hh
      simpa only [sub_add_cancel,show y-R*l+R*v=y+t by dsimp [t]; ring,
        show covers S.h (y,a) y by exact ⟨le_rfl,lt_add_of_pos_right _ (S.hl.1 _)⟩,
        show covers S.h (y+t,a) (y+t) by exact ⟨le_rfl,lt_add_of_pos_right _ (S.hl.1 _)⟩,and_true] using hh
    constructor
    · intro h; obtain ⟨i,a,ha⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨i,a,(row i a).mp ha⟩
    · intro h; obtain ⟨i,a,ha⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨i,a,(row i a).mpr ha⟩
  have transfer {y} (hy : y ∈ Icc (R*l) (R*u)) (h : y ∈ allVertices S B k) : y+t ∈ allVertices S D k := by
    rcases hy.1.eq_or_lt with he|ha
    · rw [← he,starts]; exact vertex_iter S hd.2.1 k
    rcases hy.2.eq_or_lt with he|hb
    · rw [he,ends]; exact vertex_iter S hd.2.2.1 k
    exact (vertices_eq ⟨ha,hb⟩).mp h
  rintro _ ⟨a,b,hab,ha,hb,rfl⟩
  have mid : (a+b)/2 ∈ Ioo (R*l) (R*u) := ⟨by linarith [hab.1],by linarith [hab.1]⟩
  refine ⟨a+t,b+t,⟨by linarith [hab.1],transfer ⟨ha,hab.1.le.trans hb⟩ hab.2.1,
    transfer ⟨ha.trans hab.1.le,hb⟩ hab.2.2.1,Set.disjoint_left.mpr ?_⟩,?_,?_,Prod.ext ?_ ?_⟩
  · intro y hy hv
    have h₁ : y-t ∈ Ioo a b := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact Set.disjoint_left.mp hab.2.2.2 h₁ ((vertices_eq ⟨ha.trans_lt h₁.1,h₁.2.trans_le hb⟩).mpr (by rw [sub_add_cancel]; exact hv))
  · change R*v ≤ _; linarith
  · change _ ≤ R*w; linarith
  · change a-R*l = a+t-R*v; linarith
  · apply Prod.ext (by dsimp [config]; ring)
    funext i
    ext ⟨z,j⟩
    have H := Set.ext_iff.mp (scaled_views S hc hd eq k mid i) (z+a-R*l,j)
    change ((z+a-R*l+R*l,j) ∈ seen S B k i _) ↔ ((z+a-R*l+R*v,j) ∈ seen S D k i _) at H
    change (z+a,j) ∈ seen S B k i _ ↔ (z+(a+t),j) ∈ seen S D k i ((a+t+(b+t))/2)
    simpa only [sub_add_cancel,show z+a-R*l+R*v=z+(a+t) by dsimp [t]; ring,
      show (a+t+(b+t))/2=(a+b)/2+t by ring] using H

private theorem matched_partner {B : FamilyPair S} {k l u} (hc : Cell S B k l u)
    (hm : Matched S B k l u) (side : Bool) (i : Fin (rank S)) :
    ∃ j, seen S B k (side,i) ((l+u)/2) = seen S B k (!side,j) ((l+u)/2) := by
  let x := (l+u)/2
  obtain ⟨e,he,_,_,eq⟩ := cell_cover S hc (side,i) (show x ∈ Ioo l u from ⟨by dsimp [x]; linarith [hc.1],by dsimp [x]; linarith [hc.1]⟩)
  have both : (⋃ j, seen S B k (side,j) x) = ⋃ j, seen S B k (!side,j) x := by
    cases side
    · exact hm
    · exact hm.symm
  have mem : e ∈ ⋃ j, seen S B k (!side,j) x := both ▸ mem_iUnion.mpr ⟨i,eq.symm ▸ mem_singleton _⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp mem
  exact ⟨j,eq.trans (view_subset S _ hj).symm⟩

private theorem matching_persists {B : FamilyPair S} {l u} (hc : Cell S B 0 l u)
    (hm : Matched S B 0 l u) {k a b} (hd : Cell S B k a b) (ha : S.ρ^k*l ≤ a) (hb : b ≤ S.ρ^k*u) :
    Matched S B k a b := by
  let y := (a+b)/2
  let R := S.ρ^k
  have pos : 0 < R := pow_pos (zero_lt_one.trans S.hp.2.2.1) _
  have hx : y/R ∈ Ioo l u := by
    constructor
    · apply (lt_div_iff₀ pos).mpr; dsimp [y,R]; linarith [hd.1,mul_comm (S.ρ^k) l]
    · apply (div_lt_iff₀ pos).mpr; dsimp [y,R]; linarith [hd.1,mul_comm (S.ρ^k) u]
  have incl (side : Bool) : (⋃ i,seen S B k (side,i) y) ⊆ ⋃ j,seen S B k (!side,j) y := by
    intro e he
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨j,eq⟩ := matched_partner S hc hm side i
    have mid : (l+u)/2 ∈ Ioo l u := ⟨by linarith [hc.1],by linarith [hc.1]⟩
    rw [view_on_cell S hc _ mid hx,view_on_cell S hc _ mid hx] at eq
    have h := relative_iter S (t := 0) (s := 0) (x := y/R)
      (B := B) (D := B) (i := (side,i)) (j := (!side,j)) (by simpa only [zero_add] using congrArg (move 0) eq) k
    change move (R*0) (seen S B k _ (R*(0+y/R))) = move (R*0) (seen S B k _ (R*(0+y/R))) at h
    simp only [mul_zero,zero_add,mul_div_cancel₀ _ pos.ne'] at h
    have heq := Set.ext_iff.mp h e
    simp only [move,mem_setOf_eq,add_zero,Prod.mk.eta] at heq
    exact mem_iUnion.mpr ⟨j,heq.mp hi⟩
  exact Subset.antisymm (incl false) (incl true)

/-- Lemma 4.2 [le:celltypes]. Bounds, finite types, subdivision and persistence of matching. -/
theorem cellTypes :
    (∃ b : ℝ, 0 < b ∧ ∀ B l u, Cell S B 0 l u → b ≤ u-l ∧ u-l ≤ maxTile S) ∧
    {z | ∃ B l u, Cell S B 0 l u ∧ z = config S B 0 l u}.Finite ∧
    (∀ B D l u v w, Cell S B 0 l u → Cell S D 0 v w → config S B 0 l u = config S D 0 v w →
      ∀ k, subdivision S B k l u = subdivision S D k v w) ∧
    ∀ B l u, Cell S B 0 l u → ∀ k, ∀ x ∈ Ioo (S.ρ^k*l) (S.ρ^k*u),
      (∃ i, x ∈ vertices (rowTiles S B k i)) ∨
      ∃ a b, Cell S B k a b ∧ x ∈ Ioo a b ∧ S.ρ^k*l ≤ a ∧ b ≤ S.ρ^k*u ∧
        (Matched S B 0 l u → Matched S B k a b) := by
  refine ⟨(cell_records S).1,(cell_records S).2,fun _ _ _ _ _ _ hc hd eq k =>
    Subset.antisymm (subdivision_incl S hc hd eq k) (subdivision_incl S hd hc eq.symm k),?_⟩
  intro B l u hc k x hx
  by_cases h : x ∈ allVertices S B k
  · exact Or.inl (mem_iUnion.mp h)
  obtain ⟨a,b,hd,hy⟩ := sandwich_cell S h
  obtain ⟨ha,hb⟩ := cell_within S hd hy hx (vertex_iter S hc.2.1 k) (vertex_iter S hc.2.2.1 k)
  exact Or.inr ⟨a,b,hd,hy,ha,hb,fun hm => matching_persists S hc hm hd ha hb⟩
/-- §4, Lemma 4.3 [le:agreementclasses]. Eventual local agreement near x, including its whole neighborhood. -/
def agreement (B : FamilyPair S) (i j : Row S) : Set ℝ := {x | ∃ k : ℕ, ∃ l u,
  S.ρ^k*x ∈ Ioo l u ∧ patchOn S.h (rowTiles S B k i) (Ioo l u) =
    patchOn S.h (rowTiles S B k j) (Ioo l u)}
/-- §4, Lemma 4.3 [le:agreementclasses]. Constant membership pattern on the open interval J. -/
def Stable (B : FamilyPair S) (J : Set ℝ) := ∀ i j, J ⊆ agreement S B i j ∨ Disjoint J (agreement S B i j)
private def agreesAt (B : FamilyPair S) (i j : Row S) (k : ℕ) (x : ℝ) :=
  ∃ l u, S.ρ^k*x ∈ Ioo l u ∧ patchOn S.h (rowTiles S B k i) (Ioo l u) =
    patchOn S.h (rowTiles S B k j) (Ioo l u)

private theorem agrees_later {B : FamilyPair S} {i j : Row S} {k N : ℕ} {x}
    (h : agreesAt S B i j k x) (le : k ≤ N) : agreesAt S B i j N x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨a,b,hx,he⟩ := h
  have pos := pow_pos (zero_lt_one.trans S.hp.2.2.1) n
  exact ⟨_,_,by rw [pow_add,mul_comm (S.ρ^k),mul_assoc]; exact ⟨mul_lt_mul_of_pos_left hx.1 pos,mul_lt_mul_of_pos_left hx.2 pos⟩,
    patch_iter S he n⟩

private theorem agrees_open (B : FamilyPair S) (i j : Row S) : IsOpen (agreement S B i j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨k,l,u,hx,h⟩
  apply Filter.mem_of_superset ((isOpen_Ioo.preimage (continuous_const.mul continuous_id)).mem_nhds hx)
  exact fun y hy => ⟨k,l,u,hy,h⟩

private theorem agrees_equiv (B : FamilyPair S) (J : Set ℝ) :
    Equivalence (fun i j => J ⊆ agreement S B i j) := by
  constructor
  · intro i x _
    exact ⟨0,x-1,x+1,by simp,rfl⟩
  · intro i j h x hx
    obtain ⟨k,a,b,hy,eq⟩ := h hx
    exact ⟨k,a,b,hy,eq.symm⟩
  · intro i j t hij hjt x hx
    obtain ⟨k,hk⟩ := hij hx
    obtain ⟨n,hn⟩ := hjt hx
    obtain ⟨a,b,h₁,e₁⟩ := agrees_later S hk (le_max_left k n)
    obtain ⟨c,d,h₂,e₂⟩ := agrees_later S hn (le_max_right k n)
    refine ⟨max k n,max a c,min b d,⟨max_lt h₁.1 h₂.1,lt_min h₁.2 h₂.2⟩,?_⟩
    exact (patch_restrict S e₁ (Ioo_subset_Ioo (le_max_left ..) (min_le_left ..))).trans
      (patch_restrict S e₂ (Ioo_subset_Ioo (le_max_right ..) (min_le_right ..)))

private theorem same_side {B : FamilyPair S} {i j : Row S} {x} (hx : x ∈ agreement S B i j)
    (side : i.1 = j.1) : i = j := by
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  change s=t at side
  subst t
  by_contra h
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  obtain ⟨k,l,u,hy,eq⟩ := hx
  obtain ⟨e,he,hc⟩ := cover_exists S ((forward S)^[k] (rowHist S B (s,i))) (S.ρ^k*x)
  have he' : e ∈ patchOn S.h (rowTiles S B k (s,i)) (Ioo l u) := ⟨he,_,hy,hc⟩
  rw [eq] at he'
  cases s with
  | false => exact Set.disjoint_left.mp (B.left.2.2 i j hij k) he he'.1
  | true => exact Set.disjoint_left.mp (B.right.2.2 i j hij k) he he'.1

/-- Lemma 4.3 [le:agreementclasses]. At most one member of each side per equivalence class. -/
theorem agreementClasses (B : FamilyPair S) (l u : ℝ) (hc : Cell S B 0 l u) :
    ∃ a b, a < b ∧ Ioo a b ⊆ Ioo l u ∧ Stable S B (Ioo a b) ∧
      Equivalence (fun i j => Ioo a b ⊆ agreement S B i j) ∧
      ∀ i j, Ioo a b ⊆ agreement S B i j → i.1 = j.1 → i = j := by
  classical
  let U (p : Row S × Row S) := agreement S B p.1 p.2
  have refineOpen (T : Finset (Row S × Row S)) : ∃ a b, a < b ∧ Ioo a b ⊆ Ioo l u ∧
      ∀ p ∈ T, Ioo a b ⊆ U p ∨ Disjoint (Ioo a b) (U p) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨l,u,hc.1,Subset.rfl,by simp⟩
    | insert p T _ ih =>
      obtain ⟨a,b,hab,hs,hT⟩ := ih
      by_cases ne : (Ioo a b ∩ U p).Nonempty
      · obtain ⟨a',b',hh,hsub⟩ := (isOpen_Ioo.inter (agrees_open S B p.1 p.2)).exists_Ioo_subset ne
        have inc : Ioo a' b' ⊆ Ioo a b := fun _ h => (hsub h).1
        refine ⟨a',b',hh,inc.trans hs,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact Or.inl fun _ h => (hsub h).2
        · exact (hT q hq).imp (fun h => inc.trans h) (fun h => h.mono_left inc)
      · refine ⟨a,b,hab,hs,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact Or.inr (Set.disjoint_left.mpr fun _ h h' => ne ⟨_,h,h'⟩)
        · exact hT q hq
  obtain ⟨a,b,hab,hsub,H⟩ := refineOpen Finset.univ
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr hab
  exact ⟨a,b,hab,hsub,fun i j => H (i,j) (Finset.mem_univ _),agrees_equiv S B _,
    fun _ _ h => same_side S (h hx)⟩
private theorem common_tile_agrees {B : FamilyPair S} {k} {i j : Row S} {e : ℝ × Fin d}
    (hi : e ∈ rowTiles S B k i) (hj : e ∈ rowTiles S B k j) {x}
    (hx : S.ρ^k*x ∈ Ioo e.1 (e.1+S.h e.2)) : x ∈ agreement S B i j := by
  have pos := hx.1.trans hx.2
  exact ⟨k,_,_,hx,(patch_single S hi pos le_rfl le_rfl).trans (patch_single S hj pos le_rfl le_rfl).symm⟩

private theorem separated_bound {B : FamilyPair S} {a b : ℝ} (hab : a < b)
    {n : ℕ} (rep : Fin n → Row S)
    (sep : ∀ i j, i ≠ j → Disjoint (Ioo a b) (agreement S B (rep i) (rep j))) :
    n ≤ rank S := by
  letI := (historyData S).1
  letI := (hullData S).2.1
  letI := (hullData S).1
  letI : SecondCountableTopology (Hull S.σ S.h) := inferInstance
  letI : SecondCountableTopology (ℕ → Hull S.σ S.h) := inferInstance
  letI : SecondCountableTopology (History S) := Topology.IsInducing.subtypeVal.secondCountableTopology
  let x := (a+b)/2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  let F (k : ℕ) (i : Fin n) := (forward S)^[k] (moveH S x (rowHist S B (rep i)))
  have phases (k i j) : phase S (F k i) = phase S (F k j) := by
    induction k with
    | zero => simp only [F,iterate_zero_apply,(phaseMap S).2.2.1,row_phase]
    | succ k ih => simpa only [F,iterate_succ_apply',(phaseMap S).2.2.2.1] using congrArg (advance S) ih
  obtain ⟨G,φ,mono,lim⟩ := CompactSpace.tendsto_subseq F
  have rowlim (i : Fin n) := tendsto_pi_nhds.mp lim i
  apply (rankExists S).choose_spec.2.2
  refine ⟨G,fun i j => tendsto_nhds_unique_of_eventuallyEq (((phaseMap S).1.tendsto _).comp (rowlim i))
    (((phaseMap S).1.tendsto _).comp (rowlim j)) (.of_forall fun m => phases (φ m) i j),?_⟩
  intro i j hij k
  apply Set.disjoint_left.mpr
  intro e hi hj
  obtain ⟨θ,hθ⟩ := contraction S
  obtain ⟨C,hC⟩ := transverse S θ hθ
  obtain ⟨s,hs,hm⟩ := (samePhase S θ C hC).2.2 _ _ _ _ (rowlim i) (rowlim j)
    (fun m => phases (φ m) i j) (.ofNat k) e ⟨hi,hj⟩
  let K (m : ℕ) := k + φ m
  let R (m : ℕ) := S.ρ^(K m)
  have Rpos (m) : 0 < R m := pow_pos (zero_lt_one.trans S.hp.2.2.1) _
  have top : Tendsto K atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_left _ _) mono.tendsto_atTop
  have grow : Tendsto R atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt S.hp.2.2.1).comp top
  let y (m) := x+(s m+S.h e.2/2)/R m
  have near : Tendsto y atTop (𝓝 x) := by
    have h := (hs.add (tendsto_const_nhds (x := S.h e.2/2))).mul (tendsto_inv_atTop_zero.comp grow)
    simpa only [mul_zero,add_zero,div_eq_mul_inv,y] using (tendsto_const_nhds (x := x)).add h
  obtain ⟨m,hm,hy⟩ := (hm.and (near (isOpen_Ioo.mem_nhds hx))).exists
  have uncenter (q : Fin n) (h : (s m,e.2) ∈ ((atDepth S (.ofNat k) ((F ∘ φ) m q)).1 0).1) :
      (s m+R m*x,e.2) ∈ rowTiles S B (K m) (rep q) := by
    change (s m,e.2) ∈ (((forward S)^[k] ((forward S)^[φ m] (moveH S x (rowHist S B (rep q))))).1 0).1 at h
    rw [← iterate_add_apply,forward_move_ground] at h
    exact h
  have idy : R m*y m = R m*x + (s m+S.h e.2/2) := by
    dsimp only [y]; rw [mul_add,mul_div_cancel₀ _ (Rpos m).ne']
  have interior : S.ρ^(K m)*y m ∈ Ioo (s m+R m*x) ((s m+R m*x)+S.h e.2) := by
    change R m*y m ∈ _
    rw [idy]; constructor <;> linarith [S.hl.1 e.2]
  exact Set.disjoint_left.mp (sep i j hij) hy (common_tile_agrees S (uncenter i hm.1) (uncenter j hm.2) interior)

/-- Lemma 4.4 [le:localpair]. Every interval of Lemma 4.3 admits a pairing. -/
theorem localPair (B : FamilyPair S) (l u a b : ℝ) (hc : Cell S B 0 l u)
    (hab : a < b) (hsub : Ioo a b ⊆ Ioo l u) (hs : Stable S B (Ioo a b)) :
    ∀ i : Row S, ∀ side : Bool, ∃! j : Row S, j.1 = side ∧ Ioo a b ⊆ agreement S B i j := by
  classical
  have _inside := hsub (show (a+b)/2 ∈ Ioo a b from ⟨by linarith,by linarith⟩)
  have _cell := hc.1
  intro i side
  let J := Ioo a b
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr hab
  have E := agrees_equiv S B J
  have ex : ∃ j : Fin (rank S), J ⊆ agreement S B i (side,j) := by
    by_contra! h
    let rep : Fin (rank S + 1) → Row S := Fin.cases i (fun j => (side,j))
    have no (p q : Fin (rank S+1)) (hne : p ≠ q) :
        Disjoint J (agreement S B (rep p) (rep q)) := by
      rcases hs (rep p) (rep q) with sub|hd
      · exfalso
        refine Fin.cases ?_ (fun p => ?_) p hne sub
        · intro hp
          refine Fin.cases ?_ (fun q => ?_) q hp
          · exact fun h => (h rfl).elim
          · exact fun _ hh => h q hh
        · intro hp
          refine Fin.cases ?_ (fun q => ?_) q hp
          · exact fun _ hh => h p (E.symm hh)
          · intro hp hh
            have heq : (side,p) = (side,q) := same_side S (hh hx) rfl
            exact hp (congrArg Fin.succ (congrArg Prod.snd heq))
      · exact hd
    have := separated_bound S hab rep no
    omega
  obtain ⟨j,hj⟩ := ex
  refine ⟨(side,j),⟨rfl,hj⟩,?_⟩
  rintro ⟨s,t⟩ ⟨rfl,ht⟩
  exact same_side S ((E.trans (E.symm ht) hj) hx) rfl
/-- §4, Lemma 4.5 [le:match](iii). Union of entire unmatched cells meeting the window. -/
def badCells (B : FamilyPair S) (k : ℕ) (I : Set ℝ) : Set ℝ := {x | ∃ l u,
  Cell S B k l u ∧ ¬ Matched S B k l u ∧ (I ∩ Ioo l u).Nonempty ∧ x ∈ Ioo l u}
/-- §4, Lemma 4.5 [le:match]. All three estimates including full boundary cells. -/
def MatchingEstimate (m : ℕ) (ε C : ℝ) := 0 ≤ C ∧ ∀ B : FamilyPair S,
  (∀ l u, Cell S B 0 l u → ∃ a b, Cell S B m a b ∧ S.ρ^m*l ≤ a ∧ b ≤ S.ρ^m*u ∧ Matched S B m a b) ∧
  (∀ t : ℝ, ∃ a b, Cell S B 0 a b ∧ t ≤ a ∧ b ≤ t+2*S.ρ^m*maxTile S ∧ Matched S B 0 a b) ∧
  (∀ l u : ℝ, l ≤ u → ∀ k : ℕ, volume (badCells S B k (Icc (S.ρ^k*l) (S.ρ^k*u))) ≤
    ENNReal.ofReal (C*(1+(u-l))*S.ρ^((1-ε)*(k:ℝ))))
private def shiftPair (B : FamilyPair S) (k : ℤ) : FamilyPair S where
  left := ⟨_,(families S).2.1 B.left |>.2 k⟩
  right := ⟨_,(families S).2.1 B.right |>.2 k⟩
  same := by
    let i : Fin (rank S) := ⟨0,(rankExists S).choose_spec.1⟩
    change phase S (atDepth S k (B.left.1 i)) = phase S (atDepth S k (B.right.1 i))
    cases k with
    | ofNat n =>
      induction n with
      | zero => exact B.same
      | succ n ih =>
        change phase S ((forward S)^[n+1] _) = phase S ((forward S)^[n+1] _)
        simp only [iterate_succ_apply',(phaseMap S).2.2.2.1]
        exact congrArg _ ih
    | negSucc n =>
      funext j
      change phase0 S ((parentH S)^[j] ((parentH S)^[n+1] _)) = phase0 S ((parentH S)^[j] ((parentH S)^[n+1] _))
      simpa only [← iterate_add_apply] using congrFun B.same (j+(n+1))

private theorem shift_tiles (B : FamilyPair S) (k n : ℕ) (i : Row S) :
    rowTiles S (shiftPair S B k) n i = rowTiles S B (n+k) i := by
  rcases i with ⟨_|_,i⟩ <;> simp [rowTiles,rowHist,shiftPair,atDepth,iterate_add_apply]

private theorem parent_tiles (B : FamilyPair S) (k : ℕ) (i : Row S) :
    rowTiles S (shiftPair S B (-(k:ℤ))) k i = rowTiles S B 0 i := by
  have inv (P : History S) : (forward S)^[k] (atDepth S (-(k:ℤ)) P) = P := by
    cases k with
    | zero => rfl
    | succ k => exact ((historyData S).2.2.2.2.leftInverse.iterate (k+1)) _
  rcases i with ⟨_|_,i⟩ <;> exact congrArg (fun P : History S => (P.1 0).1) (inv _)

private theorem vertices_finite (B : FamilyPair S) (k : ℕ) (l u : ℝ) :
    (allVertices S B k ∩ Icc l u).Finite := by
  apply (Set.finite_iUnion (fun i : Row S => Set.finite_iUnion (fun a : Fin d =>
    (markedData S ((forward S)^[k] (rowHist S B i)) 0 0).2 l (u+1) a))).subset
  rintro x ⟨hx,h⟩
  obtain ⟨i,a,ha⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨a,ha,h.1,by linarith [h.2]⟩⟩

private theorem interior_point (B : FamilyPair S) (k : ℕ) {l u : ℝ} (h : l < u) :
    ∃ x ∈ Ioo l u, x ∉ allVertices S B k := by
  by_contra! hh
  exact Set.Ioo_infinite h ((vertices_finite S B k l u).subset fun x hx => ⟨hh x hx,hx.1.le,hx.2.le⟩)

private def goodChild (B : FamilyPair S) (l u : ℝ) (k : ℕ) :=
  ∃ a b, Cell S B k a b ∧ S.ρ^k*l ≤ a ∧ b ≤ S.ρ^k*u ∧ Matched S B k a b

private theorem some_good {B : FamilyPair S} {l u} (hc : Cell S B 0 l u) : ∃ k, goodChild S B l u k := by
  classical
  obtain ⟨a,b,hab,sub,stable,_⟩ := agreementClasses S B l u hc
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr hab
  have pair (i : Row S) : ∃ j : Fin (rank S), x ∈ agreement S B i (!i.1,j) := by
    obtain ⟨⟨s,j⟩,⟨rfl,hj⟩,_⟩ := localPair S B l u a b hc hab sub stable i (!i.1)
    exact ⟨j,hj hx⟩
  choose j k hk using pair
  let N := Finset.univ.sup k
  have later (i) := agrees_later S (B := B) (i := i) (j := (!i.1,j i)) (x := x)
    (k := k i) (hk i) (Finset.le_sup (Finset.mem_univ i) : k i ≤ N)
  choose A U hy eq using later
  let V := Ioo (S.ρ^N*l) (S.ρ^N*u) ∩ ⋂ i, Ioo (A i) (U i)
  have openV : IsOpen V := isOpen_Ioo.inter (isOpen_iInter_of_finite fun _ => isOpen_Ioo)
  have pos := pow_pos (zero_lt_one.trans S.hp.2.2.1) N
  have mem : S.ρ^N*x ∈ V := ⟨⟨mul_lt_mul_of_pos_left (sub hx).1 pos,mul_lt_mul_of_pos_left (sub hx).2 pos⟩,
    mem_iInter.mpr hy⟩
  obtain ⟨a',b',hh,hsub⟩ := openV.exists_Ioo_subset ⟨_,mem⟩
  obtain ⟨y,hy',hv⟩ := interior_point S B N hh
  obtain ⟨v,w,hd,hyc⟩ := sandwich_cell S hv
  have hyV := hsub hy'
  obtain ⟨hv₁,hw₁⟩ := cell_within S hd hyc hyV.1 (vertex_iter S hc.2.1 N) (vertex_iter S hc.2.2.1 N)
  have mid : (v+w)/2 ∈ Ioo v w := ⟨by linarith [hd.1],by linarith [hd.1]⟩
  have incl (side : Bool) : (⋃ i,seen S B N (side,i) ((v+w)/2)) ⊆ ⋃ j,seen S B N (!side,j) ((v+w)/2) := by
    intro e he
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    let p : Row S := (side,i)
    rw [view_on_cell S hd _ mid hyc] at hi
    have old : e ∈ patchOn S.h (rowTiles S B N p) (Ioo (A p) (U p)) := ⟨hi.1,y,mem_iInter.mp hyV.2 p,hi.2⟩
    rw [eq p] at old
    apply mem_iUnion.mpr
    refine ⟨j p,?_⟩
    rw [view_on_cell S hd _ mid hyc]
    exact ⟨old.1,hi.2⟩
  exact ⟨N,v,w,hd,hv₁,hw₁,Subset.antisymm (incl false) (incl true)⟩

private theorem matched_of_config {B D : FamilyPair S} {k n a b v w}
    (eq : config S B k a b = config S D n v w) (hm : Matched S B k a b) :
    Matched S D n v w := by
  have incl (side : Bool) : (⋃ i,seen S D n (side,i) ((v+w)/2)) ⊆ ⋃ j,seen S D n (!side,j) ((v+w)/2) := by
    rintro ⟨y,c⟩ hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have mem (p : Row S) : (y-v+a,c) ∈ seen S B k p ((a+b)/2) ↔ (y,c) ∈ seen S D n p ((v+w)/2) := by
      have hh := Set.ext_iff.mp (congrArg (fun z : ℝ × (Row S → Tiles d) => z.2 p) eq) (y-v,c)
      change _ ↔ (y-v+v,c) ∈ seen S D n p _ at hh
      rwa [sub_add_cancel] at hh
    have sides : (⋃ j,seen S B k (side,j) ((a+b)/2)) = ⋃ j,seen S B k (!side,j) ((a+b)/2) := by
      cases side
      · exact hm
      · exact hm.symm
    obtain ⟨j,hj⟩ := mem_iUnion.mp (sides ▸ mem_iUnion.mpr ⟨i,(mem _).mpr hi⟩ :
      (y-v+a,c) ∈ ⋃ j,seen S B k (!side,j) ((a+b)/2))
    exact mem_iUnion.mpr ⟨j,(mem _).mp hj⟩
  exact Subset.antisymm (incl false) (incl true)

private theorem good_config {B D : FamilyPair S} {l u v w}
    (hc : Cell S B 0 l u) (hd : Cell S D 0 v w) (eq : config S B 0 l u = config S D 0 v w)
    {k} (h : goodChild S B l u k) : goodChild S D v w k := by
  obtain ⟨a,b,hab,ha,hb,hm⟩ := h
  have mem : (a-S.ρ^k*l,config S B k a b) ∈ subdivision S D k v w :=
    subdivision_incl S hc hd eq k ⟨a,b,hab,ha,hb,rfl⟩
  obtain ⟨a',b',hh,h₁,h₂,he⟩ := mem
  exact ⟨a',b',hh,h₁,h₂,matched_of_config S (congrArg Prod.snd he) hm⟩

private theorem good_later {B : FamilyPair S} {l u : ℝ} {k n : ℕ} (h : goodChild S B l u k) (hle : k ≤ n) :
    goodChild S B l u n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨a,b,hc,ha,hb,hm⟩ := h
  let D := shiftPair S B k
  have hD : Cell S D 0 a b := by simpa only [D,Cell,shift_tiles,zero_add] using hc
  have hM : Matched S D 0 a b := by simpa only [D,Matched,seen,shift_tiles,zero_add] using hm
  have pos := pow_pos (zero_lt_one.trans S.hp.2.2.1) t
  obtain ⟨x,hx,hn⟩ := interior_point S D t (mul_lt_mul_of_pos_left hc.1 pos)
  rcases (cellTypes S).2.2.2 D a b hD t x hx with hv|⟨a',b',hd,_,h₁,h₂,hm'⟩
  · exact (hn (mem_iUnion.mpr hv)).elim
  · refine ⟨a',b',?_,?_,?_,?_⟩
    · simpa only [D,Cell,shift_tiles,Nat.add_comm t] using hd
    · rw [pow_add,mul_comm (S.ρ^k),mul_assoc]; exact (mul_le_mul_of_nonneg_left ha pos.le).trans h₁
    · rw [pow_add,mul_comm (S.ρ^k),mul_assoc]; exact h₂.trans (mul_le_mul_of_nonneg_left hb pos.le)
    · simpa only [D,Matched,seen,shift_tiles,Nat.add_comm t] using hm' hM

private theorem uniform_good : ∃ m : ℕ, 1 ≤ m ∧ ∀ B l u, Cell S B 0 l u → goodChild S B l u m := by
  classical
  let T := {z | ∃ B l u, Cell S B 0 l u ∧ z = config S B 0 l u}
  have fin : T.Finite := (cell_records S).2
  letI := fin.fintype
  have ex (z : T) : ∃ k, ∀ B l u, Cell S B 0 l u → config S B 0 l u = z.1 → goodChild S B l u k := by
    obtain ⟨D,v,w,hd,he⟩ := z.2
    obtain ⟨n,hn⟩ := some_good S hd
    exact ⟨n,fun _ _ _ hc eq => good_config S hd hc (he.symm.trans eq.symm) hn⟩
  choose k hk using ex
  refine ⟨Finset.univ.sup k + 1,by omega,?_⟩
  intro B l u hc
  let z : T := ⟨_,B,l,u,hc,rfl⟩
  exact good_later S (hk z B l u hc rfl) (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ _)))

private theorem frequent_good {m : ℕ} (hm : ∀ B l u, Cell S B 0 l u → goodChild S B l u m)
    (B : FamilyPair S) (t : ℝ) : ∃ a b, Cell S B 0 a b ∧ t ≤ a ∧ b ≤ t+2*S.ρ^m*maxTile S ∧ Matched S B 0 a b := by
  let D := shiftPair S B (-(m:ℤ))
  let R := S.ρ^m
  have hp : 0 < R := pow_pos (zero_lt_one.trans S.hp.2.2.1) _
  obtain ⟨l,u,hc,hx⟩ := right_cell S (B := D) (k := 0) (t/R + maxTile S)
  have size := cell_length_bound S hc
  obtain ⟨a,b,hd,ha,hb,hM⟩ := hm D l u hc
  refine ⟨a,b,?_,?_,?_,?_⟩
  · simpa only [D,Cell,parent_tiles] using hd
  · apply le_trans _ ha
    rw [mul_comm]; apply (div_le_iff₀ hp).mp; linarith [hx.2]
  · apply hb.trans
    have hu : u ≤ t/R+2*maxTile S := by linarith [hx.1]
    have := mul_le_mul_of_nonneg_left hu hp.le
    change R*u ≤ t+2*R*maxTile S
    rw [mul_add,mul_div_cancel₀ _ hp.ne'] at this
    linarith only [this,show R*(2*maxTile S)=2*R*maxTile S by ring]
  · simpa only [D,Matched,seen,parent_tiles] using hM

private def inside (B : FamilyPair S) (k : ℕ) (l u : ℝ) : Set ℝ :=
  {x | ∃ a b, Cell S B k a b ∧ ¬ Matched S B k a b ∧ S.ρ^k*l ≤ a ∧ b ≤ S.ρ^k*u ∧ x ∈ Ioo a b}

private theorem inside_sub (B : FamilyPair S) (k : ℕ) (l u : ℝ) :
    inside S B k l u ⊆ Ioo (S.ρ^k*l) (S.ρ^k*u) := by
  rintro x ⟨_,_,_,_,ha,hb,hx⟩
  exact ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩

private theorem cells_disjoint {B : FamilyPair S} {k} {p q : ℝ × ℝ}
    (hp : Cell S B k p.1 p.2) (hq : Cell S B k q.1 q.2) (hne : p ≠ q) :
    Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2) := by
  refine Set.disjoint_left.mpr fun x hx hy => hne ?_
  have h := cell_within S hp hx hy hq.2.1 hq.2.2.1
  have g := cell_within S hq hy hx hp.2.1 hp.2.2.1
  exact Prod.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

private def badList (B : FamilyPair S) (k : ℕ) (l u : ℝ) : Finset (ℝ × ℝ) := by
  classical
  let V := (vertices_finite S B k l u).toFinset
  exact (V ×ˢ V).filter fun p => Cell S B k p.1 p.2 ∧ ¬ Matched S B k p.1 p.2

private theorem mem_badList {B : FamilyPair S} {k l u} {p : ℝ × ℝ} :
    p ∈ badList S B k l u ↔ Cell S B k p.1 p.2 ∧ ¬ Matched S B k p.1 p.2 ∧ l ≤ p.1 ∧ p.2 ≤ u := by
  classical
  simp only [badList,Finset.mem_filter,Finset.mem_product,Set.Finite.mem_toFinset,mem_inter_iff,mem_Icc]
  constructor
  · rintro ⟨⟨⟨_,hl,_⟩,_,_,hu⟩,hc,hm⟩; exact ⟨hc,hm,hl,hu⟩
  · rintro ⟨hc,hm,hl,hu⟩
    exact ⟨⟨⟨hc.2.1,hl,hc.1.le.trans hu⟩,hc.2.2.1,hl.trans hc.1.le,hu⟩,hc,hm⟩

private theorem sum_widths {B : FamilyPair S} {k l u} (hlu : l ≤ u) (T : Finset (ℝ × ℝ))
    (hT : ∀ p ∈ T, Cell S B k p.1 p.2 ∧ l ≤ p.1 ∧ p.2 ≤ u) :
    ∑ p ∈ T, (p.2-p.1) ≤ u-l := by
  let I (p : ℝ × ℝ) := Ioo p.1 p.2
  have dis : PairwiseDisjoint (T : Set _) I := fun p hp q hq hne => cells_disjoint S (hT p hp).1 (hT q hq).1 hne
  have sub : (⋃ p ∈ T,I p) ⊆ Ioo l u := by
    intro x h
    obtain ⟨p,hp⟩ := mem_iUnion.mp h
    obtain ⟨hp,hx⟩ := mem_iUnion.mp hp
    exact ⟨(hT p hp).2.1.trans_lt hx.1,hx.2.trans_le (hT p hp).2.2⟩
  have h := measureReal_mono (μ := volume) sub (by simp [Real.volume_Ioo])
  rw [Real.volume_real_Ioo_of_le hlu,measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioo)
    (fun _ _ => by simp [I,Real.volume_Ioo])] at h
  exact (Finset.sum_congr rfl fun p hp => (Real.volume_real_Ioo_of_le (hT p hp).1.1.le).symm).le.trans h

private theorem first_loss {B : FamilyPair S} {l u m} (hc : Cell S B 0 l u) (good : goodChild S B l u m)
    {b : ℝ} (low : ∀ D v w, Cell S D 0 v w → b ≤ w-v) :
    ∑ p ∈ badList S B m (S.ρ^m*l) (S.ρ^m*u), (p.2-p.1) ≤ S.ρ^m*(u-l)-b := by
  classical
  obtain ⟨v,w,hd,hv,hw,hm⟩ := good
  let T := badList S B m (S.ρ^m*l) (S.ρ^m*u)
  have out : (v,w) ∉ T := fun h => (mem_badList S |>.mp h).2.1 hm
  have hl := low (shiftPair S B m) v w (by simpa only [Cell,shift_tiles,zero_add] using hd)
  have h := sum_widths S (B := B) (k := m) (mul_le_mul_of_nonneg_left hc.1.le
    (pow_nonneg (zero_lt_one.trans S.hp.2.2.1).le _)) (insert (v,w) T) (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact ⟨hd,hv,hw⟩
      · have hh := (mem_badList S).mp hp; exact ⟨hh.1,hh.2.2⟩)
  rw [Finset.sum_insert out] at h
  change _ ≤ S.ρ^m*u-S.ρ^m*l at h
  change ∑ p ∈ T, (p.2-p.1) ≤ _
  dsimp only at h
  linarith only [h,hl,show S.ρ^m*(u-l)=S.ρ^m*u-S.ρ^m*l by ring]

private theorem split_inside (B : FamilyPair S) (m n : ℕ) {l u}
    (hl : l ∈ allVertices S B 0) (hu : u ∈ allVertices S B 0) :
    inside S B (n+m) l u ⊆ ⋃ p ∈ badList S B m (S.ρ^m*l) (S.ρ^m*u),
      inside S (shiftPair S B m) n p.1 p.2 := by
  rintro x ⟨a,b,hc,hm,ha,hb,hx⟩
  let D := shiftPair S B m
  have cellD : Cell S D n a b := by simpa only [D,Cell,shift_tiles] using hc
  have badD : ¬ Matched S D n a b := by simpa only [D,Matched,seen,shift_tiles] using hm
  let R := S.ρ^n
  have pos : 0 < R := pow_pos (zero_lt_one.trans S.hp.2.2.1) _
  let y := x/R
  have xy : R*y=x := mul_div_cancel₀ _ pos.ne'
  have hin : y ∈ Ioo (S.ρ^m*l) (S.ρ^m*u) := by
    rw [pow_add,mul_assoc] at ha hb
    exact ⟨(lt_div_iff₀ pos).mpr (by rw [mul_comm]; exact ha.trans_lt hx.1),
      (div_lt_iff₀ pos).mpr (by rw [mul_comm]; exact hx.2.trans_le hb)⟩
  have nv : y ∉ allVertices S D 0 := by
    intro h
    have H := vertex_iter S h n
    change R*y ∈ allVertices S D n at H
    exact Set.disjoint_left.mp cellD.2.2.2 hx (xy ▸ H)
  obtain ⟨v,w,hd,hy⟩ := sandwich_cell S nv
  have hd' : Cell S B m v w := by simpa only [D,Cell,shift_tiles,zero_add] using hd
  have ⟨hv,hw⟩ := cell_within S hd' hy hin (vertex_iter S hl m) (vertex_iter S hu m)
  have inner : x ∈ Ioo (R*v) (R*w) := xy ▸ ⟨mul_lt_mul_of_pos_left hy.1 pos,mul_lt_mul_of_pos_left hy.2 pos⟩
  have bounds := cell_within S cellD hx inner (vertex_iter S hd.2.1 n) (vertex_iter S hd.2.2.1 n)
  have bad : ¬ Matched S D 0 v w := fun h => badD (matching_persists S hd h cellD bounds.1 bounds.2)
  have bad' : ¬ Matched S B m v w := by simpa only [D,Matched,seen,shift_tiles,zero_add] using bad
  exact mem_iUnion.mpr ⟨(v,w),mem_iUnion.mpr ⟨(mem_badList S).mpr ⟨hd',bad',hv,hw⟩,a,b,cellD,badD,bounds.1,bounds.2,hx⟩⟩

private theorem split_mass (B : FamilyPair S) (m n : ℕ) {l u}
    (hl : l ∈ allVertices S B 0) (hu : u ∈ allVertices S B 0) :
    volume.real (inside S B (n+m) l u) ≤ ∑ p ∈ badList S B m (S.ρ^m*l) (S.ρ^m*u),
      volume.real (inside S (shiftPair S B m) n p.1 p.2) := by
  let T := badList S B m (S.ρ^m*l) (S.ρ^m*u)
  have fin (p : ℝ × ℝ) : volume (inside S (shiftPair S B m) n p.1 p.2) < ⊤ :=
    (measure_mono (inside_sub S _ _ _ _)).trans_lt (by simp [Real.volume_Ioo])
  exact (measureReal_mono (split_inside S B m n hl hu) (measure_biUnion_lt_top T.finite_toSet
    (fun p _ => fin p)).ne).trans (measureReal_biUnion_finset_le ..)

private theorem loss_exponent (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ S.ρ^m-b/maxTile S ≤ S.ρ^((1-ε)*(m:ℝ)) := by
  have pos := zero_lt_one.trans S.hp.2.2.1
  have H := (S.hl.1 ⟨0,by have := S.two; omega⟩).trans_le (max_bound S _)
  let f (e : ℝ) := S.ρ^((1-e)*(m:ℝ))
  have cont : Continuous f := (Real.continuous_const_rpow pos.ne').comp ((continuous_const.sub continuous_id).mul continuous_const)
  have openU : IsOpen {e : ℝ | S.ρ^m-b/maxTile S < f e} := isOpen_lt continuous_const cont
  have mem : (0 : ℝ) ∈ {e : ℝ | S.ρ^m-b/maxTile S < f e} := by
    simpa [f] using (sub_lt_self (S.ρ^m) (div_pos hb H))
  obtain ⟨a,u,⟨ha,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (openU.mem_nhds mem)
  obtain ⟨e,he,h'⟩ := exists_between (lt_min hu zero_lt_one)
  exact ⟨e,he,h'.trans_le (min_le_right ..),(hsub ⟨ha.trans he,h'.trans_le (min_le_left ..)⟩).le⟩

private theorem cell_mass {m : ℕ} (hm : 1 ≤ m) {b ε : ℝ} (hb : 0 < b) (he : ε < 1)
    (low : ∀ D v w, Cell S D 0 v w → b ≤ w-v)
    (good : ∀ B l u, Cell S B 0 l u → goodChild S B l u m)
    (rate : S.ρ^m-b/maxTile S ≤ S.ρ^((1-ε)*(m:ℝ))) (k : ℕ) :
    ∀ B l u, Cell S B 0 l u → volume.real (inside S B k l u) ≤
      S.ρ^m*S.ρ^((1-ε)*(k:ℝ))*(u-l) := by
  have pos := zero_lt_one.trans S.hp.2.2.1
  have H := (S.hl.1 ⟨0,by have := S.two; omega⟩).trans_le (max_bound S _)
  let f (k : ℕ) := S.ρ^((1-ε)*(k:ℝ))
  have fp (k) : 0 < f k := Real.rpow_pos_of_pos pos _
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B l u hc
    by_cases small : k < m
    · have h := measureReal_mono (μ := volume) (inside_sub S B k l u) (by simp [Real.volume_Ioo])
      rw [Real.volume_real_Ioo_of_le (mul_le_mul_of_nonneg_left hc.1.le (pow_nonneg pos.le _)),← mul_sub] at h
      have hk : S.ρ^k ≤ S.ρ^m := pow_le_pow_right₀ S.hp.2.2.1.le small.le
      have hf : 1 ≤ f k := Real.one_le_rpow S.hp.2.2.1.le (mul_nonneg (sub_nonneg.mpr he.le) (Nat.cast_nonneg _))
      exact h.trans (mul_le_mul_of_nonneg_right (hk.trans (le_mul_of_one_le_right (pow_nonneg pos.le _) hf)) (sub_nonneg.mpr hc.1.le))
    · let n := k-m
      have hnk : n < k := by dsimp [n]; omega
      have hk : n+m=k := by dsimp [n]; omega
      let T := badList S B m (S.ρ^m*l) (S.ρ^m*u)
      have each (p : ℝ × ℝ) (hp : p ∈ T) := ih n hnk (shiftPair S B m) p.1 p.2
        (by simpa only [Cell,shift_tiles,zero_add] using ((mem_badList S).mp hp).1)
      have loss := first_loss S hc (good B l u hc) low
      have frac : b/maxTile S*(u-l) ≤ b := by
        calc
          _ ≤ b/maxTile S*maxTile S := mul_le_mul_of_nonneg_left (cell_length_bound S hc) (div_nonneg hb.le H.le)
          _ = b := div_mul_cancel₀ _ H.ne'
      have width : ∑ p ∈ T, (p.2-p.1) ≤ f m*(u-l) :=
        loss.trans ((by linarith only [frac,sub_mul (S.ρ^m) (b/maxTile S) (u-l)] :
          S.ρ^m*(u-l)-b ≤ (S.ρ^m-b/maxTile S)*(u-l)).trans (mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr hc.1.le)))
      have factor : f n*f m = f k := by rw [← hk]; simp only [f,Nat.cast_add,mul_add,Real.rpow_add pos]
      calc
        _ = volume.real (inside S B (n+m) l u) := by rw [hk]
        _ ≤ _ := split_mass S B m n hc.2.1 hc.2.2.1
        _ ≤ ∑ p ∈ T, (S.ρ^m*f n)*(p.2-p.1) := Finset.sum_le_sum each
        _ = (S.ρ^m*f n)*∑ p ∈ T, (p.2-p.1) := (Finset.mul_sum ..).symm
        _ ≤ (S.ρ^m*f n)*(f m*(u-l)) := mul_le_mul_of_nonneg_left width (mul_nonneg (pow_nonneg pos.le _) (fp _).le)
        _ = _ := by change _ = S.ρ^m*f k*(u-l); rw [← factor]; ring

private theorem window_mass {m : ℕ} {ε : ℝ}
    (cell : ∀ k B l u, Cell S B 0 l u → volume.real (inside S B k l u) ≤ S.ρ^m*S.ρ^((1-ε)*(k:ℝ))*(u-l))
    (B : FamilyPair S) {l u : ℝ} (hle : l ≤ u) (k : ℕ) :
    volume (badCells S B k (Icc (S.ρ^k*l) (S.ρ^k*u))) ≤
      ENNReal.ofReal ((S.ρ^m*(1+2*maxTile S))*(1+(u-l))*S.ρ^((1-ε)*(k:ℝ))) := by
  have pos := zero_lt_one.trans S.hp.2.2.1
  have H := (S.hl.1 ⟨0,by have := S.two; omega⟩).trans_le (max_bound S _)
  obtain ⟨a,a',ha,hla⟩ := right_cell S (B := B) (k := 0) l
  obtain ⟨b',b,hb,hub⟩ := right_cell S (B := B) (k := 0) u
  have hab : a < b := (hla.1.trans hle).trans_lt hub.2
  have widen : b-a ≤ (1+2*maxTile S)*(1+(u-l)) := by
    nlinarith [cell_length_bound S ha,cell_length_bound S hb,hla.2,hub.1,mul_nonneg H.le (sub_nonneg.mpr hle)]
  let W := badCells S B k (Icc (S.ρ^k*l) (S.ρ^k*u))
  have hp := pow_pos pos k
  have sub : W ⊆ inside S B k a b := by
    rintro x ⟨v,w,hd,hm,⟨z,hz,hzc⟩,hx⟩
    have low := (mul_le_mul_of_nonneg_left hla.1 hp.le).trans hz.1
    have high := hz.2.trans_lt (mul_lt_mul_of_pos_left hub.2 hp)
    have hl : S.ρ^k*a ≤ v := le_of_not_gt fun h => Set.disjoint_left.mp hd.2.2.2 ⟨h,low.trans_lt hzc.2⟩ (vertex_iter S ha.2.1 k)
    have hu : w ≤ S.ρ^k*b := le_of_not_gt fun h => Set.disjoint_left.mp hd.2.2.2 ⟨hzc.1.trans high,h⟩ (vertex_iter S hb.2.2.1 k)
    exact ⟨v,w,hd,hm,hl,hu,hx⟩
  have fin : volume (inside S B k a b) ≠ ⊤ := ((measure_mono (inside_sub S B k a b)).trans_lt (by simp [Real.volume_Ioo])).ne
  apply (measure_mono sub).trans
  rw [← ofReal_measureReal fin]
  apply ENNReal.ofReal_le_ofReal
  let T := badList S B 0 a b
  let q := S.ρ^m*S.ρ^((1-ε)*(k:ℝ))
  have h := split_mass S B 0 k ha.2.1 hb.2.2.1
  simp only [Nat.add_zero,pow_zero,one_mul] at h
  have each (p : ℝ × ℝ) (hp : p ∈ T) :=
    cell k (shiftPair S B 0) p.1 p.2 (by simpa only [Cell,shift_tiles,zero_add] using ((mem_badList S).mp hp).1)
  have w := sum_widths S (B := B) (k := 0) hab.le T (fun p hp => ⟨((mem_badList S).mp hp).1,((mem_badList S).mp hp).2.2⟩)
  calc
    _ ≤ _ := h
    _ ≤ ∑ p ∈ T, q*(p.2-p.1) := Finset.sum_le_sum each
    _ = q*∑ p ∈ T, (p.2-p.1) := (Finset.mul_sum ..).symm
    _ ≤ q*((1+2*maxTile S)*(1+(u-l))) := mul_le_mul_of_nonneg_left (w.trans widen) (mul_nonneg (pow_nonneg pos.le _) (Real.rpow_pos_of_pos pos _).le)
    _ = _ := by dsimp [q]; ring

/-- Lemma 4.5 [le:match]. Uniform constants, outside the family and cell quantifiers. -/
theorem matching : ∃ (m : ℕ) (ε C : ℝ), 1 ≤ m ∧ 0 < ε ∧ ε < 1 ∧ MatchingEstimate S m ε C := by
  obtain ⟨m,hm,good⟩ := uniform_good S
  obtain ⟨b,hb,hlen⟩ := (cell_records S).1
  obtain ⟨ε,he,hlt,rate⟩ := loss_exponent S m hb
  have H := (S.hl.1 ⟨0,by have := S.two; omega⟩).trans_le (max_bound S _)
  refine ⟨m,ε,S.ρ^m*(1+2*maxTile S),hm,he,hlt,mul_nonneg
    (pow_nonneg (zero_lt_one.trans S.hp.2.2.1).le _) (by linarith),fun B =>
    ⟨good B,frequent_good S good B,fun _ _ hle => window_mass S
      (cell_mass S hm hb hlt (fun D v w h => (hlen D v w h).1) good rate) B hle⟩⟩
end Pisot
