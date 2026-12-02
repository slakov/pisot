import Pisot.Sec4_MatchingFamilies
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace Pisot
open Set Function MeasureTheory
variable {d : ℕ}
/-- §5, Lemma 5.1 [le:chainaction]. Boundary row, endpoint minus start. -/
def boundaryRow (i : Fin d) : Laurent d := mon (step i) - 1
/-- §5, Lemma 5.1 [le:chainaction]. Pair a row of Laurent polynomials with an edge column. -/
def pairRow (η c : Chain d) := ∑ i, η i * c i
/-- §5, Lemma 5.1 [le:chainaction]. Boundary of a chain. -/
def boundary (c : Chain d) := pairRow boundaryRow c
/-- §5, Lemma 5.1 [le:chainaction]. Replace every exponent by its k-fold transpose image. -/
def twist (σ : Subst d) (k : ℕ) (D : Laurent d) : Laurent d :=
  D.sum fun p q => Finsupp.single ((expand σ)^[k] p) q
private def expHom (σ : Subst d) : Lattice d →+ Lattice d :=
  { toFun := expand σ, map_zero' := Matrix.mulVec_zero _, map_add' := Matrix.mulVec_add _ }

private def action (σ : Subst d) : Laurent d →+* Laurent d := AddMonoidAlgebra.mapDomainRingHom ℚ (expHom σ)

private theorem mon_mul (p q : Lattice d) : mon p * mon q = mon (p+q) := by
  simp [mon,AddMonoidAlgebra.single_mul_single]

private theorem path_translate (t p : Lattice d) (w : List (Fin d)) :
    mon t • path p w = path (t+p) w := by
  induction w generalizing p with
  | nil => simp [path]
  | cons i w ih =>
    rw [path,smul_add,ih,path,add_assoc]
    congr 1
    ext1 j
    by_cases h : j=i
    · subst j; simp [Pi.smul_apply,smul_eq_mul,mon_mul]
    · simp [Pi.smul_apply,Pi.single_eq_of_ne h]

private theorem expand_step (σ : Subst d) (i : Fin d) : expand σ (step i) = ab (σ.word i) := by
  funext j
  simp [expand,step,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,matrix,ab]

private theorem ab_nil : ab ([] : List (Fin d)) = 0 := by ext i; simp [ab]

private theorem ab_cons (i : Fin d) (w : List (Fin d)) : ab (i::w) = step i + ab w := by
  funext j
  by_cases h : i=j <;> simp [h,ab,step,eq_comm,add_comm]

private theorem action_mon (σ : Subst d) (p : Lattice d) : action σ (mon p) = mon (expand σ p) :=
  Finsupp.mapDomain_single

private theorem path_append (p : Lattice d) (w v : List (Fin d)) :
    path p (w++v) = path p w + path (p+ab w) v := by
  induction w generalizing p with
  | nil => simp [path,ab_nil]
  | cons i w ih =>
    simp only [List.cons_append,path,ih,ab_cons,add_assoc]

private theorem push_formula (σ : Subst d) (c : Chain d) :
    push σ c = ∑ i, action σ (c i) • path 0 (σ.word i) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  change _ = (∑ p ∈ (c i).support, (AddMonoidAlgebra.single (expand σ p) (c i p) : Laurent d)) • _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p _
  have eq : (AddMonoidAlgebra.single (expand σ p) (c i p) : Laurent d) = (c i p) • mon (expand σ p) := by
    simp [mon,AddMonoidAlgebra.single]
  rw [eq,smul_assoc,path_translate,add_zero]

private theorem push_add (σ : Subst d) (c e : Chain d) : push σ (c+e) = push σ c + push σ e := by
  simp [push_formula,add_smul,Finset.sum_add_distrib]

private theorem push_smul (σ : Subst d) (D : Laurent d) (c : Chain d) :
    push σ (D • c) = action σ D • push σ c := by
  simp only [push_formula,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,map_mul,mul_smul]

private theorem push_edge (σ : Subst d) (i : Fin d) (p : Lattice d) :
    push σ (Pi.single i (mon p)) = path (expand σ p) (σ.word i) := by
  rw [push_formula,Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    rw [action_mon,path_translate,add_zero]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

private theorem push_path (σ : Subst d) (p : Lattice d) (w : List (Fin d)) :
    push σ (path p w) = path (expand σ p) (substWord σ w) := by
  induction w generalizing p with
  | nil => simp [path,substWord,push_formula]
  | cons i w ih =>
    rw [path,push_add,push_edge,ih]
    simp only [substWord,List.flatMap_cons,path_append,expand,Matrix.mulVec_add]
    rw [← expand_step σ i]; rfl

private theorem boundary_add (c e : Chain d) : boundary (c+e) = boundary c + boundary e := by
  simp [boundary,pairRow,mul_add,Finset.sum_add_distrib]

private def boundaryLin : Chain d →ₗ[Laurent d] Laurent d where
  toFun := boundary
  map_add' := boundary_add
  map_smul' D c := by
    simp [boundary,pairRow,Finset.mul_sum,mul_left_comm,smul_eq_mul]

private theorem boundary_edge (i : Fin d) (p : Lattice d) :
    boundary (Pi.single i (mon p)) = mon (p+step i) - mon p := by
  unfold boundary pairRow
  rw [Finset.sum_eq_single i]
  · simp [boundaryRow,sub_mul,mon_mul,add_comm]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

private theorem boundary_path (p : Lattice d) (w : List (Fin d)) :
    boundary (path p w) = mon (p+ab w)-mon p := by
  induction w generalizing p with
  | nil => simp [path,ab_nil,boundary,pairRow]
  | cons i w ih =>
    rw [path,boundary_add,boundary_edge,ih]
    rw [ab_cons,add_assoc]; abel

private theorem boundary_push (σ : Subst d) (c : Chain d) : boundary (push σ c) = action σ (boundary c) := by
  change boundaryLin (push σ c) = _
  rw [push_formula,map_sum]
  unfold boundary pairRow
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change action σ (c i) * boundary (path 0 (σ.word i)) = _
  rw [boundary_path,map_mul,mul_comm,zero_add]
  congr 1
  unfold boundaryRow
  rw [map_sub,map_one]
  rw [action_mon,expand_step]; rfl

private theorem twist_iter (σ : Subst d) (k : ℕ) (D : Laurent d) :
    twist σ k D = (action σ)^[k] D := by
  change Finsupp.mapDomain ((expand σ)^[k]) D = _
  induction k with
  | zero => exact Finsupp.mapDomain_id
  | succ k ih =>
    rw [iterate_succ',Finsupp.mapDomain_comp,ih,iterate_succ_apply']; rfl

private theorem expand_inj [NeZero d] (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ) : Injective (expand σ) := by
  let f := Int.castRingHom ℚ
  have inv := (primitivity σ ρ hp).2.1
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_transpose _).mpr inv)
  intro p q eq
  have eq' : f ∘ p = f ∘ q := by
    apply inj
    funext j
    exact (f.map_mulVec (matrix σ).transpose p j).symm.trans ((congrArg (fun z : Lattice d => f (z j)) eq).trans (f.map_mulVec _ q j))
  funext j
  exact_mod_cast (show (p j : ℚ) = q j from congrFun eq' j)

/-- Lemma 5.1 [le:chainaction]. Paths, semilinearity, norm of a twist, boundary and cycles. -/
theorem chainAction [NeZero d] (σ : Subst d) (ρ : ℝ) (hp : IrredPisot σ ρ)
    (k : ℕ) (p : Lattice d) (w : List (Fin d)) (c : Chain d) (D : Laurent d) :
    (push σ)^[k] (path p w) = path ((expand σ)^[k] p) ((substWord σ)^[k] w) ∧
    (push σ)^[k] (D • c) = twist σ k D • (push σ)^[k] c ∧
    polyNorm (twist σ k D) = polyNorm D ∧ boundary ((push σ)^[k] c) = twist σ k (boundary c) ∧
    (boundary c = 0 → boundary ((push σ)^[k] c) = 0) := by
  have path_id (n : ℕ) : (push σ)^[n] (path p w) = path ((expand σ)^[n] p) ((substWord σ)^[n] w) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply',ih,push_path]
  have semi (n : ℕ) : (push σ)^[n] (D • c) = (action σ)^[n] D • (push σ)^[n] c := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply',ih,push_smul]
  have bd (n : ℕ) : boundary ((push σ)^[n] c) = (action σ)^[n] (boundary c) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply',boundary_push,ih]
  refine ⟨path_id k,by rw [twist_iter]; exact semi k,?_,by rw [twist_iter]; exact bd k,?_⟩
  · exact Finsupp.sum_mapDomain_index_inj ((expand_inj σ ρ hp).iterate k)
  · intro h
    rw [bd,h]
    exact iterate_fixed (map_zero (action σ)) k
variable (S : Setting d)
/-- §5, Lemma 5.2 [le:decay]. Height on integer lattice points. -/
def ht (p : Lattice d) := height S (fun i => p i)
/-- §5, Lemma 5.2 [le:decay]. Inverse of height on its image, used only at same-phase vertex offsets. -/
def liftAt (o v : ℝ) : Lattice d := invFun (ht S) (v-o)
/-- §5, Lemma 5.2 [le:decay]. Include exactly the tiles from the tile containing l through the tile containing u. -/
def selected (P : Tiles d) (l u : ℝ) := patchOn S.h P (Icc l u)
/-- §5, Lemma 5.2 [le:decay]. Finite path sum in one row between the two cuts. -/
def rowPath (P : Tiles d) (o l u : ℝ) : Chain d :=
  ∑ᶠ e : selected S P l u, Pi.single e.1.2 (mon (liftAt S o e.1.1))
/-- §5, Lemma 5.2 [le:decay]. Exactly the chains constructed by the paper; no cycle or decay condition. -/
def differences : Set (Chain d) := {c | ∃ (B : FamilyPair S) (o l u : ℝ),
  (∃ i, o ∈ vertices (rowTiles S B 0 i)) ∧ l < u ∧
  (∀ x ∈ ({l,u} : Set ℝ), ∃ a b, Cell S B 0 a b ∧ Matched S B 0 a b ∧ x ∈ Ioo a b) ∧
  c = (∑ i, rowPath S (rowTiles S B 0 (false,i)) o l u) -
    ∑ i, rowPath S (rowTiles S B 0 (true,i)) o l u}
private theorem ht_add (p q : Lattice d) : ht S (p+q) = ht S p + ht S q := by
  simp [ht, height, mul_add, Finset.sum_add_distrib]

private theorem ht_injective : Injective (ht S) := by
  intro p q he
  have h := Fintype.linearIndependent_iffₛ.mp (independent S).1
    (fun i => (p i : ℚ)) (fun i => (q i : ℚ))
    (by simpa [ht,height,Rat.smul_def,mul_comm] using he)
  funext i
  have hi : (p i : ℚ) = q i := h i
  exact_mod_cast hi

private theorem row_phase (B : FamilyPair S) (i : Row S) :
    phase S (rowHist S B i) = familyPhase S B.left := by
  rcases i with ⟨_|_,i⟩
  · exact B.left.2.1 _ _
  · exact (B.right.2.1 _ _).trans B.same.symm

/-- §5, construction immediately before Lemma 5.2 [le:decay].
The lifted finite sums use offsets in the image of height. -/
theorem liftData (B : FamilyPair S) (o : ℝ) (ho : ∃ i, o ∈ vertices (rowTiles S B 0 i)) :
    (∀ i v, v ∈ vertices (rowTiles S B 0 i) → ht S (liftAt S o v) = v-o) ∧
    ∀ i l u, (selected S (rowTiles S B 0 i) l u).Finite := by
  obtain ⟨j,hj⟩ := ho
  obtain ⟨θ,hθ⟩ := contraction S
  obtain ⟨C,hC⟩ := transverse S θ hθ
  constructor
  · intro i v hv
    have eq := congrFun ((row_phase S B i).trans (row_phase S B j).symm) 0
    obtain ⟨p,hp,_⟩ := ((samePhase S θ C hC).1 _ _ eq _ hv _ hj).1
    exact invFun_eq ⟨p,hp⟩
  · intro i l u
    let P := rowHist S B i
    apply (Set.finite_iUnion (fun a : Fin d => (((markedData S P 0 0).2
      (l-maxTile S) (u+1) a).image (fun x => (x,a))))).subset
    rintro ⟨v,a⟩ ⟨he,x,hx,hcov⟩
    have high : S.h a ≤ maxTile S := Finset.le_sup' S.h (Finset.mem_univ _)
    exact mem_iUnion.mpr ⟨a,v,⟨he,by linarith [hx.1,hcov.2],by linarith [hx.2,hcov.1]⟩,rfl⟩
private theorem cover_exists (P : History S) (x : ℝ) :
    ∃ e ∈ (P.1 0).1, covers S.h e x := by
  obtain ⟨s,hs⟩ := (markedData S P x 0).1
  obtain ⟨e,he,h,_⟩ := (show s ∈ superStarts S P x 0 by rw [hs]; exact mem_singleton _)
  exact ⟨e,he,by simpa using h⟩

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

private theorem view_subset (P : Hull S.σ S.h) {x} {e} (he : e ∈ {e ∈ P.1 | covers S.h e x}) :
    {e ∈ P.1 | covers S.h e x} = {e} := by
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
  exact eq.trans (view_subset S _ (show e ∈ {e ∈ rowTiles S B k i | covers S.h e y} from
    ⟨he,hl.trans hy.1.le,hy.2.trans_le hu⟩)).symm

private def cutTile (B : FamilyPair S) (i : Row S) (x : ℝ) :=
  (cover_exists S (rowHist S B i) x).choose

private theorem cut_spec (B : FamilyPair S) (i : Row S) (x : ℝ) :
    cutTile S B i x ∈ seen S B 0 i x := (cover_exists S (rowHist S B i) x).choose_spec

private theorem cut_sum {B : FamilyPair S} {x : ℝ}
    (cut : ∃ a b, Cell S B 0 a b ∧ Matched S B 0 a b ∧ x ∈ Ioo a b)
    {A : Type*} [AddCommMonoid A] (f : ℝ × Fin d → A) :
    ∑ i, f (cutTile S B (false,i) x) = ∑ i, f (cutTile S B (true,i) x) := by
  classical
  obtain ⟨a,b,hc,hm,hx⟩ := cut
  let e (s : Bool) (i : Fin (rank S)) := cutTile S B (s,i) x
  have inj (s : Bool) : Injective (e s) := by
    intro i j h
    by_contra hn
    have hi := (cut_spec S B (s,i) x).1
    have hj := (cut_spec S B (s,j) x).1
    change cutTile S B (s,i) x = cutTile S B (s,j) x at h
    rw [← h] at hj
    cases s with
    | false => exact Set.disjoint_left.mp (B.left.2.2 i j hn 0) hi hj
    | true => exact Set.disjoint_left.mp (B.right.2.2 i j hn 0) hi hj
  have both (s : Bool) : (⋃ i,seen S B 0 (s,i) ((a+b)/2)) = range (e s) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [view_on_cell S hc _ (show (a+b)/2 ∈ Ioo a b from ⟨by linarith [hc.1],by linarith [hc.1]⟩) hx] at hi
      have hh := view_subset S _ (cut_spec S B (s,i) x)
      exact ⟨i,(Set.mem_singleton_iff.mp (hh ▸ hi)).symm⟩
    · rintro ⟨i,rfl⟩
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [view_on_cell S hc _ (show (a+b)/2 ∈ Ioo a b from ⟨by linarith [hc.1],by linarith [hc.1]⟩) hx]
      exact cut_spec S B (s,i) x
  have eq : Finset.univ.image (e false) = Finset.univ.image (e true) := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using (both false).symm.trans (hm.trans (both true))
  calc
    _ = ∑ p ∈ Finset.univ.image (e false), f p := (Finset.sum_image (inj false).injOn).symm
    _ = ∑ p ∈ Finset.univ.image (e true), f p := by rw [eq]
    _ = _ := Finset.sum_image (inj true).injOn

private theorem row_boundary (B : FamilyPair S) {o : ℝ} (ho : ∃ i, o ∈ vertices (rowTiles S B 0 i))
    (i : Row S) {l u : ℝ} (hlu : l ≤ u) :
    boundary (rowPath S (rowTiles S B 0 i) o l u) =
      mon (liftAt S o ((cutTile S B i u).1 + S.h (cutTile S B i u).2)) - mon (liftAt S o (cutTile S B i l).1) := by
  classical
  let P := (rowHist S B i).1 0
  obtain ⟨x,s,hP⟩ := P.2
  let v (k : ℤ) := start S.h x.1 k - s
  let e (k : ℤ) := (v k,x.1 k)
  have row : rowTiles S B 0 i = layout S.h x.1 s := hP
  have mono : StrictMono v := fun _ _ h => sub_lt_sub_right (start_mono S x.1 h) _
  have suc (k) : v (k+1) = v k + S.h (x.1 k) := by dsimp [v]; rw [start_succ]; ring
  have tile (k) : e k ∈ rowTiles S B 0 i := row.symm ▸ ⟨k,rfl⟩
  have lift (k) := (liftData S B o ho).1 i (v k) ⟨x.1 k,tile k⟩
  have stepLift (k) : liftAt S o (v k) + step (x.1 k) = liftAt S o (v (k+1)) := by
    apply ht_injective S
    rw [ht_add,lift,lift,suc]
    simp [ht,height,step,Pi.single_apply,mul_ite]; ring
  have cuts (y : ℝ) : ∃ k, cutTile S B i y = e k ∧ v k ≤ y ∧ y < v (k+1) := by
    have h := cut_spec S B i y
    obtain ⟨k,hk⟩ := row ▸ h.1
    refine ⟨k,hk,?_⟩
    have c := h.2
    rw [show cutTile S B i y=e k from hk] at c
    exact ⟨c.1,(suc k).symm ▸ c.2⟩
  obtain ⟨m,hm,hl,hl'⟩ := cuts l
  obtain ⟨n,hn,hu,hu'⟩ := cuts u
  have hmn : m ≤ n := by have := mono.lt_iff_lt.mp (hl.trans_lt (hlu.trans_lt hu')); omega
  let N := (n+1-m).toNat
  have endN : m+(N:ℤ)=n+1 := by dsimp [N]; omega
  let T := selected S (rowTiles S B 0 i) l u
  letI : Fintype T := ((liftData S B o ho).2 i l u).fintype
  have mem (j : ℤ) : e j ∈ T ↔ m ≤ j ∧ j ≤ n := by
    constructor
    · rintro ⟨_,y,hy,hcov⟩
      have hh : v j ≤ y ∧ y < v (j+1) := ⟨hcov.1,(suc j).symm ▸ hcov.2⟩
      have h₁ := mono.lt_iff_lt.mp (hl.trans_lt (hy.1.trans_lt hh.2))
      have h₂ := mono.lt_iff_lt.mp (hh.1.trans_lt (hy.2.trans_lt hu'))
      omega
    · rintro ⟨h₁,h₂⟩
      refine ⟨tile j,max l (v j),⟨le_max_left ..,max_le hlu ((mono.monotone h₂).trans hu)⟩,le_max_right ..,?_⟩
      rw [show (e j).1 + S.h (e j).2 = v (j+1) from (suc j).symm]
      exact max_lt (hl'.trans_le (mono.monotone (by omega))) (mono (by omega))
  let index (t : Fin N) : T := ⟨e (m+t.val),(mem _).mpr ⟨by omega,by have := t.isLt; omega⟩⟩
  have inj : Injective index := fun a b h => Fin.ext (by
    have := mono.injective (congrArg (fun z : T => z.1.1) h : v (m+a.val) = v (m+b.val)); omega)
  have onto : Surjective index := by
    rintro ⟨z,hz⟩
    obtain ⟨j,hj⟩ := row ▸ hz.1
    have heq : z = e j := hj
    have range := (mem j).mp (heq ▸ hz)
    refine ⟨⟨(j-m).toNat,by omega⟩,Subtype.ext ?_⟩
    change e (m+_) = z
    rw [show m+((j-m).toNat:ℤ)=j by omega,← heq]
  let L (t : ℕ) := mon (liftAt S o (v (m+t)))
  change boundaryLin (∑ᶠ z : T, Pi.single z.1.2 (mon (liftAt S o z.1.1))) = _
  rw [finsum_eq_sum_of_fintype,map_sum,← (Equiv.ofBijective index ⟨inj,onto⟩).sum_comp]
  calc
    _ = ∑ t : Fin N, (L (t.val+1)-L t.val) := by
      apply Finset.sum_congr rfl
      intro t _
      change boundary (Pi.single (x.1 (m+t.val)) (mon (liftAt S o (v (m+t.val))))) = _
      rw [boundary_edge,stepLift]
      simp only [L,Nat.cast_succ,add_assoc]
    _ = L N - L 0 := by rw [Fin.sum_univ_eq_sum_range (fun t => L (t+1)-L t),Finset.sum_range_sub]
    _ = _ := by simp only [L,endN,Nat.cast_zero,add_zero,hm,hn,e,suc]

/-- §5, construction immediately before Lemma 5.2 [le:decay]. Cancellation at both cuts. -/
theorem differenceBoundary (c : Chain d) (hc : c ∈ differences S) : boundary c = 0 := by
  obtain ⟨B,o,l,u,ho,hlu,cuts,rfl⟩ := hc
  change boundaryLin _ = _
  rw [map_sub,map_sum,map_sum]
  change (∑ i, boundary (rowPath S _ _ _ _)) - (∑ i, boundary (rowPath S _ _ _ _)) = _
  simp_rw [row_boundary S B ho _ hlu.le]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,cut_sum S (cuts l (by simp))
    (fun e => mon (liftAt S o e.1)),cut_sum S (cuts u (by simp))
    (fun e => mon (liftAt S o (e.1+S.h e.2))),sub_self]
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

private theorem row_succ (B : FamilyPair S) (k) (i) :
    rowTiles S B (k+1) i = inflate S.σ S.ρ S.h (rowTiles S B k i) := by
  simp only [rowTiles,iterate_succ_apply']
  exact (parents S).choose_spec.1 _

private def edge (o : ℝ) (e : ℝ × Fin d) : Chain d := Pi.single e.2 (mon (liftAt S o e.1))

private def wordTiles (s : ℝ) : List (Fin d) → Finset (ℝ × Fin d)
  | [] => ∅
  | i::w => insert (s,i) (wordTiles (s+S.h i) w)

private theorem word_start {s w e} (h : e ∈ wordTiles S s w) : s ≤ e.1 := by
  induction w generalizing s with
  | nil => simp [wordTiles] at h
  | cons i w ih =>
    rcases Finset.mem_insert.mp h with rfl|h
    · exact le_rfl
    · exact (le_add_of_nonneg_right (S.hl.1 i).le).trans (ih h)

private theorem word_tag (s : ℝ) (w : List (Fin d)) (e : ℝ × Fin d) :
    e ∈ wordTiles S s w ↔ ∃ t ∈ tagged S.h w, e = (s+t.2,t.1) := by
  simp only [tagged_iff]
  constructor
  · intro h
    induction w generalizing s with
    | nil => simp [wordTiles] at h
    | cons i w ih =>
      rcases Finset.mem_insert.mp h with h|h
      · exact ⟨_,⟨0,by simp,rfl⟩,by simpa [lengthH] using h⟩
      · obtain ⟨_,⟨j,hj,rfl⟩,he⟩ := ih _ h
        exact ⟨_,⟨j+1,by simpa using hj,rfl⟩,by simpa [lengthH,add_assoc] using he⟩
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    induction w generalizing s j with
    | nil => simp at hj
    | cons i w ih =>
      cases j with
      | zero => simp [wordTiles,lengthH]
      | succ j =>
        apply Finset.mem_insert_of_mem
        simpa [lengthH,add_assoc] using ih (s+S.h i) j (by simpa using hj)

private theorem ht_step (i : Fin d) : ht S (step i) = S.h i := by
  simp [ht,height,step,Pi.single_apply,mul_ite]

private theorem ht_expand (p : Lattice d) : ht S (expand S.σ p) = S.ρ*ht S p := by
  simp only [ht,height,expand,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Int.cast_sum,Int.cast_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (∑ j, (matrix S.σ i j : ℝ)*S.h j)*p i := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := by rw [S.hl.2]; ring

private theorem path_tiles (o : ℝ) (p : Lattice d) (w : List (Fin d)) :
    path p w = ∑ e ∈ wordTiles S (o+ht S p) w, edge S o e := by
  induction w generalizing p with
  | nil => simp [path,wordTiles]
  | cons i w ih =>
    have h : (o+ht S p,i) ∉ wordTiles S (o+ht S p+S.h i) w := fun hh => by
      have := word_start S hh; dsimp at this; linarith [S.hl.1 i]
    rw [path,wordTiles,Finset.sum_insert h,ih,ht_add,ht_step,← add_assoc]
    have eq : liftAt S o (o+ht S p) = p := by simp only [liftAt,add_sub_cancel_left]; exact leftInverse_invFun (ht_injective S) _
    rw [edge]; simp only [eq]

private def children (e : ℝ × Fin d) := wordTiles S (S.ρ*e.1) (S.σ.word e.2)

private theorem children_bounds {e f : ℝ × Fin d} (hf : f ∈ children S e) :
    S.ρ*e.1 ≤ f.1 ∧ f.1+S.h f.2 ≤ S.ρ*(e.1+S.h e.2) := by
  obtain ⟨t,ht,rfl⟩ := (word_tag S _ _ _).mp hf
  have hh := tag_bounds S ht
  dsimp; constructor <;> nlinarith [hh.1,hh.2]

private theorem child_sum (o : ℝ) {e : ℝ × Fin d} (he : ht S (liftAt S o e.1) = e.1-o) :
    push S.σ (edge S o e) = ∑ f ∈ children S e, edge S (S.ρ*o) f := by
  rw [edge,push_edge,path_tiles S (S.ρ*o),ht_expand,he]
  simp only [children,show S.ρ*o+S.ρ*(e.1-o)=S.ρ*e.1 by ring]

private def progeny (e : ℝ × Fin d) : ℕ → Finset (ℝ × Fin d)
  | 0 => {e}
  | k+1 => (progeny e k).biUnion (children S)

private theorem progeny_bounds {e f : ℝ × Fin d} {k} (h : f ∈ progeny S e k) :
    S.ρ^k*e.1 ≤ f.1 ∧ f.1+S.h f.2 ≤ S.ρ^k*(e.1+S.h e.2) := by
  induction k generalizing f with
  | zero => obtain rfl := Finset.mem_singleton.mp h; simp
  | succ k ih =>
    obtain ⟨g,hg,hf⟩ := Finset.mem_biUnion.mp h
    have H := ih hg
    have hh := children_bounds S hf
    have hp := (zero_lt_one.trans S.hp.2.2.1).le
    rw [pow_succ',mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left H.1 hp).trans hh.1,hh.2.trans (mul_le_mul_of_nonneg_left H.2 hp)⟩

private theorem descent_tiles (B : FamilyPair S) (i : Row S) (k : ℕ) {f} :
    f ∈ rowTiles S B k i ↔ ∃ e ∈ rowTiles S B 0 i, f ∈ progeny S e k := by
  induction k generalizing f with
  | zero => simp [progeny]
  | succ k ih =>
    rw [row_succ]
    constructor
    · rintro ⟨g,hg,t,ht,hf⟩
      obtain ⟨e,he,hin⟩ := ih.mp hg
      exact ⟨e,he,Finset.mem_biUnion.mpr ⟨g,hin,(word_tag S _ _ _).mpr ⟨t,ht,hf⟩⟩⟩
    · rintro ⟨e,he,hf⟩
      obtain ⟨g,hg,hf⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨t,ht,eq⟩ := (word_tag S _ _ _).mp hf
      exact ⟨g,ih.mpr ⟨e,he,hg⟩,t,ht,eq⟩

private theorem descendants_disjoint {P : Hull S.σ S.h} {e f : ℝ × Fin d} (he : e ∈ P.1) (hf : f ∈ P.1)
    (hne : e ≠ f) (k : ℕ) : Disjoint (progeny S e k) (progeny S f k) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have h₁ := progeny_bounds S hz
  have h₂ := progeny_bounds S hz'
  have hp := (pow_pos (zero_lt_one.trans S.hp.2.2.1) k).le
  rcases (tile_geometry S P he).2 f hf with eq|h|h
  · exact hne eq.symm
  · linarith [mul_le_mul_of_nonneg_left h hp,h₁.1,h₂.2,S.hl.1 z.2]
  · linarith [mul_le_mul_of_nonneg_left h hp,h₂.1,h₁.2,S.hl.1 z.2]

private def pushHom (σ : Subst d) : Chain d →+ Chain d where
  toFun := push σ
  map_zero' := by simp [push_formula]
  map_add' := push_add σ

private theorem progeny_action {B : FamilyPair S} {i : Row S} {e : ℝ × Fin d} (he : e ∈ rowTiles S B 0 i)
    {o : ℝ} (lift : ht S (liftAt S o e.1) = e.1-o) (k : ℕ) :
    (∀ f ∈ progeny S e k, ht S (liftAt S (S.ρ^k*o) f.1) = f.1-S.ρ^k*o) ∧
    (push S.σ)^[k] (edge S o e) = ∑ f ∈ progeny S e k, edge S (S.ρ^k*o) f := by
  induction k with
  | zero => simpa [progeny] using lift
  | succ k ih =>
    have exact_child {g f} (hg : g ∈ progeny S e k) (hf : f ∈ children S g) :
        ht S (liftAt S (S.ρ^(k+1)*o) f.1) = f.1-S.ρ^(k+1)*o := by
      obtain ⟨t,ht,ef⟩ := (word_tag S _ _ _).mp hf
      obtain ⟨j,_,rfl⟩ := (tagged_iff S _ _).mp ht
      apply invFun_eq
      refine ⟨expand S.σ (liftAt S (S.ρ^k*o) g.1) + ab ((S.σ.word g.2).take j),?_⟩
      rw [ht_add,ht_expand,ih.1 g hg,ef]
      have h : Pisot.ht S (ab ((S.σ.word g.2).take j)) = _ := counts_length S _
      dsimp; rw [h,pow_succ']; ring
    refine ⟨fun f hf => by obtain ⟨g,hg,hf⟩ := Finset.mem_biUnion.mp hf; exact exact_child hg hf,?_⟩
    rw [iterate_succ_apply',ih.2]
    change pushHom S.σ _ = _
    rw [map_sum,progeny,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro g hg
      simpa only [pow_succ',mul_assoc] using child_sum S _ (ih.1 g hg)
    · intro a ha b hb hn
      have inrow (z) (hz : z ∈ progeny S e k) := (descent_tiles S B i k).mpr ⟨e,he,hz⟩
      have h := descendants_disjoint S (inrow a ha) (inrow b hb) hn 1
      simpa [progeny] using h

private def baseSet (B : FamilyPair S) (i : Row S) (l u : ℝ) : Finset (ℝ × Fin d) := by
  classical
  exact if h : (selected S (rowTiles S B 0 i) l u).Finite then h.toFinset else ∅

private theorem base_mem {B : FamilyPair S} {i : Row S} {l u e} :
    e ∈ baseSet S B i l u ↔ e ∈ selected S (rowTiles S B 0 i) l u := by
  obtain ⟨z,hz,_⟩ := cover_exists S (rowHist S B i) 0
  have fin := (liftData S B z.1 ⟨i,z.2,hz⟩).2 i l u
  simp [baseSet,fin]

private def rowSet (B : FamilyPair S) (i : Row S) (k : ℕ) (l u : ℝ) :=
  (baseSet S B i l u).biUnion fun e => progeny S e k

private def sideSet (B : FamilyPair S) (s : Bool) (k : ℕ) (l u : ℝ) :=
  Finset.univ.biUnion fun i => rowSet S B (s,i) k l u

private theorem side_mem {B : FamilyPair S} {s k l u e} :
    e ∈ sideSet S B s k l u ↔ ∃ i p, p ∈ selected S (rowTiles S B 0 (s,i)) l u ∧ e ∈ progeny S p k := by
  simp [sideSet,rowSet,base_mem]

private theorem row_sub {B : FamilyPair S} {i k l u e} (h : e ∈ rowSet S B i k l u) :
    e ∈ rowTiles S B k i := by
  obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp h
  exact (descent_tiles S B i k).mpr ⟨p,((base_mem S).mp hp).1,he⟩

private def iteratePush (σ : Subst d) (k : ℕ) : Chain d →+ Chain d where
  toFun := (push σ)^[k]
  map_zero' := iterate_fixed (pushHom σ).map_zero k
  map_add' c f := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply',ih,push_add]

private theorem side_action (B : FamilyPair S) (s : Bool) {o : ℝ} (ho : ∃ i, o ∈ vertices (rowTiles S B 0 i))
    (l u : ℝ) (k : ℕ) : (iteratePush S.σ k) (∑ i, rowPath S (rowTiles S B 0 (s,i)) o l u) =
    ∑ e ∈ sideSet S B s k l u, edge S (S.ρ^k*o) e := by
  classical
  rw [map_sum,sideSet,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    let T := selected S (rowTiles S B 0 (s,i)) l u
    have fin := (liftData S B o ho).2 (s,i) l u
    letI : Fintype T := fin.fintype
    have base : rowPath S (rowTiles S B 0 (s,i)) o l u = ∑ e ∈ baseSet S B (s,i) l u, edge S o e := by
      change ∑ᶠ e : T, edge S o e.1 = _
      rw [finsum_eq_sum_of_fintype,baseSet,dif_pos fin]
      exact (Finset.sum_subtype _ (by simp [T]) _).symm
    rw [base,map_sum,rowSet,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      have h := (base_mem S).mp hp
      exact (progeny_action S h.1 ((liftData S B o ho).1 _ _ ⟨_,h.1⟩) k).2
    · intro p hp q hq hn
      exact descendants_disjoint S ((base_mem S).mp hp).1 ((base_mem S).mp hq).1 hn k
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have h₁ := row_sub S hi
    have h₂ := row_sub S hj
    cases s with
    | false => exact Set.disjoint_left.mp (B.left.2.2 i j hij k) h₁ h₂
    | true => exact Set.disjoint_left.mp (B.right.2.2 i j hij k) h₁ h₂

private theorem cut_partner {B : FamilyPair S} {x} (cut : ∃ a b, Cell S B 0 a b ∧ Matched S B 0 a b ∧ x ∈ Ioo a b)
    {s : Bool} {i : Fin (rank S)} {p} (hp : p ∈ seen S B 0 (s,i) x) :
    ∃ j, p ∈ seen S B 0 (!s,j) x := by
  obtain ⟨a,b,hc,hm,hx⟩ := cut
  have mid : (a+b)/2 ∈ Ioo a b := ⟨by linarith [hc.1],by linarith [hc.1]⟩
  have both : (⋃ i,seen S B 0 (s,i) ((a+b)/2)) = ⋃ j,seen S B 0 (!s,j) ((a+b)/2) := by
    cases s
    · exact hm
    · exact hm.symm
  rw [view_on_cell S hc _ hx mid] at hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp (both ▸ mem_iUnion.mpr ⟨i,hp⟩ : p ∈ ⋃ j,seen S B 0 (!s,j) ((a+b)/2))
  exact ⟨j,view_on_cell S hc _ mid hx ▸ hj⟩

private theorem survivor_window {B : FamilyPair S} {s k l u} (hlu : l ≤ u)
    (cuts : ∀ x ∈ ({l,u} : Set ℝ), ∃ a b, Cell S B 0 a b ∧ Matched S B 0 a b ∧ x ∈ Ioo a b)
    {e} (he : e ∈ sideSet S B s k l u) (absent : e ∉ sideSet S B (!s) k l u) :
    S.ρ^k*l ≤ e.1 ∧ e.1+S.h e.2 ≤ S.ρ^k*u := by
  obtain ⟨i,p,hp,hf⟩ := (side_mem S).mp he
  have miss (x : ℝ) (hx : x ∈ ({l,u} : Set ℝ)) (h : x ∈ Icc l u) : ¬ covers S.h p x := by
    intro hcov
    obtain ⟨j,hj⟩ := cut_partner S (cuts x hx) (show p ∈ seen S B 0 (s,i) x from ⟨hp.1,hcov⟩)
    exact absent ((side_mem S).mpr ⟨j,p,⟨hj.1,x,h,hcov⟩,hf⟩)
  obtain ⟨y,hy,hcov⟩ := hp.2
  have hl := miss l (by simp) ⟨le_rfl,hlu⟩
  have hu := miss u (by simp) ⟨hlu,le_rfl⟩
  have low : l ≤ p.1 := le_of_not_gt fun h => hl ⟨h.le,hy.1.trans_lt hcov.2⟩
  have high : p.1+S.h p.2 ≤ u := le_of_not_gt fun h => hu ⟨hcov.1.trans hy.2,h⟩
  have pos := (pow_pos (zero_lt_one.trans S.hp.2.2.1) k).le
  have H := progeny_bounds S hf
  exact ⟨(mul_le_mul_of_nonneg_left low pos).trans H.1,H.2.trans (mul_le_mul_of_nonneg_left high pos)⟩

private theorem survivor_bad {B : FamilyPair S} {s k l u} {e : ℝ × Fin d}
    (he : e ∈ sideSet S B s k l u) (absent : e ∉ sideSet S B (!s) k l u)
    (window : S.ρ^k*l ≤ e.1 ∧ e.1+S.h e.2 ≤ S.ρ^k*u)
    {x : ℝ} (hx : x ∈ Ioo e.1 (e.1+S.h e.2)) {a b} (hc : Cell S B k a b) (hxc : x ∈ Ioo a b) :
    x ∈ badCells S B k (Icc (S.ρ^k*l) (S.ρ^k*u)) := by
  have hw : x ∈ Icc (S.ρ^k*l) (S.ρ^k*u) := ⟨window.1.trans hx.1.le,hx.2.le.trans window.2⟩
  refine ⟨a,b,hc,?_,⟨x,hw,hxc⟩,hxc⟩
  intro hm
  obtain ⟨i,p,hp,hf⟩ := (side_mem S).mp he
  have mem : e ∈ seen S B k (s,i) x := ⟨(descent_tiles S B (s,i) k).mpr ⟨_,hp.1,hf⟩,hx.1.le,hx.2⟩
  have mid : (a+b)/2 ∈ Ioo a b := ⟨by linarith [hc.1],by linarith [hc.1]⟩
  have both : (⋃ i,seen S B k (s,i) ((a+b)/2)) = ⋃ j,seen S B k (!s,j) ((a+b)/2) := by
    cases s
    · exact hm
    · exact hm.symm
  rw [view_on_cell S hc _ hxc mid] at mem
  obtain ⟨j,hj⟩ := mem_iUnion.mp (both ▸ mem_iUnion.mpr ⟨i,mem⟩ : e ∈ ⋃ j,seen S B k (!s,j) ((a+b)/2))
  obtain ⟨q,hq,desc⟩ := (descent_tiles S B (!s,j) k).mp hj.1
  have h := progeny_bounds S desc
  have pos := pow_pos (zero_lt_one.trans S.hp.2.2.1) k
  exact absent ((side_mem S).mpr ⟨j,q,⟨hq,x/S.ρ^k,⟨(le_div_iff₀ pos).mpr (by simpa [mul_comm] using hw.1),
    (div_le_iff₀ pos).mpr (by simpa [mul_comm] using hw.2)⟩,(le_div_iff₀ pos).mpr (by rw [mul_comm]; exact h.1.trans hx.1.le),
    (div_lt_iff₀ pos).mpr (by rw [mul_comm]; exact hx.2.trans_le h.2)⟩,desc⟩)

private def allVertices (B : FamilyPair S) (k : ℕ) := ⋃ i, vertices (rowTiles S B k i)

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

private theorem vertices_finite (B : FamilyPair S) (k : ℕ) (l u : ℝ) :
    (allVertices S B k ∩ Icc l u).Finite := by
  apply (Set.finite_iUnion (fun i : Row S => Set.finite_iUnion (fun a : Fin d =>
    (markedData S ((forward S)^[k] (rowHist S B i)) 0 0).2 l (u+1) a))).subset
  rintro x ⟨hx,h⟩
  obtain ⟨i,a,ha⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨a,ha,h.1,by linarith [h.2]⟩⟩

private theorem poly_sub_le (D E : Laurent d) : polyNorm (D-E) ≤ polyNorm D+polyNorm E := by
  classical
  let T := D.support ∪ E.support
  have sum (P : Laurent d) (h : P.support ⊆ T) : polyNorm P = ∑ p ∈ T, |(P p : ℝ)| :=
    Finsupp.sum_of_support_subset _ h _ (by simp)
  have incl : (D-E).support ⊆ T := by
    intro x h
    by_contra hn
    simp only [T,Finset.mem_union,not_or,Finsupp.mem_support_iff,not_not] at hn
    apply (Finsupp.mem_support_iff.mp h)
    change D x-E x=0
    rw [hn.1,hn.2,sub_zero]
  rw [sum _ incl,sum D Finset.subset_union_left,sum E Finset.subset_union_right,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by change |((D p-E p : ℚ):ℝ)| ≤ _; simpa using abs_sub (D p : ℝ) (E p : ℝ)

private theorem edge_sub_le (c f : Chain d) : edgeNorm (c-f) ≤ edgeNorm c + edgeNorm f := by
  unfold edgeNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => poly_sub_le _ _

private theorem edge_neg (c : Chain d) : edgeNorm (-c) = edgeNorm c := by
  unfold edgeNorm
  apply Finset.sum_congr rfl
  intro i _
  change ((-(c i) : Lattice d →₀ ℚ).sum _) = _
  have H : (-c i).support = (c i).support := Finsupp.support_neg _
  simp [polyNorm,Finsupp.sum,H]

private theorem norm_edge (o : ℝ) (e : ℝ × Fin d) : edgeNorm (edge S o e) = 1 := by
  classical
  unfold edgeNorm edge
  rw [Finset.sum_eq_single e.2]
  · simp [polyNorm,mon,Finsupp.sum_single_index]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj,polyNorm]
  · simp

private theorem norm_set (o : ℝ) (T : Finset (ℝ × Fin d)) :
    edgeNorm (∑ e ∈ T, edge S o e) ≤ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [edgeNorm,polyNorm]
  | insert p T hp ih =>
    rw [Finset.sum_insert hp,Finset.card_insert_of_notMem hp,Nat.cast_succ]
    have h := edge_sub_le (edge S o p) (-(∑ e ∈ T, edge S o e))
    rw [sub_neg_eq_add,edge_neg,norm_edge] at h
    linarith

private theorem side_count (B : FamilyPair S) (s : Bool) {l u} (hlu : l ≤ u)
    (cuts : ∀ x ∈ ({l,u} : Set ℝ), ∃ a b, Cell S B 0 a b ∧ Matched S B 0 a b ∧ x ∈ Ioo a b)
    (k : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (vol : volume (badCells S B k (Icc (S.ρ^k*l) (S.ρ^k*u))) ≤ ENNReal.ofReal W) :
    minTile S * ((sideSet S B s k l u \ sideSet S B (!s) k l u).card : ℝ) ≤ rank S * W := by
  classical
  let T (i : Fin (rank S)) := rowSet S B (s,i) k l u \ sideSet S B (!s) k l u
  let I (e : ℝ × Fin d) := Ioo e.1 (e.1+S.h e.2)
  let V := allVertices S B k ∩ Icc (S.ρ^k*l) (S.ρ^k*u)
  let U := badCells S B k (Icc (S.ρ^k*l) (S.ρ^k*u))
  have small : volume V = 0 := (vertices_finite S B k _ _).measure_zero _
  have each (i) : minTile S*(T i).card ≤ W := by
    have mem {e} (he : e ∈ T i) := row_sub S (Finset.mem_sdiff.mp he).1
    have dis : PairwiseDisjoint (T i : Set _) I := by
      intro e he f hf hne
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      rcases (tile_geometry S _ (mem he)).2 f (mem hf) with h|h|h
      · exact hne h.symm
      · linarith [hx.1,hy.2]
      · linarith [hy.1,hx.2]
    have sub : (⋃ e ∈ T i,I e) ⊆ U ∪ V := by
      intro x hx
      obtain ⟨e,he⟩ := mem_iUnion.mp hx
      obtain ⟨he,hx⟩ := mem_iUnion.mp he
      have hh := Finset.mem_sdiff.mp he
      have hs : e ∈ sideSet S B s k l u := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hh.1⟩
      have win := survivor_window S hlu cuts hs hh.2
      by_cases hv : x ∈ allVertices S B k
      · exact Or.inr ⟨hv,win.1.trans hx.1.le,hx.2.le.trans win.2⟩
      · obtain ⟨a,b,hc,hy⟩ := sandwich_cell S hv
        exact Or.inl (survivor_bad S hs hh.2 win hx hc hy)
    have bound : volume (⋃ e ∈ T i,I e) ≤ ENNReal.ofReal W :=
      (measure_mono sub).trans ((measure_union_le _ _).trans (by rw [small,add_zero]; exact vol))
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rw [ENNReal.toReal_ofReal hW,← measureReal_def,measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioo)
      (fun _ _ => by simp [I,Real.volume_Ioo])] at h
    calc
      _ = ∑ _e ∈ T i,minTile S := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun e _ => (Finset.inf'_le S.h (Finset.mem_univ e.2) : minTile S ≤ S.h e.2)
      _ = ∑ e ∈ T i,volume.real (I e) := Finset.sum_congr rfl fun e _ => by simp [I,(S.hl.1 _).le]
      _ ≤ W := h
  have un : sideSet S B s k l u \ sideSet S B (!s) k l u = Finset.univ.biUnion T := by
    ext e
    simp only [sideSet,T,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_univ,true_and]
    grind
  have count := Finset.card_biUnion_le (s := Finset.univ) (t := T)
  have minpos : 0 < minTile S := (Finset.lt_inf'_iff _).mpr fun i _ => S.hl.1 i
  rw [un]
  calc
    _ ≤ minTile S * (∑ i, (T i).card : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) minpos.le
    _ = ∑ i, minTile S*((T i).card:ℝ) := by simp [Finset.mul_sum]
    _ ≤ ∑ _i : Fin (rank S), W := Finset.sum_le_sum fun i _ => each i
    _ = _ := by simp

private theorem side_coeff (B : FamilyPair S) (s : Bool) {o : ℝ} (ho : ∃ i, o ∈ vertices (rowTiles S B 0 i))
    (l u : ℝ) (k : ℕ) (j : Fin d) (p : Lattice d) :
    ((∑ e ∈ sideSet S B s k l u, edge S (S.ρ^k*o) e) j) p =
    if (S.ρ^k*o+ht S p,j) ∈ sideSet S B s k l u then 1 else 0 := by
  classical
  let T := sideSet S B s k l u
  let t := S.ρ^k*o
  have term (e : ℝ × Fin d) (he : e ∈ T) :
      edge S t e j p = if e = (t+ht S p,j) then 1 else 0 := by
    obtain ⟨i,q,hq,desc⟩ := (side_mem S).mp he
    have H := (progeny_action S hq.1 ((liftData S B o ho).1 _ _ ⟨_,hq.1⟩) k).1 e desc
    change ht S (liftAt S t e.1) = e.1-t at H
    have same : liftAt S t e.1 = p ↔ e.1=t+ht S p := by
      rw [← (ht_injective S).eq_iff,H]; constructor <;> intro h <;> linarith
    by_cases hj : j=e.2
    · simp [edge,Pi.single_apply,hj,mon,Finsupp.single_apply,same,Prod.ext_iff]
    · simp [edge,Prod.ext_iff,Ne.symm hj]
  rw [Finset.sum_apply,Finsupp.finset_sum_apply]
  change ∑ e ∈ T, edge S t e j p = _
  rw [Finset.sum_congr rfl term]
  simp [T,t]

private theorem difference_coeffs (B : FamilyPair S) {o : ℝ} (ho : ∃ i, o ∈ vertices (rowTiles S B 0 i))
    (l u : ℝ) (k : ℕ) (j : Fin d) (p : Lattice d) :
    (((iteratePush S.σ k) ((∑ i, rowPath S (rowTiles S B 0 (false,i)) o l u) -
    ∑ i, rowPath S (rowTiles S B 0 (true,i)) o l u)) j) p ∈ ({-1,0,1} : Set ℚ) := by
  rw [map_sub,side_action S B false ho,side_action S B true ho]
  change (_ - _ : ℚ) ∈ _
  rw [side_coeff S B false ho,side_coeff S B true ho]
  split <;> split <;> norm_num

/-- Lemma 5.2 [le:decay]. Same exponent as Lemma 4.5; constant may depend on the chain. -/
theorem decay (m : ℕ) (ε C : ℝ) (hm : 1 ≤ m) (he : 0 < ε) (hlt : ε < 1)
    (hmatch : MatchingEstimate S m ε C) (c : Chain d) (hc : c ∈ differences S) :
    ∃ K : ℝ, ∀ k : ℕ, edgeNorm ((push S.σ)^[k] c) ≤ K*S.ρ^((1-ε)*(k:ℝ)) := by
  classical
  have _admissible : 1 ≤ m ∧ ε ∈ Ioo (0:ℝ) 1 := ⟨hm,he,hlt⟩
  obtain ⟨B,o,l,u,ho,hlu,cuts,rfl⟩ := hc
  let L := 2*(rank S : ℝ)*(C*(1+(u-l)))
  have hp := zero_lt_one.trans S.hp.2.2.1
  have minpos : 0 < minTile S := (Finset.lt_inf'_iff _).mpr fun i _ => S.hl.1 i
  refine ⟨L/minTile S,fun k => ?_⟩
  let f := S.ρ^((1-ε)*(k:ℝ))
  let W := C*(1+(u-l))*f
  have Wpos : 0 ≤ W := mul_nonneg (mul_nonneg hmatch.1 (by linarith)) (Real.rpow_pos_of_pos hp _).le
  have counts (s : Bool) := side_count S B s hlu.le cuts k Wpos ((hmatch.2 B).2.2 l u hlu.le k)
  let A := sideSet S B false k l u
  let D := sideSet S B true k l u
  let F := edge S (S.ρ^k*o)
  have heq : (push S.σ)^[k] ((∑ i, rowPath S (rowTiles S B 0 (false,i)) o l u) -
      ∑ i, rowPath S (rowTiles S B 0 (true,i)) o l u) =
      (∑ e ∈ A \ D,F e) - ∑ e ∈ D \ A,F e := by
    change iteratePush S.σ k _ = _
    rw [map_sub,side_action S B false ho,side_action S B true ho,Finset.sum_sdiff_sub_sum_sdiff]
  rw [heq]
  have norm := (edge_sub_le (∑ e ∈ A \ D,F e) (∑ e ∈ D \ A,F e)).trans
    (add_le_add (norm_set S _ _) (norm_set S _ _))
  apply norm.trans
  change _ ≤ L/minTile S*f
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ minpos).mpr
  have h₁ : minTile S*((A \ D).card:ℝ) ≤ rank S*W := counts false
  have h₂ : minTile S*((D \ A).card:ℝ) ≤ rank S*W := counts true
  calc
    _ = minTile S*((A \ D).card:ℝ) + minTile S*((D \ A).card:ℝ) := by ring
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by dsimp [L,W]; ring
end Pisot
