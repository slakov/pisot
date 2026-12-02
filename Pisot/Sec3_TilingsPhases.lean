import Pisot.Sec2_PerronBalance
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

noncomputable section
namespace Pisot
open Set Filter Topology Function
variable {d : ℕ} (S : Setting d)
/-- §3 before Lemma 3.1 [le:parents]. Structural facts about the legal suspension.
In particular its specified normalized product measure is a genuine probability. -/
theorem hullData : CompactSpace (Hull S.σ S.h) ∧ TopologicalSpace.MetrizableSpace (Hull S.σ S.h) ∧
    (∀ P : Hull S.σ S.h, DenseRange fun t : ℝ => flow t P) ∧ FLC S.σ S.h ∧ AperiodicHull S.σ S.h ∧
    0 < meanRoof S.ν S.h ∧ FlowProbability (suspMeasure S.ν S.h) ∧
    ∀ μ, FlowProbability μ → μ = suspMeasure S.ν S.h := by sorry
/-- Lemma 3.1 [le:parents]. A continuous surjective lift of the explicit tile rule. -/
theorem parents : ∃ I : Hull S.σ S.h → Hull S.σ S.h,
    (∀ P, (I P).1 = inflate S.σ S.ρ S.h P.1) ∧ Continuous I ∧ Surjective I ∧
    ∀ P t, I (flow t P) = flow (S.ρ*t) (I P) := by sorry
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
    LeftInverse (parentH S) (forward S) ∧ RightInverse (parentH S) (forward S) := by sorry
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
      ({x | (x,i) ∈ (P.1 0).1 ∧ x ∈ Ico a b} : Set ℝ).Finite := by sorry
/-- Lemma 3.2 [le:transverse]. Uniform in both the mark and the hierarchy. -/
theorem transverse (θ : ℝ) (hc : Contracts S θ) : ∃ C, TransverseBound S θ C := by sorry
/-- Lemma 3.3 [le:vertex-change]. Independence of a chosen supertile boundary. -/
theorem vertexChange (P : History S) (v w : ℝ) (hv : v ∈ vertices (P.1 0).1)
    (hw : w ∈ vertices (P.1 0).1) (hlt : v < w) :
    beta S P w - beta S P v = proj S (intervalCounts (P.1 0).1 v w) := by sorry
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
/-- Lemma 3.4 [le:torus-phase], including the preceding well-definedness assertion. -/
theorem torusPhase : (∀ (P : History S) v, v ∈ vertices (P.1 0).1 → phaseAt S P v = phase0 S P)
    ∧ Continuous (phase0 S) ∧ (∀ P t, phase0 S (moveH S t P) = phase0 S P - modZ (t • unitFreq S))
    ∧ ∀ P, phase0 S (forward S P) = torusM S (phase0 S P) := by sorry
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
/-- §3 immediately before Lemma 3.5 [le:phase]. Solenoid group and flowline structure. -/
theorem solenoidData : CompactSpace (solenoid S) ∧ TopologicalSpace.MetrizableSpace (solenoid S) ∧
    Continuous (flowline S) ∧ (∀ t, flowline S t ∈ solenoid S) ∧
    (∀ t u, flowline S (t+u) = flowline S t + flowline S u) ∧
    ∃ A : (solenoid S) ≃+ (solenoid S), Continuous A ∧ Continuous A.symm ∧
      ∀ y, (A y).1 = advance S y.1 := by sorry
/-- Lemma 3.5 [le:phase]. Continuity, exact range, equivariance and minimality. -/
theorem phaseMap : Continuous (phase S) ∧ range (phase S) = solenoid S ∧
    (∀ P t, phase S (moveH S t P) = phase S P - flowline S t) ∧
    (∀ P, phase S (forward S P) = advance S (phase S P)) ∧
    ∀ y ∈ solenoid S, closure (range fun t => y - flowline S t) = solenoid S := by sorry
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
        (s n,e.2) ∈ ((atDepth S k (P n)).1 0).1 ∩ ((atDepth S k (Q n)).1 0).1 := by sorry
end Pisot
