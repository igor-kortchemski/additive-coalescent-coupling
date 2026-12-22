module

public import AdditiveCoalescentCoupling.Nodes.CarrierBridge
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding
public import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
public import Mathlib.Probability.BorelCantelli

/-!
# Cut-tree geometry almost surely (critical path of Theorem 1.1)

Under a Brownian cut-rain source, the routed cut-tree `routedCutTree e v points` is almost
surely a compact binary real tree whose root has degree one, whose mass measure is atomless with
full support and is carried by the leaves, whose labels are leaves distinct from the root and
are dense, and every branchpoint of which is the meet of two distinct positive labels.
Branchpoints are countable.  The geometry is transported from the Brownian CRT through the
rooted distance-array law and the reconstruction isometry.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutTreeGeometry

open BGW.ContinuumTrees.RealTree

/-! ## The coding distance array and its law -/

/-- The index map from rooted labels to the coordinates of the coding distance array:
`none ↦ 0`, `some i ↦ i + 1`. -/
def rootedIndex : RootedSampleLabel → ℕ
  | none => 0
  | some i => i + 1

/-- The coding time of a rooted label for a sample sequence `u`: time `0` for the root and
`u k` for `some k`. -/
def markTime (u : ℕ → I) : RootedSampleLabel → I
  | none => 0
  | some k => u k

/-- Joint continuity of the coding pseudodistance in the code and both coding times. -/
theorem continuous_codingDist_joint :
    Continuous fun q : C(I, ℝ) × I × I => Coding.codingDist q.1 q.2.1 q.2.2 := by
  rw [Metric.continuous_iff]
  intro q ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp
    (Coding.continuous_codingDist q.1) q.2 (ε / 2) (by positivity)
  refine ⟨min (ε / 8) δ, lt_min (by positivity) hδ, ?_⟩
  intro q' hq'
  have hdist : max (dist q'.1 q.1) (dist q'.2 q.2) < min (ε / 8) δ := by
    simpa only [Prod.dist_eq] using hq'
  have hgdist : dist q'.1 q.1 < ε / 8 :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have htdist : dist q'.2 q.2 < δ :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hgnorm : ‖q'.1 - q.1‖ < ε / 8 := by
    simpa only [dist_eq_norm] using hgdist
  have h₁ : |Coding.codingDist q'.1 q'.2.1 q'.2.2 -
      Coding.codingDist q.1 q'.2.1 q'.2.2| < ε / 2 := by
    apply (Coding.abs_codingDist_sub_le_norm q'.1 q.1 q'.2.1 q'.2.2).trans_lt
    calc
      4 * ‖q'.1 - q.1‖ < 4 * (ε / 8) := by nlinarith
      _ = ε / 2 := by ring
  have h₂ : |Coding.codingDist q.1 q'.2.1 q'.2.2 -
      Coding.codingDist q.1 q.2.1 q.2.2| < ε / 2 := by
    simpa only [Real.dist_eq] using hclose q'.2 htdist
  rw [Real.dist_eq]
  calc
    |Coding.codingDist q'.1 q'.2.1 q'.2.2 -
        Coding.codingDist q.1 q.2.1 q.2.2| ≤
      |Coding.codingDist q'.1 q'.2.1 q'.2.2 -
        Coding.codingDist q.1 q'.2.1 q'.2.2| +
      |Coding.codingDist q.1 q'.2.1 q'.2.2 -
        Coding.codingDist q.1 q.2.1 q.2.2| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := by ring

/-- The coding distance array: the rooted distance array of the CRT root and the mass samples
`projection (2 • e) (u k)`. -/
noncomputable def codingArray (z : C(I, ℝ) × (ℕ → I)) : RootedDistanceArray :=
  fun i j => Coding.codingDist (codedExcursion z.1) (markTime z.2 i) (markTime z.2 j)

theorem measurable_codingArray : Measurable codingArray := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hE : Measurable (fun z : C(I, ℝ) × (ℕ → I) => codedExcursion z.1) :=
    (continuous_const_smul (2 : ℝ)).measurable.comp measurable_fst
  have hT : ∀ l : RootedSampleLabel,
      Measurable (fun z : C(I, ℝ) × (ℕ → I) => markTime z.2 l) := by
    intro l
    cases l with
    | none => exact measurable_const
    | some k => exact (measurable_pi_apply k).comp measurable_snd
  exact continuous_codingDist_joint.measurable.comp
    (hE.prodMk ((hT i).prodMk (hT j)))

/-- Reindex a matrix by the rooted label index `none ↦ 0`, `some i ↦ i + 1`. -/
def reindexArray (D : ℕ → ℕ → ℝ) : RootedDistanceArray :=
  fun i j => D (rootedIndex i) (rootedIndex j)

theorem measurable_reindexArray : Measurable reindexArray :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (rootedIndex j)).comp (measurable_pi_apply (rootedIndex i))

/-- The raw coding distance matrix of the CRT root and the mass samples. -/
noncomputable def rawCodingArray (z : C(I, ℝ) × (ℕ → I)) : ℕ → ℕ → ℝ :=
  fun i j => dist (codedMarks z.1 z.2 i) (codedMarks z.1 z.2 j)

theorem measurable_rawCodingArray : Measurable rawCodingArray := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hdist : Measurable (fun z : C(I, ℝ) × (ℕ → I) =>
      Coding.codingDist (codedExcursion z.1)
        (if i = 0 then 0 else z.2 (i - 1)) (if j = 0 then 0 else z.2 (j - 1))) := by
    have hE : Measurable (fun z : C(I, ℝ) × (ℕ → I) => codedExcursion z.1) :=
      (continuous_const_smul (2 : ℝ)).measurable.comp measurable_fst
    have hT : ∀ n : ℕ, Measurable (fun z : C(I, ℝ) × (ℕ → I) =>
        if n = 0 then (0 : I) else z.2 (n - 1)) := by
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ite_false]
        exact (measurable_pi_apply (n - 1)).comp measurable_snd
    exact continuous_codingDist_joint.measurable.comp
      (hE.prodMk ((hT i).prodMk (hT j)))
  have heq : (fun z : C(I, ℝ) × (ℕ → I) =>
      Coding.codingDist (codedExcursion z.1)
        (if i = 0 then 0 else z.2 (i - 1)) (if j = 0 then 0 else z.2 (j - 1))) =
      fun z => rawCodingArray z i j := by
    funext z
    rcases i with _ | i <;> rcases j with _ | j <;>
      simp [rawCodingArray, codedMarks_zero, codedMarks_succ, Coding.root,
        Coding.dist_projection]
  rw [heq] at hdist
  exact hdist

theorem reindexArray_rawCodingArray (z : C(I, ℝ) × (ℕ → I)) :
    reindexArray (rawCodingArray z) = codingArray z := by
  funext i j
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp [reindexArray, rawCodingArray, codingArray, rootedIndex, markTime, codedMarks_zero,
      codedMarks_succ, Coding.root, Coding.dist_projection]

/-- The Brownian cut-distance array has the law of the reindexed coding distance array. -/
theorem cutDistanceArray_hasLaw_codingArray
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => brownianCutDistanceArray (e ω) (v ω) (points ω))
      (brownianMarkCoordinatesLaw.toMeasure.map codingArray) (P : Measure Ω) := by
  let label : ℕ → Option ℕ := fun
    | 0 => none
    | i + 1 => some i
  have hlabel (i : Option ℕ) : label (rootedIndex i) = i := by
    cases i <;> rfl
  have h := (hasLaw_map measurable_reindexArray.aemeasurable).fun_comp
    (brownianCutDistanceArray_hasLaw_rooted hP)
  change HasLaw (fun ω => reindexArray (fun i j =>
    brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j)))
    (Measure.map reindexArray (Measure.map rawCodingArray
      brownianMarkCoordinatesLaw.toMeasure)) (P : Measure Ω) at h
  rw [Measure.map_map measurable_reindexArray measurable_rawCodingArray] at h
  have hcomp : reindexArray ∘ rawCodingArray = codingArray :=
    funext reindexArray_rawCodingArray
  rw [hcomp] at h
  refine h.congr (EventuallyEq.of_eq ?_)
  funext ω i j
  change _ = brownianCutDistanceArray (e ω) (v ω) (points ω)
    (label (rootedIndex i)) (label (rootedIndex j))
  rw [hlabel i, hlabel j]

/-- Transfer of an array property from the coding law to the cut-rain source. -/
theorem ae_of_ae_coding {Q : RootedDistanceArray → Prop}
    (hQ : MeasurableSet {D : RootedDistanceArray | Q D})
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (h : ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      Q (codingArray z)) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Q (brownianCutDistanceArray (e ω) (v ω) (points ω)) := by
  have hLaw := cutDistanceArray_hasLaw_codingArray hP
  have hmap : ∀ᵐ D ∂(brownianMarkCoordinatesLaw.toMeasure.map codingArray), Q D := by
    rw [ae_map_iff measurable_codingArray.aemeasurable hQ]
    exact h
  rw [hLaw.ae_iff (measurableSet_setOfPred.mp hQ)]
  exact hmap

/-! ## Deterministic geometry helpers -/

section Deterministic

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A homeomorphism preserves the number of complementary components of a point. -/
theorem degree_homeomorph (h : X ≃ₜ Y) (x : X) :
    RealTree.degree (h x) = RealTree.degree x := by
  let φ : ↥(({x} : Set X)ᶜ) → ↥(({h x} : Set Y)ᶜ) := fun z =>
    ⟨h z.1, by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at z ⊢
      exact fun hh => z.2 (h.injective hh)⟩
  let ψ : ↥(({h x} : Set Y)ᶜ) → ↥(({x} : Set X)ᶜ) := fun z =>
    ⟨h.symm z.1, by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at z ⊢
      exact fun hh => z.2 ((h.apply_symm_apply z.1).symm.trans (congrArg h hh))⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact h.continuous.comp continuous_subtype_val
  have hψ : Continuous ψ := by
    apply Continuous.subtype_mk
    exact h.symm.continuous.comp continuous_subtype_val
  have hleft : Function.LeftInverse ψ φ := by intro z; apply Subtype.ext; simp [φ, ψ]
  have hright : Function.RightInverse ψ φ := by intro z; apply Subtype.ext; simp [φ, ψ]
  have hbijective : Function.Bijective hφ.connectedComponentsMap := by
    constructor
    · intro a b hab
      have hh := congrArg hψ.connectedComponentsMap hab
      have ha : hψ.connectedComponentsMap (hφ.connectedComponentsMap a) = a := by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
        simp only [Continuous.connectedComponentsMap_mk]
        exact congrArg ConnectedComponents.mk (hleft z)
      have hb : hψ.connectedComponentsMap (hφ.connectedComponentsMap b) = b := by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe b
        simp only [Continuous.connectedComponentsMap_mk]
        exact congrArg ConnectedComponents.mk (hleft z)
      rw [← ha, ← hb, hh]
    · intro b
      refine ⟨hψ.connectedComponentsMap b, ?_⟩
      have hb : hφ.connectedComponentsMap (hψ.connectedComponentsMap b) = b := by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe b
        simp only [Continuous.connectedComponentsMap_mk]
        exact congrArg ConnectedComponents.mk (hright z)
      exact hb
  rw [RealTree.degree, RealTree.degree, ENat.card_congr (Equiv.ofBijective _ hbijective).symm]

/-- An isometry preserves the number of complementary components of a point. -/
theorem degree_isometryEquiv (e : X ≃ᵢ Y) (x : X) :
    RealTree.degree (e x) = RealTree.degree x :=
  degree_homeomorph e.toHomeomorph x

/-- A homeomorphism preserves binarity. -/
theorem isBinary_homeomorph (h : X ≃ₜ Y) (hX : RealTree.IsBinary X) :
    RealTree.IsBinary Y := by
  intro y
  have hd := degree_homeomorph h (h.symm y)
  rw [h.apply_symm_apply] at hd
  rw [hd]
  exact hX (h.symm y)

/-- An isometry preserves binarity. -/
theorem isBinary_isometryEquiv (e : X ≃ᵢ Y) (h : RealTree.IsBinary X) :
    RealTree.IsBinary Y :=
  isBinary_homeomorph e.toHomeomorph h

/-- An isometry preserves leaves. -/
theorem isLeaf_isometryEquiv (e : X ≃ᵢ Y) (x : X) :
    RealTree.IsLeaf (e x) ↔ RealTree.IsLeaf x := by
  constructor
  · intro h a b hab
    have hseg : e x ∈ RealTree.segment (e a) (e b) := by
      rw [RealTree.mem_segment_iff] at hab ⊢
      rw [e.dist_eq, e.dist_eq, e.dist_eq]
      exact hab
    rcases h (e a) (e b) hseg with h' | h'
    · left; exact e.injective h'
    · right; exact e.injective h'
  · intro h a b hab
    have h' : x ∈ RealTree.segment (e.symm a) (e.symm b) := by
      rw [RealTree.mem_segment_iff, ← e.dist_eq (e.symm a) x, ← e.dist_eq x (e.symm b),
        ← e.dist_eq (e.symm a) (e.symm b), e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    rcases h (e.symm a) (e.symm b) h' with h' | h'
    · left; rw [h', e.apply_symm_apply]
    · right; rw [h', e.apply_symm_apply]

/-- The degree-one criterion from connectedness of the complement. -/
theorem degree_eq_one_of_isConnected_compl {x : X}
    (hconn : IsConnected (({x} : Set X)ᶜ)) : RealTree.degree x = 1 := by
  let _ : ConnectedSpace ↥(({x} : Set X)ᶜ) := isConnected_iff_connectedSpace.mp hconn
  rw [RealTree.degree, ENat.card_eq_one_iff_unique]
  exact nonempty_unique _

/-- The connected component of `x` in `X \ {b}` when `x ≠ b`. -/
noncomputable def compOf (x b : X) (h : x ≠ b) :
    ConnectedComponents ↥(({b} : Set X)ᶜ) :=
  ConnectedComponents.mk ⟨x, by simpa using h⟩

/-- In a real tree with a dense set, each complementary component of a point meets the dense
set inside its open side. -/
theorem exists_mem_side_of_dense (ht : RealTree.IsRealTree X) {D : Set X} (hD : Dense D)
    (b x : X) (hx : x ≠ b) :
    ∃ z ∈ D, z ∈ side b x \ {b} := by
  have hopen : IsOpen (side b x \ {b}) :=
    strict_side_open ht (r := b) ⟨RealTree.left_mem_segment b x, hx.symm⟩
  have hxmem : x ∈ side b x \ {b} := by
    refine ⟨?_, hx⟩
    rw [side]
    exact Or.inr (mem_connectedComponentIn hx)
  obtain ⟨z, hzD, hz⟩ := hD.exists_mem_open hopen ⟨x, hxmem⟩
  exact ⟨z, hzD, hz⟩

/-- Membership in a component of `X \ {b}` in terms of equality of components. -/
theorem mk_eq_mk_compl_iff {x y b : X} (hx : x ≠ b) (hy : y ≠ b) :
    ConnectedComponents.mk (⟨y, by simpa using hy⟩ : ↥(({b} : Set X)ᶜ)) =
      ConnectedComponents.mk (⟨x, by simpa using hx⟩ : ↥(({b} : Set X)ᶜ)) ↔
      y ∈ connectedComponentIn ({b}ᶜ) x := by
  rw [ConnectedComponents.coe_eq_coe]
  constructor
  · intro h
    rw [connectedComponentIn_eq_image (by simpa using hx)]
    refine ⟨⟨y, by simpa using hy⟩, ?_, rfl⟩
    rw [← h]
    exact mem_connectedComponent
  · intro hmem
    rw [connectedComponentIn_eq_image (by simpa using hx)] at hmem
    rcases hmem with ⟨z, hz, hzy⟩
    have hz' : z = ⟨y, by simpa using hy⟩ := Subtype.ext hzy
    rw [← hz']
    exact (connectedComponent_eq hz).symm

/-- Every branchpoint of a real tree is the meet of two distinct points of a dense set. -/
theorem exists_meet_eq_of_isBranchpoint (ht : RealTree.IsRealTree X) (r : X) {S : ℕ → X}
    (hS : DenseRange S) {b : X} (hb : 3 ≤ RealTree.degree b) :
    ∃ i j : ℕ, i ≠ j ∧ meet r (S i) (S j) = b := by
  classical
  have hcard : 3 ≤ ENat.card (ConnectedComponents ↥(({b} : Set X)ᶜ)) := hb
  have _ : Nontrivial (ConnectedComponents ↥(({b} : Set X)ᶜ)) :=
    (ENat.one_lt_card_iff_nontrivial _).mp (lt_of_lt_of_le (by norm_num) hcard)
  obtain ⟨A, B, hAB⟩ := exists_pair_ne (ConnectedComponents ↥(({b} : Set X)ᶜ))
  obtain ⟨C, hCA, hCB⟩ := ENat.exists_ne_ne_of_three_le hcard A B
  -- Pick two distinct components whose representatives differ from `r`.
  obtain ⟨P, Q, hPQ, hPQr⟩ : ∃ P Q : ConnectedComponents ↥(({b} : Set X)ᶜ), P ≠ Q ∧
      ∀ (hr : r ≠ b), P ≠ compOf r b hr ∧ Q ≠ compOf r b hr := by
    by_cases hr : r = b
    · exact ⟨A, B, hAB, fun h => absurd hr h⟩
    · by_cases hA : A = compOf r b hr
      · by_cases hB : B = compOf r b hr
        · exact absurd (hA.trans hB.symm) hAB
        · exact ⟨B, C, hCB.symm, fun _ => ⟨hB, by rw [← hA]; exact hCA⟩⟩
      · by_cases hC : C = compOf r b hr
        · exact ⟨A, B, hAB, fun _ => ⟨hA, by rw [← hC]; exact hCB.symm⟩⟩
        · exact ⟨A, C, hCA.symm, fun _ => ⟨hA, hC⟩⟩
  obtain ⟨a₀, ha₀⟩ := ConnectedComponents.surjective_coe P
  obtain ⟨c₀, hc₀⟩ := ConnectedComponents.surjective_coe Q
  have ha₀b : (a₀ : X) ≠ b := a₀.2
  have hc₀b : (c₀ : X) ≠ b := c₀.2
  have hSd : Dense (range S) := by
    rw [dense_iff_closure_eq, hS.closure_range]
  obtain ⟨a, haD, ha⟩ := exists_mem_side_of_dense ht hSd b (a₀ : X) ha₀b
  obtain ⟨c, hcD, hc⟩ := exists_mem_side_of_dense ht hSd b (c₀ : X) hc₀b
  obtain ⟨i, hi⟩ := haD
  obtain ⟨j, hj⟩ := hcD
  have haC : a ∈ connectedComponentIn ({b}ᶜ) (a₀ : X) := by
    rcases ha.1 with h | h
    · exact absurd h ha.2
    · exact h
  have hcC : c ∈ connectedComponentIn ({b}ᶜ) (c₀ : X) := by
    rcases hc.1 with h | h
    · exact absurd h hc.2
    · exact h
  have hab : a ≠ b := by
    rcases ha.1 with h | h
    · exact absurd h ha.2
    · simpa using connectedComponentIn_subset ({b}ᶜ) (a₀ : X) h
  have hcb : c ≠ b := by
    rcases hc.1 with h | h
    · exact absurd h hc.2
    · simpa using connectedComponentIn_subset ({b}ᶜ) (c₀ : X) h
  have hPmk : ConnectedComponents.mk (⟨a, by simpa using hab⟩ : ↥(({b} : Set X)ᶜ)) = P := by
    rw [← ha₀]
    exact (mk_eq_mk_compl_iff (x := (a₀ : X)) (y := a) (b := b) ha₀b hab).mpr haC
  have hQmk : ConnectedComponents.mk (⟨c, by simpa using hcb⟩ : ↥(({b} : Set X)ᶜ)) = Q := by
    rw [← hc₀]
    exact (mk_eq_mk_compl_iff (x := (c₀ : X)) (y := c) (b := b) hc₀b hcb).mpr hcC
  have hna : a ∉ connectedComponentIn ({b}ᶜ) (c₀ : X) := by
    intro hmem
    have hEq : ConnectedComponents.mk (⟨a, by simpa using hab⟩ : ↥(({b} : Set X)ᶜ)) = Q := by
      rw [← hc₀]
      exact (mk_eq_mk_compl_iff (x := (c₀ : X)) (y := a) (b := b) hc₀b hab).mpr hmem
    rw [hPmk] at hEq
    exact hPQ hEq
  have hnc : c ∉ connectedComponentIn ({b}ᶜ) (a₀ : X) := by
    intro hmem
    have hEq : ConnectedComponents.mk (⟨c, by simpa using hcb⟩ : ↥(({b} : Set X)ᶜ)) = P := by
      rw [← ha₀]
      exact (mk_eq_mk_compl_iff (x := (a₀ : X)) (y := c) (b := b) ha₀b hcb).mpr hmem
    rw [hQmk] at hEq
    exact hPQ hEq.symm
  -- Neither component contains `r`.
  have hr_not_a : r ∉ connectedComponentIn ({b}ᶜ) (a₀ : X) := by
    intro hmem
    have hrb : r ≠ b := by
      intro h
      exact connectedComponentIn_subset ({b}ᶜ) (a₀ : X) hmem (by simpa using h)
    have hEq : ConnectedComponents.mk (⟨r, by simpa using hrb⟩ : ↥(({b} : Set X)ᶜ)) = P := by
      rw [← ha₀]
      exact (mk_eq_mk_compl_iff (x := (a₀ : X)) (y := r) (b := b) ha₀b hrb).mpr hmem
    exact (hPQr hrb).1 (by rw [← hEq]; rfl)
  have hr_not_c : r ∉ connectedComponentIn ({b}ᶜ) (c₀ : X) := by
    intro hmem
    have hrb : r ≠ b := by
      intro h
      exact connectedComponentIn_subset ({b}ᶜ) (c₀ : X) hmem (by simpa using h)
    have hEq : ConnectedComponents.mk (⟨r, by simpa using hrb⟩ : ↥(({b} : Set X)ᶜ)) = Q := by
      rw [← hc₀]
      exact (mk_eq_mk_compl_iff (x := (c₀ : X)) (y := r) (b := b) hc₀b hrb).mpr hmem
    exact (hPQr hrb).2 (by rw [← hEq]; rfl)
  -- `b` lies on both root segments.
  have hba : b ∈ RealTree.segment r a := by
    by_contra hnot
    have hmem : a ∈ connectedComponentIn ({b}ᶜ) r := (mem_component_iff ht r a b).mpr hnot
    have hEq := connectedComponentIn_eq hmem
    have hrb : r ≠ b := by
      intro h
      exact hnot (h ▸ RealTree.left_mem_segment r a)
    have hr_a : r ∈ connectedComponentIn ({b}ᶜ) a := by
      have hr_r : r ∈ connectedComponentIn ({b}ᶜ) r :=
        mem_connectedComponentIn (by simpa using hrb)
      rwa [hEq] at hr_r
    rw [← connectedComponentIn_eq haC] at hr_a
    exact hr_not_a hr_a
  have hbc : b ∈ RealTree.segment r c := by
    by_contra hnot
    have hmem : c ∈ connectedComponentIn ({b}ᶜ) r := (mem_component_iff ht r c b).mpr hnot
    have hEq := connectedComponentIn_eq hmem
    have hrb : r ≠ b := by
      intro h
      exact hnot (h ▸ RealTree.left_mem_segment r c)
    have hr_c : r ∈ connectedComponentIn ({b}ᶜ) c := by
      have hr_r : r ∈ connectedComponentIn ({b}ᶜ) r :=
        mem_connectedComponentIn (by simpa using hrb)
      rwa [hEq] at hr_r
    rw [← connectedComponentIn_eq hcC] at hr_c
    exact hr_not_c hr_c
  -- The common prefix of the root segments is the root segment of `b`.
  have hsub : RealTree.segment r b ⊆ RealTree.segment r a ∩ RealTree.segment r c := by
    intro z hz
    exact ⟨segment_prefix ht hba hz, segment_prefix ht hbc hz⟩
  have hsub' : RealTree.segment r a ∩ RealTree.segment r c ⊆ RealTree.segment r b := by
    intro z hz
    by_contra hzb
    have hza : z ∈ RealTree.segment r a := hz.1
    have hzc : z ∈ RealTree.segment r c := hz.2
    have htot := isAncestor_total_of_ancestor ht (r := r) (x := b) (y := z) (z := a) hba hza
    have hbz : b ∈ RealTree.segment r z := by
      rcases htot with h | h
      · exact h
      · exact absurd h hzb
    have hzb_ne : z ≠ b := by
      intro h
      exact hzb (h ▸ RealTree.right_mem_segment r b)
    have hzba : z ∈ RealTree.segment b a := by
      have hsplit := segment_split ht (x := r) (y := a) (z := b) hba
      have hzmem : z ∈ RealTree.segment r b ∪ RealTree.segment b a := by
        rw [← hsplit]; exact hza
      rcases hzmem with h | h
      · exact absurd h hzb
      · exact h
    have hzCa : z ∈ connectedComponentIn ({b}ᶜ) (a₀ : X) := by
      have hzmem : z ∈ connectedComponentIn ({b}ᶜ) a := by
        rw [mem_component_iff ht a z b]
        intro hseg
        have h1 : dist b z + dist z a = dist b a := hzba
        have h2 : dist a b + dist b z = dist a z := hseg
        have h3 : dist a b = dist b a := dist_comm a b
        have h4 : dist a z = dist z a := dist_comm a z
        have h0 : dist b z = 0 := by linarith
        exact hzb_ne (dist_eq_zero.mp h0).symm
      have hz_z : z ∈ connectedComponentIn ({b}ᶜ) z :=
        mem_connectedComponentIn (by simpa using hzb_ne)
      rw [← connectedComponentIn_eq hzmem, ← connectedComponentIn_eq haC] at hz_z
      exact hz_z
    have hzCc : z ∈ connectedComponentIn ({b}ᶜ) (c₀ : X) := by
      have hzmem : z ∈ connectedComponentIn ({b}ᶜ) c := by
        rw [mem_component_iff ht c z b]
        intro hseg
        have hzc' : z ∈ RealTree.segment b c := by
          have hsplit := segment_split ht (x := r) (y := c) (z := b) hbc
          have hzmem : z ∈ RealTree.segment r b ∪ RealTree.segment b c := by
            rw [← hsplit]; exact hzc
          rcases hzmem with h | h
          · exact absurd h hzb
          · exact h
        have h1 : dist b z + dist z c = dist b c := hzc'
        have h2 : dist c b + dist b z = dist c z := hseg
        have h3 : dist c b = dist b c := dist_comm c b
        have h4 : dist c z = dist z c := dist_comm c z
        have h0 : dist b z = 0 := by linarith
        exact hzb_ne (dist_eq_zero.mp h0).symm
      have hz_z : z ∈ connectedComponentIn ({b}ᶜ) z :=
        mem_connectedComponentIn (by simpa using hzb_ne)
      rw [← connectedComponentIn_eq hzmem, ← connectedComponentIn_eq hcC] at hz_z
      exact hz_z
    exact hna (by
      have h1 : connectedComponentIn ({b}ᶜ) (a₀ : X) = connectedComponentIn ({b}ᶜ) z :=
        connectedComponentIn_eq hzCa
      have h2 : connectedComponentIn ({b}ᶜ) (c₀ : X) = connectedComponentIn ({b}ᶜ) z :=
        connectedComponentIn_eq hzCc
      rw [h2, ← h1]
      exact haC)
  have hseg : RealTree.segment r a ∩ RealTree.segment r c = RealTree.segment r b :=
    Subset.antisymm hsub' hsub
  have hmeet : meet r a c = b := (meet_unique ht hseg).symm
  refine ⟨i, j, ?_, ?_⟩
  · intro hij
    have hac : a = c := by rw [← hi, ← hj, hij]
    apply hna
    rw [connectedComponentIn_eq hcC, hac]
    exact mem_connectedComponentIn (by simpa using hcb)
  · rw [hi, hj, hmeet]

/-! ## Rational arc points and array criteria -/


/-- Clipped height of a rational arc point. -/
def clippedHeight (D : RootedDistanceArray) (i : RootedSampleLabel) (q : ℝ) : ℝ :=
  max 0 (min q (D none i))

theorem clippedHeight_mem {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (i : RootedSampleLabel) (q : ℝ) :
    clippedHeight D i q ∈ Icc 0 (D none i) :=
  ⟨le_max_left _ _, max_le (hD.dist_nonneg none i) (min_le_right _ _)⟩

/-- A rational arc point of the completion of `D`. -/
noncomputable def qArc (D : RootedDistanceArray) (hD : IsRootedFourPointArray D)
    (p : RootedSampleLabel × ℚ) : RootedArcCompletion ⟨D, hD⟩ :=
  rootedArcPoint ⟨D, hD⟩ p.1 (clippedHeight_mem hD p.1 p.2)

/-- The explicit arc distance formula in terms of the array. -/
noncomputable def rawArcDist (D : RootedDistanceArray) (i j : RootedSampleLabel) (s t : ℝ) : ℝ :=
  s + t - 2 * min s (min t ((D none i + D none j - D i j) / 2))

theorem rawArcDist_measurable (i j : RootedSampleLabel)
    {s t : RootedDistanceArray → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun D ↦ rawArcDist D i j (s D) (t D)) := by
  have h (a b : RootedSampleLabel) : Measurable (fun D : RootedDistanceArray ↦ D a b) :=
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  exact (hs.add ht).sub (measurable_const.mul (hs.min (ht.min
    ((((h none i).add (h none j)).sub (h i j)).div_const 2))))

theorem rawArcDist_comm {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (i j : RootedSampleLabel) (s t : ℝ) :
    rawArcDist D i j s t = rawArcDist D j i t s := by
  unfold rawArcDist
  rw [hD.dist_comm i j]
  have h1 : D none i + D none j - D j i = D none j + D none i - D j i := by ring
  rw [h1]
  have hmin : min s (min t ((D none j + D none i - D j i) / 2)) =
      min t (min s ((D none j + D none i - D j i) / 2)) := by
    rw [← min_assoc, ← min_assoc, min_comm s t]
  rw [hmin]
  ring

theorem measurable_clippedHeight (i : RootedSampleLabel) (q : ℚ) :
    Measurable (fun D : RootedDistanceArray ↦ clippedHeight D i q) :=
  measurable_const.max (measurable_const.min
    ((measurable_pi_apply i).comp (measurable_pi_apply none)))

theorem dist_rootedArcPoint (A : RootedFourPointArray) (i j : RootedSampleLabel)
    {s t : ℝ} (hs : s ∈ Icc 0 (A.height i)) (ht : t ∈ Icc 0 (A.height j)) :
    dist (rootedArcPoint A i hs) (rootedArcPoint A j ht) =
      s + t - 2 * min s (min t (A.branchHeight i j)) := by
  exact dist_rootedArcToCompletion (A := A) ⟨(i, s), hs⟩ ⟨(j, t), ht⟩

theorem dist_rootedArcPoint_same (A : RootedFourPointArray) (i : RootedSampleLabel)
    {s t : ℝ} (hs : s ∈ Icc 0 (A.height i)) (ht : t ∈ Icc 0 (A.height i)) :
    dist (rootedArcPoint A i hs) (rootedArcPoint A i ht) = |s - t| := by
  rw [dist_rootedArcPoint]
  have hb : A.branchHeight i i = A.height i := by
    unfold RootedFourPointArray.branchHeight
    rw [A.isFourPoint.dist_self]
    ring
  rw [hb, min_eq_left ht.2]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem dist_qArc {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (p q : RootedSampleLabel × ℚ) :
    dist (qArc D hD p) (qArc D hD q) =
      rawArcDist D p.1 q.1 (clippedHeight D p.1 p.2) (clippedHeight D q.1 q.2) := by
  exact dist_rootedArcToCompletion (A := ⟨D, hD⟩)
    ⟨(p.1, clippedHeight D p.1 p.2), by exact clippedHeight_mem hD p.1 p.2⟩
    ⟨(q.1, clippedHeight D q.1 q.2), by exact clippedHeight_mem hD q.1 q.2⟩

theorem dist_label_qArc {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (j : ℕ) (p : RootedSampleLabel × ℚ) :
    dist (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j)) (qArc D hD p) =
      rawArcDist D (some j) p.1 (D none (some j)) (clippedHeight D p.1 p.2) := by
  let A : RootedFourPointArray := ⟨D, hD⟩
  have h := dist_rootedArcPoint A (some j) p.1 (s := A.height (some j))
    ⟨A.height_nonneg (some j), le_rfl⟩ (by exact clippedHeight_mem hD p.1 p.2)
  exact h

theorem dist_root_qArc {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (p : RootedSampleLabel × ℚ) :
    dist (rootedArcRoot ⟨D, hD⟩) (qArc D hD p) =
      rawArcDist D none p.1 0 (clippedHeight D p.1 p.2) := by
  let A : RootedFourPointArray := ⟨D, hD⟩
  have h := dist_rootedArcPoint A none p.1 (s := A.height none)
    ⟨A.height_nonneg none, le_rfl⟩ (by exact clippedHeight_mem hD p.1 p.2)
  change dist (rootedArcPoint A none ⟨A.height_nonneg none, le_rfl⟩)
    (rootedArcPoint A p.1 (clippedHeight_mem hD p.1 p.2)) = _
  rw [h]
  have h0 : A.distance none none = 0 := hD.dist_self none
  have hD0 : D none none = 0 := hD.dist_self none
  have ht0 : 0 ≤ clippedHeight D p.1 p.2 := le_max_left _ _
  simp [rawArcDist, RootedFourPointArray.branchHeight, RootedFourPointArray.height, h0, hD0]

theorem dist_qArc_root {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (p : RootedSampleLabel × ℚ) :
    dist (qArc D hD p) (rootedArcRoot ⟨D, hD⟩) =
      rawArcDist D p.1 none (clippedHeight D p.1 p.2) 0 := by
  rw [dist_comm, dist_root_qArc, rawArcDist_comm hD]

theorem dist_qArc_label {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (j : ℕ) (p : RootedSampleLabel × ℚ) :
    dist (qArc D hD p) (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j)) =
      rawArcDist D p.1 (some j) (clippedHeight D p.1 p.2) (D none (some j)) := by
  rw [dist_comm, dist_label_qArc, rawArcDist_comm hD]

/-- Rational arc points are dense in the completion. -/
theorem denseRange_qArc {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) :
    DenseRange (qArc D hD) := by
  let A : RootedFourPointArray := ⟨D, hD⟩
  have hd : DenseRange (rootedArcToCompletion (A := A)) := denseRange_rootedArcToCompletion A
  apply isClosed_property hd isClosed_closure
  rintro ⟨⟨i, s⟩, hs⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show s - ε < s by linarith)
  have hc : clippedHeight D i (q : ℝ) ≤ s :=
    max_le hs.1 ((min_le_left _ _).trans hq₂.le)
  have hq : (q : ℝ) ≤ clippedHeight D i (q : ℝ) :=
    (le_of_eq (min_eq_left (hq₂.le.trans hs.2)).symm).trans (le_max_right _ _)
  refine ⟨qArc D hD (i, q), mem_range_self _, ?_⟩
  change dist (rootedArcPoint A i hs) (rootedArcPoint A i (clippedHeight_mem hD i q)) < ε
  have hdist : dist (rootedArcPoint A i hs)
      (rootedArcPoint A i (clippedHeight_mem hD i q)) = |s - clippedHeight D i q| :=
    dist_rootedArcPoint_same A i hs (clippedHeight_mem hD i q)
  rw [hdist, abs_of_nonneg (sub_nonneg.mpr hc)]
  linarith

/-- Equal distances from an endpoint on a segment determine the point. -/
theorem eq_of_mem_segment_of_dist_eq {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    {a b u v : X} (hu : u ∈ RealTree.segment a b) (hv : v ∈ RealTree.segment a b)
    (h : dist a u = dist a v) : u = v := by
  obtain ⟨γ, hγ⟩ := (ht a b).1
  have himg := RealTree.segment_eq_image
    (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ
  rw [himg] at hu hv
  obtain ⟨s, hs, rfl⟩ := hu
  obtain ⟨t, ht', rfl⟩ := hv
  have hst : s = t := by
    rw [hγ.dist_left hs, hγ.dist_left ht'] at h
    exact h
  rw [hst]

/-- Four pairwise distinct elements give degree at least four. -/
theorem four_le_degree_of_four_distinct {X : Type*} [MetricSpace X] (c : X)
    (T : Fin 4 → X) (hne : ∀ i : Fin 4, T i ≠ c)
    (hcomp : ∀ i j : Fin 4, i ≠ j → T j ∉ connectedComponentIn ({c}ᶜ) (T i)) :
    4 ≤ RealTree.degree c := by
  have hmemc : ∀ i : Fin 4, T i ∈ ({c}ᶜ : Set X) := fun i => by
    simpa using hne i
  let F : Fin 4 → ConnectedComponents ↥(({c} : Set X)ᶜ) := fun i =>
    ConnectedComponents.mk ⟨T i, hmemc i⟩
  have hinj : Function.Injective F := by
    intro i j hij
    by_contra hne'
    apply hcomp i j hne'
    rw [ConnectedComponents.coe_eq_coe] at hij
    have hmem : (⟨T j, hmemc j⟩ : ↥(({c} : Set X)ᶜ)) ∈
        connectedComponent (⟨T i, hmemc i⟩ : ↥(({c} : Set X)ᶜ)) := by
      rw [hij]
      exact mem_connectedComponent
    rw [connectedComponentIn_eq_image (hmemc i)]
    exact ⟨⟨T j, hmemc j⟩, hmem, rfl⟩
  have hle := ENat.card_le_card_of_injective hinj
  have h4 : ENat.card (Fin 4) = 4 := by simp
  rw [h4] at hle
  exact hle

/-- A branchpoint of degree at least four yields four rational arc points in star position. -/
theorem exists_star4_of_four_le_degree {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    {c : RootedArcCompletion ⟨D, hD⟩} (hc : 4 ≤ RealTree.degree c) :
    ∃ t : Fin 4 → RootedSampleLabel × ℚ,
      (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        0 < dist (qArc D hD (t i)) (qArc D hD (t j)) +
          dist (qArc D hD (t i)) (qArc D hD (t k)) -
          dist (qArc D hD (t j)) (qArc D hD (t k))) ∧
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        dist (qArc D hD (t i)) (qArc D hD (t j)) +
          dist (qArc D hD (t k)) (qArc D hD (t l)) =
        dist (qArc D hD (t i)) (qArc D hD (t k)) +
          dist (qArc D hD (t j)) (qArc D hD (t l))) := by
  classical
  let X := RootedArcCompletion ⟨D, hD⟩
  have ht := isRealTree_rootedArcCompletion (A := ⟨D, hD⟩)
  have hcard : 4 ≤ ENat.card (ConnectedComponents ↥(({c} : Set X)ᶜ)) := hc
  have hfour : ∃ f : Fin 4 → ConnectedComponents ↥(({c} : Set X)ᶜ), Function.Injective f := by
    by_cases hinf : Infinite (ConnectedComponents ↥(({c} : Set X)ᶜ))
    · obtain ⟨A, hA⟩ := hinf.exists_notMem_finset ∅
      obtain ⟨B, hB⟩ := hinf.exists_notMem_finset {A}
      obtain ⟨C, hC⟩ := hinf.exists_notMem_finset {A, B}
      obtain ⟨D', hD'⟩ := hinf.exists_notMem_finset {A, B, C}
      have hAB : A ≠ B := fun h => by subst h; exact hB (by simp)
      have hAC : A ≠ C := fun h => by subst h; exact hC (by simp)
      have hBC : B ≠ C := fun h => by subst h; exact hC (by simp)
      have hAD : A ≠ D' := fun h => by subst h; exact hD' (by simp)
      have hBD : B ≠ D' := fun h => by subst h; exact hD' (by simp)
      have hCD : C ≠ D' := fun h => by subst h; exact hD' (by simp)
      refine ⟨fun i => match i with
        | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C | ⟨3, _⟩ => D', ?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · have hfin : Finite (ConnectedComponents ↥(({c} : Set X)ᶜ)) :=
        not_infinite_iff_finite.mp hinf
      have : Fintype (ConnectedComponents ↥(({c} : Set X)ᶜ)) := Fintype.ofFinite _
      have hF : 4 ≤ Fintype.card (ConnectedComponents ↥(({c} : Set X)ᶜ)) := by
        have := ENat.card_eq_coe_fintype_card (α := ConnectedComponents ↥(({c} : Set X)ᶜ))
        rw [this] at hcard
        exact_mod_cast hcard
      let e := Fintype.equivFin (ConnectedComponents ↥(({c} : Set X)ᶜ))
      refine ⟨fun i => e.symm ⟨i.1, lt_of_lt_of_le i.2 hF⟩, ?_⟩
      intro i j hij
      have := congrArg e hij
      exact Fin.ext (by simpa using this)
  obtain ⟨f, hf⟩ := hfour
  let ysub : Fin 4 → ↥(({c} : Set X)ᶜ) := fun i =>
    Classical.choose (ConnectedComponents.surjective_coe (f i))
  have hyf : ∀ i, ConnectedComponents.mk (ysub i) = f i := fun i =>
    Classical.choose_spec (ConnectedComponents.surjective_coe (f i))
  let y : Fin 4 → X := fun i => (ysub i : X)
  have hycne : ∀ i, y i ≠ c := fun i =>
    fun h => (ysub i).2 (by simpa [Set.mem_compl_iff] using h)
  have hrep : ∀ i : Fin 4, ∃ p : RootedSampleLabel × ℚ,
      qArc D hD p ∈ side c (y i) \ {c} := by
    intro i
    have hopen : IsOpen (side c (y i) \ {c}) :=
      strict_side_open ht (r := c) ⟨RealTree.left_mem_segment c (y i), (hycne i).symm⟩
    have hne : (side c (y i) \ {c}).Nonempty := by
      refine ⟨y i, ?_, hycne i⟩
      rw [side]
      exact Or.inr (mem_connectedComponentIn
        (by simpa [Set.mem_compl_iff] using hycne i))
    obtain ⟨p, hp⟩ := (denseRange_qArc hD).exists_mem_open hopen hne
    exact ⟨p, hp⟩
  choose p hp using hrep
  have hcomp : ∀ i : Fin 4, qArc D hD (p i) ∈ connectedComponentIn ({c}ᶜ) (y i) := by
    intro i
    have := (hp i).1
    rw [side] at this
    rcases this with h | h
    · exact absurd h (hp i).2
    · exact h
  have hPmk : ∀ i : Fin 4, ConnectedComponents.mk
      (⟨qArc D hD (p i), by simpa [Set.mem_compl_iff] using (hp i).2⟩ : ↥(({c} : Set X)ᶜ)) = f i := by
    intro i
    rw [← hyf i]
    exact (mk_eq_mk_compl_iff (x := y i) (y := qArc D hD (p i)) (b := c)
      (hycne i) (fun h => (hp i).2 h)).mpr (hcomp i)
  have hdistinct : ∀ i j : Fin 4, i ≠ j →
      qArc D hD (p i) ∉ connectedComponentIn ({c}ᶜ) (qArc D hD (p j)) := by
    intro i j hij hmem
    have hEq : ConnectedComponents.mk
        (⟨qArc D hD (p i), by simpa [Set.mem_compl_iff] using (hp i).2⟩ : ↥(({c} : Set X)ᶜ)) =
        ConnectedComponents.mk
        (⟨qArc D hD (p j), by simpa [Set.mem_compl_iff] using (hp j).2⟩ : ↥(({c} : Set X)ᶜ)) :=
      (mk_eq_mk_compl_iff (x := qArc D hD (p j)) (y := qArc D hD (p i)) (b := c)
        (fun h => (hp j).2 h) (fun h => (hp i).2 h)).mpr hmem
    exact hij (hf ((hPmk i).symm.trans (hEq.trans (hPmk j))))
  have hc_seg : ∀ i j : Fin 4, i ≠ j → c ∈ RealTree.segment (qArc D hD (p i)) (qArc D hD (p j)) := by
    intro i j hij
    by_contra hnot
    have hmem : qArc D hD (p j) ∈ connectedComponentIn ({c}ᶜ) (qArc D hD (p i)) :=
      (mem_component_iff ht (qArc D hD (p i)) (qArc D hD (p j)) c).mpr hnot
    exact hdistinct j i hij.symm hmem
  have hc_ne : ∀ i : Fin 4, qArc D hD (p i) ≠ c := fun i h => (hp i).2 h
  have hstar : ∀ i j : Fin 4, i ≠ j →
      dist (qArc D hD (p i)) (qArc D hD (p j)) =
        dist (qArc D hD (p i)) c + dist (qArc D hD (p j)) c := by
    intro i j hij
    have hseg := hc_seg i j hij
    rw [RealTree.mem_segment_iff] at hseg
    rw [← hseg, dist_comm c (qArc D hD (p j))]
  exact ⟨p, fun i j k hij hik hjk => by
      rw [hstar i j hij, hstar i k hik, hstar j k hjk]
      have := dist_pos.mpr (hc_ne i)
      linarith,
    fun i j k l hij hik hil hjk hjl hkl => by
      rw [hstar i j hij, hstar k l hkl, hstar i k hik, hstar j l hjl]
      ring⟩


/-- Four rational arc points in star position give a branchpoint of degree at least four. -/
theorem four_le_degree_of_star4 {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (t : Fin 4 → RootedSampleLabel × ℚ)
    (hpos : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        0 < dist (qArc D hD (t i)) (qArc D hD (t j)) +
          dist (qArc D hD (t i)) (qArc D hD (t k)) -
          dist (qArc D hD (t j)) (qArc D hD (t k)))
    (heq : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        dist (qArc D hD (t i)) (qArc D hD (t j)) +
          dist (qArc D hD (t k)) (qArc D hD (t l)) =
        dist (qArc D hD (t i)) (qArc D hD (t k)) +
          dist (qArc D hD (t j)) (qArc D hD (t l))) :
    ∃ c : RootedArcCompletion ⟨D, hD⟩, 4 ≤ RealTree.degree c := by
  classical
  let X := RootedArcCompletion ⟨D, hD⟩
  have ht := isRealTree_rootedArcCompletion (A := ⟨D, hD⟩)
  let T : Fin 4 → X := fun i => qArc D hD (t i)
  let d : Fin 4 → Fin 4 → ℝ := fun i j => dist (T i) (T j)
  have hd_comm : ∀ i j : Fin 4, d i j = d j i := fun i j => dist_comm _ _
  let cyc1 : Fin 4 → Fin 4 := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  let cyc2 : Fin 4 → Fin 4 := fun i => match i with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  let a : Fin 4 → ℝ := fun i => (d i (cyc1 i) + d i (cyc2 i) - d (cyc1 i) (cyc2 i)) / 2
  have hpair : ∀ i j : Fin 4, i ≠ j → d i j = a i + a j := by
    intro i j hij
    have h01 := heq 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h02 := heq 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h03 := heq 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h12 := heq 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13 := heq 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h23 := heq 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hc01 := hd_comm 0 1; have hc02 := hd_comm 0 2; have hc03 := hd_comm 0 3
    have hc12 := hd_comm 1 2; have hc13 := hd_comm 1 3; have hc23 := hd_comm 2 3
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals simp only [a, cyc1, cyc2, d, T, Fin.reduceFinMk, Fin.isValue] at h01 h02 h03 h12 h13 h23 hc01 hc02 hc03 hc12 hc13 hc23 ⊢
    all_goals try linarith [h01, h02, h03, h12, h13, h23, hc01, hc02, hc03, hc12, hc13, hc23]
  have ha_pos : ∀ i : Fin 4, 0 < a i := by
    intro i
    fin_cases i
    · have h := hpos 0 1 2 (by decide) (by decide) (by decide)
      simp only [a, cyc1, cyc2, d, T, Fin.reduceFinMk, Fin.isValue] at h ⊢
      linarith
    · have h := hpos 1 2 3 (by decide) (by decide) (by decide)
      simp only [a, cyc1, cyc2, d, T, Fin.reduceFinMk, Fin.isValue] at h ⊢
      linarith
    · have h := hpos 2 3 0 (by decide) (by decide) (by decide)
      simp only [a, cyc1, cyc2, d, T, Fin.reduceFinMk, Fin.isValue] at h ⊢
      linarith
    · have h := hpos 3 0 1 (by decide) (by decide) (by decide)
      simp only [a, cyc1, cyc2, d, T, Fin.reduceFinMk, Fin.isValue] at h ⊢
      linarith
  let c : X := meet (T 0) (T 1) (T 2)
  have hca0 : dist (T 0) c = a 0 := by
    have h := meet_height ht (T 0) (T 1) (T 2)
    simp only [a, cyc1, cyc2, d, T, Fin.isValue] at h ⊢
    linarith
  have hca1 : dist (T 1) c = a 1 := by
    have hmem : c ∈ RealTree.segment (T 0) (T 1) := meet_mem_left ht (T 0) (T 1) (T 2)
    rw [RealTree.mem_segment_iff] at hmem
    have hp := hpair 0 1 (by decide)
    rw [hca0] at hmem
    have hp' : dist (T 0) (T 1) = a 0 + a 1 := hp
    rw [dist_comm (T 1) c]
    linarith
  have hca2 : dist (T 2) c = a 2 := by
    have hmem : c ∈ RealTree.segment (T 0) (T 2) := meet_mem_right ht (T 0) (T 1) (T 2)
    rw [RealTree.mem_segment_iff] at hmem
    have hp := hpair 0 2 (by decide)
    rw [hca0] at hmem
    have hp' : dist (T 0) (T 2) = a 0 + a 2 := hp
    rw [dist_comm (T 2) c]
    linarith
  have hca03 : c ∈ RealTree.segment (T 0) (T 3) := by
    let m := meet (T 0) (T 3) (T 1)
    have hm0 : dist (T 0) m = a 0 := by
      have h := meet_height ht (T 0) (T 3) (T 1)
      have hp1 := hpair 0 3 (by decide)
      have hp2 := hpair 0 1 (by decide)
      have hp3 := hpair 1 3 (by decide)
      have hc31 := hd_comm 3 1
      simp only [a, cyc1, cyc2, d, T, Fin.isValue] at h hp1 hp2 hp3 hc31 ⊢
      linarith
    have hmem : m ∈ RealTree.segment (T 0) (T 1) := meet_mem_right ht (T 0) (T 3) (T 1)
    have hmem' : c ∈ RealTree.segment (T 0) (T 1) := meet_mem_left ht (T 0) (T 1) (T 2)
    have hmc : m = c := eq_of_mem_segment_of_dist_eq ht hmem hmem' (by rw [hm0, hca0])
    rw [← hmc]
    exact meet_mem_left ht (T 0) (T 3) (T 1)
  have hca13 : c ∈ RealTree.segment (T 1) (T 3) := by
    let m := meet (T 0) (T 3) (T 1)
    have hm0 : dist (T 0) m = a 0 := by
      have h := meet_height ht (T 0) (T 3) (T 1)
      have hp1 := hpair 0 3 (by decide)
      have hp2 := hpair 0 1 (by decide)
      have hp3 := hpair 1 3 (by decide)
      have hc31 := hd_comm 3 1
      simp only [a, cyc1, cyc2, d, T, Fin.isValue] at h hp1 hp2 hp3 hc31 ⊢
      linarith
    have hmem : m ∈ RealTree.segment (T 0) (T 1) := meet_mem_right ht (T 0) (T 3) (T 1)
    have hmem' : c ∈ RealTree.segment (T 0) (T 1) := meet_mem_left ht (T 0) (T 1) (T 2)
    have hmc : m = c := eq_of_mem_segment_of_dist_eq ht hmem hmem' (by rw [hm0, hca0])
    rw [← hmc]
    rw [RealTree.segment_comm]
    exact meet_mem_segment_xy ht (T 0) (T 3) (T 1)
  have hca23 : c ∈ RealTree.segment (T 2) (T 3) := by
    let m := meet (T 0) (T 3) (T 2)
    have hm0 : dist (T 0) m = a 0 := by
      have h := meet_height ht (T 0) (T 3) (T 2)
      have hp1 := hpair 0 3 (by decide)
      have hp2 := hpair 0 2 (by decide)
      have hp3 := hpair 2 3 (by decide)
      have hc31 := hd_comm 2 3
      simp only [a, cyc1, cyc2, d, T, Fin.isValue] at h hp1 hp2 hp3 hc31 ⊢
      linarith
    have hmem : m ∈ RealTree.segment (T 0) (T 2) := meet_mem_right ht (T 0) (T 3) (T 2)
    have hmem' : c ∈ RealTree.segment (T 0) (T 2) := meet_mem_right ht (T 0) (T 1) (T 2)
    have hmc : m = c := eq_of_mem_segment_of_dist_eq ht hmem hmem' (by rw [hm0, hca0])
    rw [← hmc]
    rw [RealTree.segment_comm]
    exact meet_mem_segment_xy ht (T 0) (T 3) (T 2)
  have hca3 : dist (T 3) c = a 3 := by
    have hmem : c ∈ RealTree.segment (T 0) (T 3) := hca03
    rw [RealTree.mem_segment_iff] at hmem
    have hp := hpair 0 3 (by decide)
    rw [hca0] at hmem
    have hp' : dist (T 0) (T 3) = a 0 + a 3 := hp
    rw [dist_comm (T 3) c]
    linarith
  have hc_ne : ∀ i : Fin 4, T i ≠ c := by
    intro i h
    have hd_eq : dist (T i) c = a i := by
      fin_cases i
      · exact hca0
      · exact hca1
      · exact hca2
      · exact hca3
    rw [h, dist_self] at hd_eq
    exact (ha_pos i).ne hd_eq
  have hc_seg : ∀ i j : Fin 4, i ≠ j → c ∈ RealTree.segment (T i) (T j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    · exact meet_mem_left ht (T 0) (T 1) (T 2)
    · exact meet_mem_right ht (T 0) (T 1) (T 2)
    · exact hca03
    · rw [RealTree.segment_comm]; exact meet_mem_left ht (T 0) (T 1) (T 2)
    · exact meet_mem_segment_xy ht (T 0) (T 1) (T 2)
    · exact hca13
    · rw [RealTree.segment_comm]; exact meet_mem_right ht (T 0) (T 1) (T 2)
    · rw [RealTree.segment_comm]; exact meet_mem_segment_xy ht (T 0) (T 1) (T 2)
    · exact hca23
    · rw [RealTree.segment_comm]; exact hca03
    · rw [RealTree.segment_comm]; exact hca13
    · rw [RealTree.segment_comm]; exact hca23
  refine ⟨c, four_le_degree_of_four_distinct c T hc_ne ?_⟩
  intro i j hij hmem
  have := (mem_component_iff ht (T i) (T j) c).mp hmem
  exact this (hc_seg i j hij)



/-! ## Array criteria in terms of the coding law -/


/-- The explicit distance between two rational arc points. -/
noncomputable def arcDist (D : RootedDistanceArray) (p q : RootedSampleLabel × ℚ) : ℝ :=
  rawArcDist D p.1 q.1 (clippedHeight D p.1 p.2) (clippedHeight D q.1 q.2)

theorem measurable_arcDist (p q : RootedSampleLabel × ℚ) :
    Measurable (fun D : RootedDistanceArray => arcDist D p q) :=
  rawArcDist_measurable p.1 q.1 (measurable_clippedHeight p.1 p.2)
    (measurable_clippedHeight q.1 q.2)

theorem arcDist_eq_dist {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (p q : RootedSampleLabel × ℚ) :
    arcDist D p q = dist (qArc D hD p) (qArc D hD q) := (dist_qArc hD p q).symm

/-- The star-four condition on a quadruple of rational arc points of an array. -/
def star4 (D : RootedDistanceArray) (t : Fin 4 → RootedSampleLabel × ℚ) : Prop :=
  (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    0 < arcDist D (t i) (t j) + arcDist D (t i) (t k) - arcDist D (t j) (t k)) ∧
  (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    arcDist D (t i) (t j) + arcDist D (t k) (t l) =
      arcDist D (t i) (t k) + arcDist D (t j) (t l))

theorem measurableSet_star4 :
    MeasurableSet {D : RootedDistanceArray | ∃ t : Fin 4 → RootedSampleLabel × ℚ, star4 D t} := by
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun t : Fin 4 → RootedSampleLabel × ℚ => ?_
  have h1 : MeasurableSet {D : RootedDistanceArray | ∀ i j k : Fin 4,
      i ≠ j → i ≠ k → j ≠ k →
        0 < arcDist D (t i) (t j) + arcDist D (t i) (t k) - arcDist D (t j) (t k)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const
          (((measurable_arcDist _ _).add (measurable_arcDist _ _)).sub (measurable_arcDist _ _))
  have h2 : MeasurableSet {D : RootedDistanceArray | ∀ i j k l : Fin 4,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        arcDist D (t i) (t j) + arcDist D (t k) (t l) =
          arcDist D (t i) (t k) + arcDist D (t j) (t l)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun ((measurable_arcDist _ _).add (measurable_arcDist _ _))
          ((measurable_arcDist _ _).add (measurable_arcDist _ _))
  exact h1.inter h2

/-- Binarity of the completion in terms of the star-four array condition. -/
theorem isBinary_iff_not_exists_star4 {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) :
    RealTree.IsBinary (RootedArcCompletion ⟨D, hD⟩) ↔
      ¬ ∃ t : Fin 4 → RootedSampleLabel × ℚ, star4 D t := by
  constructor
  · rintro hbin ⟨t, ht⟩
    have h4 := four_le_degree_of_star4 hD t
      (fun i j k hij hik hjk => by
        have := ht.1 i j k hij hik hjk
        simpa only [arcDist_eq_dist hD] using this)
      (fun i j k l hij hik hil hjk hjl hkl => by
        have := ht.2 i j k l hij hik hil hjk hjl hkl
        simpa only [arcDist_eq_dist hD] using this)
    obtain ⟨c, hc⟩ := h4
    have hle : RealTree.degree c ≤ 3 := hbin c
    have : (4 : ℕ∞) ≤ (3 : ℕ∞) := le_trans hc hle
    norm_num at this
  · intro hno c
    by_contra hnot
    have h4 : (4 : ℕ∞) ≤ RealTree.degree c := by
      by_cases htop : RealTree.degree c = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
        rw [← hn] at hnot ⊢
        have hn3 : 3 < n := by
          by_contra h
          exact hnot (by exact_mod_cast Nat.le_of_not_lt h)
        exact_mod_cast Nat.succ_le_of_lt hn3
    obtain ⟨t, ht1, ht2⟩ := exists_star4_of_four_le_degree hD h4
    apply hno
    refine ⟨t, ?_, ?_⟩
    · intro i j k hij hik hjk
      have := ht1 i j k hij hik hjk
      simpa only [arcDist_eq_dist hD] using this
    · intro i j k l hij hik hil hjk hjl hkl
      have := ht2 i j k l hij hik hil hjk hjl hkl
      simpa only [arcDist_eq_dist hD] using this

/-- In a real tree with a dense range, a point is not a leaf iff it lies strictly inside a
segment between two points of the dense range. -/
theorem not_isLeaf_iff_exists_segment {X ι : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    {S : ι → X} (hS : DenseRange S) (x : X) :
    ¬ RealTree.IsLeaf x ↔
      ∃ p q : ι, x ∈ RealTree.segment (S p) (S q) ∧ x ≠ S p ∧ x ≠ S q := by
  constructor
  · intro hx
    rw [RealTree.IsLeaf] at hx
    simp only [not_forall, not_or] at hx
    obtain ⟨a, b, hab, hax, hxb⟩ := hx
    have hax' : a ≠ x := fun h => hax h.symm
    have hxb' : b ≠ x := fun h => hxb h.symm
    have hSd : Dense (range S) := by
      rw [dense_iff_closure_eq, hS.closure_range]
    have hside : ∀ y : X, y ≠ x → connectedComponentIn ({x}ᶜ) y = side x y \ {x} := by
      intro y hy
      ext z
      rw [side, Set.mem_sdiff, Set.mem_insert_iff]
      constructor
      · intro hz
        refine ⟨Or.inr hz, ?_⟩
        intro hzx
        exact (connectedComponentIn_subset ({x}ᶜ) y hz) (by simpa using hzx)
      · rintro ⟨hz | hz, hzx⟩
        · exact absurd hz hzx
        · exact hz
    have hopen : ∀ y : X, y ≠ x → IsOpen (connectedComponentIn ({x}ᶜ) y) := by
      intro y hy
      rw [hside y hy]
      exact strict_side_open ht (r := x) ⟨RealTree.left_mem_segment x y, hy.symm⟩
    have hCne : connectedComponentIn ({x}ᶜ) a ≠ connectedComponentIn ({x}ᶜ) b := by
      intro hEq
      have hmem : b ∈ connectedComponentIn ({x}ᶜ) a := by
        rw [hEq]
        exact mem_connectedComponentIn (by simpa using hxb')
      exact (mem_component_iff ht a b x).mp hmem hab
    obtain ⟨z, ⟨p, hp⟩, hz⟩ := hSd.exists_mem_open (hopen a hax')
      ⟨a, mem_connectedComponentIn (by simpa using hax')⟩
    obtain ⟨w, ⟨q, hq⟩, hw⟩ := hSd.exists_mem_open (hopen b hxb')
      ⟨b, mem_connectedComponentIn (by simpa using hxb')⟩
    have hpa : S p ∈ connectedComponentIn ({x}ᶜ) a := by rwa [← hp] at hz
    have hqb : S q ∈ connectedComponentIn ({x}ᶜ) b := by rwa [← hq] at hw
    have hpx : S p ≠ x := fun h => by
      exact (connectedComponentIn_subset ({x}ᶜ) a hpa) (by simpa using h)
    have hqx : S q ≠ x := fun h => by
      exact (connectedComponentIn_subset ({x}ᶜ) b hqb) (by simpa using h)
    have hseg : x ∈ RealTree.segment (S p) (S q) := by
      by_contra hnot
      have hmem : S q ∈ connectedComponentIn ({x}ᶜ) (S p) :=
        (mem_component_iff ht (S p) (S q) x).mpr hnot
      have h1 : connectedComponentIn ({x}ᶜ) a = connectedComponentIn ({x}ᶜ) (S p) :=
        connectedComponentIn_eq hpa
      have h2 : connectedComponentIn ({x}ᶜ) b = connectedComponentIn ({x}ᶜ) (S q) :=
        connectedComponentIn_eq hqb
      exact hCne (h1.trans ((connectedComponentIn_eq hmem).trans h2.symm))
    exact ⟨p, q, hseg, fun h => hpx h.symm, fun h => hqx h.symm⟩
  · rintro ⟨p, q, hseg, hp, hq⟩ hleaf
    rcases hleaf (S p) (S q) hseg with h | h
    · exact hp h
    · exact hq h

/-- The root has degree one iff it is not interior to a segment between rational arc points and
the completion is nontrivial. -/
theorem degree_root_eq_one_iff {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) :
    RealTree.degree (rootedArcRoot ⟨D, hD⟩) = 1 ↔
      (¬ ∃ p q : RootedSampleLabel × ℚ,
        dist (qArc D hD p) (rootedArcRoot ⟨D, hD⟩) +
            dist (rootedArcRoot ⟨D, hD⟩) (qArc D hD q) = dist (qArc D hD p) (qArc D hD q) ∧
          rootedArcRoot ⟨D, hD⟩ ≠ qArc D hD p ∧ rootedArcRoot ⟨D, hD⟩ ≠ qArc D hD q) ∧
        (∃ p : RootedSampleLabel × ℚ, qArc D hD p ≠ rootedArcRoot ⟨D, hD⟩) := by
  let X := RootedArcCompletion ⟨D, hD⟩
  have ht := isRealTree_rootedArcCompletion (A := ⟨D, hD⟩)
  let x : X := rootedArcRoot ⟨D, hD⟩
  have hnotleaf : ¬ RealTree.IsLeaf x ↔
      ∃ p q : RootedSampleLabel × ℚ,
        dist (qArc D hD p) x + dist x (qArc D hD q) = dist (qArc D hD p) (qArc D hD q) ∧
          x ≠ qArc D hD p ∧ x ≠ qArc D hD q := by
    rw [not_isLeaf_iff_exists_segment ht (denseRange_qArc hD) x]
    constructor
    · rintro ⟨p, q, hseg, hxp, hxq⟩
      refine ⟨p, q, ?_, hxp, hxq⟩
      rw [RealTree.mem_segment_iff] at hseg
      exact hseg
    · rintro ⟨p, q, hseg, hxp, hxq⟩
      refine ⟨p, q, ?_, hxp, hxq⟩
      rw [RealTree.mem_segment_iff]
      exact hseg
  have hnt : Nontrivial X ↔ ∃ p : RootedSampleLabel × ℚ, qArc D hD p ≠ x := by
    constructor
    · intro hnt'
      by_contra h
      push Not at h
      have hrange : Set.range (qArc D hD) = {x} := by
        ext w
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨p, hp⟩ => hp.symm.trans (h p), fun hw => ⟨(none, 0), (h (none, 0)).trans hw.symm⟩⟩
      have hsub : Subsingleton X := by
        refine ⟨fun y z => ?_⟩
        have hy : y ∈ closure (Set.range (qArc D hD)) := by
          rw [(denseRange_qArc hD).closure_range]; trivial
        have hz : z ∈ closure (Set.range (qArc D hD)) := by
          rw [(denseRange_qArc hD).closure_range]; trivial
        rw [hrange, closure_singleton] at hy hz
        exact hy.trans hz.symm
      exact (not_nontrivial_iff_subsingleton.mpr hsub) hnt'
    · rintro ⟨p, hp⟩
      exact ⟨⟨x, qArc D hD p, Ne.symm hp⟩⟩
  constructor
  · intro hdeg
    have hnonempty : Nonempty ↥(({x} : Set X)ᶜ) := by
      have huniq : Nonempty (Unique (ConnectedComponents ↥(({x} : Set X)ᶜ))) :=
        ENat.card_eq_one_iff_unique.mp hdeg
      obtain ⟨huniq'⟩ := huniq
      have : Nonempty (ConnectedComponents ↥(({x} : Set X)ᶜ)) := ⟨default⟩
      exact ConnectedComponents.nonempty_iff_nonempty.mp this
    obtain ⟨y⟩ := hnonempty
    have hyx : (y : X) ≠ x := fun h => y.2 (by simpa using h)
    have hhex : ∃ p : RootedSampleLabel × ℚ, qArc D hD p ≠ x := by
      by_contra h
      push Not at h
      have hrange : Set.range (qArc D hD) = {x} := by
        ext w
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨p, hp⟩ => hp.symm.trans (h p), fun hw =>
          ⟨(none, 0), (h (none, 0)).trans hw.symm⟩⟩
      have hyc : (y : X) ∈ closure (Set.range (qArc D hD)) := by
        rw [(denseRange_qArc hD).closure_range]; trivial
      rw [hrange, closure_singleton] at hyc
      exact hyx hyc
    have : Nontrivial X := hnt.mpr hhex
    have hleaf : RealTree.IsLeaf x := (isLeaf_iff_degree_eq_one ht x).mpr hdeg
    exact ⟨fun h' => (hnotleaf.mpr h') hleaf, hhex⟩
  · rintro ⟨hno, hex⟩
    have : Nontrivial X := hnt.mpr hex
    have hleaf : RealTree.IsLeaf x := by
      by_contra hnl
      obtain ⟨p, q, hseg, hxp, hxq⟩ := hnotleaf.mp hnl
      exact hno ⟨p, q, hseg, hxp, hxq⟩
    exact (isLeaf_iff_degree_eq_one ht x).mp hleaf

/-- A label is a leaf iff it is not interior to a segment between rational arc points. -/
theorem isLeaf_label_iff {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) (j : ℕ) :
    RealTree.IsLeaf (rootedLabelPoint ⟨D, hD⟩ (some j)) ↔
      ¬ ∃ p q : RootedSampleLabel × ℚ,
        dist (qArc D hD p) (rootedLabelPoint ⟨D, hD⟩ (some j)) +
            dist (rootedLabelPoint ⟨D, hD⟩ (some j)) (qArc D hD q) =
          dist (qArc D hD p) (qArc D hD q) ∧
          rootedLabelPoint ⟨D, hD⟩ (some j) ≠ qArc D hD p ∧
          rootedLabelPoint ⟨D, hD⟩ (some j) ≠ qArc D hD q := by
  let X := RootedArcCompletion ⟨D, hD⟩
  have ht := isRealTree_rootedArcCompletion (A := ⟨D, hD⟩)
  let x : X := rootedLabelPoint ⟨D, hD⟩ (some j)
  have h := not_isLeaf_iff_exists_segment ht (denseRange_qArc hD) x
  constructor
  · intro hleaf hq
    exact (h.mpr hq) hleaf
  · intro hno
    by_contra hP
    exact hno (h.mp hP)

/-- The distance from a rational arc point to a label. -/
noncomputable def arcDistLabel (D : RootedDistanceArray) (j : ℕ) (p : RootedSampleLabel × ℚ) : ℝ :=
  rawArcDist D p.1 (some j) (clippedHeight D p.1 p.2) (D none (some j))

theorem measurable_arcDistLabel (j : ℕ) (p : RootedSampleLabel × ℚ) :
    Measurable (fun D : RootedDistanceArray => arcDistLabel D j p) :=
  rawArcDist_measurable p.1 (some j) (measurable_clippedHeight p.1 p.2)
    (((measurable_pi_apply (some j)).comp (measurable_pi_apply none)))

theorem arcDistLabel_eq_dist {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (j : ℕ) (p : RootedSampleLabel × ℚ) :
    arcDistLabel D j p = dist (qArc D hD p) (rootedLabelPoint ⟨D, hD⟩ (some j)) :=
  (dist_qArc_label hD j p).symm

theorem arcDistLabel_symm {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (j : ℕ) (p : RootedSampleLabel × ℚ) :
    arcDistLabel D j p = dist (rootedLabelPoint ⟨D, hD⟩ (some j)) (qArc D hD p) := by
  rw [arcDistLabel_eq_dist hD, dist_comm]

/-- The array predicate for binarity. -/
def Qbin (D : RootedDistanceArray) : Prop :=
  ¬ ∃ t : Fin 4 → RootedSampleLabel × ℚ, star4 D t

theorem measurableSet_Qbin : MeasurableSet {D : RootedDistanceArray | Qbin D} := by
  have h : {D : RootedDistanceArray | Qbin D} =
      {D : RootedDistanceArray | ∃ t : Fin 4 → RootedSampleLabel × ℚ, star4 D t}ᶜ := rfl
  rw [h]
  exact measurableSet_star4.compl

/-- The array predicate for the root having degree one. -/
def Qroot (D : RootedDistanceArray) : Prop :=
  (¬ ∃ p q : RootedSampleLabel × ℚ,
    arcDist D p (none, 0) + arcDist D (none, 0) q = arcDist D p q ∧
      0 < arcDist D (none, 0) p ∧ 0 < arcDist D (none, 0) q) ∧
  (∃ p : RootedSampleLabel × ℚ, 0 < arcDist D (none, 0) p)

theorem measurableSet_Qroot : MeasurableSet {D : RootedDistanceArray | Qroot D} := by
  have h1 : MeasurableSet {D : RootedDistanceArray | ∃ p q : RootedSampleLabel × ℚ,
      arcDist D p (none, 0) + arcDist D (none, 0) q = arcDist D p q ∧
        0 < arcDist D (none, 0) p ∧ 0 < arcDist D (none, 0) q} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
    exact (measurableSet_eq_fun ((measurable_arcDist _ _).add (measurable_arcDist _ _))
        (measurable_arcDist _ _)).inter
      ((measurableSet_lt measurable_const (measurable_arcDist _ _)).inter
        (measurableSet_lt measurable_const (measurable_arcDist _ _)))
  have h2 : MeasurableSet {D : RootedDistanceArray | ∃ p : RootedSampleLabel × ℚ,
      0 < arcDist D (none, 0) p} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun p => measurableSet_lt measurable_const (measurable_arcDist _ _)
  exact h1.compl.inter h2

/-- The array predicate that label `j` is a leaf. -/
def Qleaf (j : ℕ) (D : RootedDistanceArray) : Prop :=
  ¬ ∃ p q : RootedSampleLabel × ℚ,
    arcDistLabel D j p + arcDistLabel D j q = arcDist D p q ∧
      0 < arcDistLabel D j p ∧ 0 < arcDistLabel D j q

theorem measurableSet_Qleaf (j : ℕ) : MeasurableSet {D : RootedDistanceArray | Qleaf j D} := by
  have h : MeasurableSet {D : RootedDistanceArray | ∃ p q : RootedSampleLabel × ℚ,
      arcDistLabel D j p + arcDistLabel D j q = arcDist D p q ∧
        0 < arcDistLabel D j p ∧ 0 < arcDistLabel D j q} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
    exact (measurableSet_eq_fun ((measurable_arcDistLabel j p).add (measurable_arcDistLabel j q))
        (measurable_arcDist _ _)).inter
      ((measurableSet_lt measurable_const (measurable_arcDistLabel j p)).inter
        (measurableSet_lt measurable_const (measurable_arcDistLabel j q)))
  exact h.compl

theorem clippedHeight_none_zero (D : RootedDistanceArray) : clippedHeight D none 0 = 0 :=
  max_eq_left (min_le_left (0 : ℝ) (D none none))

theorem qArc_none_zero {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) :
    qArc D hD (none, 0) = rootedArcRoot ⟨D, hD⟩ := by
  unfold qArc rootedArcRoot rootedLabelPoint rootedArcPoint
  apply congrArg rootedArcToCompletion
  apply Subtype.ext
  simp [clippedHeight_none_zero, RootedFourPointArray.height, hD.dist_self]

theorem Qbin_iff {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) :
    Qbin D ↔ RealTree.IsBinary (RootedArcCompletion ⟨D, hD⟩) :=
  (isBinary_iff_not_exists_star4 hD).symm

theorem Qroot_iff {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) :
    Qroot D ↔ RealTree.degree (rootedArcRoot ⟨D, hD⟩) = 1 := by
  rw [degree_root_eq_one_iff hD]
  have hq : qArc D hD (none, 0) = rootedArcRoot ⟨D, hD⟩ := qArc_none_zero hD
  have hmeet : ∀ p : RootedSampleLabel × ℚ,
      dist (qArc D hD p) (rootedArcRoot ⟨D, hD⟩) = arcDist D p (none, 0) := by
    intro p
    rw [← hq, arcDist_eq_dist hD]
  have hmeet' : ∀ q : RootedSampleLabel × ℚ,
      dist (rootedArcRoot ⟨D, hD⟩) (qArc D hD q) = arcDist D (none, 0) q := by
    intro q
    rw [← hq, arcDist_eq_dist hD]
  have hneq : ∀ p : RootedSampleLabel × ℚ,
      (rootedArcRoot ⟨D, hD⟩ ≠ qArc D hD p) ↔ 0 < arcDist D (none, 0) p := by
    intro p
    rw [← hq, arcDist_eq_dist hD]
    exact (dist_pos (x := qArc D hD (none, 0)) (y := qArc D hD p)).symm
  constructor
  · rintro ⟨hno, hex⟩
    refine ⟨fun ⟨p, q, hseg, hxp, hxq⟩ => hno ⟨p, q, ?_, ?_, ?_⟩, ?_⟩
    · rw [hmeet p, hmeet' q, ← arcDist_eq_dist hD] at hseg
      exact hseg
    · exact (hneq p).mp hxp
    · exact (hneq q).mp hxq
    · obtain ⟨p, hp⟩ := hex
      exact ⟨p, ((hneq p).mpr hp).symm⟩
  · rintro ⟨hno, hex⟩
    refine ⟨fun ⟨p, q, hseg, hp, hq'⟩ => hno ⟨p, q, ?_, ?_, ?_⟩, ?_⟩
    · rw [hmeet p, hmeet' q, ← arcDist_eq_dist hD]
      exact hseg
    · exact (hneq p).mpr hp
    · exact (hneq q).mpr hq'
    · obtain ⟨p, hp⟩ := hex
      exact ⟨p, ((hneq p).mp hp.symm)⟩

theorem Qleaf_iff {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) (j : ℕ) :
    Qleaf j D ↔ RealTree.IsLeaf (rootedLabelPoint ⟨D, hD⟩ (some j)) := by
  rw [isLeaf_label_iff hD j]
  let x := rootedLabelPoint ⟨D, hD⟩ (some j)
  have hd1 : ∀ p, arcDistLabel D j p = dist (qArc D hD p) x := fun p => arcDistLabel_eq_dist hD j p
  have hd2 : ∀ q, arcDistLabel D j q = dist x (qArc D hD q) := fun q => by
    rw [arcDistLabel_eq_dist hD j q, dist_comm]
  constructor
  · intro hno ⟨p, q, hseg, h1, h2⟩
    apply hno
    refine ⟨p, q, ?_, ?_, ?_⟩
    · rw [hd1 p, hd2 q, arcDist_eq_dist hD]; exact hseg
    · rw [hd1 p]; exact dist_pos.mpr h1.symm
    · rw [hd2 q]; exact dist_pos.mpr h2
  · intro hno ⟨p, q, hseg, h1, h2⟩
    apply hno
    refine ⟨p, q, ?_, ?_, ?_⟩
    · rw [hd1 p, hd2 q, arcDist_eq_dist hD] at hseg; exact hseg
    · rw [hd1 p] at h1; exact (dist_pos.mp h1).symm
    · rw [hd2 q] at h2; exact dist_pos.mp h2

/-! ## Countability of branchpoints -/

section CountableBranchpoints

variable {X : Type*} [MetricSpace X]

private theorem components_eq_of_not_mem_segment (h4 : RealTree.FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, RealTree.IsSegment a b γ)
    {x : X} {a b : ↥(({x} : Set X)ᶜ)} (hx : x ∉ RealTree.segment (a : X) (b : X)) :
    ConnectedComponents.mk a = ConnectedComponents.mk b := by
  obtain ⟨γ, hγ⟩ := hseg a b
  have hpre : IsPreconnected (RealTree.segment (a : X) (b : X)) := by
    rw [RealTree.segment_eq_image h4 hγ]
    exact isPreconnected_Icc.image γ hγ.continuousOn
  have hsubset : RealTree.segment (a : X) (b : X) ⊆ ({x} : Set X)ᶜ := by
    intro p hp
    simpa using fun h : p = x => hx (h ▸ hp)
  have hb := hpre.subset_connectedComponentIn (RealTree.left_mem_segment _ _) hsubset
    (RealTree.right_mem_segment (a : X) (b : X))
  rw [connectedComponentIn_eq_image a.property] at hb
  obtain ⟨c, hc, hcb⟩ := hb
  have hcb' : c = b := Subtype.ext hcb
  exact (ConnectedComponents.coe_eq_coe'.mpr (hcb' ▸ hc)).symm

private theorem exists_dense_component_rep (h4 : RealTree.FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, RealTree.IsSegment a b γ)
    {D : Set X} (hD : Dense D) {x : X}
    (C : ConnectedComponents ↥(({x} : Set X)ᶜ)) :
    ∃ a : ↥(({x} : Set X)ᶜ), (a : X) ∈ D ∧ ConnectedComponents.mk a = C := by
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe C
  let U : Set X := {b | 0 < Metric.gromovProduct x (a : X) b}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_gromovProduct x a)
  have ha : (a : X) ∈ U := by
    have hax : (a : X) ≠ x := a.2
    simpa only [U, Set.mem_ofPred_eq, Metric.gromovProduct_self] using dist_pos.mpr hax.symm
  obtain ⟨b, hbD, hbU⟩ := hD.exists_mem_open hU ⟨a, ha⟩
  have hb : 0 < Metric.gromovProduct x (a : X) b := hbU
  have hbx : b ≠ x := by
    rintro rfl
    simp at hb
  refine ⟨⟨b, by simpa using hbx⟩, hbD, ?_⟩
  symm
  apply components_eq_of_not_mem_segment h4 hseg
  exact fun hx ↦ hb.ne' (RealTree.mem_segment_iff_gromovProduct_eq_zero.mp hx)

private theorem triple_segment_subsingleton (h4 : RealTree.FourPoint X) (a b c : X) :
    (RealTree.segment a b ∩ RealTree.segment b c ∩ RealTree.segment c a).Subsingleton := by
  intro x hx y hy
  simp only [Set.mem_inter_iff, RealTree.mem_segment_iff] at hx hy
  obtain ⟨⟨habx, hbcx⟩, hcax⟩ := hx
  obtain ⟨⟨haby, hbcy⟩, hcay⟩ := hy
  simp only [dist_comm x a, dist_comm x b, dist_comm x c] at habx hbcx hcax
  simp only [dist_comm y a, dist_comm y b, dist_comm y c] at haby hbcy hcay
  have hax : dist a x = dist a y := by linarith only [habx, hbcx, hcax, haby, hbcy, hcay]
  have hbx : dist b x = dist b y := by linarith only [habx, hbcx, hcax, haby, hbcy, hcay]
  have h := h4 a b x y
  rw [← hax, ← hbx, max_self, habx] at h
  exact dist_le_zero.mp (by linarith)

/-- In a separable real tree, the branchpoints form a countable set. -/
theorem countable_branchpoints [TopologicalSpace.SeparableSpace X]
    (h4 : RealTree.FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, RealTree.IsSegment a b γ) :
    {x : X | 3 ≤ RealTree.degree x}.Countable := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDc.to_subtype
  let S : D × D × D → Set X := fun a ↦
    RealTree.segment (a.1 : X) (a.2.1 : X) ∩ RealTree.segment (a.2.1 : X) (a.2.2 : X) ∩
      RealTree.segment (a.2.2 : X) (a.1 : X)
  have hSc : (⋃ a, S a).Countable :=
    countable_iUnion fun a ↦ (triple_segment_subsingleton h4 _ _ _).countable
  refine hSc.mono ?_
  intro x hx
  have hcard : 3 ≤ ENat.card (ConnectedComponents ↥(({x} : Set X)ᶜ)) := hx
  have : Nontrivial (ConnectedComponents ↥(({x} : Set X)ᶜ)) :=
    (ENat.one_lt_card_iff_nontrivial _).mp ((by decide : (1 : ℕ∞) < 3).trans_le hcard)
  obtain ⟨A, B, hAB⟩ := exists_pair_ne (ConnectedComponents ↥(({x} : Set X)ᶜ))
  obtain ⟨C, hCA, hCB⟩ := ENat.exists_ne_ne_of_three_le hcard A B
  obtain ⟨a, haD, ha⟩ := exists_dense_component_rep h4 hseg hD A
  obtain ⟨b, hbD, hb⟩ := exists_dense_component_rep h4 hseg hD B
  obtain ⟨c, hcD, hc⟩ := exists_dense_component_rep h4 hseg hD C
  refine Set.mem_iUnion.mpr ⟨(⟨a, haD⟩, ⟨b, hbD⟩, ⟨c, hcD⟩), ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra hab
    exact hAB (ha.symm.trans ((components_eq_of_not_mem_segment h4 hseg hab).trans hb))
  · by_contra hbc
    exact hCB.symm (hb.symm.trans ((components_eq_of_not_mem_segment h4 hseg hbc).trans hc))
  · by_contra hca
    exact hCA (hc.symm.trans ((components_eq_of_not_mem_segment h4 hseg hca).trans ha))

instance separableSpace_rootedArcCompletion (A : RootedFourPointArray) :
    TopologicalSpace.SeparableSpace (RootedArcCompletion A) := by
  refine ⟨⟨Set.range (qArc A.distance A.isFourPoint), Set.countable_range _, ?_⟩⟩
  exact denseRange_qArc A.isFourPoint

end CountableBranchpoints


/-! ## Coding-side almost-sure geometry -/

section CodingSide

/-- The Vervaat path is a nonnegative loop positive in the interior. -/
theorem ae_vervaat_loop_pos :
    ∀ᵐ f ∂(VervaatBridge.law : Measure C(I, ℝ)),
      f 0 = 0 ∧ f 1 = 0 ∧ ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t := by
  have hzero : ∀ᵐ f ∂(VervaatBridge.law : Measure C(I, ℝ)), f 0 = 0 ∧ f 1 = 0 := by
    have hm : MeasurableSet {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 0} := by
      simpa only [Set.ofPred_and] using
        ((isClosed_eq (continuous_eval_const 0) continuous_const).inter
          (isClosed_eq (continuous_eval_const 1) continuous_const)).measurableSet
    rw [VervaatBridge.coe_law, ae_map_iff VervaatBridge.measurable_path.aemeasurable hm]
    exact ae_of_all _ fun ω => ⟨VervaatBridge.path_zero ω, VervaatBridge.path_one ω⟩
  filter_upwards [hzero, VervaatBridge.ae_law_pos] with f hf hpos
  exact ⟨hf.1, hf.2, hpos⟩

/-- The coded excursion `2e` of a Brownian mark pair is a nonnegative loop positive in the
interior. -/
theorem ae_brownianMarkCoordinates_loop :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      (codedExcursion z.1) 0 = 0 ∧ (codedExcursion z.1) 1 = 0 ∧
        ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < codedExcursion z.1 t := by
  have h : ∀ᵐ z ∂((VervaatBridge.law : Measure C(I, ℝ)).prod
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))),
      z.1 0 = 0 ∧ z.1 1 = 0 ∧ ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < z.1 t := by
    have hV : ∀ᵐ y ∂(VervaatBridge.law : Measure C(I, ℝ)),
        y 0 = 0 ∧ y 1 = 0 ∧ ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < y t :=
      ae_vervaat_loop_pos
    exact ae_of_ae_map (f := Prod.fst)
      (μ := (VervaatBridge.law : Measure C(I, ℝ)).prod
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))))
      (p := fun f : C(I, ℝ) => f 0 = 0 ∧ f 1 = 0 ∧
        ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t)
      measurable_fst.aemeasurable (by rw [measurePreserving_fst.map_eq]; exact hV)
  filter_upwards [h] with z hz
  refine ⟨?_, ?_, ?_⟩
  · simp [codedExcursion, hz.1]
  · simp [codedExcursion, hz.2.1]
  · intro t h0 h1
    simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_pos (by norm_num) (hz.2.2 t h0 h1)

theorem isOpenPosMeasure_unitInterval : (volume : Measure I).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  rw [unitInterval.volume_apply]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  obtain ⟨t, ht⟩ := hne
  have hc : (t : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t.property
  have hn := mem_closure_iff.mp hc V hV ht
  exact ((hV.inter isOpen_Ioo).measure_pos volume hn |>.trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'

theorem isOpenPosMeasure_coding_mass (g : C(I, ℝ)) :
    (Coding.mass g : Measure (Coding.Space g)).IsOpenPosMeasure := by
  have : (volume : Measure I).IsOpenPosMeasure := isOpenPosMeasure_unitInterval
  exact (Coding.continuous_projection g).isOpenPosMeasure_map (Coding.projection_surjective g)

/-- The coded tree of `2e` is almost surely binary. -/
theorem ae_coding_isBinary :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      RealTree.IsBinary (Coding.Space (codedExcursion z.1)) := by
  have h : ∀ᵐ z ∂((VervaatBridge.law : Measure C(I, ℝ)).prod
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))),
      RealTree.IsBinary (Coding.Space z.1) := by
    have hV : ∀ᵐ y ∂(VervaatBridge.law : Measure C(I, ℝ)),
        RealTree.IsBinary (Coding.Space y) := Coding.ae_isBinary_vervaatBridge
    exact ae_of_ae_map (f := Prod.fst)
      (μ := (VervaatBridge.law : Measure C(I, ℝ)).prod
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))))
      (p := fun f : C(I, ℝ) => RealTree.IsBinary (Coding.Space f))
      measurable_fst.aemeasurable (by rw [measurePreserving_fst.map_eq]; exact hV)
  filter_upwards [h] with z hz
  have h1 : RealTree.IsBinary (ScaledMetric (⟨2, by norm_num⟩ : Set.Ioi (0 : ℝ))
      (Coding.Space z.1)) :=
    isBinary_homeomorph (ScaledMetric.homeomorph (⟨2, by norm_num⟩ : Set.Ioi (0 : ℝ))) hz
  have h2 : RealTree.IsBinary (Coding.Space ((2 : ℝ) • z.1)) :=
    isBinary_homeomorph (Coding.scalingIsometry z.1 (2 : ℝ) (by norm_num)).toHomeomorph h1
  exact h2

/-- A nonnegative loop positive in the interior codes a tree whose root has degree one. -/
theorem degree_eq_one_root_of_loop (e : C(I, ℝ)) (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hpos : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < e t) :
    RealTree.degree (Coding.root e) = 1 := by
  have hnonneg : ∀ t : I, 0 ≤ e t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [h0]
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [h1]
    exact (hpos t (lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm)))
      (lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h)))).le
  have hroot : Coding.projection e 0 = Coding.projection e 1 :=
    Coding.projection_zero_eq_one e hnonneg h0 h1
  have hnot : ∀ t ∈ Ioo (0 : I) 1, Coding.projection e t ≠ Coding.root e := by
    intro t ht heq
    have hd := Coding.dist_root_projection e hnonneg h0 t
    rw [heq, dist_self] at hd
    exact (ne_of_gt (hpos t ht.1 ht.2)) hd.symm
  have hcover : Coding.projection e '' Ioo (0 : I) 1 = ({Coding.root e} : Set (Coding.Space e))ᶜ := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩; exact hnot t ht
    · intro hy
      obtain ⟨t, rfl⟩ := Coding.projection_surjective e y
      have ht0 : t ≠ 0 := by rintro rfl; exact hy rfl
      have ht1 : t ≠ 1 := by rintro rfl; rw [Coding.root, ← hroot] at hy; exact hy rfl
      exact ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
  apply degree_eq_one_of_isConnected_compl
  rw [← hcover]
  refine ⟨?_, isPreconnected_Ioo.image _ (Coding.continuous_projection e).continuousOn⟩
  exact ⟨Coding.projection e ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩, rfl⟩⟩

/-- The root of the coded tree of `2e` has almost surely degree one. -/
theorem ae_coding_degree_root :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      RealTree.degree (Coding.root (codedExcursion z.1)) = 1 := by
  filter_upwards [ae_brownianMarkCoordinates_loop] with z hz
  exact degree_eq_one_root_of_loop (codedExcursion z.1) hz.1 hz.2.1 hz.2.2

theorem measurePreserving_firstAndTail :
    MeasurePreserving (fun u : ℕ → I => (u 0, fun k => u (k + 1)))
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))
      ((volume : Measure I).prod (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))) := by
  let Q := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  let S : Set ℕ := {0}
  let T : Set ℕ := Set.Ioi 0
  have hd : Disjoint S T := by simp [S, T]
  have hi : iIndepFun (fun (n : ℕ) (u : ℕ → I) => u n) Q :=
    iIndepFun_infinitePi (X := fun _ t => t) (fun _ => measurable_id)
  have hind := (hi.indepFun_set S T hd (fun n => measurable_pi_apply n)).comp
    (measurable_pi_apply (⟨0, rfl⟩ : S))
    (Measurable.of_eval fun n => measurable_pi_apply (⟨n + 1, Nat.zero_lt_succ n⟩ : T))
  have hf : Measurable (fun u : ℕ → I => u 0) := measurable_pi_apply 0
  have hg : Measurable (fun (u : ℕ → I) n => u (n + 1)) :=
    Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  refine ⟨hf.prodMk hg, ?_⟩
  rw [hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

theorem measurePreserving_coding_projection_all (g : C(I, ℝ)) :
    MeasurePreserving (fun u : ℕ → I => fun k => Coding.projection g (u k))
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))
      (Measure.infinitePi (fun _ : ℕ => (Coding.mass g : Measure (Coding.Space g)))) := by
  refine ⟨Measurable.of_eval fun k => (Coding.measurable_projection g).comp (measurable_pi_apply k), ?_⟩
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => (volume : Measure I))
    (f := fun _ : ℕ => Coding.projection g) (fun _ => Coding.measurable_projection g)]
  simp only [Coding.coe_mass]

theorem codingArray_eq_sampledDistanceArray (z : C(I, ℝ) × (ℕ → I)) :
    codingArray z = rootedSampledDistanceArray (Coding.root (codedExcursion z.1))
      (Coding.projection (codedExcursion z.1) (z.2 0))
      (fun k => Coding.projection (codedExcursion z.1) (z.2 (k + 1))) := by
  funext i j
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [codingArray, markTime, rootedSampledDistanceArray, rootedSamplePoint, Coding.root,
      Coding.dist_projection]

/-- Coding-array recovery: almost surely, the original-array reconstruction of the coding array
is the rooted measured class of the coded CRT. -/
theorem ae_codingArray_recovery_GH :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      RootedReconstructionGood (codingArray z) ∧
        rootedSampledReconstruction (codingArray z) =
          Coding.rootedMeasuredGHSpace (codedExcursion z.1) := by
  -- The recovery event is measurable in `(e₀, u)`.
  have hmeasSet : MeasurableSet {z : C(I, ℝ) × (ℕ → I) |
      RootedReconstructionGood (codingArray z) ∧
        rootedSampledReconstruction (codingArray z) =
          Coding.rootedMeasuredGHSpace (codedExcursion z.1)} := by
    have h1 : Measurable (fun z : C(I, ℝ) × (ℕ → I) => codingArray z) := measurable_codingArray
    have h2 : MeasurableSet {z : C(I, ℝ) × (ℕ → I) | RootedReconstructionGood (codingArray z)} :=
      measurableSet_rootedReconstructionGood.preimage h1
    have h4 : Measurable (fun z : C(I, ℝ) × (ℕ → I) =>
        rootedSampledReconstruction (codingArray z)) :=
      measurable_rootedSampledReconstruction.comp h1
    have h3 : Measurable (fun z : C(I, ℝ) × (ℕ → I) =>
        Coding.rootedMeasuredGHSpace (codedExcursion z.1)) :=
      Coding.measurable_rootedMeasuredGHSpace.comp
        ((continuous_const_smul (2 : ℝ)).measurable.comp measurable_fst)
    exact h2.inter (measurableSet_eq_fun h4 h3)
  -- For fixed `e₀`, the recovery holds for a.e. `u`.
  have hfixed : ∀ e₀ : C(I, ℝ),
      ∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure I))),
        RootedReconstructionGood (codingArray (e₀, u)) ∧
          rootedSampledReconstruction (codingArray (e₀, u)) =
            Coding.rootedMeasuredGHSpace (codedExcursion e₀) := by
    intro e₀
    let g := codedExcursion e₀
    let μ := Coding.mass g
    let E : Set (Coding.Space g × (ℕ → Coding.Space g)) :=
      {q | RootedReconstructionGood (rootedSampledDistanceArray (Coding.root g) q.1 q.2) ∧
        rootedSampledReconstruction (rootedSampledDistanceArray (Coding.root g) q.1 q.2) =
          Coding.rootedMeasuredGHSpace g}
    have hcur : Measurable (fun (u₀ : Coding.Space g) (v : ℕ → Coding.Space g) =>
        rootedSampledDistanceArray (Coding.root g) u₀ v) := by
      apply measurable_pi_iff.mpr
      intro v
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
        simp only [rootedSampledDistanceArray, rootedSamplePoint] <;> fun_prop
    have hDmeas : Measurable (fun q : Coding.Space g × (ℕ → Coding.Space g) =>
        rootedSampledDistanceArray (Coding.root g) q.1 q.2) := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      simp only [rootedSampledDistanceArray]
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
        simp only [rootedSamplePoint] <;> fun_prop
    have hE : MeasurableSet E :=
      (measurableSet_rootedReconstructionGood.preimage hDmeas).inter
        (measurableSet_eq_fun (measurable_rootedSampledReconstruction.comp hDmeas) measurable_const)
    have hsection : ∀ u₀ : Coding.Space g,
        ∀ᵐ v ∂(Measure.infinitePi (fun _ : ℕ => (Coding.mass g : Measure (Coding.Space g)))),
          (u₀, v) ∈ E := by
      intro u₀
      have hreal : RealTree.IsRealTree (Coding.Space g) := Coding.isRealTree g
      have hopen : (Coding.mass g : Measure (Coding.Space g)).IsOpenPosMeasure :=
        isOpenPosMeasure_coding_mass g
      filter_upwards [ae_rootedSampledReconstruction_recovery (Coding.mass g) (Coding.root g) u₀ hreal]
        with v hv
      exact hv
    have hprod : ∀ᵐ q ∂((Coding.mass g : Measure (Coding.Space g)).prod
        (Measure.infinitePi (fun _ : ℕ => (Coding.mass g : Measure (Coding.Space g))))), q ∈ E :=
      (Measure.ae_prod_iff_ae_ae (p := fun q => q ∈ E) hE).mpr
        (Filter.Eventually.of_forall hsection)
    have hproj : MeasurePreserving (Coding.projection g) (volume : Measure I)
        (Coding.mass g : Measure (Coding.Space g)) :=
      ⟨Coding.measurable_projection g, by rw [Coding.coe_mass]⟩
    have hprodmap : MeasurePreserving
        (Prod.map (Coding.projection g)
          (fun w : ℕ → I => fun k => Coding.projection g (w k)))
        ((volume : Measure I).prod (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))))
        ((Coding.mass g : Measure (Coding.Space g)).prod
          (Measure.infinitePi (fun _ : ℕ => (Coding.mass g : Measure (Coding.Space g))))) :=
      hproj.prod (measurePreserving_coding_projection_all g)
    have hψ : MeasurePreserving
        (fun u : ℕ → I => (Coding.projection g (u 0), fun k => Coding.projection g (u (k + 1))))
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))
        ((Coding.mass g : Measure (Coding.Space g)).prod
          (Measure.infinitePi (fun _ : ℕ => (Coding.mass g : Measure (Coding.Space g))))) :=
      hprodmap.comp measurePreserving_firstAndTail
    have hpush := hψ.quasiMeasurePreserving.ae hprod
    filter_upwards [hpush] with u hu
    have hu' : RootedReconstructionGood (rootedSampledDistanceArray (Coding.root (codedExcursion e₀))
        (Coding.projection (codedExcursion e₀) (u 0))
        (fun k => Coding.projection (codedExcursion e₀) (u (k + 1)))) ∧
        rootedSampledReconstruction (rootedSampledDistanceArray (Coding.root (codedExcursion e₀))
        (Coding.projection (codedExcursion e₀) (u 0))
        (fun k => Coding.projection (codedExcursion e₀) (u (k + 1)))) =
          Coding.rootedMeasuredGHSpace (codedExcursion e₀) := hu
    rw [← codingArray_eq_sampledDistanceArray (e₀, u)] at hu'
    exact hu' 
  -- Fubini over the Vervaat law.
  have hprodae : ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      RootedReconstructionGood (codingArray z) ∧
        rootedSampledReconstruction (codingArray z) =
          Coding.rootedMeasuredGHSpace (codedExcursion z.1) := by
    change ∀ᵐ z ∂((VervaatBridge.law : Measure C(I, ℝ)).prod
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))),
        RootedReconstructionGood (codingArray z) ∧
          rootedSampledReconstruction (codingArray z) =
            Coding.rootedMeasuredGHSpace (codedExcursion z.1)
    rw [Measure.ae_prod_iff_ae_ae hmeasSet]
    exact Filter.Eventually.of_forall hfixed
  exact hprodae

/-- The identity isometry between `ULift X` and `X`. -/
noncomputable def uliftIsometryEquiv (X : Type*) [MetricSpace X] : ULift.{0} X ≃ᵢ X where
  toFun := ULift.down
  invFun := ULift.up
  left_inv := fun a => by cases a; rfl
  right_inv := fun a => rfl
  isometry_toFun := fun a b => by
    rw [edist_dist, edist_dist]
    congr 1

/-- On the reconstruction-good event, the coding array yields a rooted isometry onto the coded
CRT. -/
theorem codingArray_recovery_isometry {z : C(I, ℝ) × (ℕ → I)}
    (hgood : RootedReconstructionGood (codingArray z))
    (hclass : rootedSampledReconstruction (codingArray z) =
      Coding.rootedMeasuredGHSpace (codedExcursion z.1)) :
    ∃ (hD : IsRootedFourPointArray (codingArray z))
      (E : ULift.{0} (RootedArcCompletion (⟨codingArray z, hD⟩ : RootedFourPointArray)) ≃ᵢ
        Coding.Space (codedExcursion z.1)),
      E (ULift.up (rootedArcRoot (⟨codingArray z, hD⟩ : RootedFourPointArray))) =
        Coding.root (codedExcursion z.1) := by
  obtain ⟨hD, -⟩ := hgood.1
  obtain ⟨_, ν, hνlim⟩ := hgood.2.2
  rw [rootedSampledReconstruction_of_good hgood hD ν hνlim] at hclass
  obtain ⟨E, -, hroot⟩ :=
    (RootedMeasuredGHSpace.toRootedMeasuredGHSpace_eq_iff _ _).mp hclass
  exact ⟨hD, E, hroot⟩

/-- Almost surely, the coding array satisfies the binarity criterion. -/
theorem ae_coding_Qbin :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))), Qbin (codingArray z) := by
  filter_upwards [ae_codingArray_recovery_GH, ae_coding_isBinary] with z hz hbin
  obtain ⟨hD, E, -⟩ := codingArray_recovery_isometry hz.1 hz.2
  let e' : RootedArcCompletion (⟨codingArray z, hD⟩ : RootedFourPointArray) ≃ᵢ
      Coding.Space (codedExcursion z.1) := (uliftIsometryEquiv _).symm.trans E
  rw [Qbin_iff hD]
  exact isBinary_isometryEquiv e'.symm hbin

/-- Almost surely, the coding array satisfies the root degree-one criterion. -/
theorem ae_coding_Qroot :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))), Qroot (codingArray z) := by
  filter_upwards [ae_codingArray_recovery_GH, ae_coding_degree_root] with z hz hdeg
  obtain ⟨hD, E, hroot⟩ := codingArray_recovery_isometry hz.1 hz.2
  let e' : RootedArcCompletion (⟨codingArray z, hD⟩ : RootedFourPointArray) ≃ᵢ
      Coding.Space (codedExcursion z.1) := (uliftIsometryEquiv _).symm.trans E
  rw [Qroot_iff hD]
  rw [← degree_isometryEquiv e' (rootedArcRoot (⟨codingArray z, hD⟩ : RootedFourPointArray))]
  have hx : e' (rootedArcRoot (⟨codingArray z, hD⟩ : RootedFourPointArray)) =
      Coding.root (codedExcursion z.1) := by
    rw [IsometryEquiv.trans_apply]
    exact hroot
  rw [hx]
  exact hdeg


/-- The coding marks of a Vervaat pair: the CRT root at `none` and the mass samples at `some k`. -/
noncomputable def codingMark (z : C(I, ℝ) × (ℕ → I)) (i : RootedSampleLabel) :
    Coding.Space (codedExcursion z.1) :=
  codedMarks z.1 z.2 (rootedIndex i)

theorem codingMark_none (z : C(I, ℝ) × (ℕ → I)) :
    codingMark z none = Coding.root (codedExcursion z.1) := by
  simp [codingMark, rootedIndex, codedMarks_zero]

theorem codingMark_some (z : C(I, ℝ) × (ℕ → I)) (k : ℕ) :
    codingMark z (some k) = Coding.projection (codedExcursion z.1) (z.2 k) := by
  simp [codingMark, rootedIndex, codedMarks_succ]

theorem codingArray_eq_dist_codingMark (z : C(I, ℝ) × (ℕ → I)) (i j : RootedSampleLabel) :
    codingArray z i j = dist (codingMark z i) (codingMark z j) := by
  rw [← reindexArray_rawCodingArray z]
  rfl

theorem isRootedFourPointArray_codingArray (z : C(I, ℝ) × (ℕ → I)) :
    IsRootedFourPointArray (codingArray z) := by
  rw [codingArray_eq_sampledDistanceArray z]
  exact isRootedFourPointArray_rootedSampledDistanceArray
    (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree
      (Coding.isRealTree (codedExcursion z.1))) _ _ _

/-- Almost surely, iid uniform coding times are dense in the unit interval. -/
theorem ae_denseRange_uniform :
    ∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure I))), DenseRange u := by
  let Q := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  let B := TopologicalSpace.countableBasis I
  have hB : Countable B := (TopologicalSpace.countable_countableBasis I).to_subtype
  have hbasis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis I
  have : (volume : Measure I).IsOpenPosMeasure := isOpenPosMeasure_unitInterval
  have hmeasB : ∀ O : B, MeasurableSet (O : Set I) := fun O =>
    (hbasis.isOpen O.2).measurableSet
  have hhit : ∀ O : B, (O : Set I).Nonempty → ∀ᵐ u ∂Q, ∃ n, u n ∈ (O : Set I) := by
    intro O hO
    let s (i : ℕ) : Set (ℕ → I) := (fun u : ℕ → I => u i) ⁻¹' (O : Set I)
    have hs (i : ℕ) : MeasurableSet (s i) := (measurable_pi_apply i) (hmeasB O)
    have hind : iIndepSet s Q := by
      rw [iIndepSet_iff_meas_biInter hs]
      intro S
      have hf := (iIndepFun_infinitePi
        (P := fun _ : ℕ => (volume : Measure I))
        (X := fun _ (t : I) => t) (by fun_prop))
      exact hf.measure_inter_preimage_eq_mul S (fun _ _ => hmeasB O)
    have hmeasure (i : ℕ) : Q (s i) = (volume : Measure I) (O : Set I) := by
      change Q ((fun u : ℕ → I => u i) ⁻¹' (O : Set I)) = _
      rw [← Measure.map_apply (measurable_pi_apply i) (hmeasB O)]
      rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ => (volume : Measure I)) i]
    obtain ⟨x₀, hx₀⟩ := hO
    have hpos : 0 < (volume : Measure I) (O : Set I) :=
      IsOpen.measure_pos (volume : Measure I) (hbasis.isOpen O.2) ⟨x₀, hx₀⟩
    have hsum : (∑' i, Q (s i)) = ∞ := by
      simp_rw [hmeasure]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
    have hone : Q (limsup s atTop) = 1 := measure_limsup_eq_one hs hind hsum
    filter_upwards [(mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).2 hone]
      with u hu
    exact (mem_limsup_iff_frequently_mem.mp hu).exists
  have hall : ∀ᵐ u ∂Q, ∀ O : B, (O : Set I).Nonempty → ∃ n, u n ∈ (O : Set I) := by
    rw [ae_all_iff]
    intro O
    by_cases hO : (O : Set I).Nonempty
    · filter_upwards [hhit O hO] with u hu _
      exact hu
    · exact ae_of_all _ fun u h => absurd h hO
  filter_upwards [hall] with u hu
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨O, hO, hyO, hOV⟩ := hbasis.exists_subset_of_mem_open (Metric.mem_ball_self hε)
    Metric.isOpen_ball
  obtain ⟨n, hn⟩ := hu ⟨O, hO⟩ ⟨y, hyO⟩
  exact ⟨n, by simpa [Metric.mem_ball, dist_comm] using hOV hn⟩

theorem map_brownianMarkCoordinatesLaw_eval (k : ℕ) :
    (brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))).map (fun z => (z.1, z.2 k)) =
      (VervaatBridge.law : Measure C(I, ℝ)).prod (volume : Measure I) := by
  change ((VervaatBridge.law : Measure C(I, ℝ)).prod
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))).map
      (fun z => (z.1, z.2 k)) = _
  rw [show (fun z : C(I, ℝ) × (ℕ → I) => (z.1, z.2 k)) =
      Prod.map id (fun u : ℕ → I => u k) from rfl,
    ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k), Measure.map_id,
    Measure.infinitePi_map_eval]

theorem ae_coding_marks_degree_one :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      ∀ k : ℕ, RealTree.degree (codingMark z (some k)) = 1 := by
  rw [ae_all_iff]
  intro k
  have h1 := ae_degree_one_and_singleton_fibre_smul_vervaatBridge 2 (by norm_num)
  have h2 : ∀ᵐ q ∂((VervaatBridge.law : Measure C(I, ℝ)).prod (volume : Measure I)),
      RealTree.degree (Coding.projection (codedExcursion q.1) q.2) = 1 := by
    filter_upwards [h1] with q hq
    exact hq.1
  have h3 := ae_of_ae_map (f := fun z : C(I, ℝ) × (ℕ → I) => (z.1, z.2 k))
    (μ := (brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))))
    (p := fun q : C(I, ℝ) × I =>
      RealTree.degree (Coding.projection (codedExcursion q.1) q.2) = 1)
    (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)).aemeasurable
    (by rwa [map_brownianMarkCoordinatesLaw_eval])
  filter_upwards [h3] with z hz
  rwa [codingMark_some]

theorem ae_coding_mark_dense :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      DenseRange (codingMark z) := by
  have hu : ∀ᵐ z ∂((VervaatBridge.law : Measure C(I, ℝ)).prod
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))), DenseRange z.2 := by
    exact ae_of_ae_map (f := Prod.snd)
      (μ := (VervaatBridge.law : Measure C(I, ℝ)).prod
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))))
      (p := fun u : ℕ → I => DenseRange u) measurable_snd.aemeasurable
      (by rw [measurePreserving_snd.map_eq]; exact ae_denseRange_uniform)
  filter_upwards [hu] with z hz
  have hproj : DenseRange (Coding.projection (codedExcursion z.1)) :=
    (Coding.projection_surjective (codedExcursion z.1)).denseRange
  have hd : DenseRange (fun i : ℕ => Coding.projection (codedExcursion z.1) (z.2 i)) :=
    hproj.comp hz (Coding.continuous_projection (codedExcursion z.1))
  intro y
  have hsub : Set.range (fun i : ℕ => Coding.projection (codedExcursion z.1) (z.2 i)) ⊆
      Set.range (codingMark z) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, (codingMark_some z i).symm⟩
  exact closure_mono hsub (hd y)

theorem ae_coding_marks_ne_root :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      ∀ k : ℕ, codingMark z (some k) ≠ Coding.root (codedExcursion z.1) := by
  rw [ae_all_iff]
  intro k
  have hIoo : ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      z.2 k ∈ Ioo (0 : I) 1 := by
    have hvol : ∀ᵐ t ∂(volume : Measure I), t ∈ Ioo (0 : I) 1 := by
      rw [ae_iff]
      have hcompl : {t : I | ¬ t ∈ Ioo (0 : I) 1} = {0, 1} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro h
          by_cases h0 : t = 0
          · exact Or.inl h0
          · right
            by_contra h1
            exact h ⟨lt_of_le_of_ne t.2.1 (fun hh : (0 : I) = t =>
                h0 (Subtype.ext (congrArg Subtype.val hh).symm)),
              lt_of_le_of_ne t.2.2 (fun hh : t = 1 => h1 hh)⟩
        · rintro (rfl | rfl) ⟨h1, h2⟩
          · exact absurd h1 (by norm_num)
          · exact absurd h2 (by norm_num)
      rw [hcompl, Set.insert_eq, measure_union (by simp) (measurableSet_singleton 1)]
      simp
    have hmeas : Measurable (fun z : C(I, ℝ) × (ℕ → I) => z.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have hmap : (brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))).map (fun z => z.2 k) =
        (volume : Measure I) := by
      have hmap' : ((VervaatBridge.law : Measure C(I, ℝ)).prod
          (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))).map Prod.snd =
          (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))) :=
        measurePreserving_snd.map_eq
      change ((VervaatBridge.law : Measure C(I, ℝ)).prod
          (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))).map
            (fun z : C(I, ℝ) × (ℕ → I) => z.2 k) = _
      rw [show (fun z : C(I, ℝ) × (ℕ → I) => z.2 k) = (fun u : ℕ → I => u k) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_snd, hmap',
        Measure.infinitePi_map_eval]
    exact ae_of_ae_map hmeas.aemeasurable (by rwa [hmap])
  filter_upwards [hIoo, ae_brownianMarkCoordinates_loop] with z hzk hloop
  intro heq
  have hnonneg : ∀ t : I, 0 ≤ codedExcursion z.1 t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [hloop.1]
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [hloop.2.1]
    exact (hloop.2.2 t (lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm)))
      (lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h)))).le
  have hd := Coding.dist_root_projection (codedExcursion z.1) hnonneg hloop.1 (z.2 k)
  rw [← codingMark_some z k] at hd
  rw [heq, dist_self] at hd
  exact (ne_of_gt (hloop.2.2 (z.2 k) hzk.1 hzk.2)) hd.symm

/-- The array predicate that label `j` differs from the root. -/
def QneRoot (j : ℕ) (D : RootedDistanceArray) : Prop := 0 < arcDistLabel D j (none, 0)

theorem measurableSet_QneRoot (j : ℕ) : MeasurableSet {D : RootedDistanceArray | QneRoot j D} :=
  measurableSet_lt measurable_const (measurable_arcDistLabel j (none, 0))

theorem QneRoot_iff {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) (j : ℕ) :
    QneRoot j D ↔ rootedLabelPoint ⟨D, hD⟩ (some j) ≠ rootedArcRoot ⟨D, hD⟩ := by
  have hq := qArc_none_zero hD
  have hd : arcDistLabel D j (none, 0) =
      dist (rootedLabelPoint ⟨D, hD⟩ (some j)) (rootedArcRoot ⟨D, hD⟩) := by
    rw [arcDistLabel_symm hD j (none, 0), hq]
  rw [QneRoot, hd, dist_comm]
  exact dist_pos.trans ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

theorem ae_coding_Qleaf (j : ℕ) :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))), Qleaf j (codingArray z) := by
  filter_upwards [ae_coding_mark_dense, ae_coding_marks_degree_one] with z hdense hdeg
  have hD : IsRootedFourPointArray (codingArray z) := isRootedFourPointArray_codingArray z
  obtain ⟨e, he⟩ := RootedSampledReconstruction.exists_isometry_arcCompletion
    (Coding.isRealTree (codedExcursion z.1)) (⟨codingArray z, hD⟩ : RootedFourPointArray)
    (codingMark z) (fun i j => codingArray_eq_dist_codingMark z i j) hdense
  rw [Qleaf_iff hD]
  rw [← isLeaf_isometryEquiv e
    (rootedLabelPoint (⟨codingArray z, hD⟩ : RootedFourPointArray) (some j))]
  rw [he (some j)]
  have hnontriv : Nontrivial (Coding.Space (codedExcursion z.1)) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 := RealTree.degree_eq_zero_of_subsingleton
      (Coding.projection (codedExcursion z.1) (z.2 j))
    have hdg := hdeg j
    rw [codingMark_some] at hdg
    rw [hdg] at h0
    norm_num at h0
  exact (isLeaf_iff_degree_eq_one (Coding.isRealTree (codedExcursion z.1))
    (Coding.projection (codedExcursion z.1) (z.2 j))).mpr (by
      rw [← codingMark_some]; exact hdeg j)

theorem ae_coding_QneRoot (j : ℕ) :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      QneRoot j (codingArray z) := by
  filter_upwards [ae_coding_mark_dense, ae_coding_marks_ne_root] with z hdense hne
  have hD : IsRootedFourPointArray (codingArray z) := isRootedFourPointArray_codingArray z
  obtain ⟨e, he⟩ := RootedSampledReconstruction.exists_isometry_arcCompletion
    (Coding.isRealTree (codedExcursion z.1)) (⟨codingArray z, hD⟩ : RootedFourPointArray)
    (codingMark z) (fun i j => codingArray_eq_dist_codingMark z i j) hdense
  rw [QneRoot_iff hD]
  intro hEq
  have h1 : codingMark z (some j) = codingMark z none := by
    rw [← he (some j), ← he none]
    congr 1
  exact hne j (by rw [h1, codingMark_none])


end CodingSide


end Deterministic

end CutTreeGeometry

open CutTreeGeometry

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- (1) Almost surely, the carrier of the routed cut-tree is a compact real tree. -/
theorem ae_cutTree_compact_realTree (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      CompactSpace (CutTreeCarrier (e ω) (v ω) (points ω)) ∧
        RealTree.IsRealTree (CutTreeCarrier (e ω) (v ω) (points ω)) := by
  filter_upwards [ae_brownianCutTree_geometry hP] with ω hω
  obtain ⟨hD, ⟨hcomp, _⟩, hreal⟩ := hω
  obtain ⟨hD', hC⟩ := hcomp
  let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
  have hcut : cutArray (e ω) (v ω) (points ω) = (⟨D, hD⟩ : RootedFourPointArray) :=
    cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD
  have hEq : (⟨D, hD'⟩ : RootedFourPointArray) = ⟨D, hD⟩ :=
    congrArg (fun h => (⟨D, h⟩ : RootedFourPointArray)) (Subsingleton.elim hD' hD)
  have hC' : CompactSpace (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)) := by
    rwa [hEq] at hC
  change CompactSpace (RootedArcCompletion (cutArray (e ω) (v ω) (points ω))) ∧
    RealTree.IsRealTree (RootedArcCompletion (cutArray (e ω) (v ω) (points ω)))
  rw [hcut]
  exact ⟨hC', hreal⟩


/-- (2) Almost surely, the carrier of the routed cut-tree is binary. -/
theorem ae_cutTree_isBinary (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), RealTree.IsBinary (CutTreeCarrier (e ω) (v ω) (points ω)) := by
  filter_upwards [ae_of_ae_coding measurableSet_Qbin hP ae_coding_Qbin,
    ae_brownianCutTree_reconstructionGood hP] with ω hQ hgood
  obtain ⟨hD, -⟩ := hgood.1
  let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
  have hcut : cutArray (e ω) (v ω) (points ω) = (⟨D, hD⟩ : RootedFourPointArray) :=
    cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD
  change RealTree.IsBinary (RootedArcCompletion (cutArray (e ω) (v ω) (points ω)))
  rw [hcut]
  exact (Qbin_iff hD).mp hQ

/-- (3) Almost surely, the root of the routed cut-tree has degree one. -/
theorem ae_cutTree_degree_root (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), RealTree.degree (cutTreeRoot (e ω) (v ω) (points ω)) = 1 := by
  filter_upwards [ae_of_ae_coding measurableSet_Qroot hP ae_coding_Qroot,
    ae_brownianCutTree_reconstructionGood hP] with ω hQ hgood
  obtain ⟨hD, -⟩ := hgood.1
  let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
  have hcut : cutArray (e ω) (v ω) (points ω) = (⟨D, hD⟩ : RootedFourPointArray) :=
    cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD
  change RealTree.degree (rootedArcRoot (cutArray (e ω) (v ω) (points ω))) = 1
  rw [hcut]
  exact (Qroot_iff hD).mp hQ

/-- (6) Almost surely, the labels of the routed cut-tree are dense. -/
theorem ae_cutTree_labels_dense (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), DenseRange (cutLabel (e ω) (v ω) (points ω)) := by
  filter_upwards [ae_brownianCutTree_reconstructionGood hP] with ω hω
  obtain ⟨hD, hdr⟩ := hω.2.1
  let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
  have hcut : cutArray (e ω) (v ω) (points ω) = (⟨D, hD⟩ : RootedFourPointArray) :=
    cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD
  change DenseRange (fun i => rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some i))
  rw [hcut]
  intro y
  have hsub : Set.range (fun n : ℕ => rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some (n + 1))) ⊆
      Set.range (fun i : ℕ => rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some i)) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  exact closure_mono hsub (hdr y)

/-- (7) Almost surely, every branchpoint of the routed cut-tree is the meet of two distinct
positive labels. -/
theorem ae_cutTree_branchpoints_eq_meet (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ b : CutTreeCarrier (e ω) (v ω) (points ω),
      IsBranchpoint b → ∃ i j : ℕ, i ≠ j ∧
        b = meet (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))
          (cutLabel (e ω) (v ω) (points ω) (j + 1)) := by
  filter_upwards [ae_brownianCutTree_reconstructionGood hP] with ω hω
  obtain ⟨hD, hdr⟩ := hω.2.1
  let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
  have hcut : cutArray (e ω) (v ω) (points ω) = (⟨D, hD⟩ : RootedFourPointArray) :=
    cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD
  change ∀ b : RootedArcCompletion (cutArray (e ω) (v ω) (points ω)),
      IsBranchpoint b → ∃ i j : ℕ, i ≠ j ∧
        b = meet (rootedArcRoot (cutArray (e ω) (v ω) (points ω)))
          (rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some (i + 1)))
          (rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some (j + 1)))
  rw [hcut]
  intro b hb
  have ht := isRealTree_rootedArcCompletion (A := (⟨D, hD⟩ : RootedFourPointArray))
  obtain ⟨i, j, hij, hmeet⟩ := exists_meet_eq_of_isBranchpoint ht
    (rootedArcRoot (⟨D, hD⟩ : RootedFourPointArray)) hdr hb
  exact ⟨i, j, hij, hmeet.symm⟩

/-- (8) Deterministically, the branchpoints of the carrier of the routed cut-tree are countable. -/
theorem cutTree_branchpoints_countable (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    {x : CutTreeCarrier e v points | IsBranchpoint x}.Countable := by
  let A := cutArray e v points
  have ht := isRealTree_rootedArcCompletion (A := A)
  exact countable_branchpoints
    (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht)
    (fun a b => (ht a b).1)

/-- (8) Almost surely, the branchpoints of the carrier of the routed cut-tree are countable. -/
theorem ae_cutTree_branchpoints_countable
    {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} :
    ∀ᵐ ω ∂(P : Measure Ω),
      {x : CutTreeCarrier (e ω) (v ω) (points ω) | IsBranchpoint x}.Countable :=
  ae_of_all _ fun ω => cutTree_branchpoints_countable (e ω) (v ω) (points ω)

/-- (5) Almost surely, `L₀` is a leaf different from the root, and every positive label is a
leaf different from the root. -/
theorem ae_cutTree_labels_leaves (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) 0) ∧
        cutLabel (e ω) (v ω) (points ω) 0 ≠ cutTreeRoot (e ω) (v ω) (points ω) ∧
        ∀ i : ℕ, RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) (i + 1)) ∧
          cutLabel (e ω) (v ω) (points ω) (i + 1) ≠
            cutTreeRoot (e ω) (v ω) (points ω) := by
  have hleaves : ∀ᵐ ω ∂(P : Measure Ω), ∀ j : ℕ,
      Qleaf j (brownianCutDistanceArray (e ω) (v ω) (points ω)) := by
    rw [ae_all_iff]
    intro j
    exact ae_of_ae_coding (measurableSet_Qleaf j) hP (ae_coding_Qleaf j)
  have hneroot : ∀ᵐ ω ∂(P : Measure Ω), ∀ j : ℕ,
      QneRoot j (brownianCutDistanceArray (e ω) (v ω) (points ω)) := by
    rw [ae_all_iff]
    intro j
    exact ae_of_ae_coding (measurableSet_QneRoot j) hP (ae_coding_QneRoot j)
  filter_upwards [hleaves, hneroot, ae_brownianCutTree_reconstructionGood hP]
    with ω hleaf hne hgood
  obtain ⟨hD, -⟩ := hgood.1
  let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
  have hcut : cutArray (e ω) (v ω) (points ω) = (⟨D, hD⟩ : RootedFourPointArray) :=
    cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD
  change RealTree.IsLeaf (rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some 0)) ∧
    rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some 0) ≠
      rootedArcRoot (cutArray (e ω) (v ω) (points ω)) ∧
    ∀ i : ℕ, RealTree.IsLeaf (rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some (i + 1))) ∧
      rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some (i + 1)) ≠
        rootedArcRoot (cutArray (e ω) (v ω) (points ω))
  rw [hcut]
  refine ⟨(Qleaf_iff hD 0).mp (hleaf 0), (QneRoot_iff hD 0).mp (hne 0), fun i => ?_⟩
  exact ⟨(Qleaf_iff hD (i + 1)).mp (hleaf (i + 1)), (QneRoot_iff hD (i + 1)).mp (hne (i + 1))⟩

/-- Bundled cut-tree geometry: under a Brownian cut-rain source, almost surely the routed
cut-tree is a compact binary real tree whose root has degree one, whose labels are leaves
distinct from the root and dense, and every branchpoint of which is the meet of two distinct
positive labels; its branchpoints are countable. -/
theorem ae_cutTree_geometry (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (CompactSpace (CutTreeCarrier (e ω) (v ω) (points ω)) ∧
        RealTree.IsRealTree (CutTreeCarrier (e ω) (v ω) (points ω))) ∧
      RealTree.IsBinary (CutTreeCarrier (e ω) (v ω) (points ω)) ∧
      RealTree.degree (cutTreeRoot (e ω) (v ω) (points ω)) = 1 ∧
      (RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) 0) ∧
        cutLabel (e ω) (v ω) (points ω) 0 ≠ cutTreeRoot (e ω) (v ω) (points ω) ∧
        ∀ i : ℕ, RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) (i + 1)) ∧
          cutLabel (e ω) (v ω) (points ω) (i + 1) ≠
            cutTreeRoot (e ω) (v ω) (points ω)) ∧
      DenseRange (cutLabel (e ω) (v ω) (points ω)) ∧
      (∀ b : CutTreeCarrier (e ω) (v ω) (points ω), IsBranchpoint b → ∃ i j : ℕ, i ≠ j ∧
        b = meet (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))
          (cutLabel (e ω) (v ω) (points ω) (j + 1))) ∧
      {x : CutTreeCarrier (e ω) (v ω) (points ω) | IsBranchpoint x}.Countable := by
  filter_upwards [ae_cutTree_compact_realTree hP, ae_cutTree_isBinary hP,
    ae_cutTree_degree_root hP, ae_cutTree_labels_leaves hP, ae_cutTree_labels_dense hP,
    ae_cutTree_branchpoints_eq_meet hP, ae_cutTree_branchpoints_countable (P := P) (e := e) (v := v) (points := points)]
    with ω h1 h2 h3 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h5, h6, h7, h8⟩

/-- Amendment export: for distinct positive labels, their meet is a branchpoint strictly below
both and the second label lies in the descendants minus the side of the first. -/
theorem ae_cutTree_meet_positive_labels (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      cutLabel (e ω) (v ω) (points ω) (i + 1) ≠ cutLabel (e ω) (v ω) (points ω) (j + 1) →
      IsBranchpoint (meet (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))
          (cutLabel (e ω) (v ω) (points ω) (j + 1))) ∧
        IsStrictAncestor (cutTreeRoot (e ω) (v ω) (points ω))
          (meet (cutTreeRoot (e ω) (v ω) (points ω))
            (cutLabel (e ω) (v ω) (points ω) (i + 1))
            (cutLabel (e ω) (v ω) (points ω) (j + 1)))
          (cutLabel (e ω) (v ω) (points ω) (i + 1)) ∧
        IsStrictAncestor (cutTreeRoot (e ω) (v ω) (points ω))
          (meet (cutTreeRoot (e ω) (v ω) (points ω))
            (cutLabel (e ω) (v ω) (points ω) (i + 1))
            (cutLabel (e ω) (v ω) (points ω) (j + 1)))
          (cutLabel (e ω) (v ω) (points ω) (j + 1)) ∧
        cutLabel (e ω) (v ω) (points ω) (j + 1) ∈
          descendants (cutTreeRoot (e ω) (v ω) (points ω))
            (meet (cutTreeRoot (e ω) (v ω) (points ω))
              (cutLabel (e ω) (v ω) (points ω) (i + 1))
              (cutLabel (e ω) (v ω) (points ω) (j + 1))) \
            side (meet (cutTreeRoot (e ω) (v ω) (points ω))
              (cutLabel (e ω) (v ω) (points ω) (i + 1))
              (cutLabel (e ω) (v ω) (points ω) (j + 1)))
              (cutLabel (e ω) (v ω) (points ω) (i + 1)) := by
  filter_upwards [ae_cutTree_geometry hP] with ω h
  obtain ⟨⟨-, ht⟩, -, hdeg, hleaves, -, -, -⟩ := h
  intro i j hij hne
  have hnt : Nontrivial (CutTreeCarrier (e ω) (v ω) (points ω)) :=
    ⟨⟨cutTreeRoot (e ω) (v ω) (points ω), cutLabel (e ω) (v ω) (points ω) 0,
      Ne.symm hleaves.2.1⟩⟩
  have hr : RealTree.IsLeaf (cutTreeRoot (e ω) (v ω) (points ω)) :=
    (isLeaf_iff_degree_eq_one ht (cutTreeRoot (e ω) (v ω) (points ω))).mpr hdeg
  have hx : RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) (i + 1)) := (hleaves.2.2 i).1
  have hy : RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) (j + 1)) := (hleaves.2.2 j).1
  have hxr : cutLabel (e ω) (v ω) (points ω) (i + 1) ≠
      cutTreeRoot (e ω) (v ω) (points ω) := (hleaves.2.2 i).2
  have hyr : cutLabel (e ω) (v ω) (points ω) (j + 1) ≠
      cutTreeRoot (e ω) (v ω) (points ω) := (hleaves.2.2 j).2
  have hxy : ¬ IsAncestor (cutTreeRoot (e ω) (v ω) (points ω))
      (cutLabel (e ω) (v ω) (points ω) (i + 1))
      (cutLabel (e ω) (v ω) (points ω) (j + 1)) := by
    intro hmem
    rcases hx _ _ hmem with h' | h'
    · exact hxr h'
    · exact hne h'
  have hyx : ¬ IsAncestor (cutTreeRoot (e ω) (v ω) (points ω))
      (cutLabel (e ω) (v ω) (points ω) (j + 1))
      (cutLabel (e ω) (v ω) (points ω) (i + 1)) := by
    intro hmem
    rcases hy _ _ hmem with h' | h'
    · exact hyr h'
    · exact hne h'.symm
  have hstrict := meet_strictAncestors_of_not_isAncestor ht hxy hyx
  refine ⟨?_, hstrict.1, hstrict.2.1, hstrict.2.2.1⟩
  exact meet_branch_of_not_isAncestor_of_isLeaf ht hr hxr hyr hxy hyx

end MainTheorems

end AdditiveCoalescentCoupling
