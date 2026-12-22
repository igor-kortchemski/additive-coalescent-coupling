module

public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.CarrierBridge
public import BGW.ContinuumTrees.BrownianCRTGeometry
public import BGW.ContinuumTrees.BrownianPathRegularityMinima
public import BGW.Fragmentation.BrownianMarkedCuts
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The cut-tree mass is atomless, has full support, and is carried by the leaves

Under a Brownian cut-rain source, the mass measure `ν` of the routed cut-tree is almost surely
atomless, has full support, and is carried by the leaves (item (4) of the cut-tree geometry).
The argument transfers three measurable criteria on the rooted distance array from the Brownian
coding law through the coding isometry, then converts them into properties of the empirical
limit measure by the portmanteau theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

open CutTreeGeometry

namespace CutTreeMass

/-! ## Prefix empirical masses and their measurability -/

/-- The number of positive labels `1, …, n+1` satisfying a predicate. -/
noncomputable def prefixCount (n : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin (n + 1) => P (i.1 + 1))).card

/-- The sum of the indicators of a predicate on the positive labels `1, …, n+1`, in `ℝ≥0∞`. -/
noncomputable def prefixSum (n : ℕ) (P : ℕ → Prop) : ℝ≥0∞ := by
  classical
  exact ∑ i : Fin (n + 1), if P (i.1 + 1) then (1 : ℝ≥0∞) else 0

/-- The fraction of positive labels `1, …, n+1` satisfying a predicate. -/
noncomputable def prefixMass (n : ℕ) (P : ℕ → Prop) : ℝ≥0∞ :=
  (prefixCount n P : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)

/-- Empirical mass of the open ball around a rational arc point. -/
noncomputable def prefixOpenBallMass (D : RootedDistanceArray) (n : ℕ)
    (p : RootedSampleLabel × ℚ) (r : ℚ) : ℝ≥0∞ :=
  prefixMass n (fun k => arcDistLabel D k p < (r : ℝ))

/-- Empirical mass of the closed ball around a rational arc point. -/
noncomputable def prefixClosedBallMass (D : RootedDistanceArray) (n : ℕ)
    (p : RootedSampleLabel × ℚ) (r : ℚ) : ℝ≥0∞ :=
  prefixMass n (fun k => arcDistLabel D k p ≤ (r : ℝ))

/-- Empirical mass of the open thickening of the segment between two labels. -/
noncomputable def prefixThickSegMass (D : RootedDistanceArray) (n j k : ℕ) (δ : ℚ) : ℝ≥0∞ :=
  prefixMass n (fun i =>
    D (some j) (some i) + D (some i) (some k) < D (some j) (some k) + (δ : ℝ))

lemma prefixMass_eq_sum (n : ℕ) (P : ℕ → Prop) :
    prefixMass n P = prefixSum n P * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  unfold prefixMass prefixCount prefixSum
  rw [Finset.sum_boole, ENNReal.div_eq_inv_mul, mul_comm]

lemma prefixMass_apply (A : RootedFourPointArray) (n : ℕ)
    (B : Set (RootedArcCompletion A)) (hB : MeasurableSet B) :
    (rootedEmpiricalPrefix A n : Measure (RootedArcCompletion A)) B =
      prefixMass n (fun k => rootedLabelPoint A (some k) ∈ B) := by
  classical
  rw [rootedEmpiricalPrefix_toMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    prefixMass_eq_sum, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ hB]
  simp [rootedPositiveLabels, Set.indicator_apply]

lemma measurable_prefixOpenBallMass (n : ℕ) (p : RootedSampleLabel × ℚ) (r : ℚ) :
    Measurable (fun D : RootedDistanceArray => prefixOpenBallMass D n p r) := by
  classical
  unfold prefixOpenBallMass
  simp_rw [prefixMass_eq_sum]
  unfold prefixSum
  refine Measurable.mul ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_lt (measurable_arcDistLabel (i.1 + 1) p) measurable_const)
    measurable_const measurable_const

lemma measurable_prefixClosedBallMass (n : ℕ) (p : RootedSampleLabel × ℚ) (r : ℚ) :
    Measurable (fun D : RootedDistanceArray => prefixClosedBallMass D n p r) := by
  classical
  unfold prefixClosedBallMass
  simp_rw [prefixMass_eq_sum]
  unfold prefixSum
  refine Measurable.mul ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le (measurable_arcDistLabel (i.1 + 1) p) measurable_const)
    measurable_const measurable_const

lemma measurable_prefixThickSegMass (n j k : ℕ) (δ : ℚ) :
    Measurable (fun D : RootedDistanceArray => prefixThickSegMass D n j k δ) := by
  classical
  unfold prefixThickSegMass
  simp_rw [prefixMass_eq_sum]
  unfold prefixSum
  refine Measurable.mul ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable (fun D : RootedDistanceArray => D (some j) (some (i.1 + 1))) :=
    (measurable_pi_apply (some (i.1 + 1))).comp (measurable_pi_apply (some j))
  have h2 : Measurable (fun D : RootedDistanceArray => D (some (i.1 + 1)) (some k)) :=
    (measurable_pi_apply (some k)).comp (measurable_pi_apply (some (i.1 + 1)))
  have h3 : Measurable (fun D : RootedDistanceArray => D (some j) (some k)) :=
    (measurable_pi_apply (some k)).comp (measurable_pi_apply (some j))
  exact Measurable.ite (measurableSet_lt (h1.add h2) (h3.add measurable_const))
    measurable_const measurable_const

/-! ## The three measurable criteria -/

/-- Atomlessness criterion: for every `k`, some uniform radius makes the liminf of the empirical
open-ball masses below `1/(k+1)` around every rational arc point. -/
def QnoAtoms (D : RootedDistanceArray) : Prop :=
  ∀ k : ℕ, ∃ ε : ℚ, 0 < ε ∧
    ∀ q : RootedSampleLabel × ℚ,
      liminf (fun n => prefixOpenBallMass D n q ε) atTop < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹

/-- The full-support condition at a single rational arc point and index `k`. -/
def QfullSupportAt (D : RootedDistanceArray) (p : RootedSampleLabel × ℚ) (k : ℕ) : Prop :=
  ∃ r : ℚ, 0 < r ∧ (r : ℝ) < 1 / (k + 1 : ℝ) ∧
    0 < limsup (fun n => prefixClosedBallMass D n p r) atTop

/-- Full-support criterion: for every rational arc point and every `k`, a rational radius below
`1/(k+1)` has positive limsup of the empirical closed-ball masses. -/
def QfullSupport (D : RootedDistanceArray) : Prop :=
  ∀ (p : RootedSampleLabel × ℚ) (k : ℕ), QfullSupportAt D p k

/-- Leaf-mass criterion: for every pair of labels and every `m`, some thickening of their
segment has liminf of the empirical masses below `1/(m+1)`. -/
def QleafMass (D : RootedDistanceArray) : Prop :=
  ∀ (j k m : ℕ), ∃ δ : ℚ, 0 < δ ∧
    liminf (fun n => prefixThickSegMass D n j k δ) atTop < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹

lemma measurableSet_QnoAtoms : MeasurableSet {D : RootedDistanceArray | QnoAtoms D} := by
  have h : {D : RootedDistanceArray | QnoAtoms D} =
      ⋂ k : ℕ, ⋃ ε : ℚ, ⋃ (_ : 0 < ε),
        ⋂ q : RootedSampleLabel × ℚ,
          {D | liminf (fun n => prefixOpenBallMass D n q ε) atTop <
            ((k + 1 : ℕ) : ℝ≥0∞)⁻¹} := by
    ext D
    simp [QnoAtoms]
  rw [h]
  exact MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun ε => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun q =>
        measurableSet_lt (Measurable.liminf fun n => measurable_prefixOpenBallMass n q ε)
          measurable_const

lemma measurableSet_QfullSupportAt (p : RootedSampleLabel × ℚ) (k : ℕ) :
    MeasurableSet {D : RootedDistanceArray | QfullSupportAt D p k} := by
  have h : {D : RootedDistanceArray | QfullSupportAt D p k} =
      ⋃ r : ℚ, ⋃ (_ : 0 < r ∧ (r : ℝ) < 1 / (k + 1 : ℝ)),
        {D | 0 < limsup (fun n => prefixClosedBallMass D n p r) atTop} := by
    ext D
    simp only [QfullSupportAt, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨r, hr, hlt, hpos⟩
      exact ⟨r, ⟨hr, hlt⟩, hpos⟩
    · rintro ⟨r, ⟨hr, hlt⟩, hpos⟩
      exact ⟨r, hr, hlt, hpos⟩
  rw [h]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const
      (Measurable.limsup fun n => measurable_prefixClosedBallMass n p r)

lemma measurableSet_QfullSupport : MeasurableSet {D : RootedDistanceArray | QfullSupport D} := by
  have h : {D : RootedDistanceArray | QfullSupport D} =
      ⋂ p : RootedSampleLabel × ℚ, ⋂ k : ℕ, {D | QfullSupportAt D p k} := by
    ext D
    simp only [QfullSupport, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun k =>
    measurableSet_QfullSupportAt p k

lemma measurableSet_QleafMass : MeasurableSet {D : RootedDistanceArray | QleafMass D} := by
  have h : {D : RootedDistanceArray | QleafMass D} =
      ⋂ j : ℕ, ⋂ k : ℕ, ⋂ m : ℕ, ⋃ δ : ℚ, ⋃ (_ : 0 < δ),
        {D | liminf (fun n => prefixThickSegMass D n j k δ) atTop <
          ((m + 1 : ℕ) : ℝ≥0∞)⁻¹} := by
    ext D
    simp [QleafMass]
  rw [h]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun δ =>
      MeasurableSet.iUnion fun _ =>
        measurableSet_lt (Measurable.liminf fun n => measurable_prefixThickSegMass n j k δ)
          measurable_const

/-! ## Geometric sets in a completion -/

/-- The open `δ`-thickening of the segment between two points of a metric space. -/
def metricThickSeg {X : Type*} [PseudoMetricSpace X] (a b : X) (δ : ℝ) : Set X :=
  {x | dist a x + dist x b < dist a b + δ}

/-- The closed `δ`-thickening of the segment between two points of a metric space. -/
def metricClosedThickSeg {X : Type*} [PseudoMetricSpace X] (a b : X) (δ : ℝ) : Set X :=
  {x | dist a x + dist x b ≤ dist a b + δ}

lemma isOpen_metricThickSeg {X : Type*} [PseudoMetricSpace X] (a b : X) (δ : ℝ) :
    IsOpen (metricThickSeg a b δ) := by
  have hcont : Continuous (fun x : X => dist a x + dist x b) :=
    (continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)
  exact isOpen_lt hcont continuous_const

lemma isClosed_metricClosedThickSeg {X : Type*} [PseudoMetricSpace X] (a b : X) (δ : ℝ) :
    IsClosed (metricClosedThickSeg a b δ) := by
  have hcont : Continuous (fun x : X => dist a x + dist x b) :=
    (continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)
  exact isClosed_le hcont continuous_const

lemma metricThickSeg_subset_closed {X : Type*} [PseudoMetricSpace X] (a b : X) (δ : ℝ) :
    metricThickSeg a b δ ⊆ metricClosedThickSeg a b δ := by
  intro x hx
  simp only [metricThickSeg, metricClosedThickSeg, Set.mem_ofPred_eq] at hx ⊢
  exact le_of_lt hx

lemma metricClosedThickSeg_monotone {X : Type*} [PseudoMetricSpace X] (a b : X) :
    Monotone (metricClosedThickSeg a b) := by
  intro δ₁ δ₂ hδ x hx
  simp only [metricClosedThickSeg, Set.mem_ofPred_eq] at hx ⊢
  linarith

lemma metricClosedThickSeg_iInter {X : Type*} [MetricSpace X] (a b : X) :
    (⋂ n : ℕ, metricClosedThickSeg a b (1 / (n + 1 : ℝ))) = RealTree.segment a b := by
  ext x
  rw [Set.mem_iInter, RealTree.mem_segment_iff]
  constructor
  · intro h
    have hle : dist a x + dist x b ≤ dist a b := by
      by_contra hlt
      have hpos : 0 < dist a x + dist x b - dist a b := sub_pos.mpr (not_le.mp hlt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hmem : dist a x + dist x b ≤ dist a b + 1 / (n + 1 : ℝ) := h n
      linarith
    exact le_antisymm hle (dist_triangle a x b)
  · intro h n
    change dist a x + dist x b ≤ dist a b + 1 / (n + 1 : ℝ)
    rw [h]
    have hpos : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
    linarith

/-! ## Relations between prefix masses and empirical measures -/

lemma prefixOpenBallMass_eq {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) (n : ℕ)
    (p : RootedSampleLabel × ℚ) (r : ℚ) :
    prefixOpenBallMass D n p r =
      (rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
        (Metric.ball (qArc D hD p) (r : ℝ)) := by
  rw [prefixMass_apply (A := (⟨D, hD⟩ : RootedFourPointArray)) n
    (Metric.ball (qArc D hD p) (r : ℝ)) Metric.isOpen_ball.measurableSet]
  refine congrArg (prefixMass n) ?_
  ext k
  rw [Metric.mem_ball, arcDistLabel_eq_dist hD k p, dist_comm]

lemma prefixClosedBallMass_eq {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) (n : ℕ)
    (p : RootedSampleLabel × ℚ) (r : ℚ) :
    prefixClosedBallMass D n p r =
      (rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
        (Metric.closedBall (qArc D hD p) (r : ℝ)) := by
  rw [prefixMass_apply (A := (⟨D, hD⟩ : RootedFourPointArray)) n
    (Metric.closedBall (qArc D hD p) (r : ℝ)) Metric.isClosed_closedBall.measurableSet]
  refine congrArg (prefixMass n) ?_
  ext k
  rw [Metric.mem_closedBall, arcDistLabel_eq_dist hD k p, dist_comm]

lemma prefixThickSegMass_eq {D : RootedDistanceArray} (hD : IsRootedFourPointArray D) (n j k : ℕ)
    (δ : ℚ) :
    prefixThickSegMass D n j k δ =
      (rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
        (metricThickSeg (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j))
          (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some k)) (δ : ℝ)) := by
  rw [prefixMass_apply (A := (⟨D, hD⟩ : RootedFourPointArray)) n
    (metricThickSeg (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j))
      (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some k)) (δ : ℝ))
    (isOpen_metricThickSeg _ _ _).measurableSet]
  refine congrArg (prefixMass n) ?_
  ext i
  simp only [metricThickSeg, Set.mem_ofPred_eq, dist_rootedLabelPoint]

/-! ## From the criteria to the limit measure -/

lemma ennreal_eq_zero_of_forall_lt_inv {a : ℝ≥0∞}
    (h : ∀ k : ℕ, a < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) : a = 0 := by
  by_contra ha
  have hpos : 0 < a := pos_iff_ne_zero.mpr ha
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞)⁻¹ < a :=
    ENNReal.tendsto_inv_nat_nhds_zero.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact absurd (h N) (not_lt.mpr (hN (N + 1) (Nat.le_succ N)).le)

lemma noAtoms_of_QnoAtoms {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (ν : ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
    (hlim : Tendsto (rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray)) atTop (𝓝 ν))
    (hQ : QnoAtoms D) :
    ∀ x : RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray),
      (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) {x} = 0 := by
  intro x
  apply ennreal_eq_zero_of_forall_lt_inv
  intro k
  obtain ⟨ε, hεpos, hε⟩ := hQ k
  have hεpos' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hεpos
  obtain ⟨q, hq⟩ := (Metric.denseRange_iff.mp (denseRange_qArc hD)) x ((ε : ℝ) / 2)
    (by positivity)
  have hxmem : x ∈ Metric.ball (qArc D hD q) (ε : ℝ) := by
    rw [Metric.mem_ball, dist_comm]
    have hq' : dist (qArc D hD q) x < (ε : ℝ) / 2 := by rwa [dist_comm] at hq
    linarith
  have hopen : IsOpen (Metric.ball (qArc D hD q) (ε : ℝ)) := Metric.isOpen_ball
  have hle : (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
        (Metric.ball (qArc D hD q) (ε : ℝ)) ≤
      liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD q) (ε : ℝ))) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
  have hlt : liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
        ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
          Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD q) (ε : ℝ))) atTop <
      ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa only [prefixOpenBallMass_eq hD] using hε q
  calc
    (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) {x} ≤
        (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD q) (ε : ℝ)) :=
      measure_mono (fun y hy => by
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact hxmem)
    _ ≤ liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD q) (ε : ℝ))) atTop := hle
    _ < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := hlt

lemma fullSupport_of_QfullSupport {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (ν : ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
    (hlim : Tendsto (rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray)) atTop (𝓝 ν))
    (hQ : QfullSupport D) :
    ∀ U : Set (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)), IsOpen U → U.Nonempty →
      0 < (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) U := by
  intro U hU hUne
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨ε, hεpos, hballU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (ε : ℝ) / 2 by positivity)
  obtain ⟨p, hp⟩ := (Metric.denseRange_iff.mp (denseRange_qArc hD)) x ((ε : ℝ) / 2)
    (by positivity)
  obtain ⟨r, hrpos, hrlt, hrposlim⟩ := hQ p k
  have hrlt2 : (r : ℝ) < (ε : ℝ) / 2 := hrlt.trans hk
  have hclosed_sub : Metric.closedBall (qArc D hD p) (r : ℝ) ⊆ U := by
    intro y hy
    have hyx : dist y x < (ε : ℝ) := by
      have h1 : dist y (qArc D hD p) ≤ (r : ℝ) := Metric.mem_closedBall.mp hy
      have h2 : dist (qArc D hD p) x < (ε : ℝ) / 2 := by
        rwa [dist_comm] at hp
      calc
        dist y x ≤ dist y (qArc D hD p) + dist (qArc D hD p) x := dist_triangle _ _ _
        _ < (r : ℝ) + (ε : ℝ) / 2 := by linarith
        _ < (ε : ℝ) / 2 + (ε : ℝ) / 2 := by linarith
        _ = (ε : ℝ) := by ring
    exact hballU (Metric.mem_ball.mpr hyx)
  have hle : limsup (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
        ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
          Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.closedBall (qArc D hD p) (r : ℝ))) atTop ≤
      (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
        (Metric.closedBall (qArc D hD p) (r : ℝ)) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim Metric.isClosed_closedBall
  have hpos_lim : 0 < limsup (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
        ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
          Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.closedBall (qArc D hD p) (r : ℝ))) atTop := by
    simpa only [prefixClosedBallMass_eq hD] using hrposlim
  have hclosed_pos : 0 < (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
      (Metric.closedBall (qArc D hD p) (r : ℝ)) :=
    lt_of_lt_of_le hpos_lim hle
  exact lt_of_lt_of_le hclosed_pos (measure_mono hclosed_sub)

lemma leafMass_of_QleafMass {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    (ν : ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
    (hlim : Tendsto (rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray)) atTop (𝓝 ν))
    (ht : RealTree.IsRealTree (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
    (hdense : DenseRange (fun i : ℕ =>
      rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some i)))
    (hQ : QleafMass D) :
    (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
      {x | ¬ RealTree.IsLeaf x} = 0 := by
  have hseg (j k : ℕ) :
      (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
        (RealTree.segment
          (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j))
          (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some k))) = 0 := by
    apply ennreal_eq_zero_of_forall_lt_inv
    intro m
    obtain ⟨δ, hδpos, hδ⟩ := hQ j k m
    let a := rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j)
    let b := rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some k)
    let G : Set (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)) :=
      metricThickSeg a b (δ : ℝ)
    have hGopen : IsOpen G := isOpen_metricThickSeg a b (δ : ℝ)
    have hseg_sub : RealTree.segment a b ⊆ G := by
      intro x hx
      rw [RealTree.mem_segment_iff] at hx
      simp only [G, metricThickSeg, Set.mem_ofPred_eq]
      have hδr : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδpos
      linarith
    have hle : (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) G ≤
        liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) G) atTop :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hGopen
    have hlt : liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) G) atTop <
        ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      simpa only [G, a, b, prefixThickSegMass_eq hD] using hδ
    calc
      (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (RealTree.segment a b) ≤
        (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) G :=
        measure_mono hseg_sub
      _ ≤ liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) G) atTop := hle
      _ < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := hlt
  have hsub : {x : RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray) | ¬ RealTree.IsLeaf x} ⊆
      ⋃ j : ℕ, ⋃ k : ℕ, RealTree.segment
        (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j))
        (rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some k)) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rw [not_isLeaf_iff_exists_segment ht hdense x] at hx
    obtain ⟨j, k, hmem, -, -⟩ := hx
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, hmem⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun j => measure_iUnion_null fun k => hseg j k)


/-! ## Coding-side almost-sure geometry of the mass measure -/

/-- A fixed countable dense subset of the unit interval. -/
noncomputable def denseI : Set I := Classical.choose (TopologicalSpace.exists_countable_dense I)

lemma denseI_countable : denseI.Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense I)).1

lemma denseI_dense : Dense denseI :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense I)).2

/-- The deterministic two-sided-below condition at an interior time of a coding function. -/
def twoSidedBelow (e : C(I, ℝ)) (u : I) : Prop :=
  u ∈ Ioo (0 : I) 1 ∧
    ∀ ⦃a b : I⦄, a < u → u < b →
      (∃ s ∈ Ioo a u, e s < e u) ∧ (∃ t ∈ Ioo u b, e t < e u)

/-- The countable version of `twoSidedBelow` with witnesses and boundaries restricted to a dense
set. -/
def twoSidedBelowQ (Q : Set I) (e : C(I, ℝ)) (u : I) : Prop :=
  u ∈ Ioo (0 : I) 1 ∧
    ∀ ⦃a b : I⦄, a ∈ Q → b ∈ Q → a < u → u < b →
      (∃ q ∈ Q, q ∈ Ioo a u ∧ (codedExcursion e) q < (codedExcursion e) u) ∧
        (∃ q ∈ Q, q ∈ Ioo u b ∧ (codedExcursion e) q < (codedExcursion e) u)

private lemma measurableSet_exists_below_left {Q : Set I} (hQ : Q.Countable) (a : I) :
    MeasurableSet {z : C(I, ℝ) × I | ∃ q ∈ Q, q ∈ Ioo a z.2 ∧
      (codedExcursion z.1) q < (codedExcursion z.1) z.2} := by
  have hev : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have hval : Continuous fun z : C(I, ℝ) × I => (codedExcursion z.1) z.2 := by
    have h2 : Continuous fun z : C(I, ℝ) × I => ((2 : ℝ) • z.1, z.2) := by
      simpa only [Function.comp_def] using
        ((continuous_const_smul (2 : ℝ)).comp continuous_fst).prodMk continuous_snd
    simpa only [Function.comp_def, codedExcursion] using hev.comp h2
  have hvalq (q : I) : Continuous fun z : C(I, ℝ) × I => (codedExcursion z.1) q := by
    have h2 : Continuous fun z : C(I, ℝ) × I => (2 : ℝ) • z.1 :=
      (continuous_const_smul (2 : ℝ)).comp continuous_fst
    have h3 : Continuous fun z : C(I, ℝ) × I => ((2 : ℝ) • z.1) q :=
      (continuous_eval_const (F := C(I, ℝ)) (α := I) (x := q)).comp h2
    simpa only [codedExcursion] using h3
  have hz2 : Measurable (fun z : C(I, ℝ) × I => z.2) := measurable_snd
  have heq : {z : C(I, ℝ) × I | ∃ q ∈ Q, q ∈ Ioo a z.2 ∧
      (codedExcursion z.1) q < (codedExcursion z.1) z.2} =
      ⋃ q ∈ Q, {z : C(I, ℝ) × I | a < q ∧ q < z.2 ∧
        (codedExcursion z.1) q < (codedExcursion z.1) z.2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ioo]
    constructor
    · rintro ⟨q, hqQ, ⟨haq, hqu⟩, hlt⟩
      exact ⟨q, hqQ, haq, hqu, hlt⟩
    · rintro ⟨q, hqQ, haq, hqu, hlt⟩
      exact ⟨q, hqQ, ⟨haq, hqu⟩, hlt⟩
  rw [heq]
  refine MeasurableSet.biUnion hQ fun q _ => ?_
  have hq : Measurable (fun _ : C(I, ℝ) × I => q) := measurable_const
  have hset : MeasurableSet {z : C(I, ℝ) × I | a < q ∧ q < z.2 ∧
      (codedExcursion z.1) q < (codedExcursion z.1) z.2} := by
    have h := (MeasurableSet.const (α := C(I, ℝ) × I) (a < q)).inter
      ((measurableSet_lt hq hz2).inter
        (measurableSet_lt (hvalq q).measurable hval.measurable))
    convert h using 2
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact hset

private lemma measurableSet_exists_below_right {Q : Set I} (hQ : Q.Countable) (b : I) :
    MeasurableSet {z : C(I, ℝ) × I | ∃ q ∈ Q, q ∈ Ioo z.2 b ∧
      (codedExcursion z.1) q < (codedExcursion z.1) z.2} := by
  have hev : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have hval : Continuous fun z : C(I, ℝ) × I => (codedExcursion z.1) z.2 := by
    have h2 : Continuous fun z : C(I, ℝ) × I => ((2 : ℝ) • z.1, z.2) := by
      simpa only [Function.comp_def] using
        ((continuous_const_smul (2 : ℝ)).comp continuous_fst).prodMk continuous_snd
    simpa only [Function.comp_def, codedExcursion] using hev.comp h2
  have hvalq (q : I) : Continuous fun z : C(I, ℝ) × I => (codedExcursion z.1) q := by
    have h2 : Continuous fun z : C(I, ℝ) × I => (2 : ℝ) • z.1 :=
      (continuous_const_smul (2 : ℝ)).comp continuous_fst
    have h3 : Continuous fun z : C(I, ℝ) × I => ((2 : ℝ) • z.1) q :=
      (continuous_eval_const (F := C(I, ℝ)) (α := I) (x := q)).comp h2
    simpa only [codedExcursion] using h3
  have hz2 : Measurable (fun z : C(I, ℝ) × I => z.2) := measurable_snd
  have heq : {z : C(I, ℝ) × I | ∃ q ∈ Q, q ∈ Ioo z.2 b ∧
      (codedExcursion z.1) q < (codedExcursion z.1) z.2} =
      ⋃ q ∈ Q, {z : C(I, ℝ) × I | z.2 < q ∧ q < b ∧
        (codedExcursion z.1) q < (codedExcursion z.1) z.2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ioo]
    constructor
    · rintro ⟨q, hqQ, ⟨hqu, hqb⟩, hlt⟩
      exact ⟨q, hqQ, hqu, hqb, hlt⟩
    · rintro ⟨q, hqQ, hqu, hqb, hlt⟩
      exact ⟨q, hqQ, ⟨hqu, hqb⟩, hlt⟩
  rw [heq]
  refine MeasurableSet.biUnion hQ fun q _ => ?_
  have hq : Measurable (fun _ : C(I, ℝ) × I => q) := measurable_const
  have hset : MeasurableSet {z : C(I, ℝ) × I | z.2 < q ∧ q < b ∧
      (codedExcursion z.1) q < (codedExcursion z.1) z.2} := by
    have h := (measurableSet_lt hz2 hq).inter
      ((MeasurableSet.const (α := C(I, ℝ) × I) (q < b)).inter
        (measurableSet_lt (hvalq q).measurable hval.measurable))
    convert h using 2
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact hset

lemma measurableSet_twoSidedBelowQ {Q : Set I} (hQ : Q.Countable) :
    MeasurableSet {z : C(I, ℝ) × I | twoSidedBelowQ Q z.1 z.2} := by
  have hIoo : MeasurableSet {z : C(I, ℝ) × I | z.2 ∈ Ioo (0 : I) 1} :=
    isOpen_Ioo.measurableSet.preimage measurable_snd
  have hsecond : MeasurableSet {z : C(I, ℝ) × I |
      ∀ ⦃a b : I⦄, a ∈ Q → b ∈ Q → a < z.2 → z.2 < b →
        (∃ q ∈ Q, q ∈ Ioo a z.2 ∧ (codedExcursion z.1) q < (codedExcursion z.1) z.2) ∧
        (∃ q ∈ Q, q ∈ Ioo z.2 b ∧ (codedExcursion z.1) q < (codedExcursion z.1) z.2)} := by
    have heq : {z : C(I, ℝ) × I |
        ∀ ⦃a b : I⦄, a ∈ Q → b ∈ Q → a < z.2 → z.2 < b →
          (∃ q ∈ Q, q ∈ Ioo a z.2 ∧ (codedExcursion z.1) q < (codedExcursion z.1) z.2) ∧
          (∃ q ∈ Q, q ∈ Ioo z.2 b ∧ (codedExcursion z.1) q < (codedExcursion z.1) z.2)} =
        ⋂ a ∈ Q, ⋂ b ∈ Q, {z : C(I, ℝ) × I | a < z.2 → z.2 < b →
          (∃ q ∈ Q, q ∈ Ioo a z.2 ∧ (codedExcursion z.1) q < (codedExcursion z.1) z.2) ∧
          (∃ q ∈ Q, q ∈ Ioo z.2 b ∧ (codedExcursion z.1) q < (codedExcursion z.1) z.2)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h a ha b hb
        exact h (a := a) (b := b) ha hb
      · intro h a b ha hb
        exact h a ha b hb
    rw [heq]
    refine MeasurableSet.biInter hQ fun a _ =>
      MeasurableSet.biInter hQ fun b _ => ?_
    have ha : Measurable (fun _ : C(I, ℝ) × I => a) := measurable_const
    have hb : Measurable (fun _ : C(I, ℝ) × I => b) := measurable_const
    refine MeasurableSet.imp (measurableSet_lt ha measurable_snd) ?_
    refine MeasurableSet.imp (measurableSet_lt measurable_snd hb) ?_
    exact (measurableSet_exists_below_left hQ a).inter (measurableSet_exists_below_right hQ b)
  exact hIoo.inter hsecond

private lemma nonempty_Ioo {a b : I} (h : a < b) : (Ioo a b).Nonempty := by
  have hab : (a : ℝ) < (b : ℝ) := h
  let m : I := ⟨((a : ℝ) + (b : ℝ)) / 2, by
    constructor
    · linarith [a.2.1, b.2.1]
    · linarith [a.2.2, b.2.2]⟩
  refine ⟨m, ?_, ?_⟩
  · change (a : ℝ) < ((a : ℝ) + (b : ℝ)) / 2
    linarith
  · change ((a : ℝ) + (b : ℝ)) / 2 < (b : ℝ)
    linarith

lemma twoSidedBelow_iff_Q (e : C(I, ℝ)) (u : I) :
    twoSidedBelow e u ↔ twoSidedBelowQ denseI e u := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun a b haQ hbQ hau hub => ⟨?_, ?_⟩⟩
    · obtain ⟨s, hs, hslt⟩ := (h hau hub).1
      have hopen : IsOpen (Ioo a u ∩ {x : I | e x < e u}) :=
        isOpen_Ioo.inter (isOpen_lt e.continuous continuous_const)
      have hne : (Ioo a u ∩ {x : I | e x < e u}).Nonempty := ⟨s, hs, hslt⟩
      obtain ⟨q, hqQ, hqmem⟩ := denseI_dense.exists_mem_open hopen hne
      have hqlt0 : e q < e u := hqmem.2
      have hqlt : codedExcursion e q < codedExcursion e u := by
        simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul]
        nlinarith
      exact ⟨q, hqQ, hqmem.1, hqlt⟩
    · obtain ⟨t, ht, htlt⟩ := (h hau hub).2
      have hopen : IsOpen (Ioo u b ∩ {x : I | e x < e u}) :=
        isOpen_Ioo.inter (isOpen_lt e.continuous continuous_const)
      have hne : (Ioo u b ∩ {x : I | e x < e u}).Nonempty := ⟨t, ht, htlt⟩
      obtain ⟨q, hqQ, hqmem⟩ := denseI_dense.exists_mem_open hopen hne
      have hqlt0 : e q < e u := hqmem.2
      have hqlt : codedExcursion e q < codedExcursion e u := by
        simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul]
        nlinarith
      exact ⟨q, hqQ, hqmem.1, hqlt⟩
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun a b hau hub => ⟨?_, ?_⟩⟩
    · obtain ⟨a', ha'Q, ha'I⟩ := denseI_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo hau)
      obtain ⟨b', hb'Q, hb'I⟩ := denseI_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo hub)
      obtain ⟨⟨s, _, hsI, hslt⟩, _⟩ := h ha'Q hb'Q ha'I.2 hb'I.1
      have hslt' : e s < e u := by
        simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul] at hslt
        nlinarith [hslt]
      exact ⟨s, ⟨lt_trans ha'I.1 hsI.1, hsI.2⟩, hslt'⟩
    · obtain ⟨a', ha'Q, ha'I⟩ := denseI_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo hau)
      obtain ⟨b', hb'Q, hb'I⟩ := denseI_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo hub)
      obtain ⟨_, ⟨t, _, htI, htlt⟩⟩ := h ha'Q hb'Q ha'I.2 hb'I.1
      have htlt' : e t < e u := by
        simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul] at htlt
        nlinarith [htlt]
      exact ⟨t, ⟨htI.1, lt_trans htI.2 hb'I.2⟩, htlt'⟩

private lemma measurableSet_loopMin :
    MeasurableSet {e : C(I, ℝ) | e 0 = e 1 ∧ ∀ t : I, e 0 ≤ e t} := by
  have h1 : MeasurableSet {e : C(I, ℝ) | e 0 = e 1} :=
    (isClosed_eq (continuous_eval_const 0) (continuous_eval_const 1)).measurableSet
  have h2 : MeasurableSet {e : C(I, ℝ) | ∀ t : I, e 0 ≤ e t} := by
    have heq : {e : C(I, ℝ) | ∀ t : I, e 0 ≤ e t} =
        {e : C(I, ℝ) | ∀ q ∈ denseI, e 0 ≤ e q} := by
      ext e
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h q _
        exact h q
      · intro h t
        by_contra hlt
        have hlt' : e t < e 0 := lt_of_not_ge hlt
        have hopen : IsOpen {x : I | e x < e 0} :=
          isOpen_lt e.continuous continuous_const
        obtain ⟨q, hqQ, hqt⟩ := denseI_dense.exists_mem_open hopen ⟨t, hlt'⟩
        exact not_lt.mpr (h q hqQ) hqt
    rw [heq]
    have hmeas := MeasurableSet.biInter denseI_countable fun q _ =>
      measurableSet_le (continuous_eval_const (F := C(I, ℝ)) (α := I) (x := (0 : I))).measurable
        (continuous_eval_const (F := C(I, ℝ)) (α := I) (x := q)).measurable
    convert hmeas using 2
    ext e
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact h1.inter h2

/-- Almost surely, an independent uniform time in a Vervaat excursion codes a degree-one point
with a singleton coding fibre. -/
theorem ae_vervaat_degree_one_singleton :
    ∀ᵐ e ∂(VervaatBridge.law : Measure C(I, ℝ)),
      ∀ᵐ u ∂(volume : Measure I),
        RealTree.degree (Coding.projection (codedExcursion e) u) = 1 ∧
          ∀ s : I, Coding.projection (codedExcursion e) s =
            Coding.projection (codedExcursion e) u → s = u := by
  let R : C(I, ℝ) × I → Prop := fun z =>
    (z.1 0 = z.1 1 ∧ ∀ t : I, z.1 0 ≤ z.1 t) ∧ twoSidedBelowQ denseI z.1 z.2
  have hRmeas : MeasurableSet {z : C(I, ℝ) × I | R z} :=
    (measurableSet_loopMin.preimage measurable_fst).inter (measurableSet_twoSidedBelowQ denseI_countable)
  have hloop : ∀ᵐ z ∂((VervaatBridge.law : Measure C(I, ℝ)).prod (volume : Measure I)),
      z.1 0 = z.1 1 ∧ ∀ t : I, z.1 0 ≤ z.1 t := by
    have hmap := (measurePreserving_fst
      (μ := (VervaatBridge.law : Measure C(I, ℝ)))
      (ν := (volume : Measure I))).map_eq
    have h1' : ∀ᵐ e ∂((VervaatBridge.law : Measure C(I, ℝ)).prod (volume : Measure I)).map Prod.fst,
        e 0 = e 1 ∧ ∀ t : I, e 0 ≤ e t := by
      simpa only [hmap] using (BrownianAux.ae_vervaatBridge_loop_min :
        ∀ᵐ e ∂(VervaatBridge.law : Measure C(I, ℝ)), e 0 = e 1 ∧ ∀ t : I, e 0 ≤ e t)
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1'] with z hz
    exact hz
  have htwo : ∀ᵐ z ∂((VervaatBridge.law : Measure C(I, ℝ)).prod (volume : Measure I)),
      twoSidedBelowQ denseI z.1 z.2 := by
    filter_upwards [Coding.ae_twoSided_below_vervaatBridge_prod_volume] with z hz
    exact (twoSidedBelow_iff_Q z.1 z.2).mp hz
  have hR : ∀ᵐ z ∂((VervaatBridge.law : Measure C(I, ℝ)).prod (volume : Measure I)), R z := by
    filter_upwards [hloop, htwo] with z h1 h2
    exact ⟨h1, h2⟩
  have hfub : ∀ᵐ e ∂(VervaatBridge.law : Measure C(I, ℝ)),
      ∀ᵐ u ∂(volume : Measure I), R (e, u) :=
    (Measure.ae_prod_iff_ae_ae hRmeas).mp hR
  filter_upwards [hfub] with e he
  filter_upwards [he] with u hu
  obtain ⟨⟨hloop1, hloop2⟩, htwoQ⟩ := hu
  have htwo' : twoSidedBelow e u := (twoSidedBelow_iff_Q e u).mpr htwoQ
  have hseam : codedExcursion e 0 = codedExcursion e 1 := by
    simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul, hloop1]
  have hbase : ∀ t : I, codedExcursion e 0 ≤ codedExcursion e t := by
    intro t
    simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hloop2 t) (by norm_num)
  have hbelow : ∀ ⦃a b : I⦄, a < u → u < b →
      (∃ s ∈ Ioo a u, codedExcursion e s < codedExcursion e u) ∧
        (∃ t ∈ Ioo u b, codedExcursion e t < codedExcursion e u) := by
    intro a b hau hub
    obtain ⟨⟨s, hs, hslt⟩, ⟨t, ht, htlt⟩⟩ := htwo'.2 hau hub
    refine ⟨⟨s, hs, ?_⟩, ⟨t, ht, ?_⟩⟩
    · simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul] at hslt ⊢
      nlinarith
    · simp only [codedExcursion, ContinuousMap.smul_apply, smul_eq_mul] at htlt ⊢
      nlinarith
  exact Coding.degree_eq_one_and_eq_of_projection_eq_of_twoSided_below
    (codedExcursion e) hseam hbase u htwo'.1 hbelow


/-- Almost every Vervaat excursion has an atomless mass measure carried by the leaves. -/
lemma ae_vervaat_mass_properties :
    ∀ᵐ e ∂(VervaatBridge.law : Measure C(I, ℝ)),
      (∀ x : Coding.Space (codedExcursion e),
        (Coding.mass (codedExcursion e) : Measure (Coding.Space (codedExcursion e))) {x} = 0) ∧
      (Coding.mass (codedExcursion e) : Measure (Coding.Space (codedExcursion e)))
        {x | ¬ RealTree.IsLeaf x} = 0 := by
  filter_upwards [ae_vervaat_degree_one_singleton] with e he
  let g := codedExcursion e
  let A : Set I := {u | RealTree.degree (Coding.projection g u) = 1 ∧
    ∀ s : I, Coding.projection g s = Coding.projection g u → s = u}
  have hcompl : (volume : Measure I) Aᶜ = 0 := by
    have h : ∀ᵐ u ∂(volume : Measure I), u ∈ A := by
      simpa only [A, Set.mem_ofPred_eq] using he
    exact ae_iff.mp h
  have hAne : A.Nonempty := by
    by_contra hA
    rw [Set.not_nonempty_iff_eq_empty] at hA
    have hz : (volume : Measure I) (univ) = 0 := by
      have := hcompl
      rw [hA, Set.compl_empty] at this
      exact this
    simp at hz
  have hNontriv : Nontrivial (Coding.Space g) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨u, hu⟩ := hAne
    have hdeg : RealTree.degree (Coding.projection g u) = 1 := hu.1
    have hzero : RealTree.degree (Coding.projection g u) = 0 :=
      RealTree.degree_eq_zero_of_subsingleton (Coding.projection g u)
    rw [hzero] at hdeg
    norm_num at hdeg
  have hleaf_measure : (Coding.mass g : Measure (Coding.Space g))
      {x | ¬ RealTree.IsLeaf x} = 0 := by
    have hs : MeasurableSet {x : Coding.Space g | ¬ RealTree.IsLeaf x} :=
      RealTree.measurableSet_skeleton (Coding.fourPoint g)
    rw [Coding.mass_apply g hs]
    refine measure_mono_null ?_ hcompl
    intro u hu
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
    intro hA
    have hli : RealTree.IsLeaf (Coding.projection g u) :=
      (isLeaf_iff_degree_eq_one (Coding.isRealTree g) (Coding.projection g u)).mpr hA.1
    exact hu hli
  refine ⟨?_, hleaf_measure⟩
  intro x
  rw [Coding.mass_apply g (measurableSet_singleton x)]
  by_cases hx : ∃ u ∈ A, Coding.projection g u = x
  · obtain ⟨u₀, hu₀A, hu₀x⟩ := hx
    have hpre : (Coding.projection g) ⁻¹' {x} ⊆ {u₀} := by
      intro v hv
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hv
      rw [Set.mem_singleton_iff]
      exact hu₀A.2 v (by rw [hv, hu₀x])
    refine measure_mono_null hpre ?_
    rw [measure_singleton]
  · push Not at hx
    refine measure_mono_null ?_ hcompl
    intro v hv
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hv
    simp only [Set.mem_compl_iff]
    intro hvA
    exact hx v hvA hv


lemma isometryEquiv_preimage_closedBall {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (x : X) (r : ℝ) :
    e ⁻¹' Metric.closedBall (e x) r = Metric.closedBall x r := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_closedBall, e.dist_eq]

lemma isometryEquiv_preimage_ball {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (x : X) (r : ℝ) :
    e ⁻¹' Metric.ball (e x) r = Metric.ball x r := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_ball, e.dist_eq]

lemma isometryEquiv_preimage_metricThickSeg {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (a b : X) (δ : ℝ) :
    e ⁻¹' metricThickSeg (e a) (e b) δ = metricThickSeg a b δ := by
  ext y
  simp only [Set.mem_preimage, metricThickSeg, Set.mem_ofPred_eq, e.dist_eq]

lemma isometryEquiv_preimage_metricClosedThickSeg {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (a b : X) (δ : ℝ) :
    e ⁻¹' metricClosedThickSeg (e a) (e b) δ = metricClosedThickSeg a b δ := by
  ext y
  simp only [Set.mem_preimage, metricClosedThickSeg, Set.mem_ofPred_eq, e.dist_eq]

/-- The law of `CompactMeasuredSpace.of` is the supplied probability measure. -/
lemma compactMeasuredSpace_of_law {X : Type*} [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    (CompactMeasuredSpace.of X μ).law = μ := rfl

/-- On the coding-recovery event, the empirical limit measure of the coding array is carried to
the CRT mass measure by an isometry of completions. -/
theorem codingArray_recovery_measured_isometry {z : C(I, ℝ) × (ℕ → I)}
    (hgood : RootedReconstructionGood (codingArray z))
    (hclass : rootedSampledReconstruction (codingArray z) =
      Coding.rootedMeasuredGHSpace (codedExcursion z.1)) :
    ∃ (hD : IsRootedFourPointArray (codingArray z))
      (ν : ProbabilityMeasure (RootedArcCompletion (⟨codingArray z, hD⟩ : RootedFourPointArray)))
      (e : RootedArcCompletion (⟨codingArray z, hD⟩ : RootedFourPointArray) ≃ᵢ
        Coding.Space (codedExcursion z.1)),
      Tendsto (rootedEmpiricalPrefix (⟨codingArray z, hD⟩ : RootedFourPointArray)) atTop (𝓝 ν) ∧
      (ν : Measure (RootedArcCompletion (⟨codingArray z, hD⟩ : RootedFourPointArray))).map e =
        (Coding.mass (codedExcursion z.1) : Measure (Coding.Space (codedExcursion z.1))) ∧
      e (rootedArcRoot (⟨codingArray z, hD⟩ : RootedFourPointArray)) =
        Coding.root (codedExcursion z.1) := by
  obtain ⟨hD, hcomp⟩ := hgood.1
  obtain ⟨hD', ν, hνlim⟩ := hgood.2.2
  have heq : hD = hD' := Subsingleton.elim _ _
  cases heq
  have hgood' : RootedReconstructionGood (codingArray z) :=
    ⟨⟨hD, hcomp⟩, hgood.2.1, ⟨hD, ν, hνlim⟩⟩
  have hclass' : rootedSampledReconstruction (codingArray z) =
      toRootedMeasuredGHSpace (Coding.rootedCompactMeasuredSpace (codedExcursion z.1)) := hclass
  rw [rootedSampledReconstruction_of_good hgood' hD ν hνlim] at hclass'
  obtain ⟨E, hEmap, hEroot⟩ :=
    (RootedMeasuredGHSpace.toRootedMeasuredGHSpace_eq_iff _ _).mp hclass'
  let A : RootedFourPointArray := ⟨codingArray z, hD⟩
  let e : RootedArcCompletion A ≃ᵢ Coding.Space (codedExcursion z.1) :=
    (uliftIsometryEquiv (RootedArcCompletion A)).symm.trans E
  refine ⟨hD, ν, e, hνlim, ?_, ?_⟩
  · let nodeCompact : CompactSpace (RootedArcCompletion A) := hcomp
    let nodeNonempty : Nonempty (RootedArcCompletion A) :=
      RootedArcCompletion.nonempty_rootedArcCompletion A
    have hEmap' : (Measure.map E (Measure.map ULift.up (ν : Measure _))) =
        (Coding.mass (codedExcursion z.1) : Measure (Coding.Space (codedExcursion z.1))) := by
      have h := hEmap
      simp only [Coding.rootedCompactMeasuredSpace, Coding.compactMeasuredSpace] at h
      rw [compactMeasuredSpace_of_law, compactMeasuredSpace_of_law] at h
      exact h
    rw [← hEmap']
    have hu : Measurable (ULift.up : RootedArcCompletion A → ULift.{0} (RootedArcCompletion A)) :=
      continuous_uliftUp.measurable
    rw [Measure.map_map E.continuous.measurable hu]
    rfl
  · exact hEroot

private lemma iInter_closedBall_eq_singleton {X : Type*} [MetricSpace X] (x : X) :
    (⋂ n : ℕ, Metric.closedBall x (1 / (n + 1 : ℝ))) = {x} := by
  ext y
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < dist y x := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have := h n
    rw [Metric.mem_closedBall] at this
    linarith
  · intro h n
    rw [h, Metric.mem_closedBall, dist_self]
    positivity

/-- In a compact metric space, an atomless probability measure has uniformly small closed balls:
for every `k` there is a rational radius `ε > 0` such that every closed ball of radius `ε` has
mass below `1/(k+1)`. -/
lemma exists_rat_closedBall_lt_inv {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hno : ∀ x, μ {x} = 0) (k : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ x : X, μ (Metric.closedBall x (ε : ℝ)) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let c : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hcpos : (0 : ℝ≥0∞) < c := by
    simp [c]
  have hsmall (x : X) : ∃ δ : ℝ, 0 < δ ∧ μ (Metric.closedBall x δ) < c := by
    have hs_meas (n : ℕ) : NullMeasurableSet (Metric.closedBall x (1 / ((n : ℝ) + 1))) μ :=
      Metric.isClosed_closedBall.nullMeasurableSet
    have hs_anti : Antitone (fun n : ℕ => Metric.closedBall x (1 / ((n : ℝ) + 1))) := by
      intro m n hmn
      apply Metric.closedBall_subset_closedBall
      have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact one_div_le_one_div_of_le h1 h2
    have hs_fin : ∃ n : ℕ, μ (Metric.closedBall x (1 / ((n : ℝ) + 1))) ≠ ∞ :=
      ⟨0, measure_ne_top μ _⟩
    have hs_lim : Tendsto (fun n : ℕ => μ (Metric.closedBall x (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (μ (⋂ n : ℕ, Metric.closedBall x (1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
    rw [iInter_closedBall_eq_singleton, hno x] at hs_lim
    obtain ⟨n, hn⟩ := (hs_lim.eventually (Iio_mem_nhds hcpos)).exists
    exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩
  choose δ hδpos hδsmall using hsmall
  classical
  have hcover : (univ : Set X) ⊆ ⋃ x : X, Metric.ball x (δ x / 2) := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by linarith [hδpos y])⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x (δ x / 2)) (fun x => Metric.isOpen_ball) hcover
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hFne : (F.image fun x => δ x / 2).Nonempty := by
    have hx₀ : x₀ ∈ ⋃ x ∈ F, Metric.ball x (δ x / 2) := hF (Set.mem_univ x₀)
    obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp hx₀
    exact ⟨δ x / 2, Finset.mem_image.mpr ⟨x, hxF, rfl⟩⟩
  let ε₀ : ℝ := (F.image fun x => δ x / 2).min' hFne
  have hε₀pos : 0 < ε₀ := by
    obtain ⟨x, hxF, hx⟩ := Finset.mem_image.mp (Finset.min'_mem (F.image fun x => δ x / 2) hFne)
    have hx' : ε₀ = δ x / 2 := by simpa only [ε₀] using hx.symm
    rw [hx']
    linarith [hδpos x]
  have hε₀_le (x : X) (hx : x ∈ F) : ε₀ ≤ δ x / 2 :=
    Finset.min'_le (F.image fun x => δ x / 2) (δ x / 2) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hbound (y : X) : μ (Metric.closedBall y ε₀) < c := by
    have hy : y ∈ ⋃ x ∈ F, Metric.ball x (δ x / 2) := hF (Set.mem_univ y)
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp hy
    have hsub : Metric.closedBall y ε₀ ⊆ Metric.closedBall x (δ x) := by
      intro z hz
      rw [Metric.mem_closedBall] at hz ⊢
      have hyx' : dist y x < δ x / 2 := by simpa [Metric.mem_ball, dist_comm] using hyx
      have hε := hε₀_le x hxF
      calc
        dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ ≤ ε₀ + δ x / 2 := add_le_add hz hyx'.le
        _ ≤ δ x / 2 + δ x / 2 := add_le_add_left hε _
        _ = δ x := by ring
    exact lt_of_le_of_lt (measure_mono hsub) (hδsmall x)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn hε₀pos
  refine ⟨ε, ?_, fun x => ?_⟩
  · exact_mod_cast hεpos
  have hsub : Metric.closedBall x (ε : ℝ) ⊆ Metric.closedBall x ε₀ :=
    Metric.closedBall_subset_closedBall hεlt.le
  exact lt_of_le_of_lt (measure_mono hsub) (hbound x)


/-- The three measurable array criteria hold whenever the empirical limit is carried to a
full-support atomless leaf-supported measure by an isometry. -/
lemma coding_criteria_of_measured_isometry {D : RootedDistanceArray} (hD : IsRootedFourPointArray D)
    {g : C(I, ℝ)}
    (ν : ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
    (hlim : Tendsto (rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray)) atTop (𝓝 ν))
    (e : RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray) ≃ᵢ Coding.Space g)
    (hmap : (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))).map e =
      (Coding.mass g : Measure (Coding.Space g)))
    (hno : ∀ x : Coding.Space g, (Coding.mass g : Measure (Coding.Space g)) {x} = 0)
    (hleafMass : (Coding.mass g : Measure (Coding.Space g)) {x | ¬ RealTree.IsLeaf x} = 0)
    (hfull : (Coding.mass g : Measure (Coding.Space g)).IsOpenPosMeasure) :
    QnoAtoms D ∧ QfullSupport D ∧ QleafMass D := by
  have hQno : QnoAtoms D := by
    intro k
    let nodeNonempty : Nonempty (Coding.Space g) := ⟨Coding.projection g 0⟩
    obtain ⟨ε, hεpos, hε⟩ := exists_rat_closedBall_lt_inv
      (X := Coding.Space g) (μ := (Coding.mass g : Measure (Coding.Space g))) hno k
    refine ⟨ε, hεpos, fun q => ?_⟩
    have h1 : liminf (fun n => prefixOpenBallMass D n q ε) atTop =
        liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD q) (ε : ℝ))) atTop := by
      congr 1
      funext n
      exact prefixOpenBallMass_eq hD n q ε
    rw [h1]
    have h2 : liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD q) (ε : ℝ))) atTop ≤
        limsup (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.closedBall (qArc D hD q) (ε : ℝ))) atTop := by
      have hmono : liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
            (Metric.ball (qArc D hD q) (ε : ℝ))) atTop ≤
          liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
            (Metric.closedBall (qArc D hD q) (ε : ℝ))) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n =>
          measure_mono (Metric.ball_subset_closedBall (x := qArc D hD q) (ε := (ε : ℝ))))
      exact hmono.trans Filter.liminf_le_limsup
    have h3 : limsup (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.closedBall (qArc D hD q) (ε : ℝ))) atTop ≤
        (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.closedBall (qArc D hD q) (ε : ℝ)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim Metric.isClosed_closedBall
    have h4 : (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.closedBall (qArc D hD q) (ε : ℝ)) =
        (Coding.mass g : Measure (Coding.Space g))
          (Metric.closedBall (e (qArc D hD q)) (ε : ℝ)) := by
      rw [← hmap, Measure.map_apply e.continuous.measurable Metric.isClosed_closedBall.measurableSet,
        isometryEquiv_preimage_closedBall]
    have h5 : (Coding.mass g : Measure (Coding.Space g))
          (Metric.closedBall (e (qArc D hD q)) (ε : ℝ)) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      hε (e (qArc D hD q))
    exact lt_of_le_of_lt (h2.trans (h3.trans h4.le)) h5
  have hQfull : QfullSupport D := by
    intro p k
    let r : ℚ := 1 / (2 * (k + 1 : ℚ))
    have hrpos : 0 < r := by positivity
    have hrlt : (r : ℝ) < 1 / (k + 1 : ℝ) := by
      have hrval : (r : ℝ) = 1 / (2 * ((k : ℝ) + 1)) := by
        simp only [r]
        push_cast
        ring
      have hk' : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [hrval]
      calc
        1 / (2 * ((k : ℝ) + 1)) = (1 / ((k : ℝ) + 1)) / 2 := by field_simp
        _ < 1 / ((k : ℝ) + 1) := by linarith
    refine ⟨r, hrpos, hrlt, ?_⟩
    let x : Coding.Space g := e (qArc D hD p)
    have h1 : (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD p) (r : ℝ)) ≤
        liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD p) (r : ℝ))) atTop :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim Metric.isOpen_ball
    have h2 : (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD p) (r : ℝ)) =
        (Coding.mass g : Measure (Coding.Space g)) (Metric.ball x (r : ℝ)) := by
      rw [← hmap, Measure.map_apply e.continuous.measurable Metric.isOpen_ball.measurableSet,
        isometryEquiv_preimage_ball]
    have h3 : 0 < (Coding.mass g : Measure (Coding.Space g)) (Metric.ball x (r : ℝ)) :=
      (hfull.open_pos (Metric.ball x (r : ℝ)) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self (by exact_mod_cast hrpos)⟩).bot_lt
    have h4 : liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (Metric.ball (qArc D hD p) (r : ℝ))) atTop ≤
        limsup (fun n => prefixClosedBallMass D n p r) atTop := by
      have hmono : liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
              ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
                Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
            (Metric.ball (qArc D hD p) (r : ℝ))) atTop ≤
          liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
              ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
                Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
            (Metric.closedBall (qArc D hD p) (r : ℝ))) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n =>
          measure_mono (Metric.ball_subset_closedBall (x := qArc D hD p) (ε := (r : ℝ))))
      have heq : limsup (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
              ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
                Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
            (Metric.closedBall (qArc D hD p) (r : ℝ))) atTop =
          limsup (fun n => prefixClosedBallMass D n p r) atTop := by
        congr 1
        funext n
        exact (prefixClosedBallMass_eq hD n p r).symm
      exact (hmono.trans Filter.liminf_le_limsup).trans_eq heq
    have hνball : 0 < (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
        (Metric.ball (qArc D hD p) (r : ℝ)) := by
      rwa [h2]
    exact lt_of_lt_of_le (hνball.trans_le h1) h4
  have hQleaf : QleafMass D := by
    intro j k m
    let Lj : RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray) :=
      rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some j)
    let Lk : RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray) :=
      rootedLabelPoint (⟨D, hD⟩ : RootedFourPointArray) (some k)
    let a : Coding.Space g := e Lj
    let b : Coding.Space g := e Lk
    have hseg_zero : (Coding.mass g : Measure (Coding.Space g)) (RealTree.segment a b) = 0 := by
      have hsub : RealTree.segment a b ⊆ ({a, b} : Set (Coding.Space g)) ∪
          {x | ¬ RealTree.IsLeaf x} := by
        intro x hx
        by_cases hxleaf : RealTree.IsLeaf x
        · left
          rcases hxleaf a b hx with rfl | rfl <;> simp
        · right
          exact hxleaf
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff]
      refine ⟨?_, hleafMass⟩
      rw [Set.insert_eq, measure_union_null_iff]
      exact ⟨hno a, hno b⟩
    have hclosed_tendsto : Tendsto (fun n : ℕ =>
        (Coding.mass g : Measure (Coding.Space g))
          (metricClosedThickSeg a b (1 / (n + 1 : ℝ)))) atTop (𝓝 0) := by
      have hs_meas (n : ℕ) : NullMeasurableSet (metricClosedThickSeg a b (1 / (n + 1 : ℝ)))
          (Coding.mass g : Measure (Coding.Space g)) :=
        (isClosed_metricClosedThickSeg a b _).nullMeasurableSet
      have hs_anti : Antitone (fun n : ℕ => metricClosedThickSeg a b (1 / (n + 1 : ℝ))) := by
        intro m n hmn
        apply metricClosedThickSeg_monotone a b
        have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact one_div_le_one_div_of_le h1 h2
      have hs_fin : ∃ n : ℕ, (Coding.mass g : Measure (Coding.Space g))
          (metricClosedThickSeg a b (1 / (n + 1 : ℝ))) ≠ ∞ :=
        ⟨0, measure_ne_top _ _⟩
      have hlim_int := tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
      rw [metricClosedThickSeg_iInter, hseg_zero] at hlim_int
      exact hlim_int
    have hcpos : (0 : ℝ≥0∞) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by simp
    obtain ⟨n₀, hn₀⟩ := (hclosed_tendsto.eventually (Iio_mem_nhds hcpos)).exists
    let δ : ℚ := 1 / (2 * (n₀ + 1 : ℚ))
    have hδpos : 0 < δ := by positivity
    have hδlt : (δ : ℝ) < 1 / ((n₀ : ℝ) + 1) := by
      have hδval : (δ : ℝ) = 1 / (2 * ((n₀ : ℝ) + 1)) := by
        simp only [δ]
        push_cast
        ring
      have hn' : (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) := by positivity
      rw [hδval]
      calc
        1 / (2 * ((n₀ : ℝ) + 1)) = (1 / ((n₀ : ℝ) + 1)) / 2 := by field_simp
        _ < 1 / ((n₀ : ℝ) + 1) := by linarith
    refine ⟨δ, hδpos, ?_⟩
    have h1 : liminf (fun n => prefixThickSegMass D n j k δ) atTop =
        liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
            ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
              Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (metricThickSeg Lj Lk (δ : ℝ))) atTop := by
      congr 1
      funext n
      exact prefixThickSegMass_eq hD n j k δ
    rw [h1]
    have h2 : liminf (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (metricThickSeg Lj Lk (δ : ℝ))) atTop ≤
        limsup (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (metricThickSeg Lj Lk (δ : ℝ))) atTop := Filter.liminf_le_limsup
    have h3 : limsup (fun n => ((rootedEmpiricalPrefix (⟨D, hD⟩ : RootedFourPointArray) n :
          ProbabilityMeasure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray))) :
            Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (metricThickSeg Lj Lk (δ : ℝ))) atTop ≤
        (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (metricClosedThickSeg Lj Lk (δ : ℝ)) := by
      have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
        (isClosed_metricClosedThickSeg Lj Lk (δ : ℝ))
      refine le_trans ?_ hle
      exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n =>
        measure_mono (metricThickSeg_subset_closed Lj Lk (δ : ℝ)))
    have hν_le : (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
          (metricClosedThickSeg Lj Lk (δ : ℝ)) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      calc
        (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
            (metricClosedThickSeg Lj Lk (δ : ℝ)) ≤
          (ν : Measure (RootedArcCompletion (⟨D, hD⟩ : RootedFourPointArray)))
            (metricClosedThickSeg Lj Lk (1 / ((n₀ : ℝ) + 1))) :=
          measure_mono (metricClosedThickSeg_monotone Lj Lk hδlt.le)
        _ = (Coding.mass g : Measure (Coding.Space g))
            (metricClosedThickSeg a b (1 / ((n₀ : ℝ) + 1))) := by
          rw [← hmap, Measure.map_apply e.continuous.measurable
            (isClosed_metricClosedThickSeg a b _).measurableSet,
            isometryEquiv_preimage_metricClosedThickSeg]
        _ < _ := hn₀
    exact (h2.trans h3).trans_lt hν_le
  exact ⟨hQno, hQfull, hQleaf⟩

/-- Almost surely under the Brownian coding law, the three criteria hold for the coding array. -/
theorem ae_coding_criteria :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      QnoAtoms (codingArray z) ∧ QfullSupport (codingArray z) ∧ QleafMass (codingArray z) := by
  have hmass : ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))),
      (∀ x : Coding.Space (codedExcursion z.1),
        (Coding.mass (codedExcursion z.1) : Measure (Coding.Space (codedExcursion z.1))) {x} = 0) ∧
      (Coding.mass (codedExcursion z.1) : Measure (Coding.Space (codedExcursion z.1)))
        {x | ¬ RealTree.IsLeaf x} = 0 := by
    have hmap := (measurePreserving_fst
      (μ := (VervaatBridge.law : Measure C(I, ℝ)))
      (ν := (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))))).map_eq
    have h1 : ∀ᵐ e ∂((VervaatBridge.law : Measure C(I, ℝ)).prod
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))).map Prod.fst,
        (∀ x : Coding.Space (codedExcursion e),
          (Coding.mass (codedExcursion e) : Measure (Coding.Space (codedExcursion e))) {x} = 0) ∧
        (Coding.mass (codedExcursion e) : Measure (Coding.Space (codedExcursion e)))
          {x | ¬ RealTree.IsLeaf x} = 0 := by
      simpa only [hmap] using ae_vervaat_mass_properties
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with z hz
    exact hz
  filter_upwards [ae_codingArray_recovery_GH, hmass] with z hrec hm
  obtain ⟨hgood, hclass⟩ := hrec
  obtain ⟨hD, ν, e, hlim, hmap, -⟩ := codingArray_recovery_measured_isometry hgood hclass
  exact coding_criteria_of_measured_isometry hD ν hlim e hmap hm.1 hm.2
    (isOpenPosMeasure_coding_mass _)


end CutTreeMass

open CutTreeMass

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Under a Brownian cut-rain source, the mass measure of the routed cut-tree is almost surely
atomless, has full support, and is carried by the leaves. -/
theorem ae_cutTree_mass_properties (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
        ((routedCutTree (e ω) (v ω) (points ω)).ν :
          Measure (CutTreeCarrier (e ω) (v ω) (points ω))) {x} = 0) ∧
      (∀ U : Set (CutTreeCarrier (e ω) (v ω) (points ω)), IsOpen U → U.Nonempty →
        0 < ((routedCutTree (e ω) (v ω) (points ω)).ν :
          Measure (CutTreeCarrier (e ω) (v ω) (points ω))) U) ∧
      (((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω))) {x | ¬ RealTree.IsLeaf x} = 0) := by
  have hcrit : ∀ᵐ ω ∂(P : Measure Ω),
      QnoAtoms (brownianCutDistanceArray (e ω) (v ω) (points ω)) ∧
        QfullSupport (brownianCutDistanceArray (e ω) (v ω) (points ω)) ∧
        QleafMass (brownianCutDistanceArray (e ω) (v ω) (points ω)) :=
    ae_of_ae_coding
      (measurableSet_QnoAtoms.inter (measurableSet_QfullSupport.inter measurableSet_QleafMass))
      hP ae_coding_criteria
  filter_upwards [hcrit, ae_brownianCutTree_reconstructionGood hP, ae_cutTree_labels_dense hP]
    with ω hcritω hgood hdense
  let A : RootedFourPointArray := cutArray (e ω) (v ω) (points ω)
  let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
  obtain ⟨hD₀, _⟩ := hgood.1
  have hcut : A = (⟨D, hD₀⟩ : RootedFourPointArray) :=
    cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD₀
  have hAd : A.distance = D := by
    rw [hcut]
  have hcritA : QnoAtoms A.distance ∧ QfullSupport A.distance ∧ QleafMass A.distance := by
    rw [hAd]
    exact hcritω
  have hlim : Tendsto (rootedEmpiricalPrefix A) atTop
      (𝓝 (cutTreeMeasure (e ω) (v ω) (points ω))) :=
    tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good (e ω) (v ω) (points ω) hgood
  have hreal : RealTree.IsRealTree (RootedArcCompletion A) :=
    isRealTree_rootedArcCompletion (A := A)
  have hdenseA : DenseRange (fun i : ℕ => rootedLabelPoint A (some i)) := hdense
  have hno := noAtoms_of_QnoAtoms (D := A.distance) (hD := A.isFourPoint)
    (cutTreeMeasure (e ω) (v ω) (points ω)) hlim hcritA.1
  have hfull := fullSupport_of_QfullSupport (D := A.distance) (hD := A.isFourPoint)
    (cutTreeMeasure (e ω) (v ω) (points ω)) hlim hcritA.2.1
  have hleaf := leafMass_of_QleafMass (D := A.distance) (hD := A.isFourPoint)
    (cutTreeMeasure (e ω) (v ω) (points ω)) hlim hreal hdenseA hcritA.2.2
  exact ⟨hno, hfull, hleaf⟩

/-- Almost surely, the mass measure of the routed cut-tree is atomless. -/
theorem ae_cutTree_noAtoms (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ x, ((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω))) {x} = 0 := by
  filter_upwards [ae_cutTree_mass_properties hP] with ω h
  exact h.1

/-- Almost surely, the mass measure of the routed cut-tree has full support. -/
theorem ae_cutTree_fullSupport (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ U : Set (CutTreeCarrier (e ω) (v ω) (points ω)), IsOpen U → U.Nonempty →
        0 < ((routedCutTree (e ω) (v ω) (points ω)).ν :
          Measure (CutTreeCarrier (e ω) (v ω) (points ω))) U := by
  filter_upwards [ae_cutTree_mass_properties hP] with ω h
  exact h.2.1

/-- Almost surely, the mass measure of the routed cut-tree is carried by the leaves. -/
theorem ae_cutTree_leafMass (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω))) {x | ¬ RealTree.IsLeaf x} = 0) := by
  filter_upwards [ae_cutTree_mass_properties hP] with ω h
  exact h.2.2

end MainTheorems


end AdditiveCoalescentCoupling
