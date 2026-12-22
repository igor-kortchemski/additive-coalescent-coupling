module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Nodes.SourceCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.TripleCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockLaw
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockZero
public import AdditiveCoalescentCoupling.Nodes.CutSideImage
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.CutRecords
public import AdditiveCoalescentCoupling.Nodes.CutHalfRouting
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.CarrierBridge
public import AdditiveCoalescentCoupling.Nodes.CutComponents
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawArcs
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawConditional
public import BGW.Fragmentation.BrownianCutTree
public import BGW.ContinuumTrees.RootedSampledReconstruction
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Logic.Equiv.Basic

/-!
# Decoding first separations, side masses and survivors from the observation counts (B10c, C1--C3)

This file defines the observation-level quantities used by the B10c decoder and identifies them
almost surely with the cut-tree quantities:

* C1: the first separations `s_o(i,j)` read from the counts `N_ij(q)` and side membership;
* C2: the side masses `M_o(k, t)` read as empirical frequencies;
* C3: the minimum-count survivor test `Q_o(i, s, n, k)`, its measurability, and its invariance
  under finitely supported permutations of the positive labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open BGW.Fragmentation.BrownianCutDistanceLaw
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CountDecoder

/-! ## Observation-level definitions -/

/-- The count coordinate `N_ij(q)` of an observation. -/
def obsCount (o : Observation) (i j : ℕ) (q : ℚ≥0) : ℝ≥0∞ :=
  o.2 i j q

/-- The distance coordinate `D_ij` of an observation. -/
def obsDist (o : Observation) (i j : ℕ) : ℝ :=
  o.1 i j

/-- The first separation `s_o(i,j)` read from the count coordinates: the infimum of the rational
horizons `q ≥ 0` with positive count `N_ij(q) > 0`, and `⊤` if there is none. -/
noncomputable def obsSep (o : Observation) (i j : ℕ) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0, if 0 < o.2 i j q then ((q : ℚ≥0) : ℝ≥0∞) else ⊤

/-- The empirical frequency of positive labels `L (r+1)` whose separation from label `k` is
strictly greater than `t`, averaged over the first `n+1` positive labels. -/
noncomputable def sideFreq (o : Observation) (k : ℕ) (t : ℝ≥0∞) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range (n + 1),
    if t < obsSep o k (r + 1) then (1 : ℝ) else 0

/-- The decoded real side mass `M_o(k, t)`, as the limsup of the empirical frequencies. -/
noncomputable def sideMassReal (o : Observation) (k : ℕ) (t : ℝ≥0∞) : ℝ :=
  limsup (fun n => sideFreq o k t n) atTop

/-- The decoded side mass `M_o(k, t)` in `ℝ≥0∞`. -/
noncomputable def sideMassObs (o : Observation) (k : ℕ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (sideMassReal o k t)

/-- The minimum crossing count over positive pairs `(k', m')` with `k'` strictly on the `i`-side
of level `s` and `m'` at level `s`. -/
noncomputable def minCrossCount (o : Observation) (i : ℕ) (s : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨅ p : ℕ × ℕ,
    if 0 < p.1 ∧ 0 < p.2 ∧ s < obsSep o i p.1 ∧ obsSep o i p.2 = s then
      obsCount o p.1 p.2 (n : ℚ≥0)
    else ⊤

/-- The observable survivor test `Q_o(i, s, n, k)`: `k` is positive and strictly on the `i`-side
of level `s`, and some positive label `m` at level `s` has minimal crossing count `N_{km}(n)`. -/
noncomputable def obsSurvivorTest (o : Observation) (i : ℕ) (s : ℝ≥0∞) (n k : ℕ) : Prop :=
  0 < k ∧ s < obsSep o i k ∧
    ∃ m : ℕ, 0 < m ∧ obsSep o i m = s ∧
      obsCount o k m (n : ℚ≥0) = minCrossCount o i s n

/-- Reindex an observation by a permutation of labels. -/
def permObservation (π : Equiv.Perm ℕ) (o : Observation) : Observation :=
  (fun i j => o.1 (π i) (π j), fun i j q => o.2 (π i) (π j) q)

/-! ## Measurability of the observation-level quantities -/

theorem measurable_obsCount (i j : ℕ) (q : ℚ≥0) :
    Measurable (fun o : Observation => obsCount o i j q) := by
  unfold obsCount
  exact (measurable_pi_apply q).comp
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_obsDist (i j : ℕ) :
    Measurable (fun o : Observation => obsDist o i j) := by
  unfold obsDist
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)


private theorem measurableSet_const_prop {α : Type*} [MeasurableSpace α] (P : Prop) :
    MeasurableSet {_x : α | P} := by
  by_cases h : P <;> simp [h]

theorem measurable_obsSep (i j : ℕ) :
    Measurable (fun o : Observation => obsSep o i j) := by
  unfold obsSep
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_obsCount i j q))
    measurable_const measurable_const

theorem measurable_sideFreq_joint (k n : ℕ) :
    Measurable (fun p : Observation × ℝ≥0∞ => sideFreq p.1 k p.2 n) := by
  unfold sideFreq
  apply Measurable.mul measurable_const
  apply Finset.measurable_sum
  intro r _
  exact Measurable.ite
    (measurableSet_lt measurable_snd ((measurable_obsSep k (r + 1)).comp measurable_fst))
    measurable_const measurable_const

theorem measurable_sideFreq (k : ℕ) (t : ℝ≥0∞) (n : ℕ) :
    Measurable (fun o : Observation => sideFreq o k t n) :=
  (measurable_sideFreq_joint k n).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Observation => t))

theorem measurable_sideMassReal_joint (k : ℕ) :
    Measurable (fun p : Observation × ℝ≥0∞ => sideMassReal p.1 k p.2) := by
  unfold sideMassReal
  exact Measurable.limsup fun n => measurable_sideFreq_joint k n

theorem measurable_sideMassReal (k : ℕ) (t : ℝ≥0∞) :
    Measurable (fun o : Observation => sideMassReal o k t) := by
  have h : (fun p : Observation × ℝ≥0∞ => sideMassReal p.1 k p.2) ∘
      (fun o : Observation => (o, t)) = fun o : Observation => sideMassReal o k t := rfl
  rw [← h]
  exact (measurable_sideMassReal_joint k).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Observation => t))

theorem measurable_sideMassObs_joint (k : ℕ) :
    Measurable (fun p : Observation × ℝ≥0∞ => sideMassObs p.1 k p.2) :=
  ENNReal.measurable_ofReal.comp (measurable_sideMassReal_joint k)

theorem measurable_sideMassObs (k : ℕ) (t : ℝ≥0∞) :
    Measurable (fun o : Observation => sideMassObs o k t) := by
  have h : (fun p : Observation × ℝ≥0∞ => sideMassObs p.1 k p.2) ∘
      (fun o : Observation => (o, t)) = fun o : Observation => sideMassObs o k t := rfl
  rw [← h]
  exact (measurable_sideMassObs_joint k).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Observation => t))

theorem measurable_minCrossCount_joint (i n : ℕ) :
    Measurable (fun p : Observation × ℝ≥0∞ => minCrossCount p.1 i p.2 n) := by
  unfold minCrossCount
  apply Measurable.iInf
  intro q
  classical
  have h1 : MeasurableSet {_x : Observation × ℝ≥0∞ | 0 < q.1} :=
    measurableSet_const_prop _
  have h2 : MeasurableSet {_x : Observation × ℝ≥0∞ | 0 < q.2} :=
    measurableSet_const_prop _
  have h3 : MeasurableSet {p : Observation × ℝ≥0∞ | p.2 < obsSep p.1 i q.1} :=
    measurableSet_lt measurable_snd ((measurable_obsSep i q.1).comp measurable_fst)
  have h4 : MeasurableSet {p : Observation × ℝ≥0∞ | obsSep p.1 i q.2 = p.2} :=
    measurableSet_eq_fun ((measurable_obsSep i q.2).comp measurable_fst) measurable_snd
  exact Measurable.ite (h1.inter (h2.inter (h3.inter h4)))
    ((measurable_obsCount q.1 q.2 (n : ℚ≥0)).comp measurable_fst)
    measurable_const

theorem measurableSet_obsSurvivorTest_joint (i n k : ℕ) :
    MeasurableSet {p : Observation × ℝ≥0∞ | obsSurvivorTest p.1 i p.2 n k} := by
  classical
  unfold obsSurvivorTest
  have hk : MeasurableSet {_x : Observation × ℝ≥0∞ | 0 < k} :=
    measurableSet_const_prop _
  have h1 : MeasurableSet {p : Observation × ℝ≥0∞ | p.2 < obsSep p.1 i k} :=
    measurableSet_lt measurable_snd ((measurable_obsSep i k).comp measurable_fst)
  refine hk.inter (h1.inter ?_)
  change MeasurableSet {p : Observation × ℝ≥0∞ |
    ∃ m : ℕ, 0 < m ∧ obsSep p.1 i m = p.2 ∧
      obsCount p.1 k m (n : ℚ≥0) = minCrossCount p.1 i p.2 n}
  have hex : {p : Observation × ℝ≥0∞ |
      ∃ m : ℕ, 0 < m ∧ obsSep p.1 i m = p.2 ∧
        obsCount p.1 k m (n : ℚ≥0) = minCrossCount p.1 i p.2 n} =
      ⋃ m : ℕ, {p : Observation × ℝ≥0∞ |
        0 < m ∧ obsSep p.1 i m = p.2 ∧
          obsCount p.1 k m (n : ℚ≥0) = minCrossCount p.1 i p.2 n} := by
    ext p
    simp
  rw [hex]
  apply MeasurableSet.iUnion
  intro m
  have hm : MeasurableSet {_x : Observation × ℝ≥0∞ | 0 < m} :=
    measurableSet_const_prop _
  have h2 : MeasurableSet {p : Observation × ℝ≥0∞ | obsSep p.1 i m = p.2} :=
    measurableSet_eq_fun ((measurable_obsSep i m).comp measurable_fst) measurable_snd
  have h3 : MeasurableSet {p : Observation × ℝ≥0∞ |
      obsCount p.1 k m (n : ℚ≥0) = minCrossCount p.1 i p.2 n} :=
    measurableSet_eq_fun ((measurable_obsCount k m (n : ℚ≥0)).comp measurable_fst)
      (measurable_minCrossCount_joint i n)
  exact hm.inter (h2.inter h3)

theorem measurableSet_obsSurvivorTest (i : ℕ) (s : ℝ≥0∞) (n k : ℕ) :
    MeasurableSet {o : Observation | obsSurvivorTest o i s n k} :=
  (measurableSet_obsSurvivorTest_joint i n k).preimage
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Observation => s))

theorem measurableSet_obsSurvivorTest_graph (i : ℕ) (s : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {p : Observation × ℕ | obsSurvivorTest p.1 i s n p.2} := by
  have h : {p : Observation × ℕ | obsSurvivorTest p.1 i s n p.2} =
      ⋃ k : ℕ, {o : Observation | obsSurvivorTest o i s n k} ×ˢ ({k} : Set ℕ) := by
    ext p
    simp
  rw [h]
  exact MeasurableSet.iUnion fun k =>
    (measurableSet_obsSurvivorTest i s n k).prod (measurableSet_singleton k)

theorem measurable_obsSurvivorTestSet (i : ℕ) (s : ℝ≥0∞) (n : ℕ) :
    Measurable (fun o : Observation => {k : ℕ | obsSurvivorTest o i s n k}) := by
  rw [measurable_set_iff]
  intro k
  exact measurableSet_setOfPred.mp (measurableSet_obsSurvivorTest i s n k)


/-! ## Lattice and geometric helpers -/

/-- For any `s : ℝ≥0∞`, the infimum of the rationals `q ≥ s` is `s`. -/
private theorem iInf_rat_ge_eq (s : ℝ≥0∞) :
    (⨅ q : ℚ≥0, if s ≤ ((q : ℚ≥0) : ℝ≥0∞) then ((q : ℚ≥0) : ℝ≥0∞) else ⊤) = s := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨q, hq0, hsq, hq_lt⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    let q' : ℚ≥0 := ⟨q, hq0⟩
    have hq' : ((q' : ℚ≥0) : ℝ≥0∞) = (Real.toNNReal q : ℝ≥0∞) := by
      have hcoe : (q' : ℝ≥0) = Real.toNNReal q := by
        apply NNReal.coe_injective
        change (q' : ℝ) = (Real.toNNReal q : ℝ)
        rw [Real.coe_toNNReal', max_eq_left (Rat.cast_nonneg.mpr hq0)]
        rfl
      calc
        ((q' : ℚ≥0) : ℝ≥0∞) = ((q' : ℝ≥0) : ℝ≥0∞) := rfl
        _ = (Real.toNNReal q : ℝ≥0∞) := by rw [hcoe]
    have hi_le : (⨅ q : ℚ≥0,
        if s ≤ ((q : ℚ≥0) : ℝ≥0∞) then ((q : ℚ≥0) : ℝ≥0∞) else ⊤) ≤
        (if s ≤ ((q' : ℚ≥0) : ℝ≥0∞) then ((q' : ℚ≥0) : ℝ≥0∞) else ⊤) := iInf_le _ q'
    rw [hq'] at hi_le
    simp only [hsq.le, ↓reduceIte] at hi_le
    exact not_lt_of_ge hi_le hq_lt
  · apply le_iInf
    intro q
    by_cases h : s ≤ ((q : ℚ≥0) : ℝ≥0∞)
    · simp [h]
    · simp [h]

/-- The first separation of a point from itself is `⊤`. -/
private theorem firstSeparation_self {X : Type*} [MetricSpace X] (P : ℝ → Set X) (x : X) :
    firstSeparation P x x = ⊤ := by
  unfold firstSeparation separationTimes
  simp

/-- The first separation read from the rational count coordinates equals the frozen first
separation, given the closed-horizon characterization of the latter. -/
theorem obsSep_eq_firstSeparation_of_iff
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) (i j : ℕ)
    (hiff : ∀ s : ℝ≥0,
      firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (crtMark f u i) (crtMark f u j)) (cutSet f u p s)) :
    obsSep (sourceTripleCode f u p) i j =
      firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) := by
  classical
  let o := sourceTripleCode f u p
  let g := codedExcursion f
  let h4 := Coding.fourPoint g
  let hseg := fun a b : CRT f => (Coding.isRealTree g a b).1
  have hcount : ∀ q : ℚ≥0,
      o.2 i j q = arcCount f u p (markTime u i) (markTime u j) (q : ℝ) := by
    intro q
    have h := TripleCodeMeasurable.rainMeasure_segment f u p i j q
    simpa [o, sourceTripleCode, observe, crtMark] using h
  have hzero : ∀ q : ℚ≥0,
      0 < o.2 i j q ↔
        firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) ≤ (q : ℝ≥0∞) := by
    intro q
    have hq : 0 < o.2 i j q ↔
        ¬ Disjoint (RealTree.segment (crtMark f u i) (crtMark f u j))
          (cutSet f u p (q : ℝ)) := by
      rw [hcount q]
      unfold arcCount
      have hproj : arcStrip (Coding.projection g (markTime u i))
          (Coding.projection g (markTime u j)) (q : ℝ) =
          arcStrip (crtMark f u i) (crtMark f u j) (q : ℝ) := by
        rw [projection_markTime, projection_markTime]
      rw [hproj]
      have hz := geomMeasure_arcStrip_eq_zero_iff h4 hseg (codedMarks f u) p
        (crtMark f u i) (crtMark f u j) (q : ℝ)
      rw [pos_iff_ne_zero, ne_eq, hz]
      rfl
    have hr : firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) ≤ (q : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (crtMark f u i) (crtMark f u j))
          (cutSet f u p (q : ℝ)) :=
      hiff ((q : ℚ≥0) : ℝ≥0)
    exact hq.trans hr.symm
  calc
    obsSep o i j = ⨅ q : ℚ≥0,
        if firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) ≤ (q : ℝ≥0∞)
        then ((q : ℚ≥0) : ℝ≥0∞) else ⊤ := by
      unfold obsSep
      apply iInf_congr
      intro q
      by_cases h : 0 < o.2 i j q
      · have hp : firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) ≤
            (q : ℝ≥0∞) := (hzero q).mp h
        simp [h, hp]
      · have hp : ¬ firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) ≤
            (q : ℝ≥0∞) := fun hp => h ((hzero q).mpr hp)
        simp [h, hp]
    _ = firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) := iInf_rat_ge_eq _

/-- Almost surely, the decoded first separation equals the frozen separation. -/
theorem ae_obsSep_eq_separation
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ,
      obsSep (sourceTripleCode (e ω) (v ω) (points ω)) i j =
        separation (e ω) (v ω) (points ω) i j := by
  filter_upwards [ae_brownianFirstSeparation_le_iff hP] with ω hω i j
  exact obsSep_eq_firstSeparation_of_iff (e ω) (v ω) (points ω) i j (fun s => hω i j s)

/-- Almost surely, the diagonal decoded first separations are `⊤`. -/
theorem ae_obsSep_self
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      obsSep (sourceTripleCode (e ω) (v ω) (points ω)) i i = ⊤ := by
  filter_upwards [ae_obsSep_eq_separation hP] with ω hω i
  rw [hω i i]
  exact firstSeparation_self _ _


/-! ## Geometric lemmas for rain counts on segments -/

/-- A valid slab atom at time at most `T` is a cutpoint at time `T`. -/
private theorem valid_slab_atom_mem_cutSet
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    {q : RainSlab} {i : Fin (p q).1} {T : ℝ≥0}
    (hvalid : 0 < ((p q).2 i).1 ∧ ((p q).2 i).1 ≤ 1 ∧ 0 < ((p q).2 i).2 ∧
      ((p q).2 i).2 < 1 ∧ 0 < (q.2.2 : ℝ) + ((p q).2 i).2 ∧
      (q.2.2 : ℝ) + ((p q).2 i).2 < sampledStickSequence (codedMarks f u) q.1)
    (htime : ((⟨(q.2.1 : ℝ) + ((p q).2 i).1,
      add_nonneg (Nat.cast_nonneg _) ((p q).2 i).1.2⟩ : ℝ≥0) : ℝ) ≤ (T : ℝ)) :
    realizedCutPoint (Coding.fourPoint (codedExcursion f))
      (fun a b => (Coding.isRealTree (codedExcursion f) a b).1)
      (codedMarks f u) q.1 ((q.2.2 : ℝ) + ((p q).2 i).2) ∈ cutSet f u p (T : ℝ) := by
  classical
  let g := codedExcursion f
  let h4 := Coding.fourPoint g
  let hseg := fun a b : CRT f => (Coding.isRealTree g a b).1
  let x := codedMarks f u
  let time : ℝ≥0 := ⟨(q.2.1 : ℝ) + ((p q).2 i).1,
    add_nonneg (Nat.cast_nonneg _) ((p q).2 i).1.2⟩
  let z := realizedCutPoint h4 hseg x q.1 ((q.2.2 : ℝ) + ((p q).2 i).2)
  have hmeas : MeasurableSet {r : ℝ≥0 × CRT f | (r.1 : ℝ) ≤ (T : ℝ) ∧ r.2 = z} :=
    (measurableSet_le (show Measurable (fun r : ℝ≥0 × CRT f => (r.1 : ℝ)) by fun_prop)
      measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  change z ∈ geometricRain h4 hseg x p (T : ℝ)
  rw [mem_geometricRain_iff]
  change geometricRainMeasure h4 hseg x p
    {r : ℝ≥0 × CRT f | (r.1 : ℝ) ≤ (T : ℝ) ∧ r.2 = z} ≠ 0
  rw [geometricRainMeasure_apply h4 hseg x p _ hmeas]
  intro hzero
  have hq0 := (ENNReal.tsum_eq_zero.mp hzero) q
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp hq0 i
    (Finset.mem_univ i)
  have hmem : (time, z) ∈ {r : ℝ≥0 × CRT f | r.1 ≤ T ∧ r.2 = z} :=
    ⟨by exact_mod_cast htime, rfl⟩
  have hvalid' : 0 < ((p q).2 i).1 ∧ ((p q).2 i).1 ≤ 1 ∧ 0 < ((p q).2 i).2 ∧
      ((p q).2 i).2 < 1 ∧ 0 < (q.2.2 : ℝ) + ((p q).2 i).2 ∧
      (q.2.2 : ℝ) + ((p q).2 i).2 < sampledStickSequence x q.1 := hvalid
  simp [hvalid'] at hi0
  exact hi0 hmem

/-- The rain measure of a time strip over a measurable set is zero exactly when the set avoids
the cutpoints up to that time. -/
theorem rainMeasure_prod_eq_zero_iff_disjoint
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    {T : ℝ≥0} {S : Set (CRT f)} (hS : MeasurableSet S) :
    rainMeasure f u p (Iic T ×ˢ S) = 0 ↔ Disjoint S (cutSet f u p (T : ℝ)) := by
  classical
  let g := codedExcursion f
  let h4 := Coding.fourPoint g
  let hseg := fun a b : CRT f => (Coding.isRealTree g a b).1
  let x := codedMarks f u
  have hmeas : MeasurableSet (Iic T ×ˢ S) := measurableSet_Iic.prod hS
  constructor
  · intro h0
    rw [Set.disjoint_left]
    intro z hzS hzK
    have hne : geometricRainMeasure h4 hseg x p
        {r : ℝ≥0 × CRT f | (r.1 : ℝ) ≤ (T : ℝ) ∧ r.2 = z} ≠ 0 :=
      (mem_geometricRain_iff h4 hseg x p (T : ℝ) z).mp hzK
    have hsub : {r : ℝ≥0 × CRT f | (r.1 : ℝ) ≤ (T : ℝ) ∧ r.2 = z} ⊆ Iic T ×ˢ S := by
      intro r hr
      exact ⟨by simpa using hr.1, hr.2 ▸ hzS⟩
    have hle : geometricRainMeasure h4 hseg x p
        {r : ℝ≥0 × CRT f | (r.1 : ℝ) ≤ (T : ℝ) ∧ r.2 = z} ≤
        geometricRainMeasure h4 hseg x p (Iic T ×ˢ S) := measure_mono hsub
    change rainMeasure f u p (Iic T ×ˢ S) = 0 at h0
    rw [h0] at hle
    exact hne (le_antisymm hle bot_le)
  · intro hdisj
    change geometricRainMeasure h4 hseg x p (Iic T ×ˢ S) = 0
    rw [geometricRainMeasure_apply h4 hseg x p (Iic T ×ˢ S) hmeas]
    rw [ENNReal.tsum_eq_zero]
    intro q
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)]
    intro i _
    dsimp only
    by_cases hv : 0 < ((p q).2 i).1 ∧ ((p q).2 i).1 ≤ 1 ∧
        0 < ((p q).2 i).2 ∧ ((p q).2 i).2 < 1 ∧
        0 < (q.2.2 : ℝ) + ((p q).2 i).2 ∧
        (q.2.2 : ℝ) + ((p q).2 i).2 < sampledStickSequence x q.1
    · rw [ite_eq_left hv]
      by_contra hne
      have hmem : ((⟨(q.2.1 : ℝ) + ((p q).2 i).1,
          add_nonneg (Nat.cast_nonneg _) ((p q).2 i).1.2⟩ : ℝ≥0),
          realizedCutPoint h4 hseg x q.1 ((q.2.2 : ℝ) + ((p q).2 i).2)) ∈ Iic T ×ˢ S := by
        by_contra hnot
        simp [Set.indicator] at hne
        exact hnot hne
      have htime : ((⟨(q.2.1 : ℝ) + ((p q).2 i).1,
          add_nonneg (Nat.cast_nonneg _) ((p q).2 i).1.2⟩ : ℝ≥0) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast hmem.1
      exact Set.disjoint_left.mp hdisj hmem.2
        (valid_slab_atom_mem_cutSet f u p hv htime)
    · exact ite_eq_right_iff.mpr (fun h => (hv h).elim)

/-- A punctured half-segment carries no rain up to time `n` exactly when its sample survives near
`c` until time `n`. -/
theorem rainMeasure_punctured_segment_eq_zero_iff
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (x c : CRT f) (n : ℕ) :
    rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ (RealTree.segment x c \ {c})) = 0 ↔
      SurvivesNear f u p c x (n : ℝ) := by
  have h := rainMeasure_prod_eq_zero_iff_disjoint f u p (T := (n : ℝ≥0))
    ((RealTree.measurableSet_segment x c).diff (measurableSet_singleton c))
  rw [show ((n : ℝ≥0) : ℝ) = (n : ℝ) from NNReal.coe_natCast n] at h
  exact h

/-- Two subsegments at a point of a segment meet only at that point. -/
theorem segment_inter_eq_singleton {X : Type*} [MetricSpace X]
    {x y c : X} (hc : c ∈ RealTree.segment x y) :
    RealTree.segment x c ∩ RealTree.segment c y = {c} := by
  ext z
  constructor
  · intro ⟨hz1, hz2⟩
    rw [Set.mem_singleton_iff]
    rw [RealTree.mem_segment_iff] at hc hz1 hz2
    have hzc : dist z c = dist c z := dist_comm z c
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    have hzero : dist z c = 0 := by
      have h2 : 2 * dist z c ≤ 0 := by linarith
      have hnonneg : 0 ≤ dist z c := dist_nonneg
      linarith
    exact dist_eq_zero.mp hzero
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨RealTree.right_mem_segment x c, RealTree.left_mem_segment c y⟩

/-- Additive decomposition of the rain count on a segment at a point `c` of the segment into the
atom count at `c` and the two punctured half-segment counts. -/
theorem rainMeasure_segment_decomp
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (ht : RealTree.IsRealTree (CRT f)) {x y c : CRT f}
    (hc : c ∈ RealTree.segment x y) (n : ℕ) :
    rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ RealTree.segment x y) =
      rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ {c}) +
      rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ (RealTree.segment x c \ {c})) +
      rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ (RealTree.segment y c \ {c})) := by
  classical
  let A : Set (ℝ≥0 × CRT f) := Iic (n : ℝ≥0) ×ˢ {c}
  let B : Set (ℝ≥0 × CRT f) := Iic (n : ℝ≥0) ×ˢ (RealTree.segment x c \ {c})
  let C : Set (ℝ≥0 × CRT f) := Iic (n : ℝ≥0) ×ˢ (RealTree.segment y c \ {c})
  have hsplit : RealTree.segment x y =
      insert c ((RealTree.segment x c \ {c}) ∪ (RealTree.segment y c \ {c})) := by
    rw [segment_split ht hc]
    ext z
    constructor
    · intro hz
      rcases hz with hzx | hzy
      · by_cases hzc : z = c
        · exact Or.inl hzc
        · exact Or.inr (Or.inl ⟨hzx, hzc⟩)
      · have hzy' : z ∈ RealTree.segment y c := by
          simpa [RealTree.segment_comm] using hzy
        by_cases hzc : z = c
        · exact Or.inl hzc
        · exact Or.inr (Or.inr ⟨hzy', hzc⟩)
    · intro hz
      rcases hz with hz | hzB | hzC
      · rw [hz]
        exact Or.inl (RealTree.right_mem_segment x c)
      · exact Or.inl hzB.1
      · have hzC' : z ∈ RealTree.segment c y := by
          simpa [RealTree.segment_comm] using hzC.1
        exact Or.inr hzC'
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact hzB.2.2 hzA.2
  have hdisjAC : Disjoint A C := by
    rw [Set.disjoint_left]
    intro z hzA hzC
    exact hzC.2.2 hzA.2
  have hdisjBC : Disjoint B C := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have hzB' : z.2 ∈ RealTree.segment x c := hzB.2.1
    have hzC' : z.2 ∈ RealTree.segment c y := by
      simpa [RealTree.segment_comm] using hzC.2.1
    have hinter : z.2 ∈ RealTree.segment x c ∩ RealTree.segment c y := ⟨hzB', hzC'⟩
    rw [segment_inter_eq_singleton hc] at hinter
    exact hzB.2.2 hinter
  have hmeasA : MeasurableSet A := measurableSet_Iic.prod (measurableSet_singleton c)
  have hmeasB : MeasurableSet B := measurableSet_Iic.prod
    ((RealTree.measurableSet_segment x c).diff (measurableSet_singleton c))
  have hmeasC : MeasurableSet C := measurableSet_Iic.prod
    ((RealTree.measurableSet_segment y c).diff (measurableSet_singleton c))
  have hdisjABC : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_union_left]
    exact ⟨hdisjAC, hdisjBC⟩
  have hprod : Iic (n : ℝ≥0) ×ˢ RealTree.segment x y = A ∪ B ∪ C := by
    rw [hsplit]
    ext p
    simp only [A, B, C, Set.mem_union, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp1, hp2 | hp2 | hp2⟩
      · exact Or.inl (Or.inl ⟨hp1, hp2⟩)
      · exact Or.inl (Or.inr ⟨hp1, hp2⟩)
      · exact Or.inr ⟨hp1, hp2⟩
    · intro h
      rcases h with (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩) | ⟨hp1, hp2⟩
      · exact ⟨hp1, Or.inl hp2⟩
      · exact ⟨hp1, Or.inr (Or.inl hp2)⟩
      · exact ⟨hp1, Or.inr (Or.inr hp2)⟩
  rw [hprod, measure_union hdisjABC hmeasC, measure_union hdisjAB hmeasB]


/-! ## C1: clock at label meets and side membership -/

/-- Almost surely, the clock at the initial target `L 0` is infinite. -/
theorem ae_cutTree_zero_label_clock_eq_top
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (routedCutTree (e ω) (v ω) (points ω)).τ
        (cutLabel (e ω) (v ω) (points ω) 0) = ⊤ := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP,
    CutTreeClock.ae_cutTree_meet_zero_clock hP] with ω hb ha hzero
  let f := e ω
  let u := v ω
  let p := points ω
  let T := routedCutTree f u p
  let L := cutLabel f u p
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  apply iSup_le
  intro n
  obtain ⟨k, -, hdisj⟩ := exists_distinct_near_label hb ha 0 n
  have hsep_gt : (n : ℝ≥0∞) < separation f u p 0 (k + 1) := by
    have hle : ¬ separation f u p 0 (k + 1) ≤ (n : ℝ≥0∞) := fun hle =>
      (hb.first_sep 0 (k + 1) (n : ℝ≥0)).mp hle hdisj
    simpa using not_le.mp hle
  have hclock_le : separation f u p 0 (k + 1) ≤ T.τ (L 0) := by
    calc
      separation f u p 0 (k + 1) = T.τ (meet T.root (L 0) (L (k + 1))) := (hzero k).symm
      _ ≤ T.τ (L 0) := hb.clock_mono _ _ (meet_le_left hb.tree T.root (L 0) (L (k + 1)))
  exact le_of_lt (lt_of_lt_of_le hsep_gt hclock_le)

/-- Almost surely, the clock at every label (including label zero) is infinite. -/
theorem ae_cutTree_label_clock_eq_top
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      (routedCutTree (e ω) (v ω) (points ω)).τ
        (cutLabel (e ω) (v ω) (points ω) i) = ⊤ := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP,
    ae_cutTree_zero_label_clock_eq_top hP] with ω hb ha h0 i
  cases i with
  | zero => exact h0
  | succ i => exact clock_positive_label_eq_top hb ha i

/-- Almost surely, the decoded first separation is the meet clock at every pair of labels,
including the diagonal and the initial target. -/
theorem ae_obsSep_eq_meet_clock
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i k : ℕ,
      obsSep (sourceTripleCode (e ω) (v ω) (points ω)) i k =
        (routedCutTree (e ω) (v ω) (points ω)).τ
          (meet (cutTreeRoot (e ω) (v ω) (points ω))
            (cutLabel (e ω) (v ω) (points ω) i)
            (cutLabel (e ω) (v ω) (points ω) k)) := by
  filter_upwards [ae_obsSep_eq_separation hP, ae_obsSep_self hP,
    CutTreeClock.ae_cutTree_pair_clock hP, CutTreeClock.ae_cutTree_meet_zero_clock hP,
    CutUniqueness.ae_bridgeData hP, ae_cutTree_label_clock_eq_top hP]
    with ω hsep hself hpos hzero hb hlabel i k
  let f := e ω
  let u := v ω
  let p := points ω
  let T := routedCutTree f u p
  let L := cutLabel f u p
  by_cases hik : i = k
  · subst hik
    rw [hself i, meet_self hb.tree, hlabel i]
  · rcases i with _ | i <;> rcases k with _ | k
    · exact (hik rfl).elim
    · rw [hsep 0 (k + 1), hzero k]
    · rw [hsep (i + 1) 0]
      have hcomm : separation f u p (i + 1) 0 = separation f u p 0 (i + 1) :=
        firstSeparation_comm (cutSet f u p) _ _
      rw [hcomm, meet_comm hb.tree, hzero i]
    · rw [hsep (i + 1) (k + 1), hpos i k (by omega)]

/-- On the good event, membership of a label `L k` in the side of a strict ancestor `b` of
`L i` is read from the strict inequality of decoded separations. -/
theorem mem_side_iff_obsSep_gt
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (h : BridgeData f u p)
    (hobs : ∀ i k : ℕ,
      obsSep (sourceTripleCode f u p) i k =
        (routedCutTree f u p).τ
          (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)))
    (hlabel : ∀ i : ℕ, (routedCutTree f u p).τ (cutLabel f u p i) = ⊤)
    (hleaves : ∀ i : ℕ, RealTree.IsLeaf (cutLabel f u p i))
    (hne_root : ∀ i : ℕ, cutLabel f u p i ≠ cutTreeRoot f u p)
    {b : CutTreeCarrier f u p} {i : ℕ}
    (hb : IsStrictAncestor (cutTreeRoot f u p) b (cutLabel f u p i))
    {k : ℕ} :
    cutLabel f u p k ∈ side b (cutLabel f u p i) \ {b} ↔
      (routedCutTree f u p).τ b < obsSep (sourceTripleCode f u p) i k := by
  classical
  let r := cutTreeRoot f u p
  let L := cutLabel f u p
  let T := routedCutTree f u p
  have hb1 : b ∈ RealTree.segment r (L i) := hb.1
  have hb2 : b ≠ L i := hb.2
  have hLk_ne_b : L k ≠ b := by
    intro hEq
    have hmem : L k ∈ RealTree.segment r (L i) := by
      have := hb1
      rwa [← hEq] at this
    have h := hleaves k r (L i) hmem
    rcases h with h | h
    · exact hne_root k h
    · exact hb2 (hEq.symm.trans h)
  have hmem_iff : L k ∈ side b (L i) ↔ IsStrictAncestor r b (meet r (L i) (L k)) :=
    CutTreeClock.mem_side_iff_meet_strict h.tree hb hLk_ne_b
  have hτb_ne_top : T.τ b ≠ ⊤ := by
    by_cases hbr : b = r
    · rw [hbr, CutComponents.clock_root_eq_zero h]
      exact ENNReal.zero_ne_top
    · have hbnl : ¬ RealTree.IsLeaf b := by
        intro hbleaf
        have h := hbleaf r (L i) hb1
        rcases h with h | h
        · exact hbr h
        · exact hb2 h
      exact h.finite_clock b hbnl
  have hclock_iff : IsStrictAncestor r b (meet r (L i) (L k)) ↔
      T.τ b < T.τ (meet r (L i) (L k)) := by
    constructor
    · intro hbm
      by_cases hmeet : meet r (L i) (L k) = L i
      · rw [hmeet, hlabel i]
        exact lt_top_iff_ne_top.mpr hτb_ne_top
      · have hmnl : ¬ RealTree.IsLeaf (meet r (L i) (L k)) := by
          intro hleaf
          have hmem_bLi : meet r (L i) (L k) ∈ RealTree.segment b (L i) := by
            have hb1e : b ∈ RealTree.segment r (L i) := hb1
            have hbm1 : meet r (L i) (L k) ∈ RealTree.segment r (L i) :=
              meet_le_left h.tree r (L i) (L k)
            have hbmeet : b ∈ RealTree.segment r (meet r (L i) (L k)) := hbm.1
            rw [RealTree.mem_segment_iff] at hb1e hbm1 hbmeet
            rw [RealTree.mem_segment_iff]
            have h1 : dist b (meet r (L i) (L k)) =
                dist (meet r (L i) (L k)) b := dist_comm _ _
            have h2 : dist b (L i) = dist (L i) b := dist_comm _ _
            linarith
          have h := hleaf b (L i) hmem_bLi
          rcases h with h | h
          · exact hbm.2 h.symm
          · exact hmeet h
        exact h.clock_strict b _ hbm hmnl
    · intro hlt
      rcases isAncestor_total_of_ancestor h.tree hb1
        (meet_le_left h.tree r (L i) (L k)) with hle | hle
      · exact ⟨hle, fun hEq => (lt_irrefl _ (hEq ▸ hlt)).elim⟩
      · have := h.clock_mono _ _ hle
        exact (not_lt_of_ge this hlt).elim
  have hset : L k ∈ side b (L i) \ {b} ↔ L k ∈ side b (L i) := by
    rw [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hLk_ne_b⟩⟩
  rw [hset, hmem_iff, hclock_iff, hobs i k]


/-! ## C2: side masses from empirical frequencies -/

/-- The empirical prefix real mass of a measurable set is the average of the indicators of the
positive labels, hence equals the decoded side frequency when the memberships are read from the
separations. -/
theorem rootedEmpiricalPrefix_apply_toReal_eq_sideFreq
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (k : ℕ) (t : ℝ≥0∞) (E : Set (CutTreeCarrier f u p)) (hE : MeasurableSet E)
    (hiff : ∀ j : ℕ, cutLabel f u p (j + 1) ∈ E ↔
      t < obsSep (sourceTripleCode f u p) k (j + 1))
    (n : ℕ) :
    (((rootedEmpiricalPrefix (cutArray f u p) n :
        Measure (CutTreeCarrier f u p)) E).toReal) =
      sideFreq (sourceTripleCode f u p) k t n := by
  classical
  have hsum : (∑ i : Fin (n + 1),
      E.indicator (1 : CutTreeCarrier f u p → ℝ≥0∞) (rootedPositiveLabels (cutArray f u p) i.1)) =
      ∑ j ∈ Finset.range (n + 1),
        if cutLabel f u p (j + 1) ∈ E then (1 : ℝ≥0∞) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change E.indicator (fun _ => (1 : ℝ≥0∞)) (cutLabel f u p (i.1 + 1)) = _
    by_cases h : cutLabel f u p (i.1 + 1) ∈ E <;> simp [h]
  have hsum_real : (∑ i : Fin (n + 1),
      E.indicator (1 : CutTreeCarrier f u p → ℝ≥0∞) (rootedPositiveLabels (cutArray f u p) i.1)).toReal =
      ∑ j ∈ Finset.range (n + 1),
        if cutLabel f u p (j + 1) ∈ E then (1 : ℝ) else 0 := by
    rw [hsum, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : cutLabel f u p (j + 1) ∈ E <;> simp [h]
    · intro j _
      by_cases h : cutLabel f u p (j + 1) ∈ E <;> simp [h]
  rw [rootedEmpiricalPrefix_toMeasure, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hE]
  rw [smul_eq_mul, ENNReal.toReal_mul]
  have hcoef : ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹)).toReal = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hcoef, hsum_real]
  unfold sideFreq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : cutLabel f u p (j + 1) ∈ E
  · have ht : t < obsSep (sourceTripleCode f u p) k (j + 1) := (hiff j).mp h
    simp [h, ht]
  · have ht : ¬ t < obsSep (sourceTripleCode f u p) k (j + 1) := fun ht => h ((hiff j).mpr ht)
    simp [h, ht]

/-- The set of points `y` whose meet with `L k` has clock strictly above `τ_b` is the punctured
side `side b (L k) \ {b}`. This is the deterministic form of the portmanteau identification for the
side mass. -/
theorem setOf_clock_gt_eq_side_sdiff
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (h : BridgeData f u p)
    (hlabel : ∀ i : ℕ, (routedCutTree f u p).τ (cutLabel f u p i) = ⊤)
    {b : CutTreeCarrier f u p} {k : ℕ}
    (hb : IsStrictAncestor (cutTreeRoot f u p) b (cutLabel f u p k)) :
    {y : CutTreeCarrier f u p |
      (routedCutTree f u p).τ (meet (cutTreeRoot f u p) (cutLabel f u p k) y) >
        (routedCutTree f u p).τ b} =
      side b (cutLabel f u p k) \ {b} := by
  classical
  let r := cutTreeRoot f u p
  let L := cutLabel f u p
  let T := routedCutTree f u p
  have hb1 : b ∈ RealTree.segment r (L k) := hb.1
  have hb2 : b ≠ L k := hb.2
  have hτb_ne_top : T.τ b ≠ ⊤ := by
    by_cases hbr : b = r
    · rw [hbr, CutComponents.clock_root_eq_zero h]
      exact ENNReal.zero_ne_top
    · have hbnl : ¬ RealTree.IsLeaf b := by
        intro hbleaf
        have h := hbleaf r (L k) hb1
        rcases h with h | h
        · exact hbr h
        · exact hb2 h
      exact h.finite_clock b hbnl
  ext y
  constructor
  · intro hym
    change T.τ (meet r (L k) y) > T.τ b at hym
    have hyb : y ≠ b := by
      intro hEq
      have hmeet : meet r (L k) y = b := by
        rw [hEq]
        exact (meet_eq_right_iff h.tree r (L k) b).mpr hb1
      rw [hmeet] at hym
      exact lt_irrefl _ hym
    have hbm : IsStrictAncestor r b (meet r (L k) y) := by
      rcases isAncestor_total_of_ancestor h.tree hb1
        (meet_le_left h.tree r (L k) y) with hle | hle
      · exact ⟨hle, fun hEq => (lt_irrefl _ (by rw [hEq] at hym; exact hym)).elim⟩
      · exact (not_lt_of_ge (h.clock_mono _ _ hle) hym).elim
    change y ∈ side b (L k) \ {b}
    exact ⟨(CutTreeClock.mem_side_iff_meet_strict h.tree hb hyb).mpr hbm, hyb⟩
  · rintro ⟨hside, hyb⟩
    change T.τ (meet r (L k) y) > T.τ b
    have hbm : IsStrictAncestor r b (meet r (L k) y) :=
      (CutTreeClock.mem_side_iff_meet_strict h.tree hb hyb).mp hside
    by_cases hmeet : meet r (L k) y = L k
    · rw [hmeet, hlabel k]
      exact lt_top_iff_ne_top.mpr hτb_ne_top
    · have hmnl : ¬ RealTree.IsLeaf (meet r (L k) y) := by
        intro hleaf
        have hmem_bL : meet r (L k) y ∈ RealTree.segment b (L k) := by
          have hb1e : b ∈ RealTree.segment r (L k) := hb1
          have hbm1 : meet r (L k) y ∈ RealTree.segment r (L k) :=
            meet_le_left h.tree r (L k) y
          have hbmeet : b ∈ RealTree.segment r (meet r (L k) y) := hbm.1
          rw [RealTree.mem_segment_iff] at hb1e hbm1 hbmeet
          rw [RealTree.mem_segment_iff]
          have h1 : dist b (meet r (L k) y) = dist (meet r (L k) y) b := dist_comm _ _
          have h2 : dist b (L k) = dist (L k) b := dist_comm _ _
          linarith
        have hleaf' := hleaf b (L k) hmem_bL
        rcases hleaf' with hleaf' | hleaf'
        · exact hbm.2 hleaf'.symm
        · exact hmeet hleaf'
      exact h.clock_strict b _ hbm hmnl

/-- On a good realization, the decoded side mass `M_o(k, τ_b)` equals the cut-tree mass of
`side b (L k)`. -/
theorem sideMassObs_eq_of_source
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (h : BridgeData f u p)
    (hgood : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (hnoatom : ∀ z : CutTreeCarrier f u p,
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) {z} = 0)
    (hobs : ∀ i k : ℕ,
      obsSep (sourceTripleCode f u p) i k =
        (routedCutTree f u p).τ
          (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)))
    (hlabel : ∀ i : ℕ, (routedCutTree f u p).τ (cutLabel f u p i) = ⊤)
    (hleaves : ∀ i : ℕ, RealTree.IsLeaf (cutLabel f u p i))
    (hne_root : ∀ i : ℕ, cutLabel f u p i ≠ cutTreeRoot f u p)
    {b : CutTreeCarrier f u p} {k : ℕ}
    (hb : IsStrictAncestor (cutTreeRoot f u p) b (cutLabel f u p k)) :
    sideMassObs (sourceTripleCode f u p) k ((routedCutTree f u p).τ b) =
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
        (side b (cutLabel f u p k)) := by
  classical
  let r := cutTreeRoot f u p
  let L := cutLabel f u p
  let T := routedCutTree f u p
  let ν : Measure (CutTreeCarrier f u p) := (T.ν : Measure (CutTreeCarrier f u p))
  let E : Set (CutTreeCarrier f u p) := side b (L k)
  have hEclosed : IsClosed E := side_closed h.tree hb
  have hEmeas : MeasurableSet E := hEclosed.measurableSet
  have hbdry : ν (frontier E) = 0 := by
    refine measure_mono_null (CutTreeClock.frontier_side_subset h.tree hb) ?_
    exact hnoatom b
  have hlim : Tendsto (rootedEmpiricalPrefix (cutArray f u p)) atTop (𝓝 (T.ν)) :=
    tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good f u p hgood
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hbdry
  have hport_real : Tendsto (fun n : ℕ =>
      (((rootedEmpiricalPrefix (cutArray f u p) n : Measure (CutTreeCarrier f u p)) E).toReal))
      atTop (𝓝 ((ν E).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν E)).comp hport
  have hside : ∀ j : ℕ, L (j + 1) ∈ E ↔ T.τ b < obsSep (sourceTripleCode f u p) k (j + 1) := by
    intro j
    have hb1 : b ∈ RealTree.segment r (L k) := hb.1
    have hb2 : b ≠ L k := hb.2
    have hLj_ne_b : L (j + 1) ≠ b := by
      intro hEq
      have hmem : L (j + 1) ∈ RealTree.segment r (L k) := by
        have := hb1
        rwa [← hEq] at this
      have hleaf := hleaves (j + 1) r (L k) hmem
      rcases hleaf with hleaf | hleaf
      · exact hne_root (j + 1) hleaf
      · exact hb2 (hEq.symm.trans hleaf)
    have hmem_iff : L (j + 1) ∈ E ↔ L (j + 1) ∈ E \ {b} := by
      rw [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hmem => ⟨hmem, hLj_ne_b⟩, fun hmem => hmem.1⟩
    rw [hmem_iff]
    exact mem_side_iff_obsSep_gt f u p h hobs hlabel hleaves hne_root hb
  have hfreq : ∀ n : ℕ,
      (((rootedEmpiricalPrefix (cutArray f u p) n : Measure (CutTreeCarrier f u p)) E).toReal) =
        sideFreq (sourceTripleCode f u p) k (T.τ b) n :=
    fun n => rootedEmpiricalPrefix_apply_toReal_eq_sideFreq f u p k (T.τ b) E hEmeas hside n
  have hlim_real : Tendsto (fun n : ℕ => sideFreq (sourceTripleCode f u p) k (T.τ b) n)
      atTop (𝓝 ((ν E).toReal)) := hport_real.congr hfreq
  have hlimsup : sideMassReal (sourceTripleCode f u p) k (T.τ b) = (ν E).toReal :=
    hlim_real.limsup_eq
  have hfin : ν E ≠ ⊤ := measure_ne_top ν E
  unfold sideMassObs
  rw [hlimsup]
  exact ENNReal.ofReal_toReal hfin


/-- Almost surely, simultaneously for every strict ancestor `b` of a label `L k`, the decoded side
mass `M_o(k, τ_b)` equals the cut-tree mass of `side b (L k)`. -/
theorem ae_sideMassObs_eq
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (k : ℕ) (b : CutTreeCarrier (e ω) (v ω) (points ω)),
      IsStrictAncestor (cutTreeRoot (e ω) (v ω) (points ω)) b
        (cutLabel (e ω) (v ω) (points ω) k) →
      sideMassObs (sourceTripleCode (e ω) (v ω) (points ω)) k
          ((routedCutTree (e ω) (v ω) (points ω)).τ b) =
        (((routedCutTree (e ω) (v ω) (points ω)).ν :
          Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
          (side b (cutLabel (e ω) (v ω) (points ω) k))) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_brownianCutTree_reconstructionGood hP,
    ae_cutTree_noAtoms hP, ae_obsSep_eq_meet_clock hP, ae_cutTree_label_clock_eq_top hP,
    ae_cutTree_labels_leaves hP] with ω hb hgood hno hobs hlabel hleaves k b hbk
  have hleaves_all : ∀ i : ℕ, RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) i) := by
    intro i
    cases i with
    | zero => exact hleaves.1
    | succ i => exact (hleaves.2.2 i).1
  have hne_root : ∀ i : ℕ,
      cutLabel (e ω) (v ω) (points ω) i ≠ cutTreeRoot (e ω) (v ω) (points ω) := by
    intro i
    cases i with
    | zero => exact hleaves.2.1
    | succ i => exact (hleaves.2.2 i).2
  exact sideMassObs_eq_of_source (e ω) (v ω) (points ω) hb hgood hno hobs hlabel
    hleaves_all hne_root hbk


/-! ## C3: count decomposition and the minimum-count survivor test -/

private theorem not_isLeaf_of_isBranchpoint
    {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (h : BridgeData f u p) {b : CutTreeCarrier f u p} (hb : IsBranchpoint b) :
    ¬ RealTree.IsLeaf b := by
  have : Nontrivial (CutTreeCarrier f u p) :=
    ⟨⟨cutLabel f u p 0, cutTreeRoot f u p, h.root_label.2⟩⟩
  intro hleaf
  have hdeg := (isLeaf_iff_degree_eq_one h.tree b).mp hleaf
  have h3 : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [hdeg] at h3
  norm_num at h3

private theorem mem_segment_of_isAncestor_of_isAncestor {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) {r x y z : X}
    (hxy : x ∈ RealTree.segment r y) (hyz : y ∈ RealTree.segment r z) :
    y ∈ RealTree.segment x z := by
  have hxz : x ∈ RealTree.segment r z := isAncestor_trans ht hxy hyz
  rw [RealTree.mem_segment_iff] at hxy hyz hxz ⊢
  have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  linarith

private theorem not_isLeaf_of_mem_segment_ne {X : Type*} [MetricSpace X] {x y z : X}
    (hx : x ∈ RealTree.segment y z) (hxy : x ≠ y) (hxz : x ≠ z) :
    ¬ RealTree.IsLeaf x := by
  intro hleaf
  rcases hleaf y z hx with h | h
  · exact hxy h
  · exact hxz h

/-- Membership in the opposite side at a branchpoint is equivalent to equality of the decoded
separation with the branchpoint clock. -/
theorem mem_oppSide_iff_obsSep_eq
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (h : BridgeData f u p)
    (hobs : ∀ i k : ℕ,
      obsSep (sourceTripleCode f u p) i k =
        (routedCutTree f u p).τ
          (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)))
    (hlabel : ∀ i : ℕ, (routedCutTree f u p).τ (cutLabel f u p i) = ⊤)
    (hleaves : ∀ i : ℕ, RealTree.IsLeaf (cutLabel f u p i))
    {b : CutTreeCarrier f u p} (hb : IsBranchpoint b)
    {i : ℕ} (hbi : IsStrictAncestor (cutTreeRoot f u p) b (cutLabel f u p i))
    {k : ℕ} :
    cutLabel f u p k ∈ descendants (cutTreeRoot f u p) b \ side b (cutLabel f u p i) ↔
      obsSep (sourceTripleCode f u p) i k = (routedCutTree f u p).τ b := by
  classical
  let r := cutTreeRoot f u p
  let L := cutLabel f u p
  let T := routedCutTree f u p
  have hb_nl : ¬ RealTree.IsLeaf b := not_isLeaf_of_isBranchpoint h hb
  have hLk_ne_b : L k ≠ b := fun hEq => hb_nl (hEq ▸ hleaves k)
  have hτb_ne_top : T.τ b ≠ ⊤ := h.finite_clock b hb_nl
  have hbi1 : b ∈ RealTree.segment r (L i) := hbi.1
  have hmeet_iff : L k ∈ descendants r b ↔ IsAncestor r b (meet r (L i) (L k)) := by
    rw [descendants, Set.mem_ofPred_eq, isAncestor_meet_iff h.tree r b (L i) (L k)]
    exact ⟨fun h => ⟨hbi1, h⟩, fun h => h.2⟩
  have hside_iff : L k ∈ side b (L i) ↔ IsStrictAncestor r b (meet r (L i) (L k)) :=
    CutTreeClock.mem_side_iff_meet_strict h.tree hbi hLk_ne_b
  have hmeet_eq_of_τ : T.τ (meet r (L i) (L k)) = T.τ b →
      meet r (L i) (L k) = b := by
    intro hτ
    by_contra hne
    have hmeet_mem : meet r (L i) (L k) ∈ RealTree.segment r (L i) :=
      meet_le_left h.tree r (L i) (L k)
    rcases isAncestor_total_of_ancestor h.tree hbi1 hmeet_mem with hle | hle
    · have hlt : T.τ b < T.τ (meet r (L i) (L k)) := by
        by_cases hmeet_Li : meet r (L i) (L k) = L i
        · rw [hmeet_Li, hlabel i]
          exact lt_top_iff_ne_top.mpr hτb_ne_top
        · have hmnl : ¬ RealTree.IsLeaf (meet r (L i) (L k)) := by
            have hmem_bLi : meet r (L i) (L k) ∈ RealTree.segment b (L i) :=
              mem_segment_of_isAncestor_of_isAncestor h.tree hle hmeet_mem
            exact not_isLeaf_of_mem_segment_ne hmem_bLi hne hmeet_Li
          exact h.clock_strict b _ ⟨hle, fun h => hne h.symm⟩ hmnl
      rw [hτ] at hlt
      exact lt_irrefl _ hlt
    · have hlt : T.τ (meet r (L i) (L k)) < T.τ b := by
        have hmnl : ¬ RealTree.IsLeaf b := hb_nl
        exact h.clock_strict _ b ⟨hle, hne⟩ hmnl
      rw [hτ] at hlt
      exact lt_irrefl _ hlt
  constructor
  · intro hmem
    have hmeet_eq : meet r (L i) (L k) = b := by
      have hdesc : IsAncestor r b (meet r (L i) (L k)) := hmeet_iff.mp hmem.1
      have hnotstrict : ¬ IsStrictAncestor r b (meet r (L i) (L k)) :=
        fun hs => hmem.2 (hside_iff.mpr hs)
      by_contra hne
      exact hnotstrict ⟨hdesc, fun h => hne h.symm⟩
    rw [hobs i k, hmeet_eq]
  · intro heq
    have hτ : T.τ (meet r (L i) (L k)) = T.τ b := by
      rw [← hobs i k]
      exact heq
    have hmeet_eq : meet r (L i) (L k) = b := hmeet_eq_of_τ hτ
    have hdesc : L k ∈ descendants r b :=
      hmeet_iff.mpr (by rw [hmeet_eq]; exact isAncestor_refl r b)
    have hnotside : L k ∉ side b (L i) := by
      intro hside
      have hs := hside_iff.mp hside
      rw [hmeet_eq] at hs
      exact isStrictAncestor_irrefl r b hs
    exact ⟨hdesc, hnotside⟩


private theorem ennreal_add_add_eq_self_iff {a x y : ℝ≥0∞} (ha : a ≠ ⊤) :
    a + x + y = a ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hax : a + x = a := by
      apply le_antisymm
      · calc a + x ≤ (a + x) + y := by simp
          _ = a := h
      · exact le_add_right le_rfl
    have hay : a + y = a := by
      simpa [hax] using h
    have hx_le : x ≤ a := by
      calc x ≤ a + x := le_add_left le_rfl
        _ = a := hax
    have hy_le : y ≤ a := by
      calc y ≤ a + y := le_add_left le_rfl
        _ = a := hay
    have hx_ne : x ≠ ⊤ := ne_top_of_le_ne_top ha hx_le
    have hy_ne : y ≠ ⊤ := ne_top_of_le_ne_top ha hy_le
    have hx0 : x = 0 := by
      have hreal := congrArg ENNReal.toReal hax
      rw [ENNReal.toReal_add ha hx_ne] at hreal
      have hx0real : x.toReal = 0 := by linarith
      exact ((ENNReal.toReal_eq_zero_iff x).mp hx0real).resolve_right hx_ne
    have hy0 : y = 0 := by
      have hreal := congrArg ENNReal.toReal hay
      rw [ENNReal.toReal_add ha hy_ne] at hreal
      have hy0real : y.toReal = 0 := by linarith
      exact ((ENNReal.toReal_eq_zero_iff y).mp hy0real).resolve_right hy_ne
    exact ⟨hx0, hy0⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem obsCount_sourceTripleCode (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (i j n : ℕ) :
    obsCount (sourceTripleCode f u p) i j (n : ℚ≥0) =
      rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ
        RealTree.segment (crtMark f u i) (crtMark f u j)) :=
  rfl

/-- The minimum crossing count is attained by a survivor pair and equals the atom count at the
branchpoint cutpoint. -/
theorem minCrossCount_eq_atom
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (h : BridgeData f u p) (ha : ArcGood f u p)
    (hobs : ∀ i k : ℕ,
      obsSep (sourceTripleCode f u p) i k =
        (routedCutTree f u p).τ
          (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)))
    (hlabel : ∀ i : ℕ, (routedCutTree f u p).τ (cutLabel f u p i) = ⊤)
    (hleaves : ∀ i : ℕ, RealTree.IsLeaf (cutLabel f u p i))
    (hne_root : ∀ i : ℕ, cutLabel f u p i ≠ cutTreeRoot f u p)
    {b : CutTreeCarrier f u p} (hb : IsBranchpoint b)
    {A : Set (CutTreeCarrier f u p)} (hA : GenuineSide f u p b A)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hxi : cutLabel f u p i ∈ A \ {b})
    (hxj : cutLabel f u p j ∈ descendants (cutTreeRoot f u p) b \ A)
    (hsurvA : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ cutLabel f u p k ∈ A \ {b} ∧
      SurvivesNear f u p (CutRecords.branchCut f u p b) (crtMark f u k) (n : ℝ))
    (hsurvB : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧
      cutLabel f u p k ∈ descendants (cutTreeRoot f u p) b \ A ∧
      SurvivesNear f u p (CutRecords.branchCut f u p b) (crtMark f u k) (n : ℝ))
    (n : ℕ) :
    minCrossCount (sourceTripleCode f u p) i ((routedCutTree f u p).τ b) n =
      rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ {CutRecords.branchCut f u p b}) := by
  classical
  let r := cutTreeRoot f u p
  let L := cutLabel f u p
  let U := crtMark f u
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  let c := CutRecords.branchCut f u p b
  let s := T.τ b
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hcross0 : Crosses f u p b A i0 j0 := ⟨hxi, hxj⟩
  obtain ⟨hmeet0, hA_eq⟩ := crosses_meet h hA hcross0
  have hbase := genuineSide_base h hA
  have hb_Li : IsStrictAncestor r b (L (i0 + 1)) := by
    refine ⟨hbase.2.1 hxi.1, ?_⟩
    exact fun hEq => hxi.2 hEq.symm
  have hs_eq_obs_i : obsSep o (i0 + 1) (j0 + 1) = s := by
    rw [hobs (i0 + 1) (j0 + 1), hmeet0]
  have hside_iff : ∀ k' : ℕ, L k' ∈ A \ {b} ↔ s < obsSep o (i0 + 1) k' := by
    intro k'
    rw [hA_eq]
    exact mem_side_iff_obsSep_gt f u p h hobs hlabel hleaves hne_root hb_Li
  have hopp_iff : ∀ k' : ℕ, L k' ∈ descendants r b \ A ↔ obsSep o (i0 + 1) k' = s := by
    intro k'
    rw [hA_eq]
    exact mem_oppSide_iff_obsSep_eq f u p h hobs hlabel hleaves hb hb_Li
  -- Every qualifying pair crosses `b`, hence its segment passes through `c`.
  have hcross_and_c : ∀ k' m' : ℕ, 0 < k' → 0 < m' →
      s < obsSep o (i0 + 1) k' → obsSep o (i0 + 1) m' = s →
      meet r (L k') (L m') = b ∧ c ∈ RealTree.segment (U k') (U m') := by
    intro k' m' hk' hm' hsk' hsm'
    have hkA : L k' ∈ A \ {b} := (hside_iff k').mpr hsk'
    have hmB : L m' ∈ descendants r b \ A := (hopp_iff m').mpr hsm'
    obtain ⟨k0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m' ≠ 0)
    have hcross' : Crosses f u p b A k0 m0 := ⟨hkA, hmB⟩
    have hmeet : meet r (L (k0 + 1)) (L (m0 + 1)) = b := (crosses_meet h hA hcross').1
    have hLne : L (k0 + 1) ≠ L (m0 + 1) := by
      intro hEq
      exact hmB.2 (hEq ▸ hkA.1)
    have hc := CutRecords.branchCut_spec h ha hb hLne hmeet
    exact ⟨hmeet, hc.1⟩
  -- Lower bound: every crossing count is at least the atom count at `c`.
  have hmin_ge : rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ {c}) ≤
      minCrossCount o (i0 + 1) s n := by
    unfold minCrossCount
    apply le_iInf
    intro q
    by_cases hq : 0 < q.1 ∧ 0 < q.2 ∧ s < obsSep o (i0 + 1) q.1 ∧
        obsSep o (i0 + 1) q.2 = s
    · obtain ⟨hmeet, hcseg⟩ := hcross_and_c q.1 q.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
      have hdec := rainMeasure_segment_decomp f u p (Coding.isRealTree (codedExcursion f)) hcseg n
      rw [obsCount_sourceTripleCode]
      simp only [hq]
      rw [hdec]
      exact le_add_right (le_add_right le_rfl)
    · simp [hq]
  -- Upper bound: a survivor pair has no atoms on the punctured half-segments.
  have hmin_le : minCrossCount o (i0 + 1) s n ≤
      rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ {c}) := by
    obtain ⟨k', hk', hkA, hksurv⟩ := hsurvA n
    obtain ⟨m', hm', hmB, hmsurv⟩ := hsurvB n
    have hsk' : s < obsSep o (i0 + 1) k' := (hside_iff k').mp hkA
    have hsm' : obsSep o (i0 + 1) m' = s := (hopp_iff m').mp hmB
    obtain ⟨hmeet, hcseg⟩ := hcross_and_c k' m' hk' hm' hsk' hsm'
    have hdec := rainMeasure_segment_decomp f u p (Coding.isRealTree (codedExcursion f)) hcseg n
    have hzero1 : rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ
        (RealTree.segment (U k') c \ {c})) = 0 :=
      (rainMeasure_punctured_segment_eq_zero_iff f u p (U k') c n).mpr hksurv
    have hzero2 : rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ
        (RealTree.segment (U m') c \ {c})) = 0 :=
      (rainMeasure_punctured_segment_eq_zero_iff f u p (U m') c n).mpr hmsurv
    have hN : obsCount o k' m' (n : ℚ≥0) = rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ {c}) := by
      rw [obsCount_sourceTripleCode, hdec, hzero1, hzero2]
      simp
    have hle : minCrossCount o (i0 + 1) s n ≤ obsCount o k' m' (n : ℚ≥0) := by
      have hcond : 0 < k' ∧ 0 < m' ∧ s < obsSep o (i0 + 1) k' ∧
          obsSep o (i0 + 1) m' = s := ⟨hk', hm', hsk', hsm'⟩
      have h := iInf_le (f := fun q : ℕ × ℕ =>
        if 0 < q.1 ∧ 0 < q.2 ∧ s < obsSep o (i0 + 1) q.1 ∧
            obsSep o (i0 + 1) q.2 = s then
          obsCount o q.1 q.2 (n : ℚ≥0) else ⊤) (k', m')
      simpa [minCrossCount, hcond] using h
    rw [hN] at hle
    exact hle
  exact le_antisymm hmin_le hmin_ge


/-- The minimum-count survivor test is equivalent to survival near the branchpoint cutpoint on the
good event. -/
theorem obsSurvivorTest_iff_survives
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (h : BridgeData f u p) (ha : ArcGood f u p)
    (hobs : ∀ i k : ℕ,
      obsSep (sourceTripleCode f u p) i k =
        (routedCutTree f u p).τ
          (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)))
    (hlabel : ∀ i : ℕ, (routedCutTree f u p).τ (cutLabel f u p i) = ⊤)
    (hleaves : ∀ i : ℕ, RealTree.IsLeaf (cutLabel f u p i))
    (hne_root : ∀ i : ℕ, cutLabel f u p i ≠ cutTreeRoot f u p)
    (hfin : ∀ i j n : ℕ, obsCount (sourceTripleCode f u p) i j (n : ℚ≥0) ≠ ⊤)
    {b : CutTreeCarrier f u p} (hb : IsBranchpoint b)
    {A : Set (CutTreeCarrier f u p)} (hA : GenuineSide f u p b A)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hxi : cutLabel f u p i ∈ A \ {b})
    (hxj : cutLabel f u p j ∈ descendants (cutTreeRoot f u p) b \ A)
    (hsurvA : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ cutLabel f u p k ∈ A \ {b} ∧
      SurvivesNear f u p (CutRecords.branchCut f u p b) (crtMark f u k) (n : ℝ))
    (hsurvB : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧
      cutLabel f u p k ∈ descendants (cutTreeRoot f u p) b \ A ∧
      SurvivesNear f u p (CutRecords.branchCut f u p b) (crtMark f u k) (n : ℝ))
    {n k : ℕ} (hk : 0 < k) :
    obsSurvivorTest (sourceTripleCode f u p) i ((routedCutTree f u p).τ b) n k ↔
      cutLabel f u p k ∈ A \ {b} ∧
        SurvivesNear f u p (CutRecords.branchCut f u p b) (crtMark f u k) (n : ℝ) := by
  classical
  let r := cutTreeRoot f u p
  let L := cutLabel f u p
  let U := crtMark f u
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  let c := CutRecords.branchCut f u p b
  let s := T.τ b
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hcross0 : Crosses f u p b A i0 j0 := ⟨hxi, hxj⟩
  obtain ⟨hmeet0, hA_eq⟩ := crosses_meet h hA hcross0
  have hbase := genuineSide_base h hA
  have hb_Li : IsStrictAncestor r b (L (i0 + 1)) := by
    refine ⟨hbase.2.1 hxi.1, ?_⟩
    exact fun hEq => hxi.2 hEq.symm
  have hside_iff : ∀ k' : ℕ, L k' ∈ A \ {b} ↔ s < obsSep o (i0 + 1) k' := by
    intro k'
    rw [hA_eq]
    exact mem_side_iff_obsSep_gt f u p h hobs hlabel hleaves hne_root hb_Li
  have hopp_iff : ∀ k' : ℕ, L k' ∈ descendants r b \ A ↔ obsSep o (i0 + 1) k' = s := by
    intro k'
    rw [hA_eq]
    exact mem_oppSide_iff_obsSep_eq f u p h hobs hlabel hleaves hb hb_Li
  have hatom := minCrossCount_eq_atom f u p h ha hobs hlabel hleaves hne_root hb hA
    hi hj hxi hxj hsurvA hsurvB n
  have hc_mem : c ∈ RealTree.segment (U (i0 + 1)) (U (j0 + 1)) := by
    have hLne : L (i0 + 1) ≠ L (j0 + 1) := by
      intro hEq
      apply hxj.2
      change L (j0 + 1) ∈ A
      rw [← hEq]
      exact hxi.1
    exact (CutRecords.branchCut_spec h ha hb hLne hmeet0).1
  have hN_ij := rainMeasure_segment_decomp f u p
    (Coding.isRealTree (codedExcursion f)) hc_mem n
  have ha_c_ne_top : rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ {c}) ≠ ⊤ := by
    have hle : rainMeasure f u p (Iic (n : ℝ≥0) ×ˢ {c}) ≤
        obsCount o (i0 + 1) (j0 + 1) (n : ℚ≥0) := by
      rw [obsCount_sourceTripleCode, hN_ij]
      exact le_add_right (le_add_right le_rfl)
    exact ne_top_of_le_ne_top (hfin (i0 + 1) (j0 + 1) n) hle
  have hcount_iff : ∀ k' m' : ℕ, 0 < k' → 0 < m' →
      s < obsSep o (i0 + 1) k' → obsSep o (i0 + 1) m' = s →
      (obsCount o k' m' (n : ℚ≥0) = minCrossCount o (i0 + 1) s n ↔
        SurvivesNear f u p c (U k') (n : ℝ) ∧
          SurvivesNear f u p c (U m') (n : ℝ)) := by
    intro k' m' hk' hm' hsk' hsm'
    have hkA : L k' ∈ A \ {b} := (hside_iff k').mpr hsk'
    have hmB : L m' ∈ descendants r b \ A := (hopp_iff m').mpr hsm'
    obtain ⟨k0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m' ≠ 0)
    have hmeet : meet r (L (k0 + 1)) (L (m0 + 1)) = b :=
      (crosses_meet h hA (⟨hkA, hmB⟩ : Crosses f u p b A k0 m0)).1
    have hLne : L (k0 + 1) ≠ L (m0 + 1) := fun hEq => hmB.2 (hEq ▸ hkA.1)
    have hcseg : c ∈ RealTree.segment (U (k0 + 1)) (U (m0 + 1)) :=
      (CutRecords.branchCut_spec h ha hb hLne hmeet).1
    have hdec := rainMeasure_segment_decomp f u p
      (Coding.isRealTree (codedExcursion f)) hcseg n
    have hzero1 := rainMeasure_punctured_segment_eq_zero_iff f u p (U (k0 + 1)) c n
    have hzero2 := rainMeasure_punctured_segment_eq_zero_iff f u p (U (m0 + 1)) c n
    rw [hatom, obsCount_sourceTripleCode, hdec, ennreal_add_add_eq_self_iff ha_c_ne_top,
      hzero1, hzero2]
  constructor
  · intro hQ
    rcases hQ with ⟨-, hsk, m, hm, hsm, hEq⟩
    have hkA : L k ∈ A \ {b} := (hside_iff k).mpr hsk
    have hc := (hcount_iff k m hk hm hsk hsm).mp hEq
    exact ⟨hkA, hc.1⟩
  · rintro ⟨hkA, hksurv⟩
    have hsk : s < obsSep o (i0 + 1) k := (hside_iff k).mp hkA
    obtain ⟨m, hm, hmB, hmsurv⟩ := hsurvB n
    have hsm : obsSep o (i0 + 1) m = s := (hopp_iff m).mp hmB
    have hcount := (hcount_iff k m hk hm hsk hsm).mpr ⟨hksurv, hmsurv⟩
    exact ⟨hk, hsk, m, hm, hsm, hcount⟩


/-- Almost surely, all decoded arc counts at integer horizons are finite. -/
theorem ae_obsCount_ne_top
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j n : ℕ,
      obsCount (sourceTripleCode (e ω) (v ω) (points ω)) i j (n : ℚ≥0) ≠ ⊤ := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro n
  let a : Ω → I := fun ω => markTime (v ω) i
  let b : Ω → I := fun ω => markTime (v ω) j
  have ha : Measurable a := (measurable_markTime i).comp hP.measurable_times
  have hb : Measurable b := (measurable_markTime j).comp hP.measurable_times
  filter_upwards [ae_arcCount_ne_top hP ha hb (ae_kernel_markTime hP i)
    (ae_kernel_markTime hP j) (n : ℝ≥0)] with ω hω
  have h := TripleCodeMeasurable.rainMeasure_segment (e ω) (v ω) (points ω) i j (n : ℚ≥0)
  have hobs_eq : obsCount (sourceTripleCode (e ω) (v ω) (points ω)) i j (n : ℚ≥0) =
      arcCount (e ω) (v ω) (points ω) (markTime (v ω) i) (markTime (v ω) j) (n : ℝ) := by
    rw [obsCount_sourceTripleCode]
    simpa using h
  rw [hobs_eq]
  exact hω

private theorem isFirstCut_comm' {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    {a b c : CRT f} (hc : IsFirstCut f u p a b c) :
    IsFirstCut f u p b a c := by
  obtain ⟨hc1, hc2⟩ := hc
  refine ⟨?_, ?_⟩
  · rwa [RealTree.segment_comm] at hc1
  · intro s hs
    apply hc2 s
    obtain ⟨x, hxS, hxK⟩ := hs
    exact ⟨x, by rwa [RealTree.segment_comm] at hxS, hxK⟩

/-- Almost surely, simultaneously for every branchpoint, genuine side and crossing pair, the
minimum-count survivor test is equivalent to survival near the branchpoint cutpoint. -/
theorem ae_obsSurvivorTest_iff
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (n k : ℕ), 0 < k →
      ∀ (b : CutTreeCarrier (e ω) (v ω) (points ω)),
        IsBranchpoint b →
        ∀ (A : Set (CutTreeCarrier (e ω) (v ω) (points ω))),
          GenuineSide (e ω) (v ω) (points ω) b A →
          ∀ (i j : ℕ), 0 < i → 0 < j →
            cutLabel (e ω) (v ω) (points ω) i ∈ A \ {b} →
            cutLabel (e ω) (v ω) (points ω) j ∈
              descendants (cutTreeRoot (e ω) (v ω) (points ω)) b \ A →
              (obsSurvivorTest (sourceTripleCode (e ω) (v ω) (points ω)) i
                  ((routedCutTree (e ω) (v ω) (points ω)).τ b) n k ↔
                cutLabel (e ω) (v ω) (points ω) k ∈ A \ {b} ∧
                  SurvivesNear (e ω) (v ω) (points ω)
                    (CutRecords.branchCut (e ω) (v ω) (points ω) b)
                    (crtMark (e ω) (v ω) k) (n : ℝ)) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP, ae_obsSep_eq_meet_clock hP,
    ae_cutTree_label_clock_eq_top hP, ae_cutTree_labels_leaves hP, ae_obsCount_ne_top hP,
    ae_cutSideImage_spec hP, ae_branchpoint_cutpoint hP]
    with ω hb ha hobs hlabel hleaves hfin hside hbp n k hk b hbr A hA i j hi hj hxi hxj
  dsimp only at hside hbp
  have hleaves_all : ∀ i : ℕ, RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) i) := by
    intro i
    cases i with
    | zero => exact hleaves.1
    | succ i => exact (hleaves.2.2 i).1
  have hne_root : ∀ i : ℕ,
      cutLabel (e ω) (v ω) (points ω) i ≠ cutTreeRoot (e ω) (v ω) (points ω) := by
    intro i
    cases i with
    | zero => exact hleaves.2.1
    | succ i => exact (hleaves.2.2 i).2
  let r := cutTreeRoot (e ω) (v ω) (points ω)
  let L := cutLabel (e ω) (v ω) (points ω)
  let U := crtMark (e ω) (v ω)
  let T := routedCutTree (e ω) (v ω) (points ω)
  let c := CutRecords.branchCut (e ω) (v ω) (points ω) b
  have hA_orig := hA
  obtain ⟨-, y, hy, hAy⟩ := hA_orig
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hcross0 : Crosses (e ω) (v ω) (points ω) b A i0 j0 := ⟨hxi, hxj⟩
  obtain ⟨hmeet0, hA_eq⟩ := crosses_meet hb hA hcross0
  have hLne0 : L (i0 + 1) ≠ L (j0 + 1) := by
    intro hEq
    apply hxj.2
    change L (j0 + 1) ∈ A
    rw [← hEq]
    exact hxi.1
  -- Common cutpoint from `ae_branchpoint_cutpoint` agrees with `branchCut`.
  obtain ⟨c0, hc0_univ, -⟩ := hbp b hbr
  have hc0 : IsFirstCut (e ω) (v ω) (points ω) (U (i0 + 1)) (U (j0 + 1)) c0 :=
    hc0_univ i0 j0 hLne0 hmeet0
  have hc0' : IsFirstCut (e ω) (v ω) (points ω) (U (j0 + 1)) (U (i0 + 1)) c0 := by
    refine hc0_univ j0 i0 hLne0.symm ?_
    change meet (cutTreeRoot (e ω) (v ω) (points ω))
      (cutLabel (e ω) (v ω) (points ω) (j0 + 1))
      (cutLabel (e ω) (v ω) (points ω) (i0 + 1)) = b
    rw [meet_comm hb.tree]
    exact hmeet0
  have hbc_spec : IsFirstCut (e ω) (v ω) (points ω) (U (i0 + 1)) (U (j0 + 1)) c :=
    CutRecords.branchCut_spec hb ha hbr hLne0 hmeet0
  have hbc : c = c0 := firstCut_independent hb ha hA hcross0 hbc_spec hcross0 hc0
  have hbc_rev : IsFirstCut (e ω) (v ω) (points ω) (U (j0 + 1)) (U (i0 + 1)) c := by
    rw [hbc]
    exact hc0'
  -- Survivors on both sides at every horizon.
  have hsurvA : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ L k ∈ A \ {b} ∧
      SurvivesNear (e ω) (v ω) (points ω) c (U k) (n : ℝ) := by
    intro m
    have hspec := (hside b y hbr hy A hAy).2.2.2.2 i0 j0 c hxi hxj hbc_spec
    obtain ⟨k', hk', hksurv⟩ := hspec.1 m
    exact ⟨k' + 1, Nat.succ_pos k', hk', hksurv⟩
  have hsurvB : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ L k ∈ descendants r b \ A ∧
      SurvivesNear (e ω) (v ω) (points ω) c (U k) (n : ℝ) := by
    intro m
    rcases hAy with hAy | hAy
    · -- A = side b y, complement side is oppSide r b y
      subst hAy
      have hA'gen : GenuineSide (e ω) (v ω) (points ω) b (oppSide r b y) :=
        ⟨hbr, y, hy, Or.inr rfl⟩
      have hxj' : L (j0 + 1) ∈ oppSide r b y \ {b} := by
        have hb_side : b ∈ side b y := by simp [side]
        refine ⟨?_, fun hEq => hxj.2 (hEq ▸ hb_side)⟩
        simp only [oppSide, Set.mem_insert_iff]
        exact Or.inr ⟨hxj.1, hxj.2⟩
      have hxi' : L (i0 + 1) ∈ descendants r b \ oppSide r b y := by
        refine ⟨?_, ?_⟩
        · exact side_subset_descendants hb.tree hy.1 hxi.1
        · intro hmem
          simp only [oppSide, Set.mem_insert_iff] at hmem
          rcases hmem with hEq | ⟨_, hnot⟩
          · exact hxi.2 hEq
          · exact hnot hxi.1
      have hspec := (hside b y hbr hy (oppSide r b y) (Or.inr rfl)).2.2.2.2
        j0 i0 c hxj' hxi' hbc_rev
      obtain ⟨k', hk', hksurv⟩ := hspec.1 m
      refine ⟨k' + 1, Nat.succ_pos k', ?_, hksurv⟩
      obtain ⟨hmem, hne⟩ := hk'
      simp only [oppSide, Set.mem_insert_iff] at hmem
      rcases hmem with hEq | hd
      · exact (hne hEq).elim
      · exact hd
    · -- A = oppSide r b y, complement side is side b y
      subst hAy
      have hA'gen : GenuineSide (e ω) (v ω) (points ω) b (side b y) :=
        ⟨hbr, y, hy, Or.inl rfl⟩
      have hxj' : L (j0 + 1) ∈ side b y \ {b} := by
        have hdj : L (j0 + 1) ∈ descendants r b := hxj.1
        have hnb : L (j0 + 1) ∉ oppSide r b y := hxj.2
        have hne_b : L (j0 + 1) ≠ b := by
          intro hEq
          apply hnb
          simp [oppSide, hEq]
        have hside : L (j0 + 1) ∈ side b y := by
          by_contra hs
          exact hnb (by simp [oppSide, hdj, hs])
        exact ⟨hside, hne_b⟩
      have hxi' : L (i0 + 1) ∈ descendants r b \ side b y := by
        have hxi_opp : L (i0 + 1) ∈ oppSide r b y := hxi.1
        simp only [oppSide, Set.mem_insert_iff] at hxi_opp
        rcases hxi_opp with hEq | ⟨hd, hnot⟩
        · exact (hxi.2 hEq).elim
        · exact ⟨hd, hnot⟩
      have hspec := (hside b y hbr hy (side b y) (Or.inl rfl)).2.2.2.2
        j0 i0 c hxj' hxi' hbc_rev
      obtain ⟨k', hk', hksurv⟩ := hspec.1 m
      refine ⟨k' + 1, Nat.succ_pos k', ?_, hksurv⟩
      have hk' : L (k' + 1) ∈ side b y \ {b} := hk'
      have hnb : L (k' + 1) ∉ oppSide r b y := by
        intro hmem
        simp only [oppSide, Set.mem_insert_iff] at hmem
        rcases hmem with hEq | ⟨_, hnot⟩
        · exact hk'.2 hEq
        · exact hnot hk'.1
      exact ⟨side_subset_descendants hb.tree hy.1 hk'.1, hnb⟩
  exact obsSurvivorTest_iff_survives (e ω) (v ω) (points ω) hb ha hobs hlabel hleaves_all
    hne_root hfin hbr hA hi hj hxi hxj hsurvA hsurvB hk


/-! ## Permutation invariance of the decoded quantities -/

/-- The count coordinate of a permuted observation is the reindexed count. -/
@[simp] theorem obsCount_permObservation (π : Equiv.Perm ℕ) (o : Observation) (i j : ℕ)
    (q : ℚ≥0) :
    obsCount (permObservation π o) i j q = obsCount o (π i) (π j) q :=
  rfl

/-- The decoded first separation of a permuted observation is the reindexed separation. -/
theorem obsSep_permObservation (π : Equiv.Perm ℕ) (o : Observation) (i j : ℕ) :
    obsSep (permObservation π o) i j = obsSep o (π i) (π j) := by
  unfold obsSep
  apply iInf_congr
  intro q
  rfl

private theorem perm_pos_iff (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0) (x : ℕ) :
    0 < π x ↔ 0 < x := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
  constructor
  · intro h hx
    exact h (by rw [hx, hπ0])
  · intro h hx
    exact h (π.injective (by rw [hx, hπ0]))

/-- The minimum crossing count is invariant under permutations of labels fixing zero. -/
theorem minCrossCount_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (o : Observation) (i : ℕ) (s : ℝ≥0∞) (n : ℕ) :
    minCrossCount (permObservation π o) i s n = minCrossCount o (π i) s n := by
  classical
  let G : ℕ × ℕ → ℝ≥0∞ := fun p =>
    if 0 < p.1 ∧ 0 < p.2 ∧ s < obsSep (permObservation π o) i p.1 ∧
        obsSep (permObservation π o) i p.2 = s then
      obsCount (permObservation π o) p.1 p.2 (n : ℚ≥0) else ⊤
  let F : ℕ × ℕ → ℝ≥0∞ := fun p =>
    if 0 < p.1 ∧ 0 < p.2 ∧ s < obsSep o (π i) p.1 ∧ obsSep o (π i) p.2 = s then
      obsCount o p.1 p.2 (n : ℚ≥0) else ⊤
  have hG : ∀ p : ℕ × ℕ, G p = F (π p.1, π p.2) := by
    intro p
    simp only [G, F, obsSep_permObservation, obsCount_permObservation]
    have h1 := perm_pos_iff π hπ0 p.1
    have h2 := perm_pos_iff π hπ0 p.2
    by_cases hc : 0 < p.1 ∧ 0 < p.2 ∧ s < obsSep o (π i) (π p.1) ∧
        obsSep o (π i) (π p.2) = s
    · have hc' : 0 < π p.1 ∧ 0 < π p.2 ∧ s < obsSep o (π i) (π p.1) ∧
          obsSep o (π i) (π p.2) = s :=
        ⟨h1.mpr hc.1, h2.mpr hc.2.1, hc.2.2.1, hc.2.2.2⟩
      simp [hc, hc']
    · have hc' : ¬ (0 < π p.1 ∧ 0 < π p.2 ∧ s < obsSep o (π i) (π p.1) ∧
          obsSep o (π i) (π p.2) = s) :=
        fun h => hc ⟨h1.mp h.1, h2.mp h.2.1, h.2.2.1, h.2.2.2⟩
      simp [hc, hc']
  change (⨅ p, G p) = ⨅ p, F p
  calc
    (⨅ p, G p) = ⨅ p, F (π p.1, π p.2) := iInf_congr hG
    _ = ⨅ p, F p := by
      apply le_antisymm
      · apply le_iInf
        intro q
        obtain ⟨q1, q2⟩ := q
        have h := iInf_le (fun p : ℕ × ℕ => F (π p.1, π p.2)) (π.symm q1, π.symm q2)
        simpa using h
      · apply le_iInf
        intro p
        exact iInf_le (fun q : ℕ × ℕ => F q) (π p.1, π p.2)

/-- Reindexing a sum over `range (n+1)` shifted by one as a sum over `Icc 1 (n+1)`. -/
private theorem sum_range_succ_eq_sum_Icc (g : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), g (r + 1) = ∑ x ∈ Finset.Icc 1 (n + 1), g x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]

/-- For a permutation eventually fixing every index, the positive-label prefix sums are eventually
invariant. -/
private theorem sum_perm_prefix_eq (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : ∃ B : ℕ, ∀ m, B ≤ m → π m = m) (f : ℕ → ℝ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∑ r ∈ Finset.range (n + 1), f (π (r + 1)) =
        ∑ r ∈ Finset.range (n + 1), f (r + 1) := by
  classical
  obtain ⟨B, hB⟩ := hfin
  have hpos := perm_pos_iff π hπ0
  have hlt_B : ∀ m < B, π m < B := by
    intro m hm
    by_contra hge
    have hmm : B ≤ π m := le_of_not_gt hge
    have hfix : π (π m) = π m := hB (π m) hmm
    have hEq : π m = m := π.injective hfix
    exact not_lt_of_ge (hEq ▸ hmm) hm
  have hIcc_map : ∀ L : ℕ, B ≤ L → ∀ x ∈ Finset.Icc 1 L, π x ∈ Finset.Icc 1 L := by
    intro L hBL x hx
    rw [Finset.mem_Icc] at hx ⊢
    refine ⟨(hpos x).mpr hx.1, ?_⟩
    by_cases hxB : B ≤ x
    · rw [hB x hxB]; exact hx.2
    · exact le_trans (le_of_lt (hlt_B x (lt_of_not_ge hxB))) hBL
  refine ⟨B, fun n hn => ?_⟩
  let L := n + 1
  have hBL : B ≤ L := by omega
  have hs := hIcc_map L hBL
  have hsumIcc : ∑ x ∈ Finset.Icc 1 L, f (π x) = ∑ x ∈ Finset.Icc 1 L, f x := by
    have himage : (Finset.Icc 1 L).image π = Finset.Icc 1 L := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact hs x hx
      · rw [Finset.card_image_of_injective _ π.injective]
    refine Finset.sum_bij (fun x _ => π x) ?_ ?_ ?_ ?_
    · intro x hx; exact hs x hx
    · intro x _ y _ hxy; exact π.injective hxy
    · intro y hy
      have hy' : y ∈ (Finset.Icc 1 L).image π := by rwa [himage]
      rcases Finset.mem_image.mp hy' with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro x _; rfl
  have hrange : ∀ g : ℕ → ℝ,
      ∑ r ∈ Finset.range (n + 1), g (r + 1) = ∑ x ∈ Finset.Icc 1 L, g x := by
    intro g
    dsimp only [L]
    exact sum_range_succ_eq_sum_Icc g n
  rw [hrange (fun x => f (π x)), hsumIcc, ← hrange f]

/-- A permutation with finite support is eventually fixed. -/
private theorem exists_bound_of_finite_support (π : Equiv.Perm ℕ)
    (h : {m : ℕ | π m ≠ m}.Finite) : ∃ B : ℕ, ∀ m, B ≤ m → π m = m := by
  obtain ⟨B, hB⟩ := h.bddAbove
  refine ⟨B + 1, fun m hm => ?_⟩
  by_contra hne
  have hsupp : m ∈ {m : ℕ | π m ≠ m} := hne
  have hmB : m ≤ B := hB hsupp
  omega

/-- The side mass is invariant under finitely supported permutations of the positive labels. -/
theorem sideMassObs_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (k : ℕ) (t : ℝ≥0∞) :
    sideMassObs (permObservation π o) k t = sideMassObs o (π k) t := by
  classical
  let f : ℕ → ℝ := fun m => if t < obsSep o (π k) m then (1 : ℝ) else 0
  obtain ⟨B, hB⟩ := exists_bound_of_finite_support π hfin
  obtain ⟨N, hN⟩ := sum_perm_prefix_eq π hπ0 ⟨B, hB⟩ f
  have hevent : ∀ᶠ n in atTop,
      sideFreq (permObservation π o) k t n = sideFreq o (π k) t n := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    unfold sideFreq
    congr 1
    have hfun : ∀ r ∈ Finset.range (n + 1),
        (if t < obsSep (permObservation π o) k (r + 1) then (1 : ℝ) else 0) =
          f (π (r + 1)) := by
      intro r _
      simp [f, obsSep_permObservation]
    rw [Finset.sum_congr rfl hfun]
    exact hN n hn
  have hlim : limsup (fun n => sideFreq (permObservation π o) k t n) atTop =
      limsup (fun n => sideFreq o (π k) t n) atTop := limsup_congr hevent
  unfold sideMassObs sideMassReal
  rw [hlim]

/-- The minimum-count survivor test is invariant under permutations of the positive labels. -/
theorem obsSurvivorTest_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (o : Observation) (i : ℕ) (s : ℝ≥0∞) (n k : ℕ) :
    obsSurvivorTest (permObservation π o) i s n k ↔
      obsSurvivorTest o (π i) s n (π k) := by
  classical
  have hπs0 : π.symm 0 = 0 := by
    apply π.injective
    simp [hπ0]
  unfold obsSurvivorTest
  simp only [obsSep_permObservation, obsCount_permObservation,
    minCrossCount_permObservation π hπ0]
  have hposk := perm_pos_iff π hπ0 k
  constructor
  · rintro ⟨hk, hsk, m, hm, hsm, heq⟩
    exact ⟨hposk.mpr hk, hsk, π m, (perm_pos_iff π hπ0 m).mpr hm, hsm, heq⟩
  · rintro ⟨hk, hsk, m', hm', hsm', heq⟩
    refine ⟨hposk.mp hk, hsk, π.symm m', (perm_pos_iff π.symm hπs0 m').mpr hm', ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hsm'
    · simpa only [Equiv.apply_symm_apply] using heq


/-! ## Almost-sure side reading and survivor corollaries -/

/-- Almost surely, the side of the meet of two distinct positive labels is read from the strict
inequality of decoded separations. -/
theorem ae_mem_side_meet_iff_obsSep_gt
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (i j k : ℕ), 0 < i → 0 < j → i ≠ j →
        (cutLabel (e ω) (v ω) (points ω) k ∈
            side (meet (cutTreeRoot (e ω) (v ω) (points ω))
              (cutLabel (e ω) (v ω) (points ω) i)
              (cutLabel (e ω) (v ω) (points ω) j))
              (cutLabel (e ω) (v ω) (points ω) i) \
            {meet (cutTreeRoot (e ω) (v ω) (points ω))
              (cutLabel (e ω) (v ω) (points ω) i)
              (cutLabel (e ω) (v ω) (points ω) j)} ↔
          (routedCutTree (e ω) (v ω) (points ω)).τ
              (meet (cutTreeRoot (e ω) (v ω) (points ω))
                (cutLabel (e ω) (v ω) (points ω) i)
                (cutLabel (e ω) (v ω) (points ω) j)) <
            obsSep (sourceTripleCode (e ω) (v ω) (points ω)) i k) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_obsSep_eq_meet_clock hP,
    ae_cutTree_label_clock_eq_top hP, ae_cutTree_labels_leaves hP,
    CutTreeClock.ae_cutTree_positive_labels_distinct hP]
    with ω hb hobs hlabel hleaves hdist i j k hi hj hij
  have hleaves_all : ∀ i : ℕ, RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) i) := by
    intro i
    cases i with
    | zero => exact hleaves.1
    | succ i => exact (hleaves.2.2 i).1
  have hne_root : ∀ i : ℕ,
      cutLabel (e ω) (v ω) (points ω) i ≠ cutTreeRoot (e ω) (v ω) (points ω) := by
    intro i
    cases i with
    | zero => exact hleaves.2.1
    | succ i => exact (hleaves.2.2 i).2
  let r := cutTreeRoot (e ω) (v ω) (points ω)
  let L := cutLabel (e ω) (v ω) (points ω)
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hLne : L (i0 + 1) ≠ L (j0 + 1) := hdist i0 j0 (by omega)
  have hmeet_le : meet r (L (i0 + 1)) (L (j0 + 1)) ∈ RealTree.segment r (L (i0 + 1)) :=
    meet_le_left hb.tree r (L (i0 + 1)) (L (j0 + 1))
  have hmeet_ne : meet r (L (i0 + 1)) (L (j0 + 1)) ≠ L (i0 + 1) := by
    intro hEq
    have hmem : L (i0 + 1) ∈ RealTree.segment r (L (j0 + 1)) := by
      have h := meet_le_right hb.tree r (L (i0 + 1)) (L (j0 + 1))
      rw [hEq] at h
      exact h
    have hleaf := hleaves_all (i0 + 1) r (L (j0 + 1)) hmem
    rcases hleaf with hleaf | hleaf
    · exact hne_root (i0 + 1) hleaf
    · exact hLne hleaf
  have hb_Li : IsStrictAncestor r (meet r (L (i0 + 1)) (L (j0 + 1))) (L (i0 + 1)) :=
    ⟨hmeet_le, hmeet_ne⟩
  exact mem_side_iff_obsSep_gt (e ω) (v ω) (points ω) hb hobs hlabel hleaves_all hne_root hb_Li

private theorem survivesNear_anti {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    {c x : CRT f} {m n : ℕ} (hmn : m ≤ n)
    (h : SurvivesNear f u p c x (n : ℝ)) : SurvivesNear f u p c x (m : ℝ) :=
  h.mono_right (cutSet_mono f u p (by exact_mod_cast hmn))

/-- Almost surely, every crossing pair at a branchpoint has a survivor label detected by the
observable test at every horizon. -/
theorem ae_obsSurvivorTest_exists
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (n : ℕ) (b : CutTreeCarrier (e ω) (v ω) (points ω)),
        IsBranchpoint b →
        ∀ (A : Set (CutTreeCarrier (e ω) (v ω) (points ω))),
          GenuineSide (e ω) (v ω) (points ω) b A →
          ∀ {i j : ℕ}, 0 < i → 0 < j →
            cutLabel (e ω) (v ω) (points ω) i ∈ A \ {b} →
            cutLabel (e ω) (v ω) (points ω) j ∈
              descendants (cutTreeRoot (e ω) (v ω) (points ω)) b \ A →
            ∃ k : ℕ, 0 < k ∧
              obsSurvivorTest (sourceTripleCode (e ω) (v ω) (points ω)) i
                ((routedCutTree (e ω) (v ω) (points ω)).τ b) n k := by
  filter_upwards [ae_obsSurvivorTest_iff hP, ae_cutSideImage_spec hP,
    CutUniqueness.ae_bridgeData hP, ae_arcGood hP]
    with ω hiff hside hb ha n b hbr A hA i j hi hj hxi hxj
  dsimp only at hside
  have hA_orig := hA
  obtain ⟨-, y, hy, hAy⟩ := hA_orig
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hcross0 : Crosses (e ω) (v ω) (points ω) b A i0 j0 := ⟨hxi, hxj⟩
  obtain ⟨hmeet0, -⟩ := crosses_meet hb hA hcross0
  have hLne0 : cutLabel (e ω) (v ω) (points ω) (i0 + 1) ≠
      cutLabel (e ω) (v ω) (points ω) (j0 + 1) := by
    intro hEq
    apply hxj.2
    change cutLabel (e ω) (v ω) (points ω) (j0 + 1) ∈ A
    rw [← hEq]
    exact hxi.1
  have hbc_spec := CutRecords.branchCut_spec hb ha hbr hLne0 hmeet0
  have hspec := (hside b y hbr hy A hAy).2.2.2.2 i0 j0
    (CutRecords.branchCut (e ω) (v ω) (points ω) b) hxi hxj hbc_spec
  obtain ⟨k', hk', hksurv⟩ := hspec.1 n
  refine ⟨k' + 1, Nat.succ_pos k', ?_⟩
  exact (hiff n (k' + 1) (Nat.succ_pos k') b hbr A hA (i0 + 1) (j0 + 1)
    (Nat.succ_pos i0) (Nat.succ_pos j0) hxi hxj).mpr ⟨hk', hksurv⟩

/-- Almost surely, the survivors detected by the observable test at a branchpoint side converge
uniformly to the routed side image `Λ A`. -/
theorem ae_obsSurvivorTest_dist
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (b : CutTreeCarrier (e ω) (v ω) (points ω)),
        IsBranchpoint b →
        ∀ (A : Set (CutTreeCarrier (e ω) (v ω) (points ω))),
          GenuineSide (e ω) (v ω) (points ω) b A →
          ∀ {i j : ℕ}, 0 < i → 0 < j →
            cutLabel (e ω) (v ω) (points ω) i ∈ A \ {b} →
            cutLabel (e ω) (v ω) (points ω) j ∈
              descendants (cutTreeRoot (e ω) (v ω) (points ω)) b \ A →
            ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 0 < k →
              obsSurvivorTest (sourceTripleCode (e ω) (v ω) (points ω)) i
                  ((routedCutTree (e ω) (v ω) (points ω)).τ b) n k →
                dist (cutLabel (e ω) (v ω) (points ω) k)
                  ((routedCutTree (e ω) (v ω) (points ω)).Λ A) < ε := by
  filter_upwards [ae_obsSurvivorTest_iff hP, ae_cutSideImage_spec hP,
    CutUniqueness.ae_bridgeData hP, ae_arcGood hP]
    with ω hiff hside hb ha b hbr A hA i j hi hj hxi hxj ε hε
  dsimp only at hside
  have hA_orig := hA
  obtain ⟨-, y, hy, hAy⟩ := hA_orig
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hcross0 : Crosses (e ω) (v ω) (points ω) b A i0 j0 := ⟨hxi, hxj⟩
  obtain ⟨hmeet0, -⟩ := crosses_meet hb hA hcross0
  have hLne0 : cutLabel (e ω) (v ω) (points ω) (i0 + 1) ≠
      cutLabel (e ω) (v ω) (points ω) (j0 + 1) := by
    intro hEq
    apply hxj.2
    change cutLabel (e ω) (v ω) (points ω) (j0 + 1) ∈ A
    rw [← hEq]
    exact hxi.1
  have hbc_spec := CutRecords.branchCut_spec hb ha hbr hLne0 hmeet0
  have hspec := (hside b y hbr hy A hAy).2.2.2.2 i0 j0
    (CutRecords.branchCut (e ω) (v ω) (points ω) b) hxi hxj hbc_spec
  obtain ⟨N, hN⟩ := hspec.2.1 ε hε
  refine ⟨N, fun n hn k hk hQ => ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk' := (hiff n (k' + 1) (Nat.succ_pos k') b hbr A hA (i0 + 1) (j0 + 1)
    (Nat.succ_pos i0) (Nat.succ_pos j0) hxi hxj).mp hQ
  exact hN k' hk'.1 (survivesNear_anti hn hk'.2)

end CountDecoder

end AdditiveCoalescentCoupling
