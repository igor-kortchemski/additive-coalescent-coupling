module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.CutTreeClock
public import AdditiveCoalescentCoupling.Nodes.CarrierBridge
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.CutTreeMass
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import BGW.ContinuumTrees.RootedSampledReconstruction
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The clock decoder (R1.1)

This file defines the measurable clock decoder `decodedClock` on an arbitrary array
`D : RoutedCutIndex → RoutedCutIndex → ℝ`, proves its measurability and evaluates it on the
realized routed cut-tree code.

For `D` the distance array of the routed cut-tree, the height `meetHeight D a b` is the height
of the meet of the realized points `a` and `b`. The empirical weak-descendant mass
`heightMass D a s` records the limsup frequency of positive labels whose meet height with `a`
is at least `s`; the clock `decodedClock D a b` integrates its inverse over `[0, meetHeight]`.
The main identities are:

* `heightMass_eq_descendants`: for `x ⪯ P a`, the decoded mass equals `ν(𝒯_x)`;
* `decodedClock_eq`: `decodedClock D a b = τ(m(P a, P b))` for every pair of indices,
  including the root index and diagonal routing indices;
* `ae_decodedClock_eq`: the almost-sure version on any Brownian cut-rain source.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace ClockDecoder

open CutTreeClock

/-! ## Definitions on an arbitrary distance array -/

/-- The type of distance arrays on routed cut-tree indices. -/
abbrev RoutedArray := RoutedCutIndex → RoutedCutIndex → ℝ

/-- The root index `o`. -/
def rootIdx : RoutedCutIndex := Sum.inl none

/-- The label index `ℓ_i` for `i ≥ 0`. -/
def labelIdx (i : ℕ) : RoutedCutIndex := Sum.inl (some i)

/-- The routing index `z_{a,b}` for `a b : ℕ`. -/
def routeIdx (a b : ℕ) : RoutedCutIndex := Sum.inr (a, b)

/-- The height `g_D(a,b) = (D(o,a) + D(o,b) - D(a,b)) / 2`. -/
noncomputable def meetHeight (D : RoutedArray) (a b : RoutedCutIndex) : ℝ :=
  (D rootIdx a + D rootIdx b - D a b) / 2

/-- The empirical frequency in `ℝ≥0∞` of positive labels whose meet height with `a` is at
least `s`. -/
noncomputable def heightFreq (D : RoutedArray) (a : RoutedCutIndex) (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ k ∈ Finset.range (n + 1),
      if s ≤ meetHeight D a (labelIdx (k + 1)) then 1 else 0

/-- The decoded weak-descendant mass `M_D(a,s)`: the limsup of the empirical frequencies of
positive labels whose meet height with `a` is at least `s`. -/
noncomputable def heightMass (D : RoutedArray) (a : RoutedCutIndex) (s : ℝ) : ℝ≥0∞ :=
  limsup (fun n => heightFreq D a s n) atTop

/-- The decoded clock `C_D(a,b)` in real Lebesgue measure. -/
noncomputable def decodedClock (D : RoutedArray) (a b : RoutedCutIndex) : ℝ≥0∞ :=
  ∫⁻ s : ℝ, (Set.Icc (0 : ℝ) (meetHeight D a b)).indicator
    (fun s : ℝ => (heightMass D a s)⁻¹) s ∂volume

/-! ## Measurability -/

/-- The meet height is measurable in the distance array. -/
theorem measurable_meetHeight (a b : RoutedCutIndex) :
    Measurable (fun D : RoutedArray => meetHeight D a b) := by
  unfold meetHeight
  have ha : Measurable (fun D : RoutedArray => D rootIdx a) :=
    (measurable_pi_apply a).comp (measurable_pi_apply rootIdx)
  have hb : Measurable (fun D : RoutedArray => D rootIdx b) :=
    (measurable_pi_apply b).comp (measurable_pi_apply rootIdx)
  have hab : Measurable (fun D : RoutedArray => D a b) :=
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  exact ((ha.add hb).sub hab).div_const 2

/-- The empirical height frequency is jointly measurable in the array and the height. -/
theorem measurable_heightFreq_joint (a : RoutedCutIndex) (n : ℕ) :
    Measurable (fun w : RoutedArray × ℝ => heightFreq w.1 a w.2 n) := by
  unfold heightFreq
  apply Measurable.mul measurable_const
  apply Finset.measurable_sum
  intro k _
  exact Measurable.ite
    (measurableSet_le measurable_snd
      ((measurable_meetHeight a (labelIdx (k + 1))).comp measurable_fst))
    measurable_const measurable_const

/-- The decoded weak-descendant mass is jointly measurable in the array and the height. -/
theorem measurable_heightMass (a : RoutedCutIndex) :
    Measurable (fun w : RoutedArray × ℝ => heightMass w.1 a w.2) := by
  unfold heightMass
  exact Measurable.limsup fun n => measurable_heightFreq_joint a n

/-- The decoded clock is measurable in the distance array. -/
theorem measurable_decodedClock (a b : RoutedCutIndex) :
    Measurable (fun D : RoutedArray => decodedClock D a b) := by
  unfold decodedClock
  let S : Set (RoutedArray × ℝ) :=
    {w | w.2 ∈ Set.Icc (0 : ℝ) (meetHeight w.1 a b)}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {w : RoutedArray × ℝ | (0 : ℝ) ≤ w.2} :=
      measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {w : RoutedArray × ℝ | w.2 ≤ meetHeight w.1 a b} :=
      measurableSet_le measurable_snd ((measurable_meetHeight a b).comp measurable_fst)
    simpa [S, Set.ofPred_and] using h1.inter h2
  have hg : Measurable (fun w : RoutedArray × ℝ => (heightMass w.1 a w.2)⁻¹) :=
    (measurable_heightMass a).inv
  have hind : Measurable (S.indicator (fun w : RoutedArray × ℝ => (heightMass w.1 a w.2)⁻¹)) :=
    hg.indicator hS
  have hfun : (fun D : RoutedArray => ∫⁻ s : ℝ,
      (Set.Icc (0 : ℝ) (meetHeight D a b)).indicator
        (fun s : ℝ => (heightMass D a s)⁻¹) s ∂volume) =
      (fun D : RoutedArray => ∫⁻ s : ℝ,
        S.indicator (fun w : RoutedArray × ℝ => (heightMass w.1 a w.2)⁻¹) (D, s) ∂volume) := by
    funext D
    apply lintegral_congr
    intro s
    by_cases h : s ∈ Set.Icc (0 : ℝ) (meetHeight D a b)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (D, s) ∈ S from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (D, s) ∉ S from h)]
  rw [hfun]
  exact hind.lintegral_prod_right'

/-! ## Segment pushforward and evaluation on the routed cut-tree -/

/-- The height pushforward of the length measure restricted to the segment `⟦r, b⟧` is Lebesgue
measure on `[0, d(r, b)]`. -/
theorem map_height_restrict_segment {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ht : RealTree.IsRealTree Y) (r b : Y) :
    ((RealTree.lengthMeasure Y).restrict (RealTree.segment r b)).map (fun x => dist r x) =
      volume.restrict (Set.Icc (0 : ℝ) (dist r b)) := by
  classical
  let L := dist r b
  let μ : Measure Y := (RealTree.lengthMeasure Y).restrict (RealTree.segment r b)
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) L)
  have h4 : RealTree.FourPoint Y := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  have hfin : μ Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, RealTree.lengthMeasure_segment h4 (ht r b).1]
    exact ENNReal.ofReal_ne_top
  have hmufin : IsFiniteMeasure μ := ⟨by rw [lt_top_iff_ne_top]; exact hfin⟩
  have hmapfin : IsFiniteMeasure (μ.map (fun x : Y => dist r x)) :=
    Measure.isFiniteMeasure_map μ (fun x : Y => dist r x)
  refine Measure.ext_of_Iic (μ.map (fun x : Y => dist r x)) ν ?_
  intro a
  obtain ⟨γ, hγ⟩ := (ht r b).1
  have hmeas_dist : Measurable (fun z : Y => dist r z) :=
    (continuous_dist.comp (continuous_const.prodMk continuous_id)).measurable
  have hmap : (μ.map (fun z : Y => dist r z)) (Set.Iic a) =
      μ ((fun z : Y => dist r z) ⁻¹' Set.Iic a) := by
    rw [Measure.map_apply hmeas_dist measurableSet_Iic]
  rw [hmap]
  have hSmeas : MeasurableSet ((fun z : Y => dist r z) ⁻¹' Set.Iic a) :=
    measurableSet_Iic.preimage hmeas_dist
  have hrestr : μ ((fun z : Y => dist r z) ⁻¹' Set.Iic a) =
      RealTree.lengthMeasure Y
        (((fun z : Y => dist r z) ⁻¹' Set.Iic a) ∩ RealTree.segment r b) := by
    rw [Measure.restrict_apply hSmeas]
  rw [hrestr]
  have hseg := lengthMeasure_segment_apply ht hγ hSmeas
  calc
    RealTree.lengthMeasure Y
        (((fun z : Y => dist r z) ⁻¹' Set.Iic a) ∩ RealTree.segment r b)
        = volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧
            γ t ∈ ((fun z : Y => dist r z) ⁻¹' Set.Iic a)} := hseg
    _ = volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ t ≤ a} := by
          congr 1
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
          constructor
          · rintro ⟨ht, hdist⟩
            exact ⟨ht, by rwa [hγ.dist_left ht] at hdist⟩
          · rintro ⟨ht, hle⟩
            exact ⟨ht, by rwa [hγ.dist_left ht]⟩
    _ = ν (Set.Iic a) := by
          rw [Measure.restrict_apply measurableSet_Iic]
          congr 1
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact and_comm

/-- On the routed cut-tree, the meet height is the root distance of the realized meet. -/
theorem meetHeight_routedCutCode (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (a b : RoutedCutIndex) :
    meetHeight (routedCutCode f u p) a b =
      dist (cutTreeRoot f u p)
        (meet (cutTreeRoot f u p) (routedCutPoint f u p a) (routedCutPoint f u p b)) := by
  have hroot : routedCutPoint f u p rootIdx = cutTreeRoot f u p := rfl
  have h := meet_height ht (cutTreeRoot f u p)
    (routedCutPoint f u p a) (routedCutPoint f u p b)
  unfold meetHeight routedCutCode
  rw [hroot]
  linarith

/-- On the realized routed code, the decoded weak-descendant mass at the height of an ancestor
of `P a` is the cut-tree mass of its descendant cone. -/
theorem heightMass_eq_descendants
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hgood : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (hnoatom : ∀ z : CutTreeCarrier f u p,
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) {z} = 0)
    (a : RoutedCutIndex) (x : CutTreeCarrier f u p)
    (hx : IsAncestor (cutTreeRoot f u p) x (routedCutPoint f u p a)) :
    heightMass (routedCutCode f u p) a (dist (cutTreeRoot f u p) x) =
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
        (descendants (cutTreeRoot f u p) x) := by
  classical
  let r := cutTreeRoot f u p
  let P := routedCutPoint f u p
  let D := routedCutCode f u p
  let L := cutLabel f u p
  let A : RootedFourPointArray := cutArray f u p
  let μ : Measure (CutTreeCarrier f u p) :=
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
  let E : Set (CutTreeCarrier f u p) := descendants r x
  have hEclosed : IsClosed E := isClosed_descendants ht r x
  have hEmeas : MeasurableSet E := hEclosed.measurableSet
  have hbdry : μ (frontier E) = 0 := by
    refine measure_mono_null (frontier_descendants_subset ht r x) ?_
    simpa [μ] using hnoatom x
  have hlim := tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good f u p hgood
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hbdry
  have hmem : ∀ k : ℕ, L (k + 1) ∈ E ↔
      dist r x ≤ meetHeight D a (labelIdx (k + 1)) := by
    intro k
    have h1 : L (k + 1) ∈ E ↔
        IsAncestor r x (meet r (P a) (L (k + 1))) := by
      simpa [E, L, P] using
        mem_descendants_iff_meet ht (r := r) (x := x) (L := P a) (y := L (k + 1)) hx
    have h2 : IsAncestor r x (meet r (P a) (L (k + 1))) ↔
        dist r x ≤ dist r (meet r (P a) (L (k + 1))) :=
      isAncestor_iff_dist_le_of_mem_segment ht hx
        (meet_le_left ht r (P a) (L (k + 1)))
    have h3 : dist r (meet r (P a) (L (k + 1))) =
        meetHeight D a (labelIdx (k + 1)) := by
      have hP : P (labelIdx (k + 1)) = L (k + 1) := rfl
      rw [← hP]
      exact (meetHeight_routedCutCode f u p ht a (labelIdx (k + 1))).symm
    exact h1.trans (h2.trans (by rw [h3]))
  have hfreq : ∀ n : ℕ,
      heightFreq D a (dist r x) n =
        (rootedEmpiricalPrefix A n : Measure (CutTreeCarrier f u p)) E := by
    intro n
    unfold heightFreq
    rw [rootedEmpiricalPrefix_toMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    congr 1
    simp_rw [Measure.dirac_apply' _ hEmeas]
    symm
    refine (Fin.sum_univ_eq_sum_range
      (fun k : ℕ => E.indicator (1 : CutTreeCarrier f u p → ℝ≥0∞)
        (rootedPositiveLabels A k)) (n + 1)).trans ?_
    refine Finset.sum_congr rfl ?_
    intro k _
    have hpos : rootedPositiveLabels A k = L (k + 1) := rfl
    rw [hpos]
    by_cases h : L (k + 1) ∈ E
    · have h' := (hmem k).mp h
      simp [Set.indicator, h, h']
    · have h' : ¬ dist r x ≤ meetHeight D a (labelIdx (k + 1)) :=
        fun hh => h ((hmem k).mpr hh)
      simp [Set.indicator, h, h']
  have hlim' : Tendsto (fun n => heightFreq D a (dist r x) n) atTop (𝓝 (μ E)) :=
    hport.congr (fun n => (hfreq n).symm)
  have hlimsup : heightMass D a (dist r x) = μ E := hlim'.limsup_eq
  simpa [heightMass, D, r, μ] using hlimsup

/-- On the realized routed code, the decoded clock at any pair of indices is the cut-tree clock
at their meet. -/
theorem decodedClock_eq
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hgood : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (hnoatom : ∀ z : CutTreeCarrier f u p,
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) {z} = 0)
    (a b : RoutedCutIndex) :
    decodedClock (routedCutCode f u p) a b =
      (routedCutTree f u p).τ
        (meet (cutTreeRoot f u p) (routedCutPoint f u p a) (routedCutPoint f u p b)) := by
  classical
  let Y := CutTreeCarrier f u p
  let r := cutTreeRoot f u p
  let P := routedCutPoint f u p
  let D := routedCutCode f u p
  let m := meet r (P a) (P b)
  let μ : Measure Y := ((routedCutTree f u p).ν : Measure Y)
  let fR : ℝ → ℝ≥0∞ := fun s => (heightMass D a s)⁻¹
  let g : Y → ℝ := fun z => dist r z
  have hf : Measurable fR :=
    ((measurable_heightMass a).comp (measurable_const.prodMk measurable_id)).inv
  have hg : Measurable g :=
    (continuous_dist.comp (continuous_const.prodMk continuous_id)).measurable
  have hheight : meetHeight D a b = dist r m := by
    simpa [D, r, m, P] using meetHeight_routedCutCode f u p ht a b
  have hclock : decodedClock D a b =
      ∫⁻ s : ℝ, fR s ∂(volume.restrict (Set.Icc (0 : ℝ) (dist r m))) := by
    unfold decodedClock
    rw [hheight, lintegral_indicator measurableSet_Icc]
  have hmap := lintegral_map
    (μ := (RealTree.lengthMeasure Y).restrict (RealTree.segment r m))
    (f := fR) (g := g) hf hg
  rw [map_height_restrict_segment ht r m] at hmap
  have hcongr : (∫⁻ z : Y, fR (g z)
      ∂((RealTree.lengthMeasure Y).restrict (RealTree.segment r m))) =
      (routedCutTree f u p).τ m := by
    have hta : ∀ᵐ z ∂((RealTree.lengthMeasure Y).restrict (RealTree.segment r m)),
        fR (g z) = (μ (descendants r z))⁻¹ := by
      filter_upwards [ae_restrict_mem (RealTree.measurableSet_segment r m)] with z hz
      have hzPa : IsAncestor r z (P a) :=
        isAncestor_trans ht hz (meet_le_left ht r (P a) (P b))
      have hz_eq := heightMass_eq_descendants f u p ht hgood hnoatom a z hzPa
      simpa [fR, g, D, r, μ] using congrArg (fun t : ℝ≥0∞ => t⁻¹) hz_eq
    rw [lintegral_congr_ae hta]
    rfl
  calc
    decodedClock D a b
        = ∫⁻ s : ℝ, fR s ∂(volume.restrict (Set.Icc (0 : ℝ) (dist r m))) := hclock
    _ = ∫⁻ z : Y, fR (g z)
          ∂((RealTree.lengthMeasure Y).restrict (RealTree.segment r m)) := hmap
    _ = (routedCutTree f u p).τ m := hcongr

/-- Almost surely under any Brownian cut-rain source, the decoded clock at every pair of indices
equals the cut-tree clock at the meet of the corresponding point and label. -/
theorem ae_decodedClock_eq
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ a b : RoutedCutIndex,
      decodedClock (routedCutCode (e ω) (v ω) (points ω)) a b =
        clock (cutTreeRoot (e ω) (v ω) (points ω))
          ((routedCutTree (e ω) (v ω) (points ω)).ν :
            Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
          (meet (cutTreeRoot (e ω) (v ω) (points ω))
            (routedCutPoint (e ω) (v ω) (points ω) a)
            (routedCutPoint (e ω) (v ω) (points ω) b)) := by
  filter_upwards [ae_brownianCutTree_reconstructionGood hP, ae_cutTree_compact_realTree hP,
    ae_cutTree_noAtoms hP] with ω hgood hcompact hnoatom a b
  exact decodedClock_eq (e ω) (v ω) (points ω) hcompact.2 hgood hnoatom a b

end ClockDecoder

end AdditiveCoalescentCoupling
