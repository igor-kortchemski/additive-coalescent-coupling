module

public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.CarrierBridge
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLaw
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import BGW.Fragmentation.BrownianCutTree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clock and mass identities of the cut tree (Node B3)

This file proves deterministic and almost-sure identities relating the clock `τ` of the
routed cut-tree to the Breadth-first/component masses of the Brownian CRT.  In particular, for
distinct positive labels, the clock at their meet is their first separation time; along an
ancestral segment the clock is the inverse of the cumulative component mass integral; and the
closed sides and descendant cones have the corresponding closed and left-limit masses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutTreeClock

/-! ## Basic genealogy of sides and meets -/

variable {X : Type*} [MetricSpace X]

/-- If `x ⪯ m` and both `x` and `m` lie on `⟦r,L⟧` and `x ∈ ⟦L,m⟧`, then `x = m`. -/
private theorem eq_of_isAncestor_of_mem_segment_comm {r x m L : X}
    (hxL : IsAncestor r x L) (hmL : IsAncestor r m L) (hxm : IsAncestor r x m)
    (hxLm : x ∈ RealTree.segment L m) : x = m := by
  rw [IsAncestor, RealTree.mem_segment_iff] at hxL hmL hxm
  rw [RealTree.mem_segment_iff] at hxLm
  have hcomm1 : dist m L = dist L m := dist_comm m L
  have hcomm2 : dist x L = dist L x := dist_comm x L
  have hdist : dist x m = 0 := by
    linarith [dist_nonneg (x := x) (y := m)]
  exact dist_eq_zero.mp hdist

/-- If `x ⪯ m ⪯ y` and `x` lies on `⟦m,y⟧`, then `x = m`. -/
private theorem eq_of_isAncestor_of_mem_segment_away {r x m y : X}
    (hxm : IsAncestor r x m) (hmy : IsAncestor r m y) (hxy : IsAncestor r x y)
    (hxmy : x ∈ RealTree.segment m y) : x = m := by
  rw [IsAncestor, RealTree.mem_segment_iff] at hxm hmy hxy
  rw [RealTree.mem_segment_iff] at hxmy
  have hcomm : dist m x = dist x m := dist_comm m x
  have hzero : dist x m = 0 := by
    linarith [dist_nonneg (x := x) (y := m)]
  exact dist_eq_zero.mp hzero

/-- For a strict ancestor `x` of `L`, a point `y ≠ x` lies in `side x L` exactly when the
meet `meet r L y` is a strict descendant of `x`. -/
theorem mem_side_iff_meet_strict (ht : RealTree.IsRealTree X) {r x L y : X}
    (hxL : IsStrictAncestor r x L) (hyx : y ≠ x) :
    y ∈ side x L ↔ IsStrictAncestor r x (meet r L y) := by
  have h := mem_side_iff ht x L y
  simp only [hyx, false_or, RealTree.segment_comm y L] at h
  rw [h]
  constructor
  · intro hnot
    set m := meet r L y with hmdef
    have hmL : IsAncestor r m L := meet_le_left ht r L y
    have hm_seg_Ly : m ∈ RealTree.segment L y := meet_mem_segment_xy ht r L y
    have hm_not_Lm : x ∉ RealTree.segment L m := by
      intro hxLm
      exact hnot (segment_prefix ht hm_seg_Ly hxLm)
    have hx_not_mL : x ∉ RealTree.segment m L := by
      intro hmem
      exact hm_not_Lm (by simpa only [RealTree.segment_comm m L] using hmem)
    have hx_rm : x ∈ RealTree.segment r m := by
      have hsplit := segment_split ht hmL
      have hxmem : x ∈ RealTree.segment r m ∪ RealTree.segment m L := by
        rw [← hsplit]
        exact hxL.1
      exact hxmem.resolve_right hx_not_mL
    have hxm : IsAncestor r x m := hx_rm
    have hne : x ≠ m := by
      intro hEq
      apply hnot
      rw [hEq]
      exact hm_seg_Ly
    exact ⟨hxm, hne⟩
  · rintro ⟨hxm, hne⟩
    intro hmem
    set m := meet r L y with hmdef
    have hm_seg_Ly : m ∈ RealTree.segment L y := meet_mem_segment_xy ht r L y
    have hx_Lm : x ∈ RealTree.segment L m := by
      have hsplit := segment_split ht hm_seg_Ly
      have hxmem : x ∈ RealTree.segment L m ∪ RealTree.segment m y := by
        rw [← hsplit]
        exact hmem
      rcases hxmem with h | h
      · exact h
      · -- `x` is below `m`, contradicting `x ⪯ m`.
        have hmy : IsAncestor r m y := meet_le_right ht r L y
        have hxy : IsAncestor r x y := segment_suffix ht hmy h
        exfalso
        exact hne (eq_of_isAncestor_of_mem_segment_away hxm hmy hxy h)
    have hxL : IsAncestor r x L := hxL.1
    have hmL : IsAncestor r m L := meet_le_left ht r L y
    exact hne (eq_of_isAncestor_of_mem_segment_comm hxL hmL hxm hx_Lm)


/-- Membership in the descendant cone of a point on `⟦r,L⟧` is decided by the meet with `L`. -/
theorem mem_descendants_iff_meet (ht : RealTree.IsRealTree X) {r x L y : X}
    (hxL : IsAncestor r x L) :
    y ∈ descendants r x ↔ IsAncestor r x (meet r L y) := by
  rw [descendants, Set.mem_ofPred_eq, isAncestor_meet_iff ht r x L y, and_iff_right hxL]

variable (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)

/-- The Brownian component mass of the `i`-th retained mark at horizon `s`, as an extended
nonnegative real. -/
noncomputable def cutMassAt (i : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (brownianCutMass f u p i s)

/-- The left limit in horizon of the component mass, with the convention `1` at or below `0`. -/
noncomputable def cutMassLeft (i : ℕ) (s : ℝ) : ℝ≥0∞ :=
  if s ≤ 0 then 1 else ⨅ r : {r : ℝ // 0 ≤ r ∧ r < s}, cutMassAt f u p i r.1

/-- The cumulative component mass from time `0` to time `s`. -/
noncomputable def cumulativeMass (i : ℕ) (s : ℝ) : ℝ :=
  ∫ r in Set.Icc 0 s, brownianCutMass f u p i r

/-- Component masses are antitone in the horizon. -/
theorem brownianCutMass_antitone (i : ℕ) :
    AntitoneOn (fun s => brownianCutMass f u p i s) (Set.Ici 0) := by
  have hmono : MonotoneOn (cutSet f u p) (Set.Ici 0) :=
    fun _ _ _ _ hst => cutSet_mono f u p hst
  unfold brownianCutMass
  exact fullComponentMass_anti (Coding.mass (codedExcursion f)).toFiniteMeasure hmono
    (crtMark f u i)

theorem brownianCutMass_nonneg (i : ℕ) (s : ℝ) : 0 ≤ brownianCutMass f u p i s :=
  measureReal_nonneg

theorem brownianCutMass_le_one (i : ℕ) (s : ℝ) : brownianCutMass f u p i s ≤ 1 := by
  unfold brownianCutMass fullComponentMass
  exact (measureReal_mono (subset_univ _)).trans (by simp)

/-- Before the first separation, the two component masses coincide. -/
theorem brownianCutMass_eq_of_lt_firstSeparation {a b : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < separation f u p a b) :
    brownianCutMass f u p a s = brownianCutMass f u p b s := by
  unfold brownianCutMass
  have hlt' : ENNReal.ofReal s < firstSeparation (cutSet f u p)
      (crtMark f u a) (crtMark f u b) := by
    simpa only [separation] using hlt
  exact fullComponentMass_eq_of_lt_firstSeparation
    (Coding.mass (codedExcursion f)).toFiniteMeasure hs hlt' 

/-- Empirical frequency of positive labels whose first separation from label `i` is strictly
after horizon `s`. -/
noncomputable def empiricalOpenFreq (i : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
    if ENNReal.ofReal s < separation f u p i (j + 1) then (1 : ℝ) else 0

/-- Empirical frequency of positive labels whose first separation from label `i` is at least
horizon `s`. -/
noncomputable def empiricalClosedFreq (i : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
    if ENNReal.ofReal s ≤ separation f u p i (j + 1) then (1 : ℝ) else 0

/-- The real left limit of the component masses. -/
noncomputable def cutMassLeftReal (i : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else ⨅ r : {r : ℝ // 0 ≤ r ∧ r < s}, brownianCutMass f u p i r.1

/-- The empirical separation-frequency law of large numbers at all positive labels and real
horizons. -/
structure SeparationFrequency : Prop where
  open_freq : ∀ (i : ℕ), 1 ≤ i → ∀ (s : ℝ), 0 ≤ s →
    Tendsto (fun n => empiricalOpenFreq f u p i s n) atTop
      (𝓝 (brownianCutMass f u p i s))
  closed_freq : ∀ (i : ℕ), 1 ≤ i → ∀ (s : ℝ), 0 ≤ s →
    Tendsto (fun n => empiricalClosedFreq f u p i s n) atTop
      (𝓝 (cutMassLeftReal f u p i s))

/-- Along a common root segment, ancestry agrees with nondecreasing root distance. -/
theorem isAncestor_iff_dist_le_of_mem_segment (ht : RealTree.IsRealTree X) {r x y z : X}
    (hx : x ∈ RealTree.segment r z) (hy : y ∈ RealTree.segment r z) :
    IsAncestor r x y ↔ dist r x ≤ dist r y := by
  constructor
  · intro hxy
    change x ∈ RealTree.segment r y at hxy
    rw [RealTree.mem_segment_iff] at hxy
    linarith [dist_nonneg (x := x) (y := y)]
  · intro hle
    rcases isAncestor_total_of_ancestor ht hx hy with hxy | hyx
    · exact hxy
    · have hyx' : y ∈ RealTree.segment r x := hyx
      rw [RealTree.mem_segment_iff] at hyx'
      have hzero : dist y x = 0 := by
        linarith [dist_nonneg (x := y) (y := x)]
      have hyeq : y = x := dist_eq_zero.mp hzero
      rw [hyeq]
      exact RealTree.right_mem_segment r x

/-- Two points on a common root segment with equal root distance coincide. -/
private theorem eq_of_mem_segment_of_dist_eq (ht : RealTree.IsRealTree X) {r x y z : X}
    (hx : x ∈ RealTree.segment r z) (hy : y ∈ RealTree.segment r z)
    (hdist : dist r x = dist r y) : x = y := by
  rcases isAncestor_total_of_ancestor ht hx hy with hxy | hyx
  · have hxy' : x ∈ RealTree.segment r y := hxy
    rw [RealTree.mem_segment_iff] at hxy'
    have hzero : dist x y = 0 := by linarith [dist_nonneg (x := x) (y := y)]
    exact dist_eq_zero.mp hzero
  · have hyx' : y ∈ RealTree.segment r x := hyx
    rw [RealTree.mem_segment_iff] at hyx'
    have hzero : dist y x = 0 := by linarith [dist_nonneg (x := y) (y := x)]
    exact (dist_eq_zero.mp hzero).symm

/-- First separation of a mark from itself is infinite. -/
@[simp] theorem separation_self (i : ℕ) : separation f u p i i = ⊤ := by
  unfold separation firstSeparation separationTimes
  simp

/-- The cumulative mass at time zero vanishes. -/
@[simp] theorem cumulativeMass_zero (i : ℕ) : cumulativeMass f u p i 0 = 0 := by
  simp [cumulativeMass]

/-- For nonnegative times, the cumulative mass is an interval integral. -/
theorem cumulativeMass_eq_intervalIntegral {i : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    cumulativeMass f u p i s = ∫ r in (0 : ℝ)..s, brownianCutMass f u p i r := by
  rw [cumulativeMass, intervalIntegral.integral_of_le hs]
  rw [← integral_Icc_eq_integral_Ioc]

/-- If the component mass is positive at every horizon, the cumulative mass is strictly
increasing. -/
theorem cumulativeMass_strictMonoOn {i : ℕ}
    (hint : IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hpos : ∀ r : ℝ, 0 ≤ r → 0 < brownianCutMass f u p i r) :
    StrictMonoOn (cumulativeMass f u p i) (Set.Ici 0) := by
  intro a ha b hb hab
  have hai : IntervalIntegrable (brownianCutMass f u p i) volume (0 : ℝ) a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    exact hint.mono_set (fun x hx => le_of_lt hx.1)
  have habi : IntervalIntegrable (brownianCutMass f u p i) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hint.mono_set (fun x hx => le_trans ha (le_of_lt hx.1))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hai habi
  have hpos_int : 0 < ∫ r in a..b, brownianCutMass f u p i r :=
    intervalIntegral.intervalIntegral_pos_of_pos_on habi
      (fun x hx => hpos x (le_trans ha (le_of_lt hx.1))) hab
  rw [cumulativeMass_eq_intervalIntegral f u p (i := i) (s := a) ha,
    cumulativeMass_eq_intervalIntegral f u p (i := i) (s := b) hb]
  linarith

/-- If the height formula `d(ρ,x) = ∫_0^{τ_x} μ_r(U_i)` holds at a point `x` on `⟦ρ,L_i⟧`
and the recorded clock is finite, then the clock equals the cumulative-mass inverse of the
height. -/
theorem cumulativeMass_clock_eq {i : ℕ}
    (hint : IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hpos : ∀ r : ℝ, 0 ≤ r → 0 < brownianCutMass f u p i r)
    {x : CutTreeCarrier f u p} (hτ : (routedCutTree f u p).τ x ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t)
    (hheight : dist (cutTreeRoot f u p) x =
      cumulativeMass f u p i ((routedCutTree f u p).τ x).toReal)
    (htarget : dist (cutTreeRoot f u p) x = cumulativeMass f u p i t) :
    (routedCutTree f u p).τ x = ENNReal.ofReal t := by
  have hτ0 : 0 ≤ ((routedCutTree f u p).τ x).toReal := ENNReal.toReal_nonneg
  have heq : cumulativeMass f u p i ((routedCutTree f u p).τ x).toReal =
      cumulativeMass f u p i t := hheight.symm.trans htarget
  have hle : (routedCutTree f u p).τ x ≤ ENNReal.ofReal t := by
    by_contra hnot
    have hlt : ENNReal.ofReal t < (routedCutTree f u p).τ x := lt_of_not_ge hnot
    have htlt : t < ((routedCutTree f u p).τ x).toReal := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal ht hτ] at hlt
      exact hlt
    have hstrict := cumulativeMass_strictMonoOn f u p hint hpos ht hτ0 htlt
    linarith
  have hle' : t ≤ ((routedCutTree f u p).τ x).toReal := by
    by_contra hnot
    have hlt : ((routedCutTree f u p).τ x).toReal < t := lt_of_not_ge hnot
    have hstrict := cumulativeMass_strictMonoOn f u p hint hpos hτ0 ht hlt
    linarith
  have heqreal : ((routedCutTree f u p).τ x).toReal = t := le_antisymm
    (by
      by_contra hnot
      have hlt : t < ((routedCutTree f u p).τ x).toReal := lt_of_not_ge hnot
      have hstrict := cumulativeMass_strictMonoOn f u p hint hpos ht hτ0 hlt
      linarith)
    hle'
  rw [← ENNReal.ofReal_toReal hτ]
  exact congrArg ENNReal.ofReal heqreal

/-- The height of the meet of two positive labels is the cumulative component mass up to their
first separation time. -/
theorem meet_height_eq_cumulativeMass
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hD : IsRootedFourPointArray (brownianCutDistanceArray f u p))
    (hint : ∀ i, IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    {a b : ℕ}
    (hsep : SeparatedEventually (cutSet f u p) (crtMark f u a) (crtMark f u b)) :
    dist (cutTreeRoot f u p)
        (meet (cutTreeRoot f u p) (cutLabel f u p a) (cutLabel f u p b)) =
      cumulativeMass f u p a (separation f u p a b).toReal := by
  let P := cutSet f u p
  let marks := crtMark f u
  let μ := (Coding.mass (codedExcursion f)).toFiniteMeasure
  let m (i : ℕ) (s : ℝ) := brownianCutMass f u p i s
  let t : ℝ := (separation f u p a b).toReal
  have htop : separation f u p a b ≠ ⊤ :=
    (firstSeparation_ne_top_iff P (marks a) (marks b)).mpr hsep
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hsep_toReal : t = sInf (separationTimes P (marks a) (marks b)) :=
    firstSeparation_toReal hsep
  have hroot_a : dist (cutTreeRoot f u p) (cutLabel f u p a) = ∫ s in Set.Ici 0, m a s := by
    rw [dist_cutTreeRoot_cutLabel f u p hD a]
    change ∫ s in Set.Ici 0, fullComponentMass μ P s (marks a) = _
    rw [show (fun s => fullComponentMass μ P s (marks a)) = m a from rfl]
  have hroot_b : dist (cutTreeRoot f u p) (cutLabel f u p b) = ∫ s in Set.Ici 0, m b s := by
    rw [dist_cutTreeRoot_cutLabel f u p hD b]
    change ∫ s in Set.Ici 0, fullComponentMass μ P s (marks b) = _
    rw [show (fun s => fullComponentMass μ P s (marks b)) = m b from rfl]
  have hint_a' : IntegrableOn (fun s => fullComponentMass μ P s (marks a)) (Set.Ici 0) := by
    change IntegrableOn (brownianCutMass f u p a) (Set.Ici 0)
    exact hint a
  have hint_b' : IntegrableOn (fun s => fullComponentMass μ P s (marks b)) (Set.Ici 0) := by
    change IntegrableOn (brownianCutMass f u p b) (Set.Ici 0)
    exact hint b
  have hpair : dist (cutLabel f u p a) (cutLabel f u p b) =
      ∫ s in Set.Ici t, m a s + m b s := by
    rw [dist_cutLabel f u p hD a b]
    change pairCutDistance μ P (marks a) (marks b) = _
    have h := sampledCutDistance_label_label_eq_integral μ P marks hsep hint_a' hint_b'
    change pairCutDistance μ P (marks a) (marks b) = _ at h
    rw [h, show sInf (separationTimes P (marks a) (marks b)) = t from hsep_toReal.symm]
    rfl
  have hint_a_t : IntegrableOn (m a) (Set.Ici t) := by
    change IntegrableOn (brownianCutMass f u p a) (Set.Ici t)
    exact (hint a).mono_set (Set.Ici_subset_Ici.mpr ht0)
  have hint_b_t : IntegrableOn (m b) (Set.Ici t) := by
    change IntegrableOn (brownianCutMass f u p b) (Set.Ici t)
    exact (hint b).mono_set (Set.Ici_subset_Ici.mpr ht0)
  have hsplit_a : (∫ s in Set.Ici 0, m a s) - (∫ s in Set.Ici t, m a s) =
      ∫ s in Set.Ico 0 t, m a s :=
    intervalIntegral.integral_Ici_sub_Ici (by
      change IntegrableOn (brownianCutMass f u p a) (Set.Ici 0)
      exact hint a) ht0
  have hsplit_b : (∫ s in Set.Ici 0, m b s) - (∫ s in Set.Ici t, m b s) =
      ∫ s in Set.Ico 0 t, m b s :=
    intervalIntegral.integral_Ici_sub_Ici (by
      change IntegrableOn (brownianCutMass f u p b) (Set.Ici 0)
      exact hint b) ht0
  have hpair_add : (∫ s in Set.Ici t, m a s + m b s) =
      (∫ s in Set.Ici t, m a s) + (∫ s in Set.Ici t, m b s) :=
    integral_add hint_a_t hint_b_t
  have hpref_eq : (∫ s in Set.Ico 0 t, m a s) = ∫ s in Set.Ico 0 t, m b s := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hst : s < t := hs.2
    exact brownianCutMass_eq_of_lt_firstSeparation f u p hs0 (by
      rw [ENNReal.ofReal_lt_iff_lt_toReal hs0 htop]
      exact hst)
  have hmeet := meet_height ht (cutTreeRoot f u p) (cutLabel f u p a) (cutLabel f u p b)
  have hdist : dist (cutTreeRoot f u p)
      (meet (cutTreeRoot f u p) (cutLabel f u p a) (cutLabel f u p b)) =
      ((∫ s in Set.Ici 0, m a s) + (∫ s in Set.Ici 0, m b s) -
        ((∫ s in Set.Ici t, m a s) + (∫ s in Set.Ici t, m b s))) / 2 := by
    rw [hroot_a, hroot_b, hpair, hpair_add] at hmeet
    linarith
  have hfinal : ((∫ s in Set.Ici 0, m a s) + (∫ s in Set.Ici 0, m b s) -
        ((∫ s in Set.Ici t, m a s) + (∫ s in Set.Ici t, m b s))) / 2 =
      ∫ s in Set.Ico 0 t, m a s := by
    have hA : (∫ s in Set.Ici 0, m a s) - (∫ s in Set.Ici t, m a s) =
        ∫ s in Set.Ico 0 t, m a s := hsplit_a
    have hB : (∫ s in Set.Ici 0, m b s) - (∫ s in Set.Ici t, m b s) =
        ∫ s in Set.Ico 0 t, m b s := hsplit_b
    rw [← hpref_eq] at hB
    linarith
  rw [hdist, hfinal]
  exact (integral_Icc_eq_integral_Ico (f := m a) (x := (0 : ℝ)) (y := t)).symm

/-- Membership of a positive label in the descendant cone at a point of the ancestral segment,
in terms of the first separation from the reference positive label. -/
theorem mem_descendants_iff_separation_ge
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hD : IsRootedFourPointArray (brownianCutDistanceArray f u p))
    (hint : ∀ i, IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < brownianCutMass f u p i r)
    {i : ℕ} (hi : 1 ≤ i)
    (hsep_fin : ∀ k : ℕ, 1 ≤ k → k ≠ i → separation f u p i k ≠ ⊤)
    {z : CutTreeCarrier f u p}
    (hz : z ∈ RealTree.segment (cutTreeRoot f u p) (cutLabel f u p i))
    {s : ℝ} (hs0 : 0 ≤ s)
    (hzs : dist (cutTreeRoot f u p) z = cumulativeMass f u p i s)
    (k : ℕ) (hk : 1 ≤ k) :
    cutLabel f u p k ∈ descendants (cutTreeRoot f u p) z ↔
      ENNReal.ofReal s ≤ separation f u p i k := by
  by_cases hki : k = i
  · subst k
    rw [separation_self]
    simp only [le_top, iff_true]
    simpa [descendants, IsAncestor] using hz
  · have htop := hsep_fin k hk hki
    have hsepEv : SeparatedEventually (cutSet f u p) (crtMark f u i) (crtMark f u k) :=
      (firstSeparation_ne_top_iff (cutSet f u p) (crtMark f u i) (crtMark f u k)).mp (by
        simpa [separation] using htop)
    have hmeet_mem : meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k) ∈
        RealTree.segment (cutTreeRoot f u p) (cutLabel f u p i) :=
      meet_mem_left ht (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)
    have hmeet_height := meet_height_eq_cumulativeMass f u p ht hD hint hsepEv
    have hiff : cutLabel f u p k ∈ descendants (cutTreeRoot f u p) z ↔
        dist (cutTreeRoot f u p) z ≤
          dist (cutTreeRoot f u p)
            (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)) := by
      rw [mem_descendants_iff_meet ht hz]
      exact isAncestor_iff_dist_le_of_mem_segment ht hz hmeet_mem
    rw [hiff, hzs, hmeet_height]
    have htk0 : 0 ≤ (separation f u p i k).toReal := ENNReal.toReal_nonneg
    have hstrict := cumulativeMass_strictMonoOn f u p (hint i) (hpos i hi)
    constructor
    · intro hle
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr
        ((hstrict.le_iff_le hs0 htk0).mp hle)
    · intro hle
      exact (hstrict.le_iff_le hs0 htk0).mpr
        ((ENNReal.ofReal_le_iff_le_toReal htop).mp hle)

/-- Membership of a positive label in the side at a non-root point `z` of the ancestral segment,
in terms of strict comparison of first separation times. -/
theorem mem_side_iff_separation_gt
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hD : IsRootedFourPointArray (brownianCutDistanceArray f u p))
    (hint : ∀ i, IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < brownianCutMass f u p i r)
    (hlabels_leaf : ∀ k : ℕ, 1 ≤ k → RealTree.IsLeaf (cutLabel f u p k))
    {i : ℕ} (hi : 1 ≤ i)
    (hsep_fin : ∀ k : ℕ, 1 ≤ k → k ≠ i → separation f u p i k ≠ ⊤)
    {z : CutTreeCarrier f u p}
    (hzLp : IsStrictAncestor (cutTreeRoot f u p) z (cutLabel f u p i))
    (hnonleaf_z : ¬ RealTree.IsLeaf z)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hzs : dist (cutTreeRoot f u p) z = cumulativeMass f u p i s)
    (k : ℕ) (hk : 1 ≤ k) :
    cutLabel f u p k ∈ side z (cutLabel f u p i) ↔
      ENNReal.ofReal s < separation f u p i k := by
  by_cases hki : k = i
  · subst k
    rw [separation_self]
    simp only [ENNReal.ofReal_lt_top, iff_true]
    exact Or.inr (mem_connectedComponentIn (by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact hzLp.2.symm))
  · have htop := hsep_fin k hk hki
    have hleaf_k := hlabels_leaf k hk
    have hne_kz : cutLabel f u p k ≠ z := fun h => hnonleaf_z (h ▸ hleaf_k)
    have hside := mem_side_iff_meet_strict ht (r := cutTreeRoot f u p) hzLp hne_kz
    have hdesc := mem_descendants_iff_separation_ge f u p ht hD hint hpos hi hsep_fin
      hzLp.1 hs0 hzs k hk
    have hmeet_mem : meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k) ∈
        RealTree.segment (cutTreeRoot f u p) (cutLabel f u p i) :=
      meet_mem_left ht (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)
    have hle_iff : IsAncestor (cutTreeRoot f u p) z (meet (cutTreeRoot f u p)
        (cutLabel f u p i) (cutLabel f u p k)) ↔ ENNReal.ofReal s ≤ separation f u p i k :=
      (mem_descendants_iff_meet ht hzLp.1).symm.trans hdesc
    have hsepEv : SeparatedEventually (cutSet f u p) (crtMark f u i) (crtMark f u k) :=
      (firstSeparation_ne_top_iff (cutSet f u p) (crtMark f u i) (crtMark f u k)).mp (by
        simpa [separation] using htop)
    have hmeet_height := meet_height_eq_cumulativeMass f u p ht hD hint hsepEv
    have htk0 : 0 ≤ (separation f u p i k).toReal := ENNReal.toReal_nonneg
    have hstrict := cumulativeMass_strictMonoOn f u p (hint i) (hpos i hi)
    have hle_cum_iff : IsAncestor (cutTreeRoot f u p) z
        (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)) ↔
        cumulativeMass f u p i s ≤ cumulativeMass f u p i (separation f u p i k).toReal := by
      rw [hle_iff, ENNReal.ofReal_le_iff_le_toReal htop, hstrict.le_iff_le hs0 htk0]
    rw [hside]
    constructor
    · rintro ⟨hle, hne⟩
      have hle_cum := hle_cum_iff.mp hle
      have hlt : cumulativeMass f u p i s <
          cumulativeMass f u p i (separation f u p i k).toReal := by
        refine lt_of_le_of_ne hle_cum ?_
        intro heq
        apply hne
        apply eq_of_mem_segment_of_dist_eq ht hzLp.1 hmeet_mem
        rw [hzs, hmeet_height, heq]
      rw [ENNReal.ofReal_lt_iff_lt_toReal hs0 htop]
      exact (hstrict.lt_iff_lt hs0 htk0).mp hlt
    · intro hltE
      have hlt : cumulativeMass f u p i s <
          cumulativeMass f u p i (separation f u p i k).toReal := by
        apply (hstrict.lt_iff_lt hs0 htk0).mpr
        exact (ENNReal.ofReal_lt_iff_lt_toReal hs0 htop).mp hltE
      have hle : IsAncestor (cutTreeRoot f u p) z
          (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)) :=
        hle_cum_iff.mpr hlt.le
      have hne : z ≠ meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k) := by
        intro heq
        have hdist_eq : dist (cutTreeRoot f u p) z =
            dist (cutTreeRoot f u p)
              (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k)) := by
          rw [heq]
        rw [hzs, hmeet_height] at hdist_eq
        linarith
      exact ⟨hle, hne⟩

/-- Real trees are locally connected. -/
private theorem locallyConnectedSpace_node {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_of_connected_bases (fun x (r : ℝ) => Metric.ball x r)
    (fun _ r => 0 < r)
  · intro x
    exact Metric.nhds_basis_ball
  · intro c r hr
    apply isPreconnected_of_forall_pair
    intro a ha b hb
    obtain ⟨γ, hγ⟩ := (ht a b).1
    have h4 : RealTree.FourPoint X :=
      BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
    refine ⟨γ '' Set.Icc 0 (dist a b), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨t, htmem, rfl⟩
      have hseg : γ t ∈ RealTree.segment a b := by
        rw [RealTree.segment_eq_image h4 hγ]
        exact ⟨t, htmem, rfl⟩
      rcases segment_subset_union ht a b c hseg with h | h
      · rw [RealTree.mem_segment_iff] at h
        have : dist c (γ t) ≤ dist c a := by
          rw [dist_comm c (γ t), dist_comm c a]
          linarith [dist_nonneg (x := a) (y := γ t)]
        exact Metric.mem_ball'.mpr (lt_of_le_of_lt this (Metric.mem_ball'.mp ha))
      · rw [RealTree.mem_segment_iff] at h
        have : dist c (γ t) ≤ dist c b := by
          linarith [dist_nonneg (x := γ t) (y := b)]
        exact Metric.mem_ball'.mpr (lt_of_le_of_lt this (Metric.mem_ball'.mp hb))
    · exact ⟨0, left_mem_Icc.mpr dist_nonneg, hγ.1⟩
    · exact ⟨dist a b, right_mem_Icc.mpr dist_nonneg, hγ.2.1⟩
    · exact isPreconnected_Icc.image γ hγ.continuousOn

/-- Components of the complement of a point in a real tree are open. -/
private theorem isOpen_connectedComponentIn_compl_node {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) (b x : X) :
    IsOpen (connectedComponentIn ({b}ᶜ) x) := by
  let nodeLocallyConnected : LocallyConnectedSpace X := locallyConnectedSpace_node ht
  exact isOpen_compl_singleton.connectedComponentIn

/-- A closed set whose complement of one point is open has frontier contained in that point. -/
private theorem frontier_subset_singleton_of_isClosed_of_isOpen_diff {X : Type*} [TopologicalSpace X]
    {E : Set X} {z : X} (hclosed : IsClosed E) (hopen : IsOpen (E \ {z})) :
    frontier E ⊆ {z} := by
  intro y hy
  have hyE : y ∈ E := by
    have hsub : frontier E ⊆ closure E := frontier_subset_closure
    exact hclosed.closure_subset (hsub hy)
  have hyint : y ∉ interior E := by
    have : y ∈ closure E \ interior E := hy
    exact this.2
  by_contra hyz
  have hyE' : y ∈ E \ {z} := ⟨hyE, by simpa using hyz⟩
  have hsub : E \ {z} ⊆ interior E := interior_maximal (Set.sdiff_subset) hopen
  exact hyint (hsub hyE')

/-- The frontier of a descendant cone is contained in its base point. -/
theorem frontier_descendants_subset {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    (r z : X) : frontier (descendants r z) ⊆ {z} := by
  by_cases hzr : z = r
  · subst z
    simp [descendants_root]
  · intro y hy
    have hclosed : IsClosed (descendants r z) := isClosed_descendants ht r z
    have hyE : y ∈ descendants r z := hclosed.frontier_subset hy
    have hyint : y ∉ interior (descendants r z) := by
      have : y ∈ closure (descendants r z) \ interior (descendants r z) := hy
      exact this.2
    by_contra hyz
    have hyz' : y ≠ z := by simpa using hyz
    have hyF : y ∈ ({z}ᶜ : Set X) := by simpa using hyz'
    let C := connectedComponentIn ({z}ᶜ : Set X) r
    let D := connectedComponentIn ({z}ᶜ : Set X) y
    have hdesc : descendants r z = Cᶜ := descendants_eq_compl_component_root ht hzr
    have hyC : y ∉ C := by
      intro hyC
      have hyEcomp : y ∈ Cᶜ := by rwa [hdesc] at hyE
      exact hyEcomp hyC
    have hDopen : IsOpen D := isOpen_connectedComponentIn_compl_node ht z y
    have hyD : y ∈ D := mem_connectedComponentIn hyF
    have hDC : Disjoint D C := by
      rw [Set.disjoint_left]
      intro q hqD hqC
      have hqF : q ∈ ({z}ᶜ : Set X) := connectedComponentIn_subset _ _ hqD
      have hEq : D = C :=
        (connectedComponentIn_eq hqD).trans (connectedComponentIn_eq hqC).symm
      exact hyC (hEq ▸ hyD)
    have hDsub : D ⊆ descendants r z := by
      intro q hq
      rw [hdesc]
      intro hqC
      exact Set.disjoint_left.mp hDC hq hqC
    have hDint : D ⊆ interior (descendants r z) := interior_maximal hDsub hDopen
    exact hyint (hDint hyD)

/-- The frontier of a side is contained in its base point. -/
theorem frontier_side_subset {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    {r b x : X} (hx : IsStrictAncestor r b x) : frontier (side b x) ⊆ {b} :=
  frontier_subset_singleton_of_isClosed_of_isOpen_diff (side_closed ht hx) (strict_side_open ht hx)

/-- At a positive continuity point of the component mass, its left limit is its value. -/
theorem cutMassLeftReal_eq_of_continuousAt {i : ℕ} {s : ℝ} (hs : 0 < s)
    (hcont : ContinuousAt (fun r => brownianCutMass f u p i r) s) :
    cutMassLeftReal f u p i s = brownianCutMass f u p i s := by
  have hanti := brownianCutMass_antitone f u p i
  let S : Set ℝ := Set.range fun r : {r : ℝ // 0 ≤ r ∧ r < s} =>
    brownianCutMass f u p i r.1
  have hS_eq : cutMassLeftReal f u p i s = sInf S := by
    dsimp [cutMassLeftReal, S]
    simp only [not_le.mpr hs, ite_false]
    exact sInf_range.symm
  have hS_nonempty : S.Nonempty := ⟨brownianCutMass f u p i 0, ⟨⟨0, le_rfl, hs⟩, rfl⟩⟩
  have hbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact brownianCutMass_nonneg f u p i r.1⟩
  have hle1 : brownianCutMass f u p i s ≤ cutMassLeftReal f u p i s := by
    rw [hS_eq]
    apply le_csInf hS_nonempty
    rintro _ ⟨r, rfl⟩
    exact hanti r.2.1 (le_of_lt hs) r.2.2.le
  refine le_antisymm ?_ hle1
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ' : ℝ := min δ (s / 2)
  have hδ'pos : 0 < δ' := lt_min hδpos (half_pos hs)
  let r : ℝ := s - δ' / 2
  have hr0 : 0 ≤ r := by
    have hδs : δ' ≤ s / 2 := min_le_right _ _
    dsimp [r]
    linarith
  have hrs : r < s := by
    dsimp [r]
    linarith [hδ'pos]
  have hdist : dist r s < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrs)]
    have hδs : δ' ≤ δ := min_le_left _ _
    dsimp [r]
    linarith
  have hMr : brownianCutMass f u p i r < brownianCutMass f u p i s + ε := by
    have h := hball hdist
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).2
    linarith
  have hle_r : cutMassLeftReal f u p i s ≤ brownianCutMass f u p i r := by
    rw [hS_eq]
    exact csInf_le hbdd ⟨⟨r, hr0, hrs⟩, rfl⟩
  linarith

/-- The derivative of the cumulative component mass at a positive continuity point is the
component mass there. -/
theorem hasDerivAt_cumulativeMass_of_continuousAt {i : ℕ} {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hcont : ContinuousAt (fun r => brownianCutMass f u p i r) s) :
    HasDerivAt (cumulativeMass f u p i) (brownianCutMass f u p i s) s := by
  have hint_on : IntervalIntegrable (brownianCutMass f u p i) volume (0 : ℝ) s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    exact hint.mono_set (fun x hx => le_of_lt hx.1)
  have hint_ae : AEStronglyMeasurable (brownianCutMass f u p i) (volume.restrict (Set.Ioi 0)) :=
    hint.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (fun x hx => le_of_lt hx) le_rfl)
  have hmeas : StronglyMeasurableAtFilter (brownianCutMass f u p i) (𝓝 s) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hint_ae (Ioi_mem_nhds hs)
  have hder := intervalIntegral.integral_hasDerivAt_right hint_on hmeas hcont
  refine hder.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with z hz
  exact cumulativeMass_eq_intervalIntegral f u p (i := i) (s := z) (le_of_lt hz)

/-- A geodesic segment pushes the length measure to Lebesgue measure on its parameter
interval. -/
theorem lintegral_lengthMeasure_segment {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ht : RealTree.IsRealTree Y) {a b : Y} {γ : ℝ → Y}
    (hγ : RealTree.IsSegment a b γ) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in RealTree.segment a b, g y ∂(RealTree.lengthMeasure Y)
      = ∫⁻ t in Set.Icc 0 (dist a b), g (γ t) := by
  let L := dist a b
  let f : ↥(Set.Icc 0 L) → Y := fun t => γ t.1
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq ?_
    intro s t
    exact hγ.2.2 s.1 s.2 t.1 t.2
  let γext : ℝ → Y := f ∘ Set.projIcc (0 : ℝ) L dist_nonneg
  have hγext_cont : Continuous γext :=
    hf_iso.continuous.comp continuous_projIcc
  have hγext_meas : Measurable γext := hγext_cont.measurable
  have hmap : Measure.map γext (volume.restrict (Set.Icc 0 L)) =
      (RealTree.lengthMeasure Y).restrict (RealTree.segment a b) := by
    apply Measure.ext
    intro S hS
    rw [Measure.map_apply hγext_meas hS, Measure.restrict_apply (hS.preimage hγext_meas), Measure.restrict_apply hS]
    have hproj (t : ℝ) (ht : t ∈ Set.Icc 0 L) :
        (Set.projIcc (0 : ℝ) L dist_nonneg t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem dist_nonneg ht)
    have hpre : Set.Icc 0 L ∩ γext ⁻¹' S = {t ∈ Set.Icc 0 L | γ t ∈ S} := by
      ext t
      constructor
      · rintro ⟨ht, hmem⟩
        exact ⟨ht, by simpa [γext, f, hproj t ht] using hmem⟩
      · rintro ⟨ht, hmem⟩
        exact ⟨ht, by simpa [γext, f, hproj t ht] using hmem⟩
    rw [Set.inter_comm (γext ⁻¹' S), hpre]
    exact (lengthMeasure_segment_apply ht hγ hS).symm
  have hproj (t : ℝ) (ht : t ∈ Set.Icc 0 L) :
      (Set.projIcc (0 : ℝ) L dist_nonneg t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem dist_nonneg ht)
  rw [← hmap, lintegral_map hg hγext_meas]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp [γext, f, hproj t ht]

/-- The extended left-limit mass is the `ofReal` of the real left limit. -/
theorem cutMassLeft_eq_ofReal (i : ℕ) (s : ℝ) :
    cutMassLeft f u p i s = ENNReal.ofReal (cutMassLeftReal f u p i s) := by
  by_cases hs : s ≤ 0
  · simp [cutMassLeft, cutMassLeftReal, hs]
  · have hs' : 0 < s := lt_of_not_ge hs
    have hne : Nonempty {r : ℝ // 0 ≤ r ∧ r < s} := ⟨⟨0, le_rfl, hs'⟩⟩
    simp only [cutMassLeft, cutMassLeftReal, hs, ↓reduceIte]
    rw [ENNReal.ofReal_iInf]
    rfl

/-- Empirical probabilities of closed sets with boundary contained in a `ν`-null point
converge to the limit measure. -/
theorem measure_eq_of_empirical_freq
    (hgood : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (hnoatom : ∀ z : CutTreeCarrier f u p,
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) {z} = 0)
    {E : Set (CutTreeCarrier f u p)} (hEclosed : IsClosed E) {z : CutTreeCarrier f u p}
    (hfront : frontier E ⊆ {z})
    (P : ℕ → Bool) (hiff : ∀ j : ℕ, cutLabel f u p (j + 1) ∈ E ↔ P j = true)
    {a : ℝ}
    (hfreq : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), if P j then (1 : ℝ) else 0) atTop (𝓝 a)) :
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) E = ENNReal.ofReal a := by
  classical
  let A : RootedFourPointArray := cutArray f u p
  let μ := (routedCutTree f u p).ν
  have hbdry : (μ : Measure (CutTreeCarrier f u p)) (frontier E) = 0 := by
    exact measure_mono_null hfront (by simpa [μ] using hnoatom z)
  have hlim := tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good f u p hgood
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hbdry
  have hport_real : Tendsto (fun n : ℕ =>
      (((rootedEmpiricalPrefix A n : Measure (CutTreeCarrier f u p)) E).toReal)) atTop
      (𝓝 (((μ : Measure (CutTreeCarrier f u p)) E).toReal)) := by
    exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure _) E)).comp hport
  have hmeas : MeasurableSet E := hEclosed.measurableSet
  have hfreq_eq : ∀ n : ℕ,
      (((rootedEmpiricalPrefix A n : Measure (CutTreeCarrier f u p)) E).toReal) =
        ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (n + 1), if P j then (1 : ℝ) else 0 := by
    intro n
    have hsum : (∑ i : Fin (n + 1),
        E.indicator (1 : CutTreeCarrier f u p → ℝ≥0∞) (rootedPositiveLabels A i)) =
        ∑ j ∈ Finset.range (n + 1),
          if cutLabel f u p (j + 1) ∈ E then (1 : ℝ≥0∞) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      change E.indicator (1 : CutTreeCarrier f u p → ℝ≥0∞)
        (cutLabel f u p (i.val + 1)) = _
      by_cases h : cutLabel f u p (i.val + 1) ∈ E
      · simp [h]
      · simp [h]
    have hsum_real : (∑ i : Fin (n + 1),
        E.indicator (1 : CutTreeCarrier f u p → ℝ≥0∞) (rootedPositiveLabels A i)).toReal =
        ∑ j ∈ Finset.range (n + 1),
          if cutLabel f u p (j + 1) ∈ E then (1 : ℝ) else 0 := by
      rw [hsum, ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro j _
        by_cases h : cutLabel f u p (j + 1) ∈ E <;> simp [h]
      · intro j _
        by_cases h : cutLabel f u p (j + 1) ∈ E <;> simp [h]
    rw [rootedEmpiricalPrefix_toMeasure, Measure.smul_apply]
    rw [Measure.finsetSum_apply]
    simp only [Measure.dirac_apply' _ hmeas]
    rw [smul_eq_mul, ENNReal.toReal_mul]
    have hcoef : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hcoef]
    rw [hsum_real]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : cutLabel f u p (j + 1) ∈ E
    · have hp : P j = true := (hiff j).mp h
      simp [h, hp]
    · have hp : P j ≠ true := fun hb => h ((hiff j).mpr hb)
      simp [h, hp]
  have hlim_real : Tendsto (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), if P j then (1 : ℝ) else 0) atTop
      (𝓝 (((μ : Measure (CutTreeCarrier f u p)) E).toReal)) := by
    exact hport_real.congr (fun n => hfreq_eq n)
  have hreal_eq : ((μ : Measure (CutTreeCarrier f u p)) E).toReal = a :=
    tendsto_nhds_unique hlim_real hfreq
  have hfin : (μ : Measure (CutTreeCarrier f u p)) E ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, hreal_eq]

/-- The cut-tree mass of the descendant cone at a point of an ancestral segment is the
left-limit CRT component mass at the corresponding cumulative-mass parameter. -/
theorem cutTreeMeasure_descendants_eq_left
    (hgood : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hD : IsRootedFourPointArray (brownianCutDistanceArray f u p))
    (hint : ∀ i, IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < brownianCutMass f u p i r)
    (hnoatom : ∀ z : CutTreeCarrier f u p,
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) {z} = 0)
    (hfreq : SeparationFrequency f u p)
    {i : ℕ} (hi : 1 ≤ i)
    (hsep_fin : ∀ k : ℕ, 1 ≤ k → k ≠ i → separation f u p i k ≠ ⊤)
    {z : CutTreeCarrier f u p}
    (hz : z ∈ RealTree.segment (cutTreeRoot f u p) (cutLabel f u p i))
    {s : ℝ} (hs0 : 0 ≤ s)
    (hzs : dist (cutTreeRoot f u p) z = cumulativeMass f u p i s) :
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
        (descendants (cutTreeRoot f u p) z) = cutMassLeft f u p i s := by
  let P : ℕ → Bool := fun j => decide (ENNReal.ofReal s ≤ separation f u p i (j + 1))
  have hiff : ∀ j : ℕ, cutLabel f u p (j + 1) ∈ descendants (cutTreeRoot f u p) z ↔ P j = true := by
    intro j
    rw [mem_descendants_iff_separation_ge f u p ht hD hint hpos hi hsep_fin hz hs0 hzs (j + 1)
      (Nat.succ_le_succ (Nat.zero_le j))]
    simp [P]
  have hfreqP : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), if P j then (1 : ℝ) else 0) atTop
      (𝓝 (cutMassLeftReal f u p i s)) := by
    simpa [P, empiricalClosedFreq] using hfreq.closed_freq i hi s hs0
  have hmeas := measure_eq_of_empirical_freq f u p hgood hnoatom
    (isClosed_descendants ht (cutTreeRoot f u p) z) (frontier_descendants_subset ht _ z)
    P hiff hfreqP
  rw [← cutMassLeft_eq_ofReal f u p i s] at hmeas
  exact hmeas

/-- The cut-tree mass of a side at a point of an ancestral segment is the closed-horizon CRT
component mass at the corresponding cumulative-mass parameter. -/
theorem cutTreeMeasure_side_eq
    (hgood : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hD : IsRootedFourPointArray (brownianCutDistanceArray f u p))
    (hint : ∀ i, IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < brownianCutMass f u p i r)
    (hlabels_leaf : ∀ k : ℕ, 1 ≤ k → RealTree.IsLeaf (cutLabel f u p k))
    (hnoatom : ∀ z : CutTreeCarrier f u p,
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) {z} = 0)
    (hfreq : SeparationFrequency f u p)
    {i : ℕ} (hi : 1 ≤ i)
    (hsep_fin : ∀ k : ℕ, 1 ≤ k → k ≠ i → separation f u p i k ≠ ⊤)
    {z : CutTreeCarrier f u p}
    (hzLp : IsStrictAncestor (cutTreeRoot f u p) z (cutLabel f u p i))
    (hnonleaf_z : ¬ RealTree.IsLeaf z)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hzs : dist (cutTreeRoot f u p) z = cumulativeMass f u p i s) :
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
        (side z (cutLabel f u p i)) = cutMassAt f u p i s := by
  let P : ℕ → Bool := fun j => decide (ENNReal.ofReal s < separation f u p i (j + 1))
  have hiff : ∀ j : ℕ, cutLabel f u p (j + 1) ∈ side z (cutLabel f u p i) ↔ P j = true := by
    intro j
    rw [mem_side_iff_separation_gt f u p ht hD hint hpos hlabels_leaf hi hsep_fin hzLp hnonleaf_z
      hs0 hzs (j + 1) (Nat.succ_le_succ (Nat.zero_le j))]
    simp [P]
  have hfreqP : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), if P j then (1 : ℝ) else 0) atTop
      (𝓝 (brownianCutMass f u p i s)) := by
    simpa [P, empiricalOpenFreq] using hfreq.open_freq i hi s hs0
  have hmeas := measure_eq_of_empirical_freq f u p hgood hnoatom
    (side_closed ht hzLp) (frontier_side_subset ht hzLp) P hiff hfreqP
  simpa [cutMassAt] using hmeas

/-- Almost surely under a cut-rain source, and conditional on the separation-frequency law of
large numbers, positivity of component masses, finiteness of positive-pair separations, and
atomlessness of the cut-tree measure, every point of an ancestral segment at cumulative-mass
parameter `s` has descendant mass equal to the left-limit mass at `s` and, if it is a non-leaf
strict ancestor, side mass equal to the closed-horizon mass at `s`. -/
theorem ae_cutTree_mass_identities
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (hFreq : ∀ᵐ ω ∂(P : Measure Ω),
      SeparationFrequency (e ω) (v ω) (points ω))
    (hnoatom : ∀ᵐ ω ∂(P : Measure Ω), ∀ z : CutTreeCarrier (e ω) (v ω) (points ω),
      ((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω))) {z} = 0)
    (hpos : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ), 1 ≤ i → ∀ r : ℝ, 0 ≤ r →
      0 < brownianCutMass (e ω) (v ω) (points ω) i r)
    (hsep_fin : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i k : ℕ), 1 ≤ i → 1 ≤ k → k ≠ i →
      separation (e ω) (v ω) (points ω) i k ≠ ⊤) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ), 1 ≤ i →
      ∀ z : CutTreeCarrier (e ω) (v ω) (points ω),
        z ∈ RealTree.segment (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) i) →
        ∀ s : ℝ, 0 ≤ s →
          dist (cutTreeRoot (e ω) (v ω) (points ω)) z =
            cumulativeMass (e ω) (v ω) (points ω) i s →
          ((routedCutTree (e ω) (v ω) (points ω)).ν :
              Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
              (descendants (cutTreeRoot (e ω) (v ω) (points ω)) z) =
            cutMassLeft (e ω) (v ω) (points ω) i s ∧
          (IsStrictAncestor (cutTreeRoot (e ω) (v ω) (points ω)) z
              (cutLabel (e ω) (v ω) (points ω) i) →
            ¬ RealTree.IsLeaf z →
            ((routedCutTree (e ω) (v ω) (points ω)).ν :
                Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
                (side z (cutLabel (e ω) (v ω) (points ω) i)) =
              cutMassAt (e ω) (v ω) (points ω) i s) := by
  have hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Set.Ici 0) :=
    ae_all_iff.mpr (ae_integrableOn_brownianCutMass hP)
  filter_upwards [ae_brownianCutTree_reconstructionGood hP, ae_cutTree_geometry hP,
    hFreq, hnoatom, hpos, hsep_fin, hint] with ω hgood hgeom hfr hno hpo hsf hintω
  obtain ⟨⟨-, ht⟩, -, -, hleaves, -, -, -⟩ := hgeom
  have hlabels_leaf : ∀ k : ℕ, 1 ≤ k →
      RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hleaves.2.2 m).1
  intro i hi z hz s hs0 hzs
  constructor
  · exact cutTreeMeasure_descendants_eq_left (e ω) (v ω) (points ω) hgood ht hgood.1.choose
      hintω hpo hno hfr hi (fun k hk hki => hsf i k hi hk hki) hz hs0 hzs
  · intro hzLp hnonleaf
    exact cutTreeMeasure_side_eq (e ω) (v ω) (points ω) hgood ht hgood.1.choose hintω hpo
      hlabels_leaf hno hfr hi (fun k hk hki => hsf i k hi hk hki) hzLp hnonleaf hs0 hzs

/-- The pair-clock identity from the height formula along the ancestral segment. -/
theorem pair_clock_of_height
    (ht : RealTree.IsRealTree (CutTreeCarrier f u p))
    (hD : IsRootedFourPointArray (brownianCutDistanceArray f u p))
    (hint : ∀ i, IntegrableOn (brownianCutMass f u p i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < brownianCutMass f u p i r)
    (hfinite : ∀ x, ¬ RealTree.IsLeaf x → (routedCutTree f u p).τ x ≠ ⊤)
    (hheight : ∀ i : ℕ, 1 ≤ i → ∀ x,
      x ∈ RealTree.segment (cutTreeRoot f u p) (cutLabel f u p i) →
      ¬ RealTree.IsLeaf x →
      dist (cutTreeRoot f u p) x =
        cumulativeMass f u p i ((routedCutTree f u p).τ x).toReal)
    {a b : ℕ} (ha : 1 ≤ a) (hsep : SeparatedEventually (cutSet f u p)
      (crtMark f u a) (crtMark f u b))
    (hnonleaf : ¬ RealTree.IsLeaf
      (meet (cutTreeRoot f u p) (cutLabel f u p a) (cutLabel f u p b))) :
    (routedCutTree f u p).τ
        (meet (cutTreeRoot f u p) (cutLabel f u p a) (cutLabel f u p b)) =
      separation f u p a b := by
  let x := meet (cutTreeRoot f u p) (cutLabel f u p a) (cutLabel f u p b)
  have hmem : x ∈ RealTree.segment (cutTreeRoot f u p) (cutLabel f u p a) :=
    meet_mem_left ht (cutTreeRoot f u p) (cutLabel f u p a) (cutLabel f u p b)
  have hτ : (routedCutTree f u p).τ x ≠ ⊤ := hfinite x hnonleaf
  have hheight_x : dist (cutTreeRoot f u p) x =
      cumulativeMass f u p a ((routedCutTree f u p).τ x).toReal :=
    hheight a ha x hmem hnonleaf
  have htarget : dist (cutTreeRoot f u p) x =
      cumulativeMass f u p a (separation f u p a b).toReal :=
    meet_height_eq_cumulativeMass f u p ht hD hint hsep
  have hclock := cumulativeMass_clock_eq f u p (i := a) (hint a) (hpos a ha) hτ
    ENNReal.toReal_nonneg hheight_x htarget
  have htop : separation f u p a b ≠ ⊤ :=
    (firstSeparation_ne_top_iff (cutSet f u p) (crtMark f u a) (crtMark f u b)).mpr hsep
  rw [hclock]
  exact ENNReal.ofReal_toReal htop


/-- Almost-sure positive-label pair-clock identity, conditional on the height formula, finiteness
of non-leaf clocks, positivity of component masses, finiteness of positive-pair separations, and
distinctness of positive labels. -/
theorem ae_cutTree_pair_clock_of_height
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (hheight : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ), 1 ≤ i →
      ∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
        x ∈ RealTree.segment (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) i) →
        ¬ RealTree.IsLeaf x →
        dist (cutTreeRoot (e ω) (v ω) (points ω)) x =
          cumulativeMass (e ω) (v ω) (points ω) i
            ((routedCutTree (e ω) (v ω) (points ω)).τ x).toReal)
    (hfinite_clock : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
        ¬ RealTree.IsLeaf x →
          (routedCutTree (e ω) (v ω) (points ω)).τ x ≠ ⊤)
    (hpos : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ), 1 ≤ i → ∀ r : ℝ, 0 ≤ r →
      0 < brownianCutMass (e ω) (v ω) (points ω) i r)
    (hsep_fin : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i k : ℕ), 1 ≤ i → 1 ≤ k → k ≠ i →
      separation (e ω) (v ω) (points ω) i k ≠ ⊤)
    (hdistinct : ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      cutLabel (e ω) (v ω) (points ω) (i + 1) ≠
        cutLabel (e ω) (v ω) (points ω) (j + 1)) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      (routedCutTree (e ω) (v ω) (points ω)).τ
          (meet (cutTreeRoot (e ω) (v ω) (points ω))
            (cutLabel (e ω) (v ω) (points ω) (i + 1))
            (cutLabel (e ω) (v ω) (points ω) (j + 1))) =
        separation (e ω) (v ω) (points ω) (i + 1) (j + 1) := by
  have hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Set.Ici 0) :=
    ae_all_iff.mpr (ae_integrableOn_brownianCutMass hP)
  filter_upwards [ae_brownianCutTree_reconstructionGood hP, ae_cutTree_geometry hP,
    ae_cutTree_meet_positive_labels hP, hheight, hfinite_clock, hpos, hsep_fin,
    hdistinct, hint] with ω hgood hgeom hmeet hheightω hfin hpo hsf hdist hintω
  obtain ⟨⟨-, ht⟩, -, -, hleaves, -, -, -⟩ := hgeom
  let nodeNontrivial : Nontrivial (CutTreeCarrier (e ω) (v ω) (points ω)) :=
    ⟨⟨cutTreeRoot (e ω) (v ω) (points ω),
      cutLabel (e ω) (v ω) (points ω) 0, Ne.symm hleaves.2.1⟩⟩
  intro i j hij
  let x := meet (cutTreeRoot (e ω) (v ω) (points ω))
    (cutLabel (e ω) (v ω) (points ω) (i + 1))
    (cutLabel (e ω) (v ω) (points ω) (j + 1))
  have hlab_ne : cutLabel (e ω) (v ω) (points ω) (i + 1) ≠
      cutLabel (e ω) (v ω) (points ω) (j + 1) := hdist i j hij
  have hbranch : IsBranchpoint x := (hmeet i j hij hlab_ne).1
  have hnonleaf : ¬ RealTree.IsLeaf x := by
    intro hleaf
    have hdeg := (@isLeaf_iff_degree_eq_one _ _ ht nodeNontrivial x).mp hleaf
    have h3 : 3 ≤ RealTree.degree x := hbranch
    rw [hdeg] at h3
    norm_num at h3
  have hmem : x ∈ RealTree.segment (cutTreeRoot (e ω) (v ω) (points ω))
      (cutLabel (e ω) (v ω) (points ω) (i + 1)) :=
    meet_mem_left ht (cutTreeRoot (e ω) (v ω) (points ω))
      (cutLabel (e ω) (v ω) (points ω) (i + 1))
      (cutLabel (e ω) (v ω) (points ω) (j + 1))
  have hsepEv : SeparatedEventually (cutSet (e ω) (v ω) (points ω))
      (crtMark (e ω) (v ω) (i + 1)) (crtMark (e ω) (v ω) (j + 1)) :=
    (firstSeparation_ne_top_iff (cutSet (e ω) (v ω) (points ω))
      (crtMark (e ω) (v ω) (i + 1)) (crtMark (e ω) (v ω) (j + 1))).mp (by
        simpa [separation] using
          hsf (i + 1) (j + 1) (Nat.succ_le_succ (Nat.zero_le i))
            (Nat.succ_le_succ (Nat.zero_le j)) (by omega : j + 1 ≠ i + 1))
  exact pair_clock_of_height (e ω) (v ω) (points ω) ht hgood.1.choose hintω hpo
    (fun z hz => hfin z hz) hheightω (Nat.succ_le_succ (Nat.zero_le i)) hsepEv hnonleaf

end CutTreeClock

end AdditiveCoalescentCoupling
