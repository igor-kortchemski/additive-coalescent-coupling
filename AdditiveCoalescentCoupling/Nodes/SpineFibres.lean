module

public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.SpineMatching
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Accessible spines and crossing fibres (Proposition 4.3, P1a)

For an accessible spine `⟦b, L⟧` in a good routed tree, this module constructs its normalized
geodesic parameterization and the side-mass functions `p` and `q`.  It proves the right-value and
left-limit properties, strict separation of the fibres, the exact first-crossing fibre equivalence,
and recursive accessibility at a branchpoint.  The clock, Pac-Man slope, and metric-estimate fields
of `Spine.AccessibleSpine` are deliberately left to the subsequent P1b and P1c modules.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling.SpineFibres

open RoutedTree PacManCrossing

variable {X : Type*} [MetricSpace X]

/-! ## The normalized geodesic parameterization -/

/-- A chosen geodesic from `b` to `L`, parameterized by distance. -/
noncomputable def geodesic (ht : RealTree.IsRealTree X) (b L : X) : ℝ → X :=
  Classical.choose (ht b L).1

theorem geodesic_isSegment (ht : RealTree.IsRealTree X) (b L : X) :
    RealTree.IsSegment b L (geodesic ht b L) :=
  Classical.choose_spec (ht b L).1

/-- The geodesic from `b` to `L`, reparameterized on `[0,1]`. -/
noncomputable def param (ht : RealTree.IsRealTree X) (b L : X) (s : ℝ) : X :=
  geodesic ht b L (s * dist b L)

@[simp] theorem param_zero (ht : RealTree.IsRealTree X) (b L : X) :
    param ht b L 0 = b := by
  simp [param, (geodesic_isSegment ht b L).1]

theorem param_one (ht : RealTree.IsRealTree X) (b L : X) :
    param ht b L 1 = L := by
  rw [param, one_mul]
  exact (geodesic_isSegment ht b L).2.1

theorem param_mem_segment (ht : RealTree.IsRealTree X) {b L : X} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : param ht b L s ∈ RealTree.segment b L := by
  rw [RealTree.segment_eq_image
    (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht)
    (geodesic_isSegment ht b L)]
  refine ⟨s * dist b L, ⟨mul_nonneg hs.1 dist_nonneg, ?_⟩, rfl⟩
  simpa using mul_le_mul_of_nonneg_right hs.2 dist_nonneg

theorem dist_param (ht : RealTree.IsRealTree X) {b L : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (htmem : t ∈ Icc (0 : ℝ) 1) :
    dist (param ht b L s) (param ht b L t) = |(s - t) * dist b L| := by
  have hs' : s * dist b L ∈ Icc (0 : ℝ) (dist b L) :=
    ⟨mul_nonneg hs.1 dist_nonneg, by simpa using mul_le_mul_of_nonneg_right hs.2 dist_nonneg⟩
  have ht' : t * dist b L ∈ Icc (0 : ℝ) (dist b L) :=
    ⟨mul_nonneg htmem.1 dist_nonneg,
      by simpa using mul_le_mul_of_nonneg_right htmem.2 dist_nonneg⟩
  rw [param, param, (geodesic_isSegment ht b L).2.2 _ hs' _ ht']
  congr 1
  ring

theorem dist_left_param (ht : RealTree.IsRealTree X) {b L : X} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : dist b (param ht b L s) = s * dist b L := by
  have h := dist_param ht (b := b) (L := L) (s := 0) (t := s)
    ⟨le_rfl, zero_le_one⟩ hs
  rw [param_zero, zero_sub, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) dist_nonneg)] at h
  simpa only [neg_mul, neg_neg] using h

theorem dist_right_param (ht : RealTree.IsRealTree X) {b L : X} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : dist (param ht b L s) L = (1 - s) * dist b L := by
  have h := dist_param ht (b := b) (L := L) hs (right_mem_Icc.mpr zero_le_one)
  rw [param_one, abs_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) dist_nonneg)] at h
  calc
    dist (param ht b L s) L = -((s - 1) * dist b L) := h
    _ = (1 - s) * dist b L := by ring

theorem param_injOn (ht : RealTree.IsRealTree X) {b L : X} (hbL : b ≠ L) :
    InjOn (param ht b L) (Icc (0 : ℝ) 1) := by
  intro s hs t hmem heq
  have hdist := congrArg (dist b) heq
  rw [dist_left_param ht hs, dist_left_param ht hmem] at hdist
  exact (mul_right_cancel₀ (dist_pos.mpr hbL).ne' hdist)

theorem continuousOn_param (ht : RealTree.IsRealTree X) (b L : X) :
    ContinuousOn (param ht b L) (Icc (0 : ℝ) 1) := by
  apply (geodesic_isSegment ht b L).continuousOn.comp (continuous_id.mul continuous_const).continuousOn
  intro s hs
  exact ⟨mul_nonneg hs.1 dist_nonneg,
    by simpa using mul_le_mul_of_nonneg_right hs.2 dist_nonneg⟩

theorem dist_add_param (ht : RealTree.IsRealTree X) {b L : X} {s t u : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (htmem : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hst : s ≤ t) (htu : t ≤ u) :
    dist (param ht b L s) (param ht b L u) =
      dist (param ht b L s) (param ht b L t) + dist (param ht b L t) (param ht b L u) := by
  rw [dist_param ht hs hu, dist_param ht hs htmem, dist_param ht htmem hu,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hst.trans htu)) dist_nonneg),
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) dist_nonneg),
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htu) dist_nonneg)]
  ring

theorem param_mem_segment_right (ht : RealTree.IsRealTree X) {b L : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (htmem : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    param ht b L t ∈ RealTree.segment (param ht b L s) L := by
  rw [RealTree.mem_segment_iff, dist_param ht hs htmem, dist_right_param ht htmem,
    dist_right_param ht hs, abs_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) dist_nonneg)]
  ring

theorem param_mem_segment_left (ht : RealTree.IsRealTree X) {b L : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (htmem : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    param ht b L s ∈ RealTree.segment b (param ht b L t) := by
  rw [RealTree.mem_segment_iff, dist_left_param ht hs, dist_param ht hs htmem,
    dist_left_param ht htmem, abs_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) dist_nonneg)]
  ring

theorem exists_param_of_mem_segment (ht : RealTree.IsRealTree X) {b L x : X}
    (hbL : b ≠ L) (hx : x ∈ RealTree.segment b L) :
    ∃ s ∈ Icc (0 : ℝ) 1, param ht b L s = x := by
  have hdist : dist b x ∈ Icc (0 : ℝ) (dist b L) := by
    refine ⟨dist_nonneg, ?_⟩
    have h := RealTree.mem_segment_iff.mp hx
    linarith [dist_nonneg (x := x) (y := L)]
  refine ⟨dist b x / dist b L, ⟨div_nonneg dist_nonneg dist_nonneg, ?_⟩, ?_⟩
  · exact (div_le_one (dist_pos.mpr hbL)).mpr hdist.2
  · rw [param, div_mul_cancel₀ _ (dist_pos.mpr hbL).ne']
    exact RealTree.eq_of_dist_add_dist
      (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht)
      (geodesic_isSegment ht b L) hx

/-! ## Crossing-fibre data on an accessible spine -/

section Accessible

variable [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X} {k : ℕ} {b L : X} {a d : ℝ}

/-- The lower fibre endpoint, composed with the normalized geodesic. -/
noncomputable def lower (hT : T.IsGood) (b L : X) (s : ℝ) : ℝ :=
  T.crossingLower L (param hT.tree b L s)

/-- The upper fibre endpoint, including the base-point exception, composed with the normalized
geodesic. -/
noncomputable def upper (hT : T.IsGood) (b L : X) (s : ℝ) : ℝ :=
  T.crossingUpper b L (param hT.tree b L s)

theorem param_isAncestor (hT : T.IsGood) (hacc : Accessible T k b L a d) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    IsAncestor T.root (param hT.tree b L s) (param hT.tree b L t) := by
  have hbt : b ∈ RealTree.segment T.root (param hT.tree b L t) :=
    mem_segment_of_mem_segment_left_of_mid hacc.hbL.1 (param_mem_segment hT.tree ht)
  exact mem_segment_of_mem_segment_right hbt (param_mem_segment_left hT.tree hs ht hst)

theorem param_isAncestor_target (hT : T.IsGood) (hacc : Accessible T k b L a d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsAncestor T.root (param hT.tree b L s) L :=
  mem_segment_of_mem_segment_right hacc.hbL.1 (param_mem_segment hT.tree hs)

theorem param_isStrictAncestor (hT : T.IsGood) (hacc : Accessible T k b L a d) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    IsStrictAncestor T.root (param hT.tree b L s) (param hT.tree b L t) := by
  refine ⟨param_isAncestor hT hacc hs ht hst.le, ?_⟩
  intro heq
  have := param_injOn hT.tree hacc.hbL.2 hs ht heq
  exact (ne_of_lt hst) this

@[simp] theorem lower_zero (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    lower hT b L 0 = d := by
  rw [lower, param_zero, crossingLower_def, ← hacc.hd]

@[simp] theorem upper_zero (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    upper hT b L 0 = d := by
  rw [upper, param_zero, crossingUpper_of_eq, ← hacc.hd]

@[simp] theorem lower_one (hT : T.IsGood) (b L : X) : lower hT b L 1 = 0 := by
  rw [lower, param_one, crossingLower_def, mass_side_self hT]

theorem lower_pos (hT : T.IsGood) (hacc : Accessible T k b L a d) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : 0 < lower hT b L s := by
  apply crossingLower_pos hT
  refine ⟨param_isAncestor_target hT hacc ⟨hs.1, hs.2.le⟩, ?_⟩
  intro heq
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have heq' : param hT.tree b L s = param hT.tree b L 1 := by rw [heq, param_one]
  exact (ne_of_lt hs.2) (param_injOn hT.tree hacc.hbL.2 hs1 hone heq')

theorem lower_le_upper (hT : T.IsGood) (hacc : Accessible T k b L a d) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : lower hT b L s ≤ upper hT b L s :=
  crossingLower_le_crossingUpper hT (param_isAncestor_target hT hacc ⟨hs.1, hs.2.le⟩)

theorem upper_lt_lower (hT : T.IsGood) (hacc : Accessible T k b L a d) {s t : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hst : s < t) :
    upper hT b L t < lower hT b L s := by
  apply crossingUpper_lt_crossingLower_of_isStrictAncestor hT hacc.hbL.1
    (param_mem_segment hT.tree ⟨hs.1, hs.2.le⟩)
    (param_mem_segment hT.tree ⟨ht.1, ht.2.le⟩)
  exact param_isStrictAncestor hT hacc ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ hst

theorem lower_antitoneOn (hT : T.IsGood) (b L : X) :
    AntitoneOn (lower hT b L) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  exact mass_mono T (side_subset_side_of_mem_segment hT.tree
    (param_mem_segment_right hT.tree hs ht hst))


theorem tendsto_param_right (hT : T.IsGood) (b L : X) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (param hT.tree b L) (𝓝[>] s) (𝓝 (param hT.tree b L s)) := by
  apply (continuousOn_param hT.tree b L s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with t hts ht1
  exact ⟨hs.1.trans hts.le, ht1.le⟩

theorem tendsto_param_left (hT : T.IsGood) (b L : X) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    Tendsto (param hT.tree b L) (𝓝[<] s) (𝓝 (param hT.tree b L s)) := by
  apply (continuousOn_param hT.tree b L s ⟨hs.1.le, hs.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hs.1)] with t hts ht0
  exact ⟨ht0.le, hts.le.trans hs.2⟩

/-- The side mass has its value at `s` as its limit from the target side. -/
theorem lower_tendsto_right (hT : T.IsGood) (hacc : Accessible T k b L a d) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (lower hT b L) (𝓝[>] s) (𝓝 (lower hT b L s)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hu_nhds : Tendsto u atTop (𝓝 s) := (tendsto_nhdsWithin_iff.mp hu).1
  have hu_gt : ∀ᶠ n in atTop, u n ∈ Ioi s := (tendsto_nhdsWithin_iff.mp hu).2
  have hu_lt : ∀ᶠ n in atTop, u n < 1 := (tendsto_order.mp hu_nhds).2 1 hs.2
  have hev : ∀ᶠ n in atTop, u n ∈ Icc (0 : ℝ) 1 ∧ s < u n := by
    filter_upwards [hu_gt, hu_lt] with n hn hn1
    exact ⟨⟨hs.1.trans hn.le, hn1.le⟩, hn⟩
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hu_shift : Tendsto (fun n => u (n + N)) atTop (𝓝[Icc (0 : ℝ) 1] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hu_nhds.comp (tendsto_add_atTop_nat N), Eventually.of_forall (fun n => (hN (n + N) (Nat.le_add_left N n)).1)⟩
  have hc : Tendsto (param hT.tree b L) (𝓝[Icc (0 : ℝ) 1] s)
      (𝓝 (param hT.tree b L s)) := continuousOn_param hT.tree b L s ⟨hs.1, hs.2.le⟩
  have hparam_lim : Tendsto (fun n => param hT.tree b L (u (n + N))) atTop
      (𝓝 (param hT.tree b L s)) := hc.comp hu_shift
  have hmass := tendsto_mass_side_of_tendsto_of_mem_segment_right hT
    (param_isAncestor_target hT hacc ⟨hs.1, hs.2.le⟩)
    (fun n => param_mem_segment_right hT.tree ⟨hs.1, hs.2.le⟩
      (hN (n + N) (Nat.le_add_left N n)).1 (hN (n + N) (Nat.le_add_left N n)).2.le)
    hparam_lim
  apply (Filter.tendsto_add_atTop_iff_nat N).mp
  simpa only [lower, crossingLower_def, Function.comp_def] using hmass


/-- The side mass approaches the upper fibre endpoint from the root side. -/
theorem lower_tendsto_left (hT : T.IsGood) (hacc : Accessible T k b L a d) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (lower hT b L) (𝓝[<] s) (𝓝 (upper hT b L s)) := by
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hxb : param hT.tree b L s ≠ b := by
    intro heq
    have heq' : param hT.tree b L s = param hT.tree b L 0 := by rw [heq, param_zero]
    exact hs.1.ne' (param_injOn hT.tree hacc.hbL.2 hsIcc ⟨le_rfl, zero_le_one⟩ heq')
  rw [tendsto_order]
  constructor
  · intro z hz
    filter_upwards [Ioo_mem_nhdsLT hs.1] with t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hs.2.le⟩
    have hstrict := param_isStrictAncestor hT hacc htIcc hsIcc ht.2
    have hm := mass_descendants_lt_mass_side hT hstrict
      (param_isAncestor_target hT hacc hsIcc)
    rw [upper, crossingUpper_of_ne hxb] at hz
    rw [lower, crossingLower_def]
    linarith
  · intro z hz
    have hu : T.mass (descendants T.root (param hT.tree b L s)) < z := by
      simpa only [upper, crossingUpper_of_ne hxb] using hz
    obtain ⟨y, hyseg, hyx, hymass⟩ := exists_mem_segment_mass_side_lt_of_mass_descendants_lt
      hT hacc.hbL.1 (param_mem_segment hT.tree hsIcc) hxb hu
    have hy_bL : y ∈ RealTree.segment b L :=
      segment_prefix hT.tree (param_mem_segment hT.tree hsIcc) hyseg
    obtain ⟨r, hrIcc, hrparam⟩ := exists_param_of_mem_segment hT.tree hacc.hbL.2 hy_bL
    have hrs : r < s := by
      have hdist := RealTree.mem_segment_iff.mp hyseg
      rw [← hrparam, dist_left_param hT.tree hrIcc, dist_left_param hT.tree hsIcc] at hdist
      have hpos : 0 < dist (param hT.tree b L r) (param hT.tree b L s) := by
        simpa only [hrparam] using dist_pos.mpr hyx
      have hmul : r * dist b L < s * dist b L := by linarith
      by_contra hn
      have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (dist_nonneg : 0 ≤ dist b L)
      linarith
    filter_upwards [Ioo_mem_nhdsLT hrs] with t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨hrIcc.1.trans ht.1.le, ht.2.le.trans hs.2.le⟩
    calc
      lower hT b L t ≤ lower hT b L r := lower_antitoneOn hT b L hrIcc htIcc ht.1.le
      _ = T.mass (side y L) := by rw [lower, hrparam, crossingLower_def]
      _ < z := hymass

/-- The side mass tends to zero at the target leaf. -/
theorem lower_tendsto_one (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    Tendsto (lower hT b L) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hLr : L ≠ T.root := by
    intro hLr
    subst L
    have hb : b = T.root := isAncestor_antisymm hT.tree hacc.hbL.1
      (RealTree.left_mem_segment T.root b)
    exact hacc.hbL.2 hb
  have hparam : Tendsto (param hT.tree b L) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    simpa only [param_one] using tendsto_param_left hT b L ⟨zero_lt_one, le_rfl⟩
  have hlimE := (hT.tendsto_descendants_mass_of_isLeaf hacc.hL hLr).comp hparam
  have hlimR : Tendsto (fun s => T.mass (descendants T.root (param hT.tree b L s)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlimE
    simpa only [RoutedTree.mass, MeasureTheory.Measure.real, Function.comp_def,
      ENNReal.toReal_zero] using hc
  rw [tendsto_order]
  refine ⟨fun z hz => Eventually.of_forall (fun s => ?_), fun z hz => ?_⟩
  · exact hz.trans_le (mass_nonneg T _)
  · have hev := (tendsto_order.mp hlimR).2 z hz
    filter_upwards [hev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t hdesc ht1 ht0
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    exact lt_of_le_of_lt
      (mass_mono T (side_subset_descendants hT.tree (param_isAncestor_target hT hacc htIcc))) hdesc

/-- The P1a part of `Spine.AccessibleSpine`, before its clock, Pac-Man slope, and metric bounds. -/
structure CrossingFibres (T : RoutedTree X) (k : ℕ) (b L : X) (a d : ℝ)
    extends Accessible T k b L a d where
  pt : ℝ → X
  pt_zero : pt 0 = b
  pt_one : pt 1 = L
  pt_inj : InjOn pt (Icc (0 : ℝ) 1)
  pt_continuous : ContinuousOn pt (Icc (0 : ℝ) 1)
  dist_add : ∀ ⦃s s' s'' : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
    s'' ∈ Icc (0 : ℝ) 1 → s ≤ s' → s' ≤ s'' →
    dist (pt s) (pt s'') = dist (pt s) (pt s') + dist (pt s') (pt s'')
  p : ℝ → ℝ
  q : ℝ → ℝ
  p_zero : p 0 = d
  q_zero : q 0 = d
  p_one : p 1 = 0
  p_pos : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → 0 < p s
  p_le_q : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → p s ≤ q s
  sep : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s < s' → q s' < p s
  p_right : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → Tendsto p (𝓝[>] s) (𝓝 (p s))
  q_left : ∀ ⦃s : ℝ⦄, s ∈ Ioo (0 : ℝ) 1 → Tendsto p (𝓝[<] s) (𝓝 (q s))
  p_tendsto_one : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝 0)
  branch_iff : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s ≠ 0 →
    (IsBranchpoint (pt s) ↔ p s < q s)


namespace CrossingFibres

variable (W : CrossingFibres T k b L a d)

/-- The infimum parameter used by the abstract spine interface. -/
noncomputable def crossParam (u : ℝ) : ℝ := Spine.crossParamOf W.p u

/-- The corresponding point on the spine. -/
noncomputable def cross (u : ℝ) : X := W.pt (W.crossParam u)

omit [BorelSpace X] in
theorem p_antitone : AntitoneOn W.p (Icc (0 : ℝ) 1) := by
  intro s hs s' hs' hss'
  rcases lt_or_eq_of_le hss' with hlt | rfl
  · by_cases hs'_one : s' = 1
    · subst hs'_one
      rw [W.p_one]
      by_cases hs_one : s = 1
      · subst hs_one; rw [W.p_one]
      · exact le_of_lt (W.p_pos ⟨hs.1, lt_of_le_of_ne hs.2 hs_one⟩)
    · have hs'_lt : s' < 1 := lt_of_le_of_ne hs'.2 hs'_one
      exact le_trans (W.p_le_q ⟨hs'.1, hs'_lt⟩)
        (le_of_lt (W.sep ⟨hs.1, hlt.trans hs'_lt⟩ ⟨hs'.1, hs'_lt⟩ hlt))
  · exact le_rfl

omit [BorelSpace X] in
theorem exists_p_lt {u : ℝ} (hu : 0 < u) : ∃ s ∈ Ioo (0 : ℝ) 1, W.p s < u := by
  have hmem : ∀ᶠ s in 𝓝[<] (1 : ℝ), W.p s < u :=
    W.p_tendsto_one.eventually (Iio_mem_nhds hu)
  have hpos : ∀ᶠ s in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
  obtain ⟨s, hs⟩ := (hmem.and (hpos.and hlt)).exists
  exact ⟨s, ⟨hs.2.1, hs.2.2⟩, hs.1⟩

omit [BorelSpace X] in
theorem crossParam_nonempty {u : ℝ} (hu : 0 < u) :
    {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ W.p s ≤ u}.Nonempty := by
  obtain ⟨s, hs, hps⟩ := W.exists_p_lt hu
  exact ⟨s, ⟨⟨hs.1.le, hs.2.le⟩, hps.le⟩⟩

omit [BorelSpace X] in
theorem crossParam_bddBelow {u : ℝ} : BddBelow {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ W.p s ≤ u} :=
  ⟨0, fun _ hs => hs.1.1⟩

omit [BorelSpace X] in
theorem crossParam_mem {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) : W.crossParam u ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨s0, hs0, hps0⟩ := W.exists_p_lt hu.1
  have hle : W.crossParam u ≤ s0 :=
    csInf_le W.crossParam_bddBelow ⟨⟨hs0.1.le, hs0.2.le⟩, hps0.le⟩
  refine ⟨?_, hle.trans_lt hs0.2⟩
  exact le_csInf (W.crossParam_nonempty hu.1) (fun s hs => hs.1.1)

omit [BorelSpace X] in
/-- Right value of the side mass at the infimum crossing parameter. -/
theorem p_crossParam_le {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) : W.p (W.crossParam u) ≤ u := by
  set s := W.crossParam u with hsdef
  have hs_inf : s = sInf {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u} := by rw [hsdef]; rfl
  have hs : s ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hAne : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u}.Nonempty := W.crossParam_nonempty hu.1
  have hev : ∀ᶠ s' in 𝓝[>] s, W.p s' ≤ u := by
    filter_upwards [Ioo_mem_nhdsGT hs.2] with s' hs'
    have hex : ∃ t ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u}, t < s' := by
      by_contra h
      have hle : s' ≤ sInf {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u} := by
        apply le_csInf hAne
        intro t ht
        by_contra hlt
        exact h ⟨t, ht, lt_of_not_ge hlt⟩
      linarith [hle, hs'.1, hs_inf]
    obtain ⟨t, ht, hts'⟩ := hex
    exact le_trans (W.p_antitone ht.1 ⟨(hs.1.trans hs'.1.le), hs'.2.le⟩ hts'.le) ht.2
  exact le_of_tendsto (W.p_right hs) hev

omit [BorelSpace X] in
/-- Upper value of the fibre at the infimum crossing parameter. -/
theorem le_q_crossParam {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) : u ≤ W.q (W.crossParam u) := by
  set s := W.crossParam u with hsdef
  have hs : s ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · have hq : W.q (W.crossParam u) = d := by rw [← hsdef, ← hs0, W.q_zero]
    rw [hq]
    exact hu.2
  · have hev : ∀ᶠ t in 𝓝[<] s, u ≤ W.p t := by
      filter_upwards [Ioo_mem_nhdsLT hs_pos] with t ht
      have htA : t ∉ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u} := by
        intro hmem
        have hle : W.crossParam u ≤ t := csInf_le W.crossParam_bddBelow hmem
        rw [← hsdef] at hle
        linarith [hle, ht.2]
      by_contra hlt
      exact htA ⟨⟨ht.1.le, (ht.2.trans hs.2).le⟩, (lt_of_not_ge hlt).le⟩
    exact ge_of_tendsto (W.q_left ⟨hs_pos, hs.2⟩) hev

end CrossingFibres

theorem lower_lt_upper_iff_isBranchpoint (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs0 : s ≠ 0) :
    lower hT b L s < upper hT b L s ↔ IsBranchpoint (param hT.tree b L s) := by
  have hxb : param hT.tree b L s ≠ b := by
    intro heq
    have heq' : param hT.tree b L s = param hT.tree b L 0 := by rw [heq, param_zero]
    exact hs0 (param_injOn hT.tree hacc.hbL.2 ⟨hs.1, hs.2.le⟩ ⟨le_rfl, zero_le_one⟩ heq')
  exact crossingLower_lt_crossingUpper_iff_isBranchpoint hT hacc.hbL hacc.hL
    (param_mem_segment hT.tree ⟨hs.1, hs.2.le⟩) hxb

/-- The canonical P1a fibre profile of an accessible spine. -/
noncomputable def crossingFibres (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    CrossingFibres T k b L a d where
  toAccessible := hacc
  pt := param hT.tree b L
  pt_zero := param_zero hT.tree b L
  pt_one := param_one hT.tree b L
  pt_inj := param_injOn hT.tree hacc.hbL.2
  pt_continuous := continuousOn_param hT.tree b L
  dist_add := fun _ _ _ hs ht hu hst htu => dist_add_param hT.tree hs ht hu hst htu
  p := lower hT b L
  q := upper hT b L
  p_zero := lower_zero hT hacc
  q_zero := upper_zero hT hacc
  p_one := lower_one hT b L
  p_pos := fun _ hs => lower_pos hT hacc hs
  p_le_q := fun _ hs => lower_le_upper hT hacc hs
  sep := fun _ _ hs ht hst => upper_lt_lower hT hacc hs ht hst
  p_right := fun _ hs => lower_tendsto_right hT hacc hs
  q_left := fun _ hs => lower_tendsto_left hT hacc hs
  p_tendsto_one := lower_tendsto_one hT hacc
  branch_iff := fun _ hs hs0 => (lower_lt_upper_iff_isBranchpoint hT hacc hs hs0).symm

@[simp] theorem crossingFibres_pt (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    (crossingFibres hT hacc).pt = param hT.tree b L := rfl

@[simp] theorem crossingFibres_p (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    (crossingFibres hT hacc).p = lower hT b L := rfl

@[simp] theorem crossingFibres_q (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    (crossingFibres hT hacc).q = upper hT b L := rfl

/-- Root accessibility, together with its canonical crossing-fibre profile. -/
noncomputable def accessible_root (hT : T.IsGood) :
    CrossingFibres T 0 T.root T.initialTarget 0 1 :=
  crossingFibres hT (PacManCrossing.accessible_root hT)

/-- Recursive descent to the opposite side at a branchpoint. -/
noncomputable def accessible_child (hT : T.IsGood) (W : CrossingFibres T k b L a d)
    {x : X} (hx : x ∈ RealTree.segment b L) (hxb : x ≠ b) (hbranch : IsBranchpoint x) :
    CrossingFibres T (k + 1) x (T.Λ (oppSide T.root x L))
      (a + T.crossingLower L x) (T.crossingUpper b L x - T.crossingLower L x) :=
  crossingFibres hT (PacManCrossing.accessible_child hT W.toAccessible hx hxb hbranch)

/-- The first crossing lies on the accessible half-open spine. -/
theorem firstCrossing_mem (hT : T.IsGood) (hacc : Accessible T k b L a d) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) d) :
    T.firstCrossing b L u ∈ RealTree.segment b L ∧ T.firstCrossing b L u ≠ L := by
  apply firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
  rw [← hacc.hd]
  exact hu.2

/-- Exact crossing fibres on the accessible spine, including the exception at `b`. -/
theorem firstCrossing_eq_iff' (hT : T.IsGood) (hacc : Accessible T k b L a d) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) d) {x : X} (hx : x ∈ RealTree.segment b L) :
    T.firstCrossing b L u = x ↔ T.crossingLower L x ≤ u ∧ u ≤ T.crossingUpper b L x := by
  apply firstCrossing_eq_iff hT hacc.hbL.1 hx hu.1.le
  rw [← hacc.hd]
  exact hu.2

/-- The same fibre equivalence in the normalized geodesic parameter. -/
theorem firstCrossing_param_eq_iff (hT : T.IsGood) (hacc : Accessible T k b L a d) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) d) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    T.firstCrossing b L u = param hT.tree b L s ↔
      lower hT b L s ≤ u ∧ u ≤ upper hT b L s :=
  firstCrossing_eq_iff' hT hacc hu (param_mem_segment hT.tree ⟨hs.1, hs.2.le⟩)

/-- Pac-Man's first crossing is the point at the abstract infimum parameter. -/
theorem firstCrossing_eq_cross (hT : T.IsGood) (hacc : Accessible T k b L a d) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) d) :
    T.firstCrossing b L u = (crossingFibres hT hacc).cross u := by
  let W := crossingFibres hT hacc
  have hmemparam := W.crossParam_mem hu
  have hmem : param hT.tree b L (W.crossParam u) ∈ RealTree.segment b L :=
    param_mem_segment hT.tree ⟨hmemparam.1, hmemparam.2.le⟩
  apply (firstCrossing_eq_iff' hT hacc hu hmem).2
  exact ⟨W.p_crossParam_le hu, W.le_q_crossParam hu⟩

/-- Complete the P1a profile to the abstract interface by supplying the later P1b/P1c fields. -/
noncomputable def CrossingFibres.toAccessibleSpine (W : CrossingFibres T k b L a d)
    (τ : ℝ → ℝ) (hτcont : ContinuousOn τ (Ico (0 : ℝ) 1))
    (hτstrict : StrictMonoOn τ (Ico (0 : ℝ) 1)) (F : ℝ → ℝ)
    (slope_ge : ∀ ⦃u : ℝ⦄, u ∈ Ioc (0 : ℝ) d →
      τ (Spine.crossParamOf W.p u) * u ≤ F (a + u) - F a)
    (slope_at_p : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → F (a + W.p s) - F a = τ s * W.p s)
    (slope_at_q : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → F (a + W.q s) - F a = τ s * W.q s)
    (dist_lower : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
      W.p s' * (τ s' - τ s) ≤ dist (W.pt s) (W.pt s'))
    (dist_upper : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
      dist (W.pt s) (W.pt s') ≤ W.p s * (τ s' - τ s)) : Spine.AccessibleSpine X where
  b := b
  L := L
  pt := W.pt
  pt_zero := W.pt_zero
  pt_one := W.pt_one
  pt_inj := W.pt_inj
  pt_continuous := W.pt_continuous
  dist_add := W.dist_add
  a := a
  d := d
  ha := W.ha
  hd := W.hdpos
  had := W.had
  p := W.p
  q := W.q
  p_zero := W.p_zero
  q_zero := W.q_zero
  p_one := W.p_one
  p_pos := W.p_pos
  p_le_q := W.p_le_q
  sep := W.sep
  p_right := W.p_right
  q_left := W.q_left
  p_tendsto_one := W.p_tendsto_one
  τ := τ
  τ_continuous := hτcont
  τ_strictMono := hτstrict
  branch_iff := W.branch_iff
  F := F
  slope_ge := slope_ge
  slope_at_p := slope_at_p
  slope_at_q := slope_at_q
  dist_lower := dist_lower
  dist_upper := dist_upper

end Accessible

end AdditiveCoalescentCoupling.SpineFibres
