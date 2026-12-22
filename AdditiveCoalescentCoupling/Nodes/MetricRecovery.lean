module

public import AdditiveCoalescentCoupling.Nodes.SlopeRecovery
public import AdditiveCoalescentCoupling.Nodes.SpineMatching
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.CutTreeClock
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion

/-!
# Metric recovery along an accessible spine (Proposition 4.3, P1c)

For a good routed tree `T` and an accessible spine `Accessible T k b L a d`, this module proves
the two metric bounds (6.4) from the clock integral: for `s ≤ s'` in `[0, 1)`,

* `p s' * (τ s' - τ s) ≤ d(pt s, pt s')`,
* `d(pt s, pt s') ≤ p s * (τ s' - τ s)`.

For an interior point `z` of the segment `⟦pt s, pt s'⟧`, the side masses satisfy
`ν(𝒯_{pt s'}^L) ≤ ν(𝒞_z) ≤ ν(𝒯_{pt s}^L)`. Integrating the reciprocal bounds in the
definition of the clock gives the estimates.

Combining them with `SlopeRecovery.toAccessibleSpine` gives the total constructor
`accessibleSpine`, together with its root and child versions corresponding to P1a's
`accessible_root` and `accessible_child`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling.MetricRecovery

open RoutedTree PacManCrossing SpineFibres SlopeRecovery

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X} {k : ℕ} {b L : X} {a d : ℝ}

/-! ## Clock splitting across an open segment -/

omit [MeasurableSpace X] [BorelSpace X] in
private theorem segment_self (x : X) : RealTree.segment x x = {x} := by
  ext w
  rw [RealTree.mem_segment_iff]
  constructor
  · intro h
    rw [dist_self] at h
    have hcomm : dist w x = dist x w := dist_comm w x
    have h1 : dist w x = 0 := by linarith [dist_nonneg (x := x) (y := w)]
    exact dist_eq_zero.mp h1
  · rintro rfl
    simp

private theorem lengthMeasure_singleton (ht : RealTree.IsRealTree X) (x : X) :
    RealTree.lengthMeasure X ({x} : Set X) = 0 := by
  have h4 : RealTree.FourPoint X :=
    RootedSampledReconstruction.fourPoint_of_isRealTree ht
  rw [← segment_self x, RealTree.lengthMeasure_segment h4 (ht x x).1]
  simp

omit [MeasurableSpace X] [BorelSpace X] in
private theorem inter_segment_left_segment_eq_singleton (ht : RealTree.IsRealTree X)
    {r x y : X} (hyx : IsAncestor r y x) :
    RealTree.segment r y ∩ RealTree.segment y x = {y} := by
  have h := PacManExhaustion.segment_inter_eq_singleton_of_mem_segment ht hyx
  rwa [RealTree.segment_comm y r] at h

/-- Splitting the clock at an intermediate ancestor. -/
private theorem clock_eq_add_lintegral_openSegment (ht : RealTree.IsRealTree X) {r x y : X}
    (hyx : IsAncestor r y x) (ν : Measure X) :
    clock r ν x =
      clock r ν y +
        ∫⁻ z in RealTree.openSegment y x, (ν (descendants r z))⁻¹
          ∂(RealTree.lengthMeasure X) := by
  by_cases hy_eq : y = x
  · rw [hy_eq]
    have hempty : RealTree.openSegment x x = ∅ := by
      simp [RealTree.openSegment, segment_self]
    simp [clock, hempty]
  · have hsplit1 : RealTree.segment r x =
        RealTree.segment r y ∪ (RealTree.segment y x \ {y}) := by
      rw [segment_split ht hyx]
      ext z
      constructor
      · intro hz
        rcases hz with hz | hz
        · exact Or.inl hz
        · by_cases hzy : z = y
          · exact Or.inl (by rw [hzy]; exact RealTree.right_mem_segment r y)
          · exact Or.inr ⟨hz, hzy⟩
      · rintro (hz | ⟨hz, _⟩)
        · exact Or.inl hz
        · exact Or.inr hz
    have hdisj1 : Disjoint (RealTree.segment r y) (RealTree.segment y x \ {y}) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hmem : z ∈ RealTree.segment r y ∩ RealTree.segment y x := ⟨hz1, hz2.1⟩
      rw [inter_segment_left_segment_eq_singleton ht hyx] at hmem
      exact hz2.2 (by simpa using hmem)
    have hsplit2 : RealTree.segment y x \ {y} = RealTree.openSegment y x ∪ {x} := by
      ext z
      simp only [RealTree.openSegment, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_union, not_or]
      constructor
      · rintro ⟨hz, hzy⟩
        by_cases hzx : z = x
        · exact Or.inr hzx
        · exact Or.inl ⟨hz, hzy, hzx⟩
      · rintro (⟨hz, hzy, _⟩ | hzx)
        · exact ⟨hz, hzy⟩
        · rw [hzx]
          exact ⟨RealTree.right_mem_segment y x, fun hxy => hy_eq hxy.symm⟩
    have hmeas_sing : MeasurableSet ({x} : Set X) := measurableSet_singleton x
    have hdisj2 : Disjoint (RealTree.openSegment y x) ({x} : Set X) := by
      rw [Set.disjoint_singleton_right]
      simp [RealTree.openSegment]
    have hzero_x : ∫⁻ z in ({x} : Set X), (ν (descendants r z))⁻¹
        ∂(RealTree.lengthMeasure X) = 0 :=
      setLIntegral_measure_zero _ _ (lengthMeasure_singleton ht x)
    have hcl : clock r ν x = ∫⁻ z in RealTree.segment r x, (ν (descendants r z))⁻¹
        ∂(RealTree.lengthMeasure X) := rfl
    rw [hcl, hsplit1,
      lintegral_union ((RealTree.measurableSet_segment y x).diff (measurableSet_singleton y))
        hdisj1]
    rw [hsplit2, lintegral_union hmeas_sing hdisj2, hzero_x, add_zero]
    rfl

/-! ## Finiteness of the clock along the spine -/

private theorem param_ne_target (hT : T.IsGood) (hacc : Accessible T k b L a d) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : param hT.tree b L s ≠ L := by
  intro hEq
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hEq' : param hT.tree b L s = param hT.tree b L 1 := by rw [hEq, param_one]
  exact (ne_of_lt hs.2)
    (param_injOn hT.tree hacc.hbL.2 hsIcc ⟨zero_le_one, le_rfl⟩ hEq')

omit [BorelSpace X] in
private theorem eq_root_or_not_isLeaf_of_mem_segment {T : RoutedTree X} {b L x : X}
    (hbL : IsStrictAncestor T.root b L) (hx : x ∈ RealTree.segment b L) (hxL : x ≠ L) :
    x = T.root ∨ ¬ RealTree.IsLeaf x := by
  by_cases hxr : x = T.root
  · exact Or.inl hxr
  · right
    intro hleaf
    have hxroot : x ∈ RealTree.segment T.root L := mem_segment_of_mem_segment_right hbL.1 hx
    rcases hleaf T.root L hxroot with h | h
    · exact hxr h
    · exact hxL h

private theorem τ_param_ne_top (hT : T.IsGood) (hacc : Accessible T k b L a d) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : T.τ (param hT.tree b L s) ≠ ⊤ := by
  have hmem : param hT.tree b L s ∈ RealTree.segment b L :=
    param_mem_segment hT.tree ⟨hs.1, hs.2.le⟩
  rcases eq_root_or_not_isLeaf_of_mem_segment hacc.hbL hmem (param_ne_target hT hacc hs) with
    hroot | hnl
  · rw [hroot, PacManExhaustion.τ_root hT]
    simp
  · exact hT.finite_clock _ hnl

/-! ## The metric bounds (6.4) -/

private theorem dist_bounds_param (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) (hss' : s ≤ s') :
    (crossingFibres hT hacc).p s' *
        (slopeClock hT b L s' - slopeClock hT b L s) ≤
        dist ((crossingFibres hT hacc).pt s) ((crossingFibres hT hacc).pt s') ∧
      dist ((crossingFibres hT hacc).pt s) ((crossingFibres hT hacc).pt s') ≤
        (crossingFibres hT hacc).p s *
          (slopeClock hT b L s' - slopeClock hT b L s) := by
  simp only [crossingFibres_pt, crossingFibres_p]
  rcases lt_or_eq_of_le hss' with hlt | rfl
  · set x : X := param hT.tree b L s
    set y : X := param hT.tree b L s'
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hs'Icc : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.le⟩
    have hx_bL : x ∈ RealTree.segment b L := param_mem_segment hT.tree hsIcc
    have hy_bL : y ∈ RealTree.segment b L := param_mem_segment hT.tree hs'Icc
    have hx_rL : x ∈ RealTree.segment T.root L := mem_segment_of_mem_segment_right hacc.hbL.1 hx_bL
    have hy_rL : y ∈ RealTree.segment T.root L := mem_segment_of_mem_segment_right hacc.hbL.1 hy_bL
    have hxL : IsAncestor T.root x L := hx_rL
    have hyL : IsAncestor T.root y L := hy_rL
    have hxy_anc : IsAncestor T.root x y := param_isAncestor hT hacc hsIcc hs'Icc hlt.le
    have hx_ne_y : x ≠ y := by
      intro hEq
      exact (ne_of_lt hlt) (param_injOn hT.tree hacc.hbL.2 hsIcc hs'Icc hEq)
    have hpx_pos : 0 < lower hT b L s := lower_pos hT hacc hs
    have hpy_pos : 0 < lower hT b L s' := lower_pos hT hacc hs'
    have h4 : RealTree.FourPoint X := RootedSampledReconstruction.fourPoint_of_isRealTree hT.tree

    -- Pointwise bounds on the descendant mass along the open segment.
    have hν_inv_le : ∀ z ∈ RealTree.openSegment x y,
        ((T.ν : Measure X) (descendants T.root z))⁻¹ ≤
          ENNReal.ofReal ((lower hT b L s')⁻¹) := by
      intro z hz
      obtain ⟨hz_xy, hzx, hzy⟩ := RealTree.mem_openSegment_iff.mp hz
      have hx_ry : x ∈ RealTree.segment T.root y := hxy_anc
      have hz_ry : z ∈ RealTree.segment T.root y :=
        segment_suffix hT.tree hx_ry hz_xy
      have hzL : IsAncestor T.root z L := segment_prefix hT.tree hy_rL hz_ry
      have hx_rz : x ∈ RealTree.segment T.root z :=
        mem_segment_of_mem_segment_left_of_mid hxy_anc hz_xy
      have hdesc_sub : descendants T.root z ⊆ side x L :=
        descendants_subset_side_of_isStrictAncestor hT.tree ⟨hx_rz, hzx.symm⟩ hzL
      have hside_sub : side y L ⊆ descendants T.root z := fun u hu =>
        isAncestor_trans hT.tree hz_ry (side_subset_descendants hT.tree hyL hu)
      have hν_le : ENNReal.ofReal (lower hT b L s') ≤
          (T.ν : Measure X) (descendants T.root z) := by
        have h := mass_mono T hside_sub
        have h' : ENNReal.ofReal (T.mass (side y L)) ≤
            ENNReal.ofReal (T.mass (descendants T.root z)) := ENNReal.ofReal_le_ofReal h
        simpa [RoutedTree.mass, Measure.real, lower, crossingLower_def, y,
          ENNReal.ofReal_toReal (measure_ne_top (T.ν : Measure X) _)] using h'
      calc
        ((T.ν : Measure X) (descendants T.root z))⁻¹
            ≤ (ENNReal.ofReal (lower hT b L s'))⁻¹ := ENNReal.inv_le_inv' hν_le
        _ = ENNReal.ofReal ((lower hT b L s')⁻¹) :=
              (ENNReal.ofReal_inv_of_pos hpy_pos).symm

    have hν_inv_ge : ∀ z ∈ RealTree.openSegment x y,
        ENNReal.ofReal ((lower hT b L s)⁻¹) ≤
          ((T.ν : Measure X) (descendants T.root z))⁻¹ := by
      intro z hz
      obtain ⟨hz_xy, hzx, hzy⟩ := RealTree.mem_openSegment_iff.mp hz
      have hx_ry : x ∈ RealTree.segment T.root y := hxy_anc
      have hz_ry : z ∈ RealTree.segment T.root y :=
        segment_suffix hT.tree hx_ry hz_xy
      have hzL : IsAncestor T.root z L := segment_prefix hT.tree hy_rL hz_ry
      have hx_rz : x ∈ RealTree.segment T.root z :=
        mem_segment_of_mem_segment_left_of_mid hxy_anc hz_xy
      have hdesc_sub : descendants T.root z ⊆ side x L :=
        descendants_subset_side_of_isStrictAncestor hT.tree ⟨hx_rz, hzx.symm⟩ hzL
      have hν_le : (T.ν : Measure X) (descendants T.root z) ≤
          ENNReal.ofReal (lower hT b L s) := by
        have h := mass_mono T hdesc_sub
        have h' : ENNReal.ofReal (T.mass (descendants T.root z)) ≤
            ENNReal.ofReal (T.mass (side x L)) := ENNReal.ofReal_le_ofReal h
        simpa [RoutedTree.mass, Measure.real, lower, crossingLower_def, x,
          ENNReal.ofReal_toReal (measure_ne_top (T.ν : Measure X) _)] using h'
      calc
        ENNReal.ofReal ((lower hT b L s)⁻¹)
            = (ENNReal.ofReal (lower hT b L s))⁻¹ :=
                ENNReal.ofReal_inv_of_pos hpx_pos
        _ ≤ ((T.ν : Measure X) (descendants T.root z))⁻¹ := ENNReal.inv_le_inv' hν_le

    -- Clock splitting at the open segment.
    set J : ℝ≥0∞ := ∫⁻ z in RealTree.openSegment x y,
      ((T.ν : Measure X) (descendants T.root z))⁻¹ ∂(RealTree.lengthMeasure X) with hJdef
    have hsplit : T.τ y = T.τ x + J := by
      rw [hJdef]
      exact clock_eq_add_lintegral_openSegment hT.tree hxy_anc (T.ν : Measure X)
    have hlen : RealTree.lengthMeasure X (RealTree.openSegment x y) =
        ENNReal.ofReal (dist x y) :=
      RealTree.lengthMeasure_openSegment h4 (hT.tree x y).1
    have hJ_le : J ≤ ENNReal.ofReal ((lower hT b L s')⁻¹) *
        RealTree.lengthMeasure X (RealTree.openSegment x y) := by
      rw [hJdef]
      calc
        ∫⁻ z in RealTree.openSegment x y, ((T.ν : Measure X) (descendants T.root z))⁻¹
            ∂(RealTree.lengthMeasure X)
            ≤ ∫⁻ _ in RealTree.openSegment x y, ENNReal.ofReal ((lower hT b L s')⁻¹)
                ∂(RealTree.lengthMeasure X) := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_mem (RealTree.measurableSet_openSegment x y)] with z hz
              exact hν_inv_le z hz
        _ = ENNReal.ofReal ((lower hT b L s')⁻¹) *
              RealTree.lengthMeasure X (RealTree.openSegment x y) := by
              rw [setLIntegral_const]
    have hJ_ge : ENNReal.ofReal ((lower hT b L s)⁻¹) *
          RealTree.lengthMeasure X (RealTree.openSegment x y) ≤ J := by
      rw [hJdef]
      calc
        ENNReal.ofReal ((lower hT b L s)⁻¹) *
            RealTree.lengthMeasure X (RealTree.openSegment x y)
            = ∫⁻ _ in RealTree.openSegment x y, ENNReal.ofReal ((lower hT b L s)⁻¹)
                ∂(RealTree.lengthMeasure X) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ z in RealTree.openSegment x y,
              ((T.ν : Measure X) (descendants T.root z))⁻¹
                ∂(RealTree.lengthMeasure X) := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_mem (RealTree.measurableSet_openSegment x y)] with z hz
              exact hν_inv_ge z hz
    have hJ_le' : J ≤ ENNReal.ofReal ((lower hT b L s')⁻¹) * ENNReal.ofReal (dist x y) := by
      simpa only [hlen] using hJ_le
    have hJ_ge' : ENNReal.ofReal ((lower hT b L s)⁻¹) * ENNReal.ofReal (dist x y) ≤ J := by
      simpa only [hlen] using hJ_ge
    have hJ_lt_top : J < ⊤ :=
      lt_of_le_of_lt hJ_le' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have hJ_ne_top : J ≠ ⊤ := hJ_lt_top.ne
    have hJ_toReal_le : J.toReal ≤ ((lower hT b L s')⁻¹) * dist x y := by
      have hfin : ENNReal.ofReal ((lower hT b L s')⁻¹) * ENNReal.ofReal (dist x y) ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
      calc
        J.toReal ≤ (ENNReal.ofReal ((lower hT b L s')⁻¹) *
            ENNReal.ofReal (dist x y)).toReal := ENNReal.toReal_mono hfin hJ_le'
        _ = ((lower hT b L s')⁻¹) * dist x y := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpy_pos.le),
                ENNReal.toReal_ofReal dist_nonneg]
    have hJ_toReal_ge : ((lower hT b L s)⁻¹) * dist x y ≤ J.toReal := by
      calc
        ((lower hT b L s)⁻¹) * dist x y
            = (ENNReal.ofReal ((lower hT b L s)⁻¹) *
                ENNReal.ofReal (dist x y)).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpx_pos.le),
                ENNReal.toReal_ofReal dist_nonneg]
        _ ≤ J.toReal := ENNReal.toReal_mono hJ_ne_top hJ_ge'
    have hclock_x_ne_top : T.τ x ≠ ⊤ := τ_param_ne_top hT hacc hs
    have hclock_diff : slopeClock hT b L s' - slopeClock hT b L s = J.toReal := by
      unfold slopeClock
      have h := congrArg ENNReal.toReal hsplit
      rw [ENNReal.toReal_add hclock_x_ne_top hJ_ne_top] at h
      have h' : (T.τ y).toReal = (T.τ x).toReal + J.toReal := by
        simpa [x, y] using h
      linarith
    constructor
    · rw [hclock_diff]
      have h : J.toReal ≤ dist x y / lower hT b L s' := by
        rw [div_eq_mul_inv]
        simpa [mul_comm] using hJ_toReal_le
      have h'' : J.toReal * lower hT b L s' ≤ dist x y := (le_div_iff₀ hpy_pos).mp h
      simpa [mul_comm] using h''
    · rw [hclock_diff]
      have h : dist x y / lower hT b L s ≤ J.toReal := by
        rw [div_eq_mul_inv]
        simpa [mul_comm] using hJ_toReal_ge
      have h'' : dist x y ≤ J.toReal * lower hT b L s := (div_le_iff₀ hpx_pos).mp h
      simpa [mul_comm] using h''
  · simp

/-- Lower metric bound (6.4): `p s' * (τ s' - τ s) ≤ d(pt s, pt s')`. -/
theorem dist_lower (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
      (crossingFibres hT hacc).p s' *
        (slopeClock hT b L s' - slopeClock hT b L s) ≤
        dist ((crossingFibres hT hacc).pt s) ((crossingFibres hT hacc).pt s') :=
  fun _ _ hs hs' hss' => (dist_bounds_param hT hacc hs hs' hss').1

/-- Upper metric bound (6.4): `d(pt s, pt s') ≤ p s * (τ s' - τ s)`. -/
theorem dist_upper (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
      dist ((crossingFibres hT hacc).pt s) ((crossingFibres hT hacc).pt s') ≤
        (crossingFibres hT hacc).p s *
          (slopeClock hT b L s' - slopeClock hT b L s) :=
  fun _ _ hs hs' hss' => (dist_bounds_param hT hacc hs hs' hss').2

/-! ## Total accessible-spine constructors -/

/-- The total accessible spine of a good routed tree, with no remaining hypotheses. -/
noncomputable def accessibleSpine (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    Spine.AccessibleSpine X :=
  SlopeRecovery.toAccessibleSpine hT hacc (dist_lower hT hacc) (dist_upper hT hacc)

/-- The accessible spine at the root. -/
noncomputable def accessibleSpine_root (hT : T.IsGood) : Spine.AccessibleSpine X :=
  accessibleSpine hT (PacManCrossing.accessible_root hT)

/-- Recursive descent to the opposite side at a branchpoint, mirroring P1a's
`accessible_child`. -/
noncomputable def accessibleSpine_child (hT : T.IsGood) (W : CrossingFibres T k b L a d)
    {x : X} (hx : x ∈ RealTree.segment b L) (hxb : x ≠ b) (hbranch : IsBranchpoint x) :
    Spine.AccessibleSpine X :=
  accessibleSpine hT (PacManCrossing.accessible_child hT W.toAccessible hx hxb hbranch)

/-- The same child-spine constructor from an accessibility witness. -/
noncomputable def accessibleSpine_child_of_accessible (hT : T.IsGood)
    (hacc : Accessible T k b L a d) {x : X} (hx : x ∈ RealTree.segment b L) (hxb : x ≠ b)
    (hbranch : IsBranchpoint x) : Spine.AccessibleSpine X :=
  accessibleSpine hT (PacManCrossing.accessible_child hT hacc hx hxb hbranch)

end AdditiveCoalescentCoupling.MetricRecovery
