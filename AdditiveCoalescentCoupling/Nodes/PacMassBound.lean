module

public import AdditiveCoalescentCoupling.Nodes.PacTarget
public import AdditiveCoalescentCoupling.Nodes.PacManSkeleton
public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import AdditiveCoalescentCoupling.Nodes.RecordConvergence
public import AdditiveCoalescentCoupling.Nodes.RecordThresholdMono
public import AdditiveCoalescentCoupling.Nodes.PacValueBound
public import AdditiveCoalescentCoupling.Nodes.MassClockProduct
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# Deterministic core of Lemma 3.9 (`lem:h1nux`)

This file compares appetites with masses of descendant subtrees on a good routed tree.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace PacMassBound

open RoutedTree PacManCrossing PacManExhaustion PacManRecord PacTarget

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- The unconditional estimate in Lemma 3.9, once Lemma 3.7 has located the appetite. -/
theorem abs_h₁_sub_le_mass_of_mem_Ioc {T : RoutedTree X} {x : X}
    (hx : x ∈ paperSkeleton X) {h : ℝ} (hh : h ∈ Ioc (T.h₀ x) (T.h₁ x)) :
    |T.h₁ x - h| ≤ T.mass (descendants T.root x) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hh.2)]
  rw [T.h₀_of_not_isBranchpoint x hx.2] at hh
  have hlt := sub_lt_sub_left hh.1 (T.h₁ x)
  calc
    T.h₁ x - h ≤ T.h₁ x - (T.h₁ x - T.mass (descendants T.root x)) := le_of_lt hlt
    _ = T.mass (descendants T.root x) := by ring

/-- Mass of the set difference between two nested descendant cones. -/
theorem mass_descendants_sdiff {T : RoutedTree X} (hT : T.IsGood) {x y : X}
    (hxy : IsAncestor T.root x y) :
    T.mass (descendants T.root x \ descendants T.root y) =
      T.mass (descendants T.root x) - T.mass (descendants T.root y) := by
  have hsub : descendants T.root y ⊆ descendants T.root x := by
    intro z hz
    exact isAncestor_trans hT.tree hxy hz
  have hmeas : NullMeasurableSet (descendants T.root y) (T.ν : Measure X) :=
    (isClosed_descendants hT.tree T.root y).measurableSet.nullMeasurableSet
  rw [mass_eq_toReal, mass_eq_toReal, mass_eq_toReal,
    measure_sdiff hsub hmeas (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]

/-- The sharp estimate in Lemma 3.9, given the record lower bound on the hitting appetite. -/
theorem abs_h₁_sub_le_mass_sdiff_of_mem_Ioc_of_le {T : RoutedTree X} (hT : T.IsGood)
    {x y : X} (hxy : IsStrictAncestor T.root x y) (hx : x ∈ paperSkeleton X)
    {h : ℝ} (hh : h ∈ Ioc (T.h₀ x) (T.h₁ x))
    (hlower : T.h₀ x + T.mass (descendants T.root y) ≤ h) :
    |T.h₁ x - h| ≤ T.mass (descendants T.root x \ descendants T.root y) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hh.2), mass_descendants_sdiff hT hxy.1]
  rw [T.h₀_of_not_isBranchpoint x hx.2] at hlower
  linarith

/-- A positive appetite landing in the descendant cone of a skeleton point belongs to its
record interval. -/
theorem mem_Ioc_of_pacPoint_mem_descendants {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x ∈ paperSkeleton X) {h : I} (hh : 0 < (h : ℝ))
    (hdesc : T.pacPoint h ∈ descendants T.root x) :
    (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) := by
  obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_not_isLeaf hT hx.1
  have hprefix := h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx.1
  constructor
  · rw [hprefix]
    exact lt_of_not_ge fun hle =>
      pacPoint_not_mem_descendants_of_le_prefix hT hstop hx.1 hh hle hdesc
  · have hsum : recordPrefixSum T x (N - 1) + T.mass (descendants T.root x) =
        T.h₁ x := by
      rw [← hprefix, T.h₀_of_not_isBranchpoint x hx.2]
      ring
    rw [← hsum]
    exact le_of_not_gt fun hgt =>
      pacPoint_not_mem_descendants_of_gt_prefix_upper hT hstop hx.1 hgt hdesc

/-- The first record step stops at any non-leaf on the initial target segment. -/
private theorem h₀_eq_zero_of_initialTarget_descendant {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : ¬ RealTree.IsLeaf x) (hxi : IsAncestor T.root x T.initialTarget) :
    T.h₀ x = 0 := by
  have hstop : RecordStopsAt T x 1 := by
    refine ⟨(recordState_succ_of_mem_segment hT.tree (n := 0) (by simp) ?_).2.1, ?_⟩
    · simpa only [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L, IsAncestor]
        using hxi
    · intro k hk
      have hk0 : k = 0 := by omega
      simp [hk0]
  rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx]
  simp [recordPrefixSum]

/-- At a skeleton point the hitting appetite is the entire record sum. -/
theorem eq_h₁_of_pacPoint_eq_of_mem_paperSkeleton {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x ∈ paperSkeleton X) {h : I} (hπ : T.pacPoint h = x) :
    (h : ℝ) = T.h₁ x := by
  have hpos : 0 < (h : ℝ) := by
    by_contra! hle
    have hh : h = 0 := Subtype.ext (le_antisymm hle h.2.1)
    rw [hh, PacManExhaustion.pacPoint_zero hT] at hπ
    exact hx.1 (hπ ▸ hT.initialTarget_leaf.1)
  have hdesc : T.pacPoint h ∈ descendants T.root x := by
    rw [hπ]
    exact RealTree.right_mem_segment T.root x
  have hh := mem_Ioc_of_pacPoint_mem_descendants hT hx hpos hdesc
  obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_not_isLeaf hT hx.1
  let k := N - 1
  have hk : k < N := by
    have := record_stopsAt_pos hstop
    omega
  let B := (T.recordState x k).B
  let L := (T.recordState x k).L
  let S := recordPrefixSum T x k
  let u := (h : ℝ) - S
  have hB := record_last_B_lt hT hstop hx.1
  have hL := record_last_x_lt_L hT hstop hx.1
  have hS : T.h₀ x = S := h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx.1
  have hsum : T.h₁ x = S + T.mass (side x L) :=
    (h₁_eq_recordPrefixSum_of_recordStopsAt hstop).trans
      (record_prefixSum_succ_eq hT hstop hx.1)
  have hu : 0 < u := by
    rw [hS] at hh
    exact sub_pos.mpr hh.1
  have hmass : u ≤ T.mass (side x L) := by
    have hle := hh.2
    rw [hsum] at hle
    exact sub_le_iff_le_add.mpr (hle.trans_eq (add_comm _ _))
  have hule : u ≤ T.mass (side B L) :=
    hmass.trans (mass_mono T
      (side_subset_side_of_mem_segment hT.tree (mem_segment_of_isAncestor_trans hB.1 hL.1)))
  have hacc := accessible_recordState_of_lt hT hstop hx.1 hk
  have hstate := hacc.hstate u hu hule
  have heq : S + u = (h : ℝ) := by dsimp [u]; ring
  change (T.pacState (S + u) k).B = B ∧ (T.pacState (S + u) k).L = L ∧
    (T.pacState (S + u) k).H = u ∧ (T.pacState (S + u) k).stopped = false at hstate
  rw [heq] at hstate
  obtain ⟨hBk, hLk, hHk, hact⟩ := hstate
  let z := T.firstCrossing B L u
  have hz : (T.pacState (h : ℝ) (k + 1)).B = z := by
    rw [pacState_succ_B hact, hBk, hLk, hHk]
  have hzx : IsAncestor T.root z x := by
    have hanc := isAncestor_pacState_B_pacPoint hT h.2.1 h.2.2 (k + 1)
    change IsAncestor T.root (T.pacState (h : ℝ) (k + 1)).B (T.pacPoint h) at hanc
    rwa [hz, hπ] at hanc
  have hle : T.mass (side x L) ≤ u :=
    (mass_mono T (side_subset_side_of_mem_segment hT.tree
      (mem_segment_of_isAncestor_trans hzx hL.1))).trans
      (firstCrossing_mass_le hT B L hu.le)
  rw [hsum, le_antisymm hle hmass, heq]

/-- The lower record thresholds of nested skeleton cones are ordered by inclusion. -/
theorem h₀_le_h₀_of_isAncestor_of_mem_paperSkeleton {T : RoutedTree X} (hT : T.IsGood)
    {x y : X} (hxy : IsAncestor T.root x y)
    (hx : x ∈ paperSkeleton X) (hy : y ∈ paperSkeleton X) :
    T.h₀ x ≤ T.h₀ y := by
  obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_not_isLeaf hT hy.1
  have hy₀ : 0 ≤ T.h₀ y := by
    rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hy.1, recordPrefixSum]
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hmass : 0 < T.mass (descendants T.root y) := by
    rw [mass_eq_toReal]
    exact ENNReal.toReal_pos (ne_of_gt (hT.descendants_mass_pos hy.1)) (measure_ne_top _ _)
  have hy₀₁ : T.h₀ y < T.h₁ y := by
    rw [T.h₀_of_not_isBranchpoint y hy.2]
    linarith
  by_contra! hlt
  let a := min (T.h₀ x) (T.h₁ y)
  have ha : T.h₀ y < a := lt_min hlt hy₀₁
  have hpos : 0 < a := hy₀.trans_lt ha
  have ha₁ : a ≤ T.h₁ y := min_le_right _ _
  let h : I := ⟨a, hpos.le, ha₁.trans (h₁_mem_I_of_not_isLeaf hT hstop hy.1).2⟩
  have hydesc := ((hT.pacPoint_target y).1 hy).1 h ⟨ha, ha₁⟩
  have hxdesc : T.pacPoint h ∈ descendants T.root x := isAncestor_trans hT.tree hxy hydesc
  exact (not_lt_of_ge (min_le_left (T.h₀ x) (T.h₁ y)))
    (mem_Ioc_of_pacPoint_mem_descendants hT hx hpos hxdesc).1

end PacMassBound

/-- The deterministic estimates of Lemma 3.9 (`lem:h1nux`) on a good routed tree. -/
theorem RoutedTree.IsGood.h₁_sub_le_mass {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : RoutedTree X} (hT : T.IsGood) :
    ∀ x y, IsStrictAncestor T.root x y → x ∈ paperSkeleton _ →
      ∀ h' : I, T.pacPoint h' = y →
        (y ∈ paperSkeleton _ →
          |T.h₁ x - h'| ≤ T.mass (descendants T.root x \ descendants T.root y)) ∧
        |T.h₁ x - h'| ≤ T.mass (descendants T.root x) := by
  open PacMassBound in
  intro x y hxy hx h' hπ
  rcases eq_or_lt_of_le h'.2.1 with hzero | hpos
  · have hh : h' = 0 := Subtype.ext hzero.symm
    have hyi : T.initialTarget = y := by
      rwa [hh, PacManExhaustion.pacPoint_zero hT] at hπ
    have hxi : IsAncestor T.root x T.initialTarget := hyi.symm ▸ hxy.1
    have h₀ := h₀_eq_zero_of_initialTarget_descendant hT hx.1 hxi
    rw [T.h₀_of_not_isBranchpoint x hx.2] at h₀
    have h₁ : T.h₁ x = T.mass (descendants T.root x) := sub_eq_zero.mp h₀
    refine ⟨fun hy => (hy.1 (hyi ▸ hT.initialTarget_leaf.1)).elim, ?_⟩
    rw [← hzero, sub_zero, h₁, abs_of_nonneg (PacManCrossing.mass_nonneg T _)]
  · have hloc := mem_Ioc_of_pacPoint_mem_descendants hT hx hpos (hπ.symm ▸ hxy.1)
    refine ⟨fun hy => ?_, abs_h₁_sub_le_mass_of_mem_Ioc hx hloc⟩
    apply abs_h₁_sub_le_mass_sdiff_of_mem_Ioc_of_le hT hxy hx hloc
    rw [eq_h₁_of_pacPoint_eq_of_mem_paperSkeleton hT hy hπ]
    have hle := h₀_le_h₀_of_isAncestor_of_mem_paperSkeleton hT hxy.1 hx hy
    rw [T.h₀_of_not_isBranchpoint y hy.2] at hle
    linarith

end AdditiveCoalescentCoupling
