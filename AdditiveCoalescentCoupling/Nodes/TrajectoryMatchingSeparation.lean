module

public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion

/-!
# Separation of opposite sides along a spine (Proposition 4.3, X3a)

Deterministic real-tree separation lemma used in the matched-trajectory induction: if
`x ≺ y ⪯ L` lie on a spine and `z`, `w` belong to the opposite sides at `x` and `y`, then
`d(z, w) = d(z, x) + d(x, y) + d(y, w)`.
-/

@[expose] public section

open Set Filter Topology Metric
open BGW.ContinuumTrees

namespace AdditiveCoalescentCoupling.TrajectoryMatching

open AdditiveCoalescentCoupling

variable {X : Type*} [MetricSpace X]

/-- A metric segment in a real tree is preconnected. -/
theorem isPreconnected_segment (ht : RealTree.IsRealTree X) (a b : X) :
    IsPreconnected (RealTree.segment a b) := by
  obtain ⟨γ, hγ⟩ := (ht a b).1
  have h4 : RealTree.FourPoint X :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  rw [RealTree.segment_eq_image h4 hγ]
  exact isPreconnected_Icc.image γ hγ.continuousOn

/-- Convexity of a side: the segment from the base `x` to a point of `side x L` lies in
`side x L`. -/
theorem segment_subset_side_of_mem_side (ht : RealTree.IsRealTree X) {x L t w : X}
    (htw : t ∈ RealTree.segment x w) (hw : w ∈ side x L) :
    t ∈ side x L := by
  by_cases htx : t = x
  · rw [htx]
    exact mem_insert_iff.mpr (Or.inl rfl)
  · have hwx : w ≠ x := by
      intro hwx
      rw [hwx] at htw
      rw [RealTree.mem_segment_iff] at htw
      simp only [dist_self] at htw
      have hsym : dist t x = dist x t := dist_comm t x
      have h0 : dist x t = 0 := by linarith [dist_nonneg (x := x) (y := t)]
      exact htx (dist_eq_zero.mp h0).symm
    have hwcomp : w ∈ connectedComponentIn ({x}ᶜ) L := by
      rw [side, mem_insert_iff] at hw
      rcases hw with h | h
      · exact (hwx h).elim
      · exact h
    have hseg_tw : RealTree.segment t w ⊆ ({x}ᶜ : Set X) := by
      intro z hz
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hzx
      subst z
      rw [RealTree.mem_segment_iff] at htw hz
      have h1 : dist x t + dist t w = dist x w := htw
      have h2 : dist t x + dist x w = dist t w := hz
      have hcomm : dist t x = dist x t := dist_comm t x
      have h0 : dist x t = 0 := by
        linarith [dist_nonneg (x := x) (y := t)]
      exact htx (dist_eq_zero.mp h0).symm
    have htc : t ∈ connectedComponentIn ({x}ᶜ) w := by
      have hpre := isPreconnected_segment ht t w
      have hsub := hpre.subset_connectedComponentIn (RealTree.left_mem_segment t w) hseg_tw
      have hw_in : w ∈ connectedComponentIn ({x}ᶜ) t := hsub (RealTree.right_mem_segment t w)
      have hcomp1 : connectedComponentIn ({x}ᶜ) t = connectedComponentIn ({x}ᶜ) w :=
        connectedComponentIn_eq hw_in
      rw [← hcomp1]
      exact mem_connectedComponentIn (by simpa using htx)
    have hcomp_eq : connectedComponentIn ({x}ᶜ) w = connectedComponentIn ({x}ᶜ) L :=
      (connectedComponentIn_eq hwcomp).symm
    rw [side]
    exact mem_insert_iff.mpr (Or.inr (hcomp_eq ▸ htc))

/-- The meet of two points lying in opposite sides at distinct spine positions is the earlier
spine position. -/
theorem meet_eq_of_mem_oppSide (ht : RealTree.IsRealTree X) {r x y L z w : X}
    (hxy : IsStrictAncestor r x y) (hyL : IsAncestor r y L)
    (hz : z ∈ oppSide r x L) (hw : w ∈ oppSide r y L) :
    meet r z w = x := by
  set m := meet r z w with hmdef
  have hzx : IsAncestor r x z := oppSide_subset_descendants r x L hz
  have hwy : IsAncestor r y w := oppSide_subset_descendants r y L hw
  have hwx : IsAncestor r x w := isAncestor_trans ht hxy.1 hwy
  have hxm : IsAncestor r x m := (isAncestor_meet_iff ht r x z w).mpr ⟨hzx, hwx⟩
  by_contra hne
  have hmw_raw : IsAncestor r m w := meet_le_right ht r z w
  have hm_seg : m ∈ RealTree.segment x w :=
    PacManCrossing.mem_segment_of_isAncestor_trans hxm hmw_raw
  have hw_side : w ∈ side x L :=
    PacManCrossing.descendants_subset_side_of_isStrictAncestor ht hxy hyL hwy
  have hm_side : m ∈ side x L := segment_subset_side_of_mem_side ht hm_seg hw_side
  have hzm : IsAncestor r m z := meet_le_left ht r z w
  have hz_side : z ∈ side x L :=
    PacManExhaustion.mem_side_of_mem_side_of_isAncestor ht hxm hzm hm_side hne
  have hz_not_side : z ∉ side x L := by
    have hz' := hz
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hz'
    rcases hz' with hzx_eq | ⟨_, hnot⟩
    · exfalso
      have hmx : m = x := by
        rw [hmdef, hzx_eq]
        exact (meet_eq_left_iff ht r x w).mpr hwx
      exact hne hmx
    · exact hnot
  exact hz_not_side hz_side

/-- Real-tree separation: for `x ≺ y ⪯ L`, points in the opposite sides at `x` and `y` have
distance equal to the sum of the two distances to the spine and the spine distance `d(x, y)`. -/
theorem dist_eq_of_mem_oppSide (ht : RealTree.IsRealTree X) {r x y L z w : X}
    (hxy : IsStrictAncestor r x y) (hyL : IsAncestor r y L)
    (hz : z ∈ oppSide r x L) (hw : w ∈ oppSide r y L) :
    dist z w = dist z x + dist x y + dist y w := by
  have hmeet : meet r z w = x := meet_eq_of_mem_oppSide ht hxy hyL hz hw
  have hxzw : x ∈ RealTree.segment z w := by
    rw [← hmeet]
    exact meet_mem_segment_xy ht r z w
  have hzxw : dist z w = dist z x + dist x w :=
    (RealTree.mem_segment_iff.mp hxzw).symm
  have hwy : IsAncestor r y w := oppSide_subset_descendants r y L hw
  have hyxw : y ∈ RealTree.segment x w :=
    PacManCrossing.mem_segment_of_isAncestor_trans hxy.1 hwy
  have hxw : dist x w = dist x y + dist y w :=
    (RealTree.mem_segment_iff.mp hyxw).symm
  rw [hzxw, hxw]
  ring


/-- Unordered version of `dist_eq_of_mem_oppSide`: either order of the two spine positions
gives the same sum formula. -/
theorem dist_eq_of_mem_oppSide_of_ne (ht : RealTree.IsRealTree X) {r x y L z w : X}
    (hxL : IsAncestor r x L) (hyL : IsAncestor r y L)
    (hord : IsAncestor r x y ∨ IsAncestor r y x) (hne : x ≠ y)
    (hz : z ∈ oppSide r x L) (hw : w ∈ oppSide r y L) :
    dist z w = dist z x + dist x y + dist y w := by
  rcases hord with hxy | hyx
  · exact dist_eq_of_mem_oppSide ht ⟨hxy, hne⟩ hyL hz hw
  · have h := dist_eq_of_mem_oppSide ht ⟨hyx, fun h' => hne h'.symm⟩ hxL hw hz
    rw [dist_comm w z, dist_comm w y, dist_comm y x, dist_comm x z] at h
    linarith

end AdditiveCoalescentCoupling.TrajectoryMatching
