module

public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Order.Compact

/-!
# Pac-Man crossings and step invariants (Node F4.1)

This file develops the deterministic Pac-Man API on a good routed tree `T.IsGood`:

* attainment of the first crossing `firstCrossing T b L H`: its mass bound
  `ν(side B' L) ≤ H`, equality unless `B'` is a branchpoint, and the fact that a non-stopping
  position is a branchpoint;
* the crossing-fibre API with exact mass endpoints `p(x) = ν(side x L)` and
  `q(x) = d` at `x = b`, `q(x) = ν(descendants x)` otherwise;
* the accessible-spine predicate `Accessible` and the accessible-child invariant;
* monotonicity and nonnegativity of the remaining appetite `H_k`, the fact that the routing map
  `Λ` is evaluated only at branchpoints on an opposite side, and disjointness of the meals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The lower mass endpoint `p(x) = ν(side x L)` of the crossing fibre of `x`. -/
noncomputable def crossingLower (T : RoutedTree X) (L x : X) : ℝ := T.mass (side x L)

/-- The upper mass endpoint `q(x)` of the crossing fibre of `x`: `d = ν(side b L)` at
`x = b`, and `ν(descendants ρ x)` for `x ≠ b`. -/
noncomputable def crossingUpper (T : RoutedTree X) (b L x : X) : ℝ := by
  classical
  exact if x = b then T.mass (side b L) else T.mass (descendants T.root x)

@[simp] theorem crossingLower_def (T : RoutedTree X) (L x : X) :
    T.crossingLower L x = T.mass (side x L) := rfl

@[simp] theorem crossingUpper_of_eq (T : RoutedTree X) (b L : X) :
    T.crossingUpper b L b = T.mass (side b L) := by
  simp [crossingUpper]

@[simp] theorem crossingUpper_of_ne {T : RoutedTree X} {b L x : X} (h : x ≠ b) :
    T.crossingUpper b L x = T.mass (descendants T.root x) := by
  simp [crossingUpper, h]

end RoutedTree

namespace PacManCrossing

open RoutedTree

/-! ## Elementary facts about the real mass `T.mass` -/

section MassFacts

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The real mass of any set is nonnegative. -/
@[simp] theorem mass_nonneg (T : RoutedTree X) (S : Set X) : 0 ≤ T.mass S :=
  MeasureTheory.measureReal_nonneg

/-- The real mass of any set of a probability measure is at most one. -/
theorem mass_le_one (T : RoutedTree X) (S : Set X) : T.mass S ≤ 1 := by
  have h : (T.ν : Measure X) S ≤ 1 := by
    calc (T.ν : Measure X) S ≤ (T.ν : Measure X) univ := measure_mono (subset_univ S)
      _ = 1 := by simp
  simpa [RoutedTree.mass, MeasureTheory.Measure.real] using
    ENNReal.toReal_mono ENNReal.one_ne_top h

/-- The real mass of the whole space is one. -/
@[simp] theorem mass_univ (T : RoutedTree X) : T.mass univ = 1 := by
  simp [RoutedTree.mass, MeasureTheory.Measure.real]

/-- The real mass of the empty set is zero. -/
@[simp] theorem mass_empty (T : RoutedTree X) : T.mass ∅ = 0 := by
  simp [RoutedTree.mass, MeasureTheory.Measure.real]

/-- `T.mass` along any sequence of sets is bounded below. -/
theorem isBoundedUnder_ge_mass (T : RoutedTree X) (S : ℕ → Set X) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun n : ℕ => T.mass (S n)) :=
  Filter.isBoundedUnder_of ⟨0, fun n : ℕ => mass_nonneg T (S n)⟩

/-- `T.mass` along any sequence of sets is cobounded below (bounded above by `1`). -/
theorem isCoboundedUnder_ge_mass (T : RoutedTree X) (S : ℕ → Set X) :
    (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) (fun n : ℕ => T.mass (S n)) := by
  have hbdd : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun n : ℕ => T.mass (S n)) :=
    Filter.isBoundedUnder_of ⟨1, fun n : ℕ => mass_le_one T (S n)⟩
  exact hbdd.isCoboundedUnder_flip

/-- Monotonicity of the real mass. -/
theorem mass_mono (T : RoutedTree X) {A B : Set X} (hAB : A ⊆ B) : T.mass A ≤ T.mass B := by
  simpa [RoutedTree.mass, MeasureTheory.Measure.real] using
    MeasureTheory.measureReal_mono (μ := (T.ν : Measure X)) hAB

/-- Additivity of the real mass for a disjoint union of measurable sets. -/
theorem mass_union (T : RoutedTree X) {A B : Set X} (hdisj : Disjoint A B)
    (hB : MeasurableSet B) : T.mass (A ∪ B) = T.mass A + T.mass B := by
  simpa [RoutedTree.mass, MeasureTheory.Measure.real] using
    MeasureTheory.measureReal_union (μ := (T.ν : Measure X)) hdisj hB

end MassFacts

/-! ## Elementary real-tree geometry -/

section Geometry

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of a point of `⟦b, L⟧` at a given distance from `b`. -/
theorem eq_of_mem_segment_of_dist_eq (ht : RealTree.IsRealTree X) {b L x y : X}
    (hx : x ∈ RealTree.segment b L) (hy : y ∈ RealTree.segment b L)
    (hxy : dist b x = dist b y) : x = y := by
  have h4 : RealTree.FourPoint X :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  obtain ⟨γ, hγ⟩ := (ht b L).1
  rw [RealTree.segment_eq_image h4 hγ] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc, rfl⟩ := hy
  have ha' : dist b (γ a) = a := hγ.dist_left ha
  have hc' : dist b (γ c) = c := hγ.dist_left hc
  have hac : a = c := by rw [← ha', ← hc', hxy]
  subst hac
  rfl

/-- If `y` lies on `⟦x, L⟧`, then `side y L ⊆ side x L`. -/
theorem side_subset_side_of_mem_segment (ht : RealTree.IsRealTree X) {x y L : X}
    (hy : y ∈ RealTree.segment x L) : side y L ⊆ side x L := by
  intro z hz
  rw [mem_side_iff ht] at hz ⊢
  rcases hz with hzy | hz
  · rw [hzy]
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      intro hxy
      have h1 : dist x y + dist y L = dist x L := RealTree.mem_segment_iff.mp hy
      have h2 : dist y x + dist x L = dist y L := RealTree.mem_segment_iff.mp hxy
      have hsym : dist y x = dist x y := dist_comm y x
      have hpos : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
      linarith
  · by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      intro hxz
      apply hz
      have h1 : dist z x + dist x L = dist z L := RealTree.mem_segment_iff.mp hxz
      have h2 : dist x y + dist y L = dist x L := RealTree.mem_segment_iff.mp hy
      have htri : dist z L ≤ dist z y + dist y L := dist_triangle z y L
      have htri2 : dist z y ≤ dist z x + dist x y := dist_triangle z x y
      have h3 : dist z y + dist y L = dist z L := by linarith
      exact RealTree.mem_segment_iff.mpr h3

/-- If `z ∈ ⟦x, L⟧` and `y ∈ ⟦z, L⟧`, then `y ∈ ⟦x, L⟧`: segments concatenate. -/
theorem mem_segment_of_mem_segment_right {x y z L : X}
    (hz : z ∈ RealTree.segment x L) (hy : y ∈ RealTree.segment z L) :
    y ∈ RealTree.segment x L := by
  rw [RealTree.mem_segment_iff] at hz hy ⊢
  have htri1 : dist x L ≤ dist x y + dist y L := dist_triangle x y L
  have htri2 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  have hsym1 : dist z y = dist y z := dist_comm z y
  have hsym2 : dist x z = dist z x := dist_comm x z
  linarith

/-- If `y ≺ x ⪯ L`, then `x ∈ ⟦y, L⟧`. -/
theorem mem_segment_of_isAncestor_trans {r y x L : X}
    (hyx : IsAncestor r y x) (hxL : IsAncestor r x L) :
    x ∈ RealTree.segment y L := by
  have hyx' : y ∈ RealTree.segment r x := hyx
  have hxL' : x ∈ RealTree.segment r L := hxL
  rw [RealTree.mem_segment_iff] at hyx' hxL' ⊢
  have htri1 : dist r L ≤ dist r y + dist y L := dist_triangle r y L
  have htri2 : dist y L ≤ dist y x + dist x L := dist_triangle y x L
  have hsym1 : dist y x = dist x y := dist_comm y x
  have hsym2 : dist x L = dist L x := dist_comm x L
  have hsym3 : dist r x = dist x r := dist_comm r x
  have hsym4 : dist r y = dist y r := dist_comm r y
  have hsym5 : dist r L = dist L r := dist_comm r L
  linarith

/-- If `x ∈ ⟦y, L⟧` and `y ∈ ⟦x, L⟧`, then `x = y`. -/
theorem eq_of_mem_segment_swap {x y L : X}
    (hxy : x ∈ RealTree.segment y L) (hyx : y ∈ RealTree.segment x L) : x = y := by
  rw [RealTree.mem_segment_iff] at hxy hyx
  have htri : dist x L ≤ dist x y + dist y L := dist_triangle x y L
  have htri' : dist y L ≤ dist y x + dist x L := dist_triangle y x L
  have hsym : dist x y = dist y x := dist_comm x y
  have hnonneg : 0 ≤ dist x y := dist_nonneg
  have : dist x y = 0 := by linarith
  exact dist_eq_zero.mp this

/-- Strictly below a strict ancestor, the descendant cone is contained in the side above the
ancestor. -/
theorem descendants_subset_side_of_isStrictAncestor (ht : RealTree.IsRealTree X)
    {r y x L : X} (hyx : IsStrictAncestor r y x) (hxL : IsAncestor r x L) :
    descendants r x ⊆ side y L := by
  have hxy_ne : x ≠ y := hyx.2.symm
  have hx_side : x ∈ side y L := by
    rw [mem_side_iff ht]
    right
    intro hyxL
    have h1 : dist x y + dist y L = dist x L := RealTree.mem_segment_iff.mp hyxL
    have h2 : dist r y + dist y x = dist r x := RealTree.mem_segment_iff.mp hyx.1
    have h3 : dist r x + dist x L = dist r L := RealTree.mem_segment_iff.mp hxL
    have htri : dist r L ≤ dist r y + dist y L := dist_triangle r y L
    have hsym1 : dist y x = dist x y := dist_comm y x
    have hsym2 : dist y L = dist L y := dist_comm y L
    have hsym3 : dist x L = dist L x := dist_comm x L
    have hsym4 : dist r x = dist x r := dist_comm r x
    have hsym5 : dist r y = dist y r := dist_comm r y
    have hsym6 : dist r L = dist L r := dist_comm r L
    have hpos : 0 < dist x y := dist_pos.mpr hxy_ne
    linarith
  have hy_not_desc : y ∉ descendants r x := by
    intro h
    have h1 : x ∈ RealTree.segment r y := h
    have h2 : y ∈ RealTree.segment r x := hyx.1
    exact hyx.2 (isAncestor_antisymm ht h2 h1)
  have hpre : IsPreconnected (descendants r x) := isPreconnected_descendants ht r x
  have hsubF : descendants r x ⊆ ({y}ᶜ : Set X) := by
    intro z hz
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact hy_not_desc hz
  have hcomp : descendants r x ⊆ connectedComponentIn ({y}ᶜ) x :=
    hpre.subset_connectedComponentIn (isAncestor_refl r x) hsubF
  have hx_mem : x ∈ connectedComponentIn ({y}ᶜ) L := by
    have h := hx_side
    rw [side, mem_insert_iff] at h
    rcases h with h | h
    · exact (hxy_ne h).elim
    · exact h
  have heq : connectedComponentIn ({y}ᶜ) L = connectedComponentIn ({y}ᶜ) x :=
    connectedComponentIn_eq hx_mem
  rw [← heq] at hcomp
  exact hcomp.trans (subset_insert y _)

/-- There is a point strictly between two distinct points of a real tree. -/
theorem exists_midpoint_between (ht : RealTree.IsRealTree X) {x y : X} (hxy : x ≠ y) :
    ∃ z, z ∈ RealTree.segment x y ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨γ, hγ⟩ := (ht x y).1
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  have hmem : dist x y / 2 ∈ Icc (0 : ℝ) (dist x y) := by
    constructor <;> linarith
  refine ⟨γ (dist x y / 2), ?_, ?_, ?_⟩
  · rw [RealTree.segment_eq_image
      (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ]
    exact ⟨dist x y / 2, hmem, rfl⟩
  · intro h
    have hdist : dist x (γ (dist x y / 2)) = dist x y / 2 := hγ.dist_left hmem
    rw [h] at hdist
    simp at hdist
    linarith
  · intro h
    have hdist : dist (γ (dist x y / 2)) y = dist x y / 2 := by
      rw [hγ.dist_right hmem]
      ring
    rw [h] at hdist
    simp at hdist
    linarith


/-- A segment between two descendants of `x` is contained in the descendants of `x`. -/
theorem segment_subset_descendants_of_mem (ht : RealTree.IsRealTree X) {r x a b : X}
    (ha : a ∈ descendants r x) (hb : b ∈ descendants r x) :
    RealTree.segment a b ⊆ descendants r x := by
  intro z hz
  have ha' : x ∈ RealTree.segment r a := ha
  have hb' : x ∈ RealTree.segment r b := hb
  have hz' := segment_subset_union ht a b x hz
  change x ∈ RealTree.segment r z
  rcases hz' with h | h
  · rw [RealTree.mem_segment_iff] at ha' h ⊢
    have htri1 : dist r a ≤ dist r z + dist z a := dist_triangle r z a
    have htri2 : dist r z ≤ dist r x + dist x z := dist_triangle r x z
    have hxa : dist x a = dist a x := dist_comm x a
    have hzx : dist z x = dist x z := dist_comm z x
    have hza : dist z a = dist a z := dist_comm z a
    linarith
  · rw [RealTree.segment_comm x b] at h
    rw [RealTree.mem_segment_iff] at hb' h ⊢
    have htri1 : dist r b ≤ dist r z + dist z b := dist_triangle r z b
    have htri2 : dist r z ≤ dist r x + dist x z := dist_triangle r x z
    have hxb : dist x b = dist b x := dist_comm x b
    have hzx : dist z x = dist x z := dist_comm z x
    have hzb : dist z b = dist b z := dist_comm z b
    linarith

/-- If `u` is closer to `x` than `v` on the segment `⟦x, L⟧`, then `u ∈ ⟦x, v⟧`. -/
theorem mem_segment_of_mem_segment_of_dist_le (ht : RealTree.IsRealTree X) {x L u v : X}
    (hu : u ∈ RealTree.segment x L) (hv : v ∈ RealTree.segment x L)
    (hle : dist x u ≤ dist x v) : u ∈ RealTree.segment x v := by
  have h4 : RealTree.FourPoint X :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  obtain ⟨γ, hγ⟩ := (ht x L).1
  rw [RealTree.segment_eq_image h4 hγ] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨c, hc, rfl⟩ := hv
  have ha' : dist x (γ a) = a := hγ.dist_left ha
  have hc' : dist x (γ c) = c := hγ.dist_left hc
  have hac : a ≤ c := by rwa [ha', hc'] at hle
  rw [RealTree.mem_segment_iff, ha', hc']
  have hdist : dist (γ a) (γ c) = c - a := by
    rw [hγ.2.2 a ha c hc, abs_of_nonpos (by linarith), neg_sub]
  linarith

/-- If `x ∈ ⟦r, m⟧` and `y ∈ ⟦x, m⟧`, then `x ∈ ⟦r, y⟧`. -/
theorem mem_segment_of_mem_segment_left_of_mid {r x y m : X}
    (hxm : x ∈ RealTree.segment r m) (hy : y ∈ RealTree.segment x m) :
    x ∈ RealTree.segment r y := by
  rw [RealTree.mem_segment_iff] at hxm hy ⊢
  have htri1 : dist r y ≤ dist r x + dist x y := dist_triangle r x y
  have htri2 : dist r m ≤ dist r y + dist y m := dist_triangle r y m
  have hsym1 : dist x y = dist y x := dist_comm x y
  have hsym2 : dist y m = dist m y := dist_comm y m
  have hsym3 : dist r x = dist x r := dist_comm r x
  have hsym4 : dist r y = dist y r := dist_comm r y
  have hsym5 : dist r m = dist m r := dist_comm r m
  linarith

/-- If `z ∈ side x L \ {x}` and `x ⪯ L`, then there is `y` with `x ≺ y ⪯ L` and `z ∈ side y L`. -/
theorem exists_side_mem_of_mem_side_diff (ht : RealTree.IsRealTree X) {r x L z : X}
    (hxL : IsAncestor r x L) (hz : z ∈ side x L) (hzx : z ≠ x) :
    ∃ y, IsStrictAncestor r x y ∧ IsAncestor r y L ∧ z ∈ side y L := by
  have hxz : IsAncestor r x z := side_subset_descendants ht hxL hz
  have hx_not_seg : x ∉ RealTree.segment z L := by
    rw [mem_side_iff ht] at hz
    rcases hz with h | h
    · exact (hzx h).elim
    · exact h
  set m := meet r z L
  have hxm : IsAncestor r x m := (isAncestor_meet_iff ht r x z L).mpr ⟨hxz, hxL⟩
  have hmL : IsAncestor r m L := meet_le_right ht r z L
  have hxm_ne : x ≠ m := by
    intro h
    apply hx_not_seg
    rw [h]
    exact meet_mem_segment_xy ht r z L
  obtain ⟨y, hy_seg, hyx, hym⟩ := exists_midpoint_between ht hxm_ne
  have hm_xL : m ∈ RealTree.segment x L :=
    mem_segment_of_isAncestor_trans hxm hmL
  have hy_xL : y ∈ RealTree.segment x L :=
    segment_prefix ht hm_xL hy_seg
  have hy_rL : y ∈ RealTree.segment r L :=
    mem_segment_of_mem_segment_right hxL hy_xL
  have hx_ry : x ∈ RealTree.segment r y :=
    mem_segment_of_mem_segment_left_of_mid hxm hy_seg
  have hxy : IsStrictAncestor r x y := ⟨hx_ry, hyx.symm⟩
  have hyL : IsAncestor r y L := hy_rL
  have hy_rm : y ∈ RealTree.segment r m :=
    mem_segment_of_mem_segment_right hxm hy_seg
  have hym_strict : IsStrictAncestor r y m := ⟨hy_rm, hym⟩
  have hy_not_desc : y ∉ descendants r m := by
    intro h
    exact hym (isAncestor_antisymm ht hy_rm h)
  have hseg_sub : RealTree.segment z L ⊆ descendants r m :=
    segment_subset_descendants_of_mem ht (meet_le_left ht r z L) (meet_le_right ht r z L)
  have hy_not_zL : y ∉ RealTree.segment z L := fun h => hy_not_desc (hseg_sub h)
  refine ⟨y, hxy, hyL, ?_⟩
  rw [mem_side_iff ht]
  exact Or.inr hy_not_zL

/-- If `b ⪯ x ⪯ L`, `x ≠ b`, and `z ∉ descendants x`, then there is `y` with `b ⪯ y ≺ x` and
`z ∉ side y L`. -/
theorem exists_not_mem_side_of_not_mem_descendants (ht : RealTree.IsRealTree X)
    {r b L x z : X} (hbL : IsAncestor r b L) (hx : x ∈ RealTree.segment b L)
    (hxb : x ≠ b) (hz : z ∉ descendants r x) :
    ∃ y, IsAncestor r b y ∧ IsStrictAncestor r y x ∧ z ∉ side y L := by
  have hx_rL : x ∈ RealTree.segment r L :=
    mem_segment_of_mem_segment_right hbL hx
  have hxL : IsAncestor r x L := hx_rL
  have hb_x : IsAncestor r b x := mem_segment_of_mem_segment_left_of_mid hbL hx
  have hxz : ¬ IsAncestor r x z := hz
  set w := meet r z L
  have hwz : IsAncestor r w z := meet_le_left ht r z L
  have hwL : IsAncestor r w L := meet_le_right ht r z L
  have hw_seg_zL : w ∈ RealTree.segment z L := meet_mem_segment_xy ht r z L
  have hwx : IsAncestor r w x := by
    rcases isAncestor_total_of_ancestor ht hxL hwL with hxw | hwx
    · exact (hxz (isAncestor_trans ht hxw hwz)).elim
    · exact hwx
  have hwx_ne : w ≠ x := by
    intro h
    apply hxz
    rw [← h]
    exact hwz
  have hw_strict_x : IsStrictAncestor r w x := ⟨hwx, hwx_ne⟩
  rcases isAncestor_total_of_ancestor ht hb_x hwx with hbw | hwb
  · obtain ⟨y, hy_seg, hyw, hyx⟩ := exists_midpoint_between ht hwx_ne
    have hy_wx : y ∈ RealTree.segment w x := hy_seg
    have hwx' : w ∈ RealTree.segment r x := hwx
    have hy_rx : y ∈ RealTree.segment r x :=
      mem_segment_of_mem_segment_right hwx' hy_wx
    have hwy : IsAncestor r w y :=
      mem_segment_of_mem_segment_left_of_mid hwx' hy_wx
    have hby : IsAncestor r b y := isAncestor_trans ht hbw hwy
    have hy_strict_x : IsStrictAncestor r y x := ⟨hy_rx, hyx⟩
    have hyL : IsAncestor r y L := isAncestor_trans ht hy_rx hxL
    have hy_wL : y ∈ RealTree.segment w L := mem_segment_of_isAncestor_trans hwy hyL
    have hy_zL : y ∈ RealTree.segment z L :=
      mem_segment_of_mem_segment_right hw_seg_zL hy_wL
    have hzy : z ≠ y := by
      intro hzy_eq
      have hw_eq : w = y := by
        rw [show w = meet r z L from rfl, hzy_eq]
        exact (meet_eq_left_iff ht r y L).mpr hyL
      exact hyw hw_eq.symm
    refine ⟨y, hby, hy_strict_x, ?_⟩
    rw [mem_side_iff ht]
    rintro (h | h)
    · exact hzy h
    · exact h hy_zL
  · by_cases hzb : z = b
    · have hxb' : b ≠ x := hxb.symm
      obtain ⟨y, hy_seg, hyb, hyx⟩ := exists_midpoint_between ht hxb'
      have hy_bx : y ∈ RealTree.segment b x := hy_seg
      have hb_x' : b ∈ RealTree.segment r x := hb_x
      have hy_rx : y ∈ RealTree.segment r x :=
        mem_segment_of_mem_segment_right hb_x' hy_bx
      have hby : IsAncestor r b y :=
        mem_segment_of_mem_segment_left_of_mid hb_x' hy_bx
      have hy_strict_x : IsStrictAncestor r y x := ⟨hy_rx, hyx⟩
      have hyL : IsAncestor r y L := isAncestor_trans ht hy_rx hxL
      have hy_bL : y ∈ RealTree.segment b L :=
        mem_segment_of_isAncestor_trans hby hyL
      have hy_zL : y ∈ RealTree.segment z L := by
        rw [hzb]
        exact hy_bL
      refine ⟨y, hby, hy_strict_x, ?_⟩
      rw [mem_side_iff ht]
      rintro (h | h)
      · exact hyb (h.symm.trans hzb)
      · exact h hy_zL
    · refine ⟨b, isAncestor_refl r b, ⟨hb_x, hxb.symm⟩, ?_⟩
      rw [mem_side_iff ht]
      rintro (h | h)
      · exact hzb h
      · exact h (by
          have hb_wL : b ∈ RealTree.segment w L :=
            mem_segment_of_isAncestor_trans hwb hbL
          exact segment_suffix ht hw_seg_zL hb_wL)


private theorem isPreconnected_ball_pac (ht : RealTree.IsRealTree X) (c : X) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r) := by
  have _ := hr
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  obtain ⟨γ, hγ⟩ := (ht a b).1
  refine ⟨γ '' Icc 0 (dist a b), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, htmem, rfl⟩
    have hseg : γ t ∈ RealTree.segment a b := by
      rw [RealTree.segment_eq_image
        (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ]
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

private theorem locallyConnectedSpace_of_isRealTree_pac (ht : RealTree.IsRealTree X) :
    LocallyConnectedSpace X := by
  apply locallyConnectedSpace_of_connected_bases (fun x (r : ℝ) => Metric.ball x r)
    (fun _ r => 0 < r)
  · intro x
    exact Metric.nhds_basis_ball
  · intro x r hr
    exact isPreconnected_ball_pac ht x hr

private theorem isOpen_connectedComponentIn_compl_pac (ht : RealTree.IsRealTree X) (b x : X) :
    IsOpen (connectedComponentIn ({b}ᶜ) x) := by
  have := locallyConnectedSpace_of_isRealTree_pac ht
  exact isOpen_compl_singleton.connectedComponentIn

end Geometry

/-! ## Good-tree consequences and strict mass inequalities -/

section GoodTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Atomlessness in real-mass form. -/
theorem mass_singleton {T : RoutedTree X} (hT : T.IsGood) (x : X) : T.mass {x} = 0 := by
  simp [RoutedTree.mass, hT.no_atoms x]

omit [BorelSpace X] in
/-- The real mass is the `toReal` of the measure. -/
@[simp] theorem mass_eq_toReal {T : RoutedTree X} (S : Set X) :
    T.mass S = ((T.ν : Measure X) S).toReal := rfl

/-- The real mass of `side x x = {x}`. -/
theorem mass_side_self {T : RoutedTree X} (hT : T.IsGood) (x : X) : T.mass (side x x) = 0 := by
  rw [side_self]
  exact mass_singleton hT x

/-- Removing a single point does not change the real mass. -/
theorem mass_sdiff_singleton {T : RoutedTree X} (hT : T.IsGood) (S : Set X) (x : X) :
    T.mass (S \ {x}) = T.mass S := by
  have h1 : T.mass (S \ {x}) ≤ T.mass S := mass_mono T sdiff_subset
  have h2 : S ⊆ (S \ {x}) ∪ {x} := by
    intro z hz
    by_cases hzx : z = x
    · exact Or.inr (by simpa using hzx)
    · exact Or.inl ⟨hz, by simpa [mem_singleton_iff] using hzx⟩
  have hmeas : MeasurableSet ({x} : Set X) := measurableSet_singleton x
  have hdisj : Disjoint (S \ {x}) {x} := by
    rw [Set.disjoint_singleton_right]
    intro h
    exact h.2 rfl
  have h3 : T.mass S ≤ T.mass (S \ {x}) := by
    calc T.mass S ≤ T.mass ((S \ {x}) ∪ {x}) := mass_mono T h2
      _ = T.mass (S \ {x}) + T.mass {x} := mass_union T hdisj hmeas
      _ = T.mass (S \ {x}) := by rw [mass_singleton hT x, add_zero]
  exact le_antisymm h1 h3

/-- Two measurable sets whose intersection is contained in a single atomless point have additive
real mass. -/
theorem mass_union_of_inter_subset_singleton {T : RoutedTree X} (hT : T.IsGood) {A B : Set X}
    (hB : MeasurableSet B) {x : X} (hinter : A ∩ B ⊆ {x}) :
    T.mass (A ∪ B) = T.mass A + T.mass B := by
  have hsum := MeasureTheory.measureReal_union_add_inter (μ := (T.ν : Measure X)) (s := A) (t := B) hB
  have hzero : T.mass (A ∩ B) = 0 := by
    apply le_antisymm ?_ (mass_nonneg T (A ∩ B))
    calc T.mass (A ∩ B) ≤ T.mass {x} := mass_mono T hinter
      _ = 0 := mass_singleton hT x
  have hsum' : T.mass (A ∪ B) + T.mass (A ∩ B) = T.mass A + T.mass B := by
    simpa [RoutedTree.mass, MeasureTheory.Measure.real] using hsum
  linarith

/-- Every side is Borel measurable. -/
theorem measurableSet_side (ht : RealTree.IsRealTree X) (x y : X) : MeasurableSet (side x y) := by
  have hopen : IsOpen (side x y \ {x}) := by
    have h := isOpen_connectedComponentIn_compl_pac ht x y
    have heq : side x y \ {x} = connectedComponentIn ({x}ᶜ) y := by
      ext z
      rw [side, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hz | hz, hzx⟩
        · exact (hzx hz).elim
        · exact hz
      · intro hz
        refine ⟨Or.inr hz, ?_⟩
        have hzF := connectedComponentIn_subset ({x}ᶜ) y hz
        simpa using hzF
    rw [heq]
    exact h
  have hdecomp : side x y = (side x y \ {x}) ∪ {x} := by
    ext z
    rw [side, Set.mem_union, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | hz)
      · exact Or.inr rfl
      · by_cases hzx : z = x
        · exact Or.inr hzx
        · exact Or.inl ⟨Or.inr hz, hzx⟩
    · rintro (⟨hz | hz, hzx⟩ | rfl)
      · exact (hzx hz).elim
      · exact Or.inr hz
      · exact Or.inl rfl
  rw [hdecomp]
  exact hopen.measurableSet.union (measurableSet_singleton x)

/-- The root is a leaf. -/
theorem isLeaf_root {T : RoutedTree X} (hT : T.IsGood) : RealTree.IsLeaf T.root := by
  have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
  exact (isLeaf_iff_degree_eq_one hT.tree (x := T.root)).mpr hT.root_degree

/-- The root is a strict ancestor of the initial target. -/
theorem root_strictAncestor_initialTarget {T : RoutedTree X} (hT : T.IsGood) :
    IsStrictAncestor T.root T.root T.initialTarget := by
  refine ⟨RealTree.left_mem_segment T.root T.initialTarget, ?_⟩
  exact hT.initialTarget_leaf.2.symm

/-- The `L`-side of the root is the whole space. -/
theorem side_root_eq_univ {T : RoutedTree X} (hT : T.IsGood) (L : X) (hL : T.root ≠ L) :
    side T.root L = univ := by
  ext z
  constructor
  · intro _; exact mem_univ z
  · intro _
    by_cases hz : z = T.root
    · simp [side, hz]
    · rw [mem_side_iff hT.tree]
      right
      intro hmem
      rcases isLeaf_root hT z L hmem with h | h
      · exact hz h.symm
      · exact hL h

/-- The initial side of Pac-Man has mass one. -/
theorem mass_side_root_initialTarget {T : RoutedTree X} (hT : T.IsGood) :
    T.mass (side T.root T.initialTarget) = 1 := by
  rw [side_root_eq_univ hT T.initialTarget hT.initialTarget_leaf.2.symm, mass_univ]

/-- A strict side above a strict ancestor has positive mass. -/
theorem mass_side_pos_of_isStrictAncestor {T : RoutedTree X} (hT : T.IsGood) {x L : X}
    (hxL : IsStrictAncestor T.root x L) : 0 < T.mass (side x L) := by
  have hopen : IsOpen (side x L \ {x}) := strict_side_open hT.tree hxL
  have hL_mem : L ∈ side x L \ {x} := by
    refine ⟨?_, hxL.2.symm⟩
    rw [mem_side_iff hT.tree]
    right
    intro hxL'
    have h := RealTree.mem_segment_iff.mp hxL'
    have h0 : dist L x = 0 := by
      have h1 : 0 ≤ dist L x := dist_nonneg
      have h2 : 0 ≤ dist x L := dist_nonneg
      have hsym : dist x L = dist L x := dist_comm x L
      simp only [dist_self] at h
      linarith
    exact hxL.2 (dist_eq_zero.mp h0).symm
  have hne : (side x L \ {x}).Nonempty := ⟨L, hL_mem⟩
  have hpos_enn : 0 < (T.ν : Measure X) (side x L \ {x}) := hT.full_support _ hopen hne
  have hfin : (T.ν : Measure X) (side x L \ {x}) ≠ ⊤ := measure_ne_top _ _
  have hpos_real : 0 < T.mass (side x L \ {x}) := by
    simpa [RoutedTree.mass, MeasureTheory.Measure.real] using
      ENNReal.toReal_pos hpos_enn.ne' hfin
  have hmeas : MeasurableSet ({x} : Set X) := measurableSet_singleton x
  have hdecomp : side x L = (side x L \ {x}) ∪ {x} := by
    ext z
    constructor
    · intro hz
      by_cases hzx : z = x
      · exact Or.inr (mem_singleton_iff.mpr hzx)
      · exact Or.inl ⟨hz, by simpa [mem_singleton_iff] using hzx⟩
    · rintro (hz | hz)
      · exact hz.1
      · rw [mem_singleton_iff.mp hz]
        simp [side]
  have hdisj : Disjoint (side x L \ {x}) {x} := by
    rw [Set.disjoint_singleton_right]
    intro h
    exact h.2 rfl
  have hsum : T.mass (side x L) = T.mass (side x L \ {x}) + T.mass {x} := by
    conv_lhs => rw [hdecomp]
    rw [mass_union T hdisj hmeas]
  rw [hsum, mass_singleton hT x, add_zero]
  exact hpos_real

/-- The strict mass inequality `ν(descendants x) < ν(side y L)` for `y ≺ x ⪯ L`, by full
support on the open portion between `y` and `x`. -/
theorem mass_descendants_lt_mass_side {T : RoutedTree X} (hT : T.IsGood) {y x L : X}
    (hyx : IsStrictAncestor T.root y x) (hxL : IsAncestor T.root x L) :
    T.mass (descendants T.root x) < T.mass (side y L) := by
  have hsub : descendants T.root x ⊆ side y L :=
    descendants_subset_side_of_isStrictAncestor hT.tree hyx hxL
  obtain ⟨z, hz_seg, hzy, hzx⟩ := exists_midpoint_between hT.tree hyx.2
  have hxL_y : x ∈ RealTree.segment y L := mem_segment_of_isAncestor_trans hyx.1 hxL
  have hz_yL : z ∈ RealTree.segment y L := segment_prefix hT.tree hxL_y hz_seg
  have hz_side : z ∈ side y L := by
    rw [mem_side_iff hT.tree]
    right
    intro hyzL
    exact hzy (eq_of_mem_segment_swap hyzL hz_yL).symm
  have hy_not_desc : y ∉ descendants T.root x := by
    intro h
    have h1 : x ∈ RealTree.segment T.root y := h
    have h2 : y ∈ RealTree.segment T.root x := hyx.1
    exact hyx.2 (isAncestor_antisymm hT.tree h2 h1)
  have hz_not_desc : z ∉ descendants T.root x := by
    intro h
    have hxz : x ∈ RealTree.segment T.root z := h
    rw [RealTree.mem_segment_iff] at hxz
    have hzseg : dist y z + dist z x = dist y x := RealTree.mem_segment_iff.mp hz_seg
    have hyx' : dist T.root y + dist y x = dist T.root x := RealTree.mem_segment_iff.mp hyx.1
    have htri : dist T.root z ≤ dist T.root y + dist y z := dist_triangle T.root y z
    have hpos : 0 < dist z x := dist_pos.mpr hzx
    have hsym1 : dist z x = dist x z := dist_comm z x
    have hsym2 : dist y x = dist x y := dist_comm y x
    have hsym3 : dist y z = dist z y := dist_comm y z
    linarith
  have hyL : IsStrictAncestor T.root y L := by
    refine ⟨isAncestor_trans hT.tree hyx.1 hxL, ?_⟩
    intro hyL_eq
    have hx_y : x ∈ RealTree.segment T.root L := hxL
    rw [← hyL_eq] at hx_y
    have h1 : y ∈ RealTree.segment T.root x := hyx.1
    exact hyx.2 (isAncestor_antisymm hT.tree h1 hx_y)
  have hopen_sub : IsOpen ((side y L \ {y}) ∩ (descendants T.root x)ᶜ) :=
    (strict_side_open hT.tree hyL).inter (isClosed_descendants hT.tree T.root x).isOpen_compl
  have hz_mem_open : z ∈ (side y L \ {y}) ∩ (descendants T.root x)ᶜ :=
    ⟨⟨hz_side, hzy⟩, by simpa using hz_not_desc⟩
  have hpos_enn : 0 < (T.ν : Measure X) (side y L \ descendants T.root x) := by
    have hle : (side y L \ {y}) ∩ (descendants T.root x)ᶜ ⊆
        side y L \ descendants T.root x := by
      intro w hw
      exact ⟨hw.1.1, by simpa using hw.2⟩
    exact lt_of_lt_of_le (hT.full_support _ hopen_sub ⟨z, hz_mem_open⟩) (measure_mono hle)
  have hfin : (T.ν : Measure X) (side y L \ descendants T.root x) ≠ ⊤ := measure_ne_top _ _
  have hpos_real : 0 < T.mass (side y L \ descendants T.root x) := by
    simpa [RoutedTree.mass, MeasureTheory.Measure.real] using
      ENNReal.toReal_pos hpos_enn.ne' hfin
  have hmeas : MeasurableSet (side y L \ descendants T.root x) :=
    ((side_closed hT.tree hyL).measurableSet).diff
      (isClosed_descendants hT.tree T.root x).measurableSet
  have hdecomp : side y L = descendants T.root x ∪ (side y L \ descendants T.root x) := by
    ext w
    constructor
    · intro hw
      by_cases hw' : w ∈ descendants T.root x
      · exact Or.inl hw'
      · exact Or.inr ⟨hw, hw'⟩
    · rintro (hw | ⟨hw, _⟩)
      · exact hsub hw
      · exact hw
  have hdisj : Disjoint (descendants T.root x) (side y L \ descendants T.root x) :=
    disjoint_sdiff_self_right
  calc T.mass (descendants T.root x)
      < T.mass (descendants T.root x) + T.mass (side y L \ descendants T.root x) := by linarith
    _ = T.mass (descendants T.root x ∪ (side y L \ descendants T.root x)) := by
        rw [mass_union T hdisj hmeas]
    _ = T.mass (side y L) := by rw [← hdecomp]

/-- Along any sequence in `⟦x, L⟧` tending to `x`, the mass of the `L`-side tends to `ν(side x L)`.
-/
theorem tendsto_mass_side_of_tendsto_of_mem_segment_right {T : RoutedTree X} (hT : T.IsGood)
    {x L : X} (hxL : IsAncestor T.root x L)
    {y : ℕ → X} (hy : ∀ n, y n ∈ RealTree.segment x L)
    (hylim : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => T.mass (side (y n) L)) atTop (𝓝 (T.mass (side x L))) := by
  let S : ℕ → Set X := fun n => side (y n) L
  have hsub : ∀ n, S n ⊆ side x L := fun n => side_subset_side_of_mem_segment hT.tree (hy n)
  have hevent : ∀ z ∈ side x L, z ≠ x → ∃ N, ∀ n ≥ N, z ∈ S n := by
    intro z hz hzx
    obtain ⟨y0, hxy0, hy0L, hz0⟩ := exists_side_mem_of_mem_side_diff hT.tree hxL hz hzx
    have hy0_xL : y0 ∈ RealTree.segment x L := mem_segment_of_isAncestor_trans hxy0.1 hy0L
    have hpos : 0 < dist x y0 := dist_pos.mpr hxy0.2
    have hdist_tendsto : Tendsto (fun n => dist x (y n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => dist (y n) x) atTop (𝓝 (dist x x)) :=
        hylim.dist tendsto_const_nhds
      have h2 : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) := by
        simpa using h1
      exact h2.congr (fun n => dist_comm (y n) x)
    have hev : ∀ᶠ n in atTop, dist x (y n) < dist x y0 :=
      (tendsto_order.mp hdist_tendsto).2 (dist x y0) hpos
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, ?_⟩
    intro n hn
    have hlt : dist x (y n) < dist x y0 := hN n hn
    have hyn_xy0 : y n ∈ RealTree.segment x y0 :=
      mem_segment_of_mem_segment_of_dist_le hT.tree (hy n) hy0_xL (le_of_lt hlt)
    have hyn_xL : y n ∈ RealTree.segment x L := segment_prefix hT.tree hy0_xL hyn_xy0
    have hy0_not_xyn : y0 ∉ RealTree.segment x (y n) := by
      intro hmem
      have hle := RealTree.mem_segment_iff.mp hmem
      linarith [dist_nonneg (x := y0) (y := y n)]
    have hy0_xnL : y0 ∈ RealTree.segment (y n) L := by
      have hsplit := segment_split hT.tree hyn_xL
      have hy0_in : y0 ∈ RealTree.segment x (y n) ∪ RealTree.segment (y n) L := by
        rw [← hsplit]
        exact hy0_xL
      rcases hy0_in with h | h
      · exact (hy0_not_xyn h).elim
      · exact h
    have hsub_side : side y0 L ⊆ side (y n) L := side_subset_side_of_mem_segment hT.tree hy0_xnL
    exact hsub_side hz0
  have hS_mass : T.mass (side x L) = T.mass (side x L \ {x}) :=
    (mass_sdiff_singleton hT (side x L) x).symm
  have hlim_eventually : ∀ a < T.mass (side x L), ∀ᶠ n in atTop, a < T.mass (S n) := by
    intro a ha
    let B : ℕ → Set X := fun N => ⋂ n : ℕ, S (N + n)
    have hB_mono : Monotone B := by
      intro N₁ N₂ hN z hz
      simp only [B, mem_iInter] at hz ⊢
      intro n
      have h := hz (N₂ - N₁ + n)
      have heq : N₁ + (N₂ - N₁ + n) = N₂ + n := by omega
      rwa [heq] at h
    have hB_union : side x L \ {x} ⊆ ⋃ N, B N := by
      intro z hz
      obtain ⟨hzS, hzx⟩ := hz
      obtain ⟨N, hN⟩ := hevent z hzS hzx
      refine mem_iUnion.mpr ⟨N, ?_⟩
      simp only [B, mem_iInter]
      intro n
      exact hN (N + n) (Nat.le_add_right N n)
    have hmeasure_lim : Tendsto (fun N => (T.ν : Measure X) (B N)) atTop
        (𝓝 ((T.ν : Measure X) (⋃ N, B N))) :=
      tendsto_measure_iUnion_atTop (μ := (T.ν : Measure X)) hB_mono
    have hreal_lim : Tendsto (fun N => T.mass (B N)) atTop
        (𝓝 (T.mass (⋃ N, B N))) := by
      have hcomp := (ENNReal.tendsto_toReal (measure_ne_top (T.ν : Measure X) _)).comp
        hmeasure_lim
      simpa [RoutedTree.mass, MeasureTheory.Measure.real, Function.comp_def] using hcomp
    have hle : T.mass (side x L) ≤ T.mass (⋃ N, B N) := by
      rw [hS_mass]
      exact mass_mono T hB_union
    have hlt : a < T.mass (⋃ N, B N) := lt_of_lt_of_le ha hle
    have hevB : ∀ᶠ N in atTop, a < T.mass (B N) :=
      (tendsto_order.mp hreal_lim).1 a hlt
    rw [eventually_atTop] at hevB ⊢
    obtain ⟨N, hN⟩ := hevB
    refine ⟨N, ?_⟩
    intro n hn
    have hBN_sub : B N ⊆ S n := by
      intro z hz
      simp only [B, mem_iInter] at hz
      have h := hz (n - N)
      have heq : N + (n - N) = n := by omega
      rwa [heq] at h
    exact lt_of_lt_of_le (hN N le_rfl) (mass_mono T hBN_sub)
  rw [tendsto_order]
  refine ⟨hlim_eventually, ?_⟩
  intro a ha
  exact Filter.Eventually.of_forall (fun n => lt_of_le_of_lt (mass_mono T (hsub n)) ha)

/-- Along the geodesic from `b` towards `x`, the mass of the `L`-side tends to `ν(descendants x)`.
-/
theorem tendsto_mass_side_approach_left {T : RoutedTree X} (hT : T.IsGood)
    {b L x : X} (hbL : IsAncestor T.root b L) (hx : x ∈ RealTree.segment b L) (hxb : x ≠ b) :
    ∃ y : ℕ → X, (∀ n, y n ∈ RealTree.segment b x) ∧ (∀ n, y n ≠ x) ∧
      Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => T.mass (side (y n) L)) atTop (𝓝 (T.mass (descendants T.root x))) := by
  have hbx : b ≠ x := hxb.symm
  have hd : 0 < dist b x := dist_pos.mpr hbx
  obtain ⟨γ, hγ⟩ := (hT.tree b x).1
  have h4 : RealTree.FourPoint X :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree hT.tree
  let y : ℕ → X := fun n => γ (dist b x - dist b x / ((n + 2 : ℕ) : ℝ))
  have ht_mem : ∀ n : ℕ, dist b x - dist b x / ((n + 2 : ℕ) : ℝ) ∈ Icc (0 : ℝ) (dist b x) := by
    intro n
    have hpos : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    have hm : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have hdiv_pos : 0 < dist b x / ((n + 2 : ℕ) : ℝ) := div_pos hd hpos
    have hdiv_le : dist b x / ((n + 2 : ℕ) : ℝ) ≤ dist b x := by
      rw [div_le_iff₀ hpos]
      nlinarith [hd]
    constructor <;> linarith
  have hy_seg : ∀ n, y n ∈ RealTree.segment b x := by
    intro n
    rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨_, ht_mem n, rfl⟩
  have hy_dist : ∀ n, dist b (y n) = dist b x - dist b x / ((n + 2 : ℕ) : ℝ) :=
    fun n => hγ.dist_left (ht_mem n)
  have hy_ne : ∀ n, y n ≠ x := by
    intro n h
    have h1 := hy_dist n
    rw [h] at h1
    have hpos : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    have hdiv_pos : 0 < dist b x / ((n + 2 : ℕ) : ℝ) := div_pos hd hpos
    linarith
  have hdist_tendsto : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ => dist b x / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (dist b x)).comp (tendsto_add_atTop_nat 2)
    refine hdiv.congr' ?_
    filter_upwards with n
    rw [hγ.dist_right (ht_mem n)]
    ring
  have hy_tendsto : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hdist_tendsto
  have hx_rL : x ∈ RealTree.segment T.root L := mem_segment_of_mem_segment_right hbL hx
  have hxL : IsAncestor T.root x L := hx_rL
  have hb_x : IsAncestor T.root b x := mem_segment_of_mem_segment_left_of_mid hbL hx
  have hy_strict : ∀ n, IsStrictAncestor T.root (y n) x := by
    intro n
    have hy_rx : y n ∈ RealTree.segment T.root x :=
      mem_segment_of_mem_segment_right hb_x (hy_seg n)
    exact ⟨hy_rx, hy_ne n⟩
  have hyL_strict : ∀ n, IsStrictAncestor T.root (y n) L := by
    intro n
    refine ⟨isAncestor_trans hT.tree (hy_strict n).1 hxL, ?_⟩
    intro hynL
    have h1 : dist b (y n) + dist (y n) x = dist b x := RealTree.mem_segment_iff.mp (hy_seg n)
    have h2 : dist b x + dist x L = dist b L := RealTree.mem_segment_iff.mp hx
    rw [hynL] at h1
    have hsym : dist L x = dist x L := dist_comm L x
    have hnonneg : 0 ≤ dist x L := dist_nonneg
    have hxL0 : dist x L = 0 := by linarith
    exact hy_ne n (hynL.trans (dist_eq_zero.mp hxL0).symm)
  have hdesc_sub : descendants T.root x ⊆ ⋂ n, side (y n) L := by
    intro z hz
    simp only [mem_iInter]
    intro n
    exact descendants_subset_side_of_isStrictAncestor hT.tree (hy_strict n) hxL hz
  have hinter_sub : (⋂ n, side (y n) L) ⊆ descendants T.root x := by
    intro z hz
    by_contra hzdesc
    simp only [mem_iInter] at hz
    obtain ⟨y0, hy0b, hy0x, hz0⟩ :=
      exists_not_mem_side_of_not_mem_descendants hT.tree hbL hx hxb hzdesc
    have hy0_bx : y0 ∈ RealTree.segment b x :=
      mem_segment_of_isAncestor_trans hy0b hy0x.1
    have hy0_ne_x : y0 ≠ x := hy0x.2
    have hy0_dist_lt : dist b y0 < dist b x := by
      have h1 : dist b y0 + dist y0 x = dist b x := RealTree.mem_segment_iff.mp hy0_bx
      have hpos : 0 < dist y0 x := dist_pos.mpr hy0_ne_x
      linarith
    have hdist_tendsto : Tendsto (fun n => dist b (y n)) atTop (𝓝 (dist b x)) := by
      have hdiv : Tendsto (fun n : ℕ => dist b x / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (dist b x)).comp (tendsto_add_atTop_nat 2)
      have hsub : Tendsto (fun n : ℕ => dist b x - dist b x / ((n + 2 : ℕ) : ℝ)) atTop
          (𝓝 (dist b x - 0)) := tendsto_const_nhds.sub hdiv
      simpa [hy_dist] using hsub
    have hev : ∀ᶠ n in atTop, dist b y0 < dist b (y n) :=
      (tendsto_order.mp hdist_tendsto).1 (dist b y0) hy0_dist_lt
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hle : dist b y0 ≤ dist b (y N) := le_of_lt (hN N le_rfl)
    have hy0_byn : y0 ∈ RealTree.segment b (y N) :=
      mem_segment_of_mem_segment_of_dist_le hT.tree hy0_bx (hy_seg N) hle
    have hyn_y0x : y N ∈ RealTree.segment y0 x := by
      have h1 : dist b y0 + dist y0 (y N) = dist b (y N) :=
        RealTree.mem_segment_iff.mp hy0_byn
      have h2 : dist b (y N) + dist (y N) x = dist b x :=
        RealTree.mem_segment_iff.mp (hy_seg N)
      have h3 : dist b y0 + dist y0 x = dist b x := RealTree.mem_segment_iff.mp hy0_bx
      have hsym : dist y0 (y N) = dist (y N) y0 := dist_comm y0 (y N)
      exact RealTree.mem_segment_iff.mpr (by linarith)
    have hy0_xL : x ∈ RealTree.segment y0 L :=
      mem_segment_of_isAncestor_trans hy0x.1 hxL
    have hyn_y0L : y N ∈ RealTree.segment y0 L :=
      segment_prefix hT.tree hy0_xL hyn_y0x
    exact hz0 (side_subset_side_of_mem_segment hT.tree hyn_y0L (hz N))
  have hinter : (⋂ n, side (y n) L) = descendants T.root x := le_antisymm hinter_sub hdesc_sub
  have hanti_step : ∀ n, side (y (n + 1)) L ⊆ side (y n) L := by
    intro n
    have hden1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hden_le : ((n + 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 2 ≤ n + 3)
    have hdiv_le : dist b x / ((n + 3 : ℕ) : ℝ) ≤ dist b x / ((n + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hd.le hden1 hden_le
    have hle : dist b (y n) ≤ dist b (y (n + 1)) := by
      rw [hy_dist n, hy_dist (n + 1)]
      linarith
    have hsplit := segment_split hT.tree (hy_seg n)
    have hyn1_in : y (n + 1) ∈ RealTree.segment b (y n) ∪ RealTree.segment (y n) x := by
      rw [← hsplit]
      exact hy_seg (n + 1)
    have hyn1_ny : y (n + 1) ∈ RealTree.segment (y n) x := by
      rcases hyn1_in with h | h
      · exfalso
        have hdist := RealTree.mem_segment_iff.mp h
        have hneq : dist b (y n) ≠ dist b (y (n + 1)) := by
          rw [hy_dist n, hy_dist (n + 1)]
          have : dist b x / ((n + 3 : ℕ) : ℝ) < dist b x / ((n + 2 : ℕ) : ℝ) := by
            exact div_lt_div_of_pos_left hd hden1 (by exact_mod_cast (by omega : n + 2 < n + 3))
          linarith
        have heq : dist b (y n) = dist b (y (n + 1)) := by
          have hnn : 0 ≤ dist (y (n + 1)) (y n) := dist_nonneg
          linarith
        exact hneq heq
      · exact h
    have hyn_ynL : x ∈ RealTree.segment (y n) L :=
      mem_segment_of_isAncestor_trans (hy_strict n).1 hxL
    have hyn1_ynL : y (n + 1) ∈ RealTree.segment (y n) L :=
      segment_prefix hT.tree hyn_ynL hyn1_ny
    exact side_subset_side_of_mem_segment hT.tree hyn1_ynL
  have hanti : Antitone (fun n => side (y n) L) := antitone_nat_of_succ_le hanti_step
  have hmeasure_lim : Tendsto (fun n => (T.ν : Measure X) (side (y n) L)) atTop
      (𝓝 ((T.ν : Measure X) (⋂ n, side (y n) L))) :=
    tendsto_measure_iInter_atTop (μ := (T.ν : Measure X))
      (s := fun n => side (y n) L)
      (fun n => (side_closed hT.tree (hyL_strict n)).measurableSet.nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hmeasure_lim
  have hreal_lim : Tendsto (fun n => T.mass (side (y n) L)) atTop
      (𝓝 (T.mass (descendants T.root x))) := by
    have hcomp := (ENNReal.tendsto_toReal (measure_ne_top (T.ν : Measure X) _)).comp
      hmeasure_lim
    simpa [RoutedTree.mass, MeasureTheory.Measure.real, Function.comp_def] using hcomp
  exact ⟨y, hy_seg, hy_ne, hy_tendsto, hreal_lim⟩

/-- If `u > ν(descendants x)`, some `y ∈ ⟦b, x⟧`, `y ≠ x` has `ν(side y L) < u`. -/
theorem exists_mem_segment_mass_side_lt_of_mass_descendants_lt {T : RoutedTree X}
    (hT : T.IsGood) {b L x : X} (hbL : IsAncestor T.root b L) (hx : x ∈ RealTree.segment b L)
    (hxb : x ≠ b) {u : ℝ} (hu : T.mass (descendants T.root x) < u) :
    ∃ y ∈ RealTree.segment b x, y ≠ x ∧ T.mass (side y L) < u := by
  obtain ⟨y, hy_seg, hyx, _, hlim⟩ := tendsto_mass_side_approach_left hT hbL hx hxb
  have hev : ∀ᶠ n in atTop, T.mass (side (y n) L) < u :=
    (tendsto_order.mp hlim).2 u hu
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨y N, hy_seg N, hyx N, hN N le_rfl⟩

/-- Lower semicontinuity of `x ↦ ν(side x L)` along the segment `⟦b, L⟧`. -/
theorem mass_side_le_liminf_of_tendsto_mem_segment {T : RoutedTree X} (hT : T.IsGood)
    {b L x : X} (hx : x ∈ RealTree.segment b L) {y : ℕ → X}
    (hy : ∀ n, y n ∈ RealTree.segment b L) (hlim : Tendsto y atTop (𝓝 x)) :
    T.mass (side x L) ≤ liminf (fun n => T.mass (side (y n) L)) atTop := by
  by_cases hxL_eq : x = L
  · rw [hxL_eq, side_self, mass_singleton hT L]
    exact (le_liminf_iff (isCoboundedUnder_ge_mass T (fun n => side (y n) L))
      (isBoundedUnder_ge_mass T (fun n => side (y n) L))).2
      (fun a ha => Filter.Eventually.of_forall (fun n =>
        by linarith [mass_nonneg T (side (y n) L)]))
  · -- Every point of `side x L \ {x}` is eventually in `side (y n) L`.
    have hevent : ∀ z ∈ side x L, z ≠ x → ∃ N, ∀ n ≥ N, z ∈ side (y n) L := by
      intro z hz hzx
      obtain ⟨y0, hxy0, hy0L, hz0⟩ :=
        exists_side_mem_of_mem_side_diff hT.tree (r := b) hx hz hzx
      have hy0_xL : y0 ∈ RealTree.segment x L := mem_segment_of_isAncestor_trans hxy0.1 hy0L
      have hpos : 0 < dist x y0 := dist_pos.mpr hxy0.2
      have hdist_tendsto : Tendsto (fun n => dist x (y n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => dist (y n) x) atTop (𝓝 (dist x x)) :=
          hlim.dist tendsto_const_nhds
        have h2 : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) := by
          simpa using h1
        exact h2.congr (fun n => dist_comm (y n) x)
      have hev : ∀ᶠ n in atTop, dist x (y n) < dist x y0 :=
        (tendsto_order.mp hdist_tendsto).2 (dist x y0) hpos
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, ?_⟩
      intro n hn
      have hlt : dist x (y n) < dist x y0 := hN n hn
      have hsplit := segment_split hT.tree hx
      have hyn_in : y n ∈ RealTree.segment b x ∪ RealTree.segment x L := by
        rw [← hsplit]
        exact hy n
      rcases hyn_in with hyn_bx | hyn_xL
      · -- Approaching from the root side: `side x L ⊆ side (y n) L`.
        have hx_ynL : x ∈ RealTree.segment (y n) L :=
          mem_segment_of_isAncestor_trans (r := b) hyn_bx hx
        exact side_subset_side_of_mem_segment hT.tree hx_ynL hz
      · -- Approaching from the target side: use the geodesic `y0`.
        have hyn_xy0 : y n ∈ RealTree.segment x y0 :=
          mem_segment_of_mem_segment_of_dist_le hT.tree hyn_xL hy0_xL (le_of_lt hlt)
        have hyn_xL' : y n ∈ RealTree.segment x L := segment_prefix hT.tree hy0_xL hyn_xy0
        have hy0_not_xyn : y0 ∉ RealTree.segment x (y n) := by
          intro hmem
          have hle := RealTree.mem_segment_iff.mp hmem
          linarith [dist_nonneg (x := y0) (y := y n)]
        have hy0_xnL : y0 ∈ RealTree.segment (y n) L := by
          have hsplit2 := segment_split hT.tree hyn_xL'
          have hy0_in : y0 ∈ RealTree.segment x (y n) ∪ RealTree.segment (y n) L := by
            rw [← hsplit2]
            exact hy0_xL
          rcases hy0_in with h | h
          · exact (hy0_not_xyn h).elim
          · exact h
        exact side_subset_side_of_mem_segment hT.tree hy0_xnL hz0
    -- Measure inequality from eventual membership of `side x L \ {x}`.
    let S : ℕ → Set X := fun n => side (y n) L
    let B : ℕ → Set X := fun N => ⋂ n : ℕ, S (N + n)
    have hB_mono : Monotone B := by
      intro N₁ N₂ hN z hz
      simp only [B, mem_iInter] at hz ⊢
      intro n
      have h := hz (N₂ - N₁ + n)
      have heq : N₁ + (N₂ - N₁ + n) = N₂ + n := by omega
      rwa [heq] at h
    have hB_union : side x L \ {x} ⊆ ⋃ N, B N := by
      intro z hz
      obtain ⟨hzS, hzx⟩ := hz
      obtain ⟨N, hN⟩ := hevent z hzS hzx
      refine mem_iUnion.mpr ⟨N, ?_⟩
      simp only [B, mem_iInter]
      intro n
      exact hN (N + n) (Nat.le_add_right N n)
    have hmeasure_lim : Tendsto (fun N => (T.ν : Measure X) (B N)) atTop
        (𝓝 ((T.ν : Measure X) (⋃ N, B N))) :=
      tendsto_measure_iUnion_atTop (μ := (T.ν : Measure X)) hB_mono
    have hreal_lim : Tendsto (fun N => T.mass (B N)) atTop
        (𝓝 (T.mass (⋃ N, B N))) := by
      have hcomp := (ENNReal.tendsto_toReal (measure_ne_top (T.ν : Measure X) _)).comp
        hmeasure_lim
      simpa [RoutedTree.mass, MeasureTheory.Measure.real, Function.comp_def] using hcomp
    have hevent_gt : ∀ a < T.mass (side x L), ∀ᶠ n in atTop, a < T.mass (S n) := by
      intro a ha
      have hS_mass : T.mass (side x L) = T.mass (side x L \ {x}) :=
        (mass_sdiff_singleton hT (side x L) x).symm
      have hle : T.mass (side x L) ≤ T.mass (⋃ N, B N) := by
        rw [hS_mass]
        exact mass_mono T hB_union
      have hlt : a < T.mass (⋃ N, B N) := lt_of_lt_of_le ha hle
      have hevB : ∀ᶠ N in atTop, a < T.mass (B N) :=
        (tendsto_order.mp hreal_lim).1 a hlt
      rw [eventually_atTop] at hevB ⊢
      obtain ⟨N, hN⟩ := hevB
      refine ⟨N, ?_⟩
      intro n hn
      have hBN_sub : B N ⊆ S n := by
        intro z hz
        simp only [B, mem_iInter] at hz
        have h := hz (n - N)
        have heq : N + (n - N) = n := by omega
        rwa [heq] at h
      exact lt_of_lt_of_le (hN N le_rfl) (mass_mono T hBN_sub)
    exact (le_liminf_iff (isCoboundedUnder_ge_mass T (fun n => side (y n) L))
      (isBoundedUnder_ge_mass T (fun n => side (y n) L))).2 hevent_gt

/-- Attainment of the first-crossing infimum: for `H ≥ 0`, there is a point of `⟦b, L⟧` at
distance `crossingDistance T b L H` whose `L`-side has mass at most `H`. -/
theorem exists_mem_segment_dist_eq_crossingDistance {T : RoutedTree X} (hT : T.IsGood)
    (b L : X) {H : ℝ} (hH : 0 ≤ H) :
    ∃ x ∈ RealTree.segment b L,
      dist b x = T.crossingDistance b L H ∧ T.mass (side x L) ≤ H := by
  let S : Set X := {x | x ∈ RealTree.segment b L ∧ T.mass (side x L) ≤ H}
  have hS_ne : S.Nonempty := by
    refine ⟨L, RealTree.right_mem_segment b L, ?_⟩
    rw [side_self, mass_singleton hT L]
    exact hH
  have hS_closed : IsClosed S := by
    refine IsSeqClosed.isClosed ?_
    intro x_seq x hx_seq hlim
    have hx_mem : x ∈ RealTree.segment b L :=
      (RealTree.isClosed_segment b L).mem_of_tendsto hlim
        (Filter.Eventually.of_forall (fun n => (hx_seq n).1))
    have hx_mass : T.mass (side x L) ≤ H := by
      have hlsc := mass_side_le_liminf_of_tendsto_mem_segment hT hx_mem
        (y := x_seq) (fun n => (hx_seq n).1) hlim
      have hliminf_le : liminf (fun n => T.mass (side (x_seq n) L)) atTop ≤ H := by
        refine (liminf_le_iff (isCoboundedUnder_ge_mass T (fun n => side (x_seq n) L))
          (isBoundedUnder_ge_mass T (fun n => side (x_seq n) L))).2 ?_
        intro y hy
        exact (Filter.Eventually.of_forall (fun n =>
          lt_of_le_of_lt (hx_seq n).2 hy)).frequently
      exact le_trans hlsc hliminf_le
    exact ⟨hx_mem, hx_mass⟩
  have hS_compact : IsCompact S :=
    hT.compact.of_isClosed_subset hS_closed (subset_univ S)
  have hcont : ContinuousOn (fun x => dist b x) S :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨x, hxS, hxdist⟩ :=
    hS_compact.exists_sInf_image_eq hS_ne (f := fun x => dist b x) hcont
  have hxdist' : T.crossingDistance b L H = dist b x := by
    simpa [RoutedTree.crossingDistance, S] using hxdist
  have h_ex : ∃ y ∈ RealTree.segment b L, dist b y = T.crossingDistance b L H :=
    ⟨x, hxS.1, hxdist'.symm⟩
  have hfirst : T.firstCrossing b L H = x := by
    have hfx : T.firstCrossing b L H = h_ex.choose := by
      simp [RoutedTree.firstCrossing, h_ex]
    rw [hfx]
    exact eq_of_mem_segment_of_dist_eq hT.tree h_ex.choose_spec.1 hxS.1
      (by rw [h_ex.choose_spec.2, hxdist'])
  exact ⟨x, hxS.1, hxdist'.symm, hxS.2⟩

/-- `firstCrossing T b L H` is a point of `⟦b, L⟧` when `H ≥ 0`. -/
theorem firstCrossing_mem_segment {T : RoutedTree X} (hT : T.IsGood) (b L : X) {H : ℝ}
    (hH : 0 ≤ H) : T.firstCrossing b L H ∈ RealTree.segment b L := by
  obtain ⟨x, hx, hxdist, _⟩ := exists_mem_segment_dist_eq_crossingDistance hT b L hH
  have h_ex : ∃ y ∈ RealTree.segment b L, dist b y = T.crossingDistance b L H :=
    ⟨x, hx, hxdist⟩
  have hfx : T.firstCrossing b L H = h_ex.choose := by
    simp [RoutedTree.firstCrossing, h_ex]
  rw [hfx]
  exact h_ex.choose_spec.1

/-- The mass of the `L`-side at `firstCrossing T b L H` is at most `H` when `H ≥ 0`. -/
theorem firstCrossing_mass_le {T : RoutedTree X} (hT : T.IsGood) (b L : X) {H : ℝ}
    (hH : 0 ≤ H) : T.mass (side (T.firstCrossing b L H) L) ≤ H := by
  obtain ⟨x, hx, hxdist, hmass⟩ := exists_mem_segment_dist_eq_crossingDistance hT b L hH
  have h_ex : ∃ y ∈ RealTree.segment b L, dist b y = T.crossingDistance b L H :=
    ⟨x, hx, hxdist⟩
  have hfirst : T.firstCrossing b L H = x := by
    have hfx : T.firstCrossing b L H = h_ex.choose := by
      simp [RoutedTree.firstCrossing, h_ex]
    rw [hfx]
    exact eq_of_mem_segment_of_dist_eq hT.tree h_ex.choose_spec.1 hx
      (by rw [h_ex.choose_spec.2, hxdist])
  rw [hfirst]
  exact hmass

/-- The lower and upper endpoints are ordered. -/
theorem crossingLower_le_crossingUpper {T : RoutedTree X} (hT : T.IsGood)
    {b L x : X} (hxL : IsAncestor T.root x L) :
    T.crossingLower L x ≤ T.crossingUpper b L x := by
  by_cases hxb : x = b
  · simp [hxb]
  · simp only [crossingLower_def, crossingUpper_of_ne hxb]
    exact mass_mono T (side_subset_descendants hT.tree hxL)

/-- Strict separation of the crossing fibres: `x ≺ y` implies `q(y) < p(x)`. -/
theorem crossingUpper_lt_crossingLower_of_isStrictAncestor {T : RoutedTree X} (hT : T.IsGood)
    {b L x y : X} (hbL : IsAncestor T.root b L) (hx : x ∈ RealTree.segment b L)
    (hy : y ∈ RealTree.segment b L) (hxy : IsStrictAncestor T.root x y) :
    T.crossingUpper b L y < T.crossingLower L x := by
  have hyL : IsAncestor T.root y L := mem_segment_of_mem_segment_right hbL hy
  have hyb : y ≠ b := by
    intro h
    have hxb : x ∈ RealTree.segment T.root b := by
      rw [← h]
      exact hxy.1
    have hbx : b ∈ RealTree.segment T.root x :=
      mem_segment_of_mem_segment_left_of_mid hbL hx
    have hxeq : x = b := isAncestor_antisymm hT.tree hxb hbx
    exact hxy.2 (hxeq.trans h.symm)
  rw [crossingUpper_of_ne hyb, crossingLower_def]
  exact mass_descendants_lt_mass_side hT hxy hyL

omit [BorelSpace X] in
/-- For a non-root leaf `L`, the descendant cone is the singleton `{L}`. -/
theorem descendants_eq_singleton_of_isLeaf {T : RoutedTree X} {L : X}
    (hL : RealTree.IsLeaf L) (hLr : L ≠ T.root) :
    descendants T.root L = {L} := by
  ext z
  constructor
  · intro hz
    have hseg : L ∈ RealTree.segment T.root z := hz
    rcases hL T.root z hseg with h | h
    · exact (hLr h).elim
    · simp [h]
  · intro hz
    rw [mem_singleton_iff.mp hz]
    exact isAncestor_refl T.root L

private theorem mk_eq_mk_iff_mem {X : Type*} [TopologicalSpace X] {F : Set X} {a b : X}
    (ha : a ∈ F) (hb : b ∈ F) :
    ConnectedComponents.mk (⟨a, ha⟩ : F) = ConnectedComponents.mk (⟨b, hb⟩ : F) ↔
      b ∈ connectedComponentIn F a := by
  rw [ConnectedComponents.coe_eq_coe, connectedComponentIn_eq_image ha]
  constructor
  · intro hEq
    exact ⟨⟨b, hb⟩, by rw [hEq]; exact mem_connectedComponent, rfl⟩
  · rintro ⟨c, hc, hcb⟩
    have hceq : c = ⟨b, hb⟩ := Subtype.ext hcb
    rw [connectedComponent_eq hc, hceq]

private theorem mem_connectedComponentIn_iff_mk_eq {X : Type*} [TopologicalSpace X] {F : Set X}
    {a b : X} (ha : a ∈ F) (hb : b ∈ F) :
    b ∈ connectedComponentIn F a ↔
      ConnectedComponents.mk (⟨b, hb⟩ : F) = ConnectedComponents.mk (⟨a, ha⟩ : F) := by
  rw [eq_comm]
  exact (mk_eq_mk_iff_mem ha hb).symm

private theorem eq_of_two_components {α : Type*} {a b c : α} (hcard : ENat.card α = 2)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : False := by
  let f : Fin 3 → α := fun i => if i = 0 then a else if i = 1 then b else c
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hle : (3 : ℕ∞) ≤ ENat.card α := by
    simpa using ENat.card_le_card_of_injective hinj
  rw [hcard] at hle
  norm_num at hle

/-- At a non-branchpoint `x ≺ L` in a binary tree, the descendant cone is the `L`-side. -/
theorem descendants_eq_side_of_not_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {r x L : X} (hxr : x ≠ r) (hxL : IsStrictAncestor r x L) (hnb : ¬ IsBranchpoint x) :
    descendants r x = side x L := by
  have hrL : r ≠ L := by
    intro h
    apply hxr
    have hxmem : x ∈ RealTree.segment r L := hxL.1
    rw [← h] at hxmem
    have hmem : x ∈ RealTree.segment r r := hxmem
    have h0 : dist r x + dist x r = dist r r := RealTree.mem_segment_iff.mp hmem
    have h1 : dist r x = 0 := by
      have h2 : dist x r = dist r x := dist_comm x r
      simp only [dist_self] at h0
      linarith [dist_nonneg (x := r) (y := x)]
    exact (dist_eq_zero.mp h1).symm
  have hx_not_leaf : ¬ RealTree.IsLeaf x := by
    intro hleaf
    have hcases := hleaf r L hxL.1
    rcases hcases with h | h
    · exact hxr h
    · exact hxL.2 h
  have hnt : Nontrivial X := ⟨r, L, hrL⟩
  have hdeg_ne_one : RealTree.degree x ≠ 1 :=
    fun h => hx_not_leaf
      ((@isLeaf_iff_degree_eq_one X _ hT.tree hnt x).mpr h)
  have hdeg_le_three : RealTree.degree x ≤ 3 := hT.binary x
  have hdeg_ne_three : RealTree.degree x ≠ 3 :=
    fun h => hnb ((isBranchpoint_iff_degree_eq_three hT.binary x).mpr h)
  have hdeg_ne_zero : RealTree.degree x ≠ 0 := by
    rw [RealTree.degree]
    have hmem : r ∈ ({x}ᶜ : Set X) := by simpa using hxr.symm
    exact ENat.card_ne_zero_iff_nonempty _
      |>.2 ⟨ConnectedComponents.mk ⟨r, hmem⟩⟩
  have hcardF : ENat.card (ConnectedComponents ↥({x}ᶜ : Set X)) = 2 := by
    have hne_top : RealTree.degree x ≠ ⊤ :=
      ne_top_of_le_ne_top (by norm_num : (3 : ℕ∞) ≠ ⊤) hdeg_le_three
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
    rw [← hn] at hdeg_ne_zero hdeg_ne_one hdeg_ne_three hdeg_le_three
    have hn0 : n ≠ 0 := fun h => hdeg_ne_zero (by rw [h]; rfl)
    have hn1 : n ≠ 1 := fun h => hdeg_ne_one (by rw [h]; rfl)
    have hn3 : n ≠ 3 := fun h => hdeg_ne_three (by rw [h]; rfl)
    have hle3 : n ≤ 3 := ENat.natCast_le_natCast.mp hdeg_le_three
    have hn2 : n = 2 := by omega
    have hdeg_two : RealTree.degree x = 2 := by
      rw [← hn, hn2]
      norm_num
      rfl
    simpa [RealTree.degree] using hdeg_two
  let F : Set X := ({x}ᶜ : Set X)
  have hrF : r ∈ F := by simpa [F] using hxr.symm
  have hLF : L ∈ F := by simpa [F] using hxL.2.symm
  let cr : ConnectedComponents ↥F := ConnectedComponents.mk (⟨r, hrF⟩ : F)
  let cL : ConnectedComponents ↥F := ConnectedComponents.mk (⟨L, hLF⟩ : F)
  have hcardF' : ENat.card (ConnectedComponents ↥F) = 2 := hcardF
  have hcr_ne : cr ≠ cL := by
    intro h
    have hmem : L ∈ connectedComponentIn F r := (mk_eq_mk_iff_mem (F := F) hrF hLF).mp h
    exact (mem_component_iff hT.tree r L x).mp hmem hxL.1
  have hdesc : descendants r x = (connectedComponentIn F r)ᶜ := by
    simpa [F] using descendants_eq_compl_component_root hT.tree hxr
  ext z
  rw [hdesc, side, mem_insert_iff, mem_compl_iff]
  by_cases hzx : z = x
  · subst hzx
    simp only [true_or, iff_true]
    intro hmem
    exact (connectedComponentIn_subset F r hmem) (by simp)
  · have hzF : z ∈ F := by simpa [F] using hzx
    have hrz : z ∈ connectedComponentIn F r ↔
        ConnectedComponents.mk (⟨z, hzF⟩ : F) = cr :=
      mem_connectedComponentIn_iff_mk_eq hrF hzF
    have hLz : z ∈ connectedComponentIn F L ↔
        ConnectedComponents.mk (⟨z, hzF⟩ : F) = cL :=
      mem_connectedComponentIn_iff_mk_eq hLF hzF
    have hdich : ∀ c : ConnectedComponents ↥F, c = cr ∨ c = cL := by
      intro c
      by_contra h
      push Not at h
      exact eq_of_two_components hcardF' hcr_ne h.1 h.2
    have hiff : z ∉ connectedComponentIn F r ↔ z ∈ connectedComponentIn F L := by
      rw [hrz, hLz]
      constructor
      · intro hne
        rcases hdich (ConnectedComponents.mk (⟨z, hzF⟩ : F)) with h | h
        · exact (hne h).elim
        · exact h
      · intro heq h
        exact hcr_ne (h.symm.trans heq)
    simp only [hzx, false_or, hiff]
    rfl

/-- At a point that is not a branchpoint, the upper and lower fibre endpoints coincide. -/
theorem crossingUpper_eq_crossingLower_of_not_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {b L x : X} (hbL : IsStrictAncestor T.root b L) (hL : RealTree.IsLeaf L)
    (hx : x ∈ RealTree.segment b L) (hxb : ¬ IsBranchpoint x) :
    T.crossingUpper b L x = T.crossingLower L x := by
  by_cases hxb_eq : x = b
  · rw [hxb_eq, crossingUpper_of_eq, crossingLower_def]
  · by_cases hxL_eq : x = L
    · rw [hxL_eq, crossingUpper_of_ne (by exact fun h => hbL.2 h.symm), crossingLower_def,
        side_self, mass_singleton hT L]
      have hLr : L ≠ T.root := by
        intro h
        have hbLmem : b ∈ RealTree.segment T.root L := hbL.1
        rw [h] at hbLmem
        have hb : b ∈ RealTree.segment T.root T.root := hbLmem
        have hb0 : dist T.root b = 0 := by
          have h0 : dist T.root b + dist b T.root = dist T.root T.root :=
            RealTree.mem_segment_iff.mp hb
          have hsym : dist b T.root = dist T.root b := dist_comm b T.root
          simp only [dist_self] at h0
          linarith [dist_nonneg (x := T.root) (y := b)]
        have hbeq : b = T.root := (dist_eq_zero.mp hb0).symm
        exact hbL.2 (hbeq.trans h.symm)
      rw [descendants_eq_singleton_of_isLeaf hL hLr, mass_singleton hT L]
    · have hxL : IsStrictAncestor T.root x L := by
        refine ⟨mem_segment_of_mem_segment_right hbL.1 hx, hxL_eq⟩
      have hxr : x ≠ T.root := by
        intro h
        have hbr_x : b ∈ RealTree.segment T.root x :=
          mem_segment_of_mem_segment_left_of_mid hbL.1 hx
        have hbr : b ∈ RealTree.segment T.root T.root := by
          rw [h] at hbr_x
          exact hbr_x
        have hbeq : b = T.root :=
          isAncestor_antisymm hT.tree (r := T.root) (x := b) (y := T.root) hbr
            (RealTree.left_mem_segment T.root b)
        exact hxb_eq (h.trans hbeq.symm)
      rw [crossingUpper_of_ne hxb_eq, crossingLower_def,
        descendants_eq_side_of_not_isBranchpoint hT hxr hxL hxb]

/-- Distance formula for `firstCrossing`. -/
theorem firstCrossing_dist_eq {T : RoutedTree X} (hT : T.IsGood) (b L : X) {u : ℝ}
    (hu : 0 ≤ u) : T.crossingDistance b L u = dist b (T.firstCrossing b L u) := by
  obtain ⟨x, hx, hxdist, _⟩ := exists_mem_segment_dist_eq_crossingDistance hT b L hu
  have h_ex : ∃ y ∈ RealTree.segment b L, dist b y = T.crossingDistance b L u :=
    ⟨x, hx, hxdist⟩
  have hfx : T.firstCrossing b L u = h_ex.choose := by
    simp [RoutedTree.firstCrossing, h_ex]
  rw [hfx]
  exact h_ex.choose_spec.2.symm

/-- The crossing fibre identity: `firstCrossing T b L u = x` iff `p(x) ≤ u ≤ q(x)`. -/
theorem firstCrossing_eq_iff {T : RoutedTree X} (hT : T.IsGood)
    {b L x : X} (hbL : IsAncestor T.root b L) (hx : x ∈ RealTree.segment b L)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ T.mass (side b L)) :
    T.firstCrossing b L u = x ↔
      T.crossingLower L x ≤ u ∧ u ≤ T.crossingUpper b L x := by
  constructor
  · intro hfx
    have hBmem : T.firstCrossing b L u ∈ RealTree.segment b L :=
      firstCrossing_mem_segment hT b L hu0
    have hBmass : T.mass (side (T.firstCrossing b L u) L) ≤ u :=
      firstCrossing_mass_le hT b L hu0
    have hpeq : T.crossingLower L x = T.mass (side (T.firstCrossing b L u) L) := by
      rw [hfx, crossingLower_def]
    refine ⟨by rw [hpeq]; exact hBmass, ?_⟩
    by_cases hxb : x = b
    · rw [hxb, crossingUpper_of_eq]
      exact hu1
    · rw [crossingUpper_of_ne hxb]
      by_contra hlt
      have hlt' : T.mass (descendants T.root x) < u := lt_of_not_ge hlt
      obtain ⟨y, hy_bx, hyx, hy_mass⟩ :=
        exists_mem_segment_mass_side_lt_of_mass_descendants_lt hT hbL hx hxb hlt'
      have hx_bL : x ∈ RealTree.segment b L := hx
      have hdist_le : T.crossingDistance b L u ≤ dist b y := by
        refine csInf_le ?_ (mem_image_of_mem (fun z => dist b z) ⟨?_, le_of_lt hy_mass⟩)
        · exact ⟨0, by rintro _ ⟨z, _, rfl⟩; exact dist_nonneg⟩
        · exact segment_prefix hT.tree hx_bL hy_bx
      have hdist_eq : dist b (T.firstCrossing b L u) = T.crossingDistance b L u :=
        (firstCrossing_dist_eq hT b L hu0).symm
      have hy_lt_x : dist b y < dist b x := by
        have h1 : dist b y + dist y x = dist b x := RealTree.mem_segment_iff.mp hy_bx
        have hpos : 0 < dist y x := dist_pos.mpr hyx
        linarith
      rw [hfx] at hdist_eq
      linarith
  · rintro ⟨hp, hq⟩
    let B' := T.firstCrossing b L u
    have hB'mem : B' ∈ RealTree.segment b L := firstCrossing_mem_segment hT b L hu0
    have hB'mass : T.mass (side B' L) ≤ u := firstCrossing_mass_le hT b L hu0
    have hS_bdd : BddBelow ((fun z => dist b z) '' {z | z ∈ RealTree.segment b L ∧ T.mass (side z L) ≤ u}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      exact dist_nonneg
    have hx_qual : x ∈ {z | z ∈ RealTree.segment b L ∧ T.mass (side z L) ≤ u} :=
      ⟨hx, by simpa [crossingLower_def] using hp⟩
    have hdist_le : T.crossingDistance b L u ≤ dist b x :=
      csInf_le hS_bdd (mem_image_of_mem (fun z => dist b z) hx_qual)
    have hB'dist_le : dist b B' ≤ dist b x := by
      have := firstCrossing_dist_eq hT b L hu0
      rw [← this]
      exact hdist_le
    have hB'x : B' ∈ RealTree.segment b x :=
      mem_segment_of_mem_segment_of_dist_le hT.tree hB'mem hx hB'dist_le
    by_cases hB'eq : B' = x
    · exact hB'eq
    · exfalso
      have hb_x : IsAncestor T.root b x :=
        mem_segment_of_mem_segment_left_of_mid hbL hx
      have hB'_r : B' ∈ RealTree.segment T.root x :=
        mem_segment_of_mem_segment_right hb_x hB'x
      have hstrict : IsStrictAncestor T.root B' x := ⟨hB'_r, hB'eq⟩
      have hlt := crossingUpper_lt_crossingLower_of_isStrictAncestor hT hbL hB'mem hx hstrict
      have hB'low : T.crossingLower L B' = T.mass (side B' L) := crossingLower_def T L B'
      have : T.crossingUpper b L x < u := by
        calc T.crossingUpper b L x < T.crossingLower L B' := hlt
          _ = T.mass (side B' L) := hB'low
          _ ≤ u := hB'mass
      exact not_lt.mpr hq this

/-- For `0 < u ≤ d`, the first crossing is a point of `⟦b, L)`. -/
theorem firstCrossing_mem_segment_and_ne_target {T : RoutedTree X} (hT : T.IsGood)
    {b L : X} (hbL : IsStrictAncestor T.root b L) (hL : RealTree.IsLeaf L)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ T.mass (side b L)) :
    T.firstCrossing b L u ∈ RealTree.segment b L ∧ T.firstCrossing b L u ≠ L := by
  have hmem := firstCrossing_mem_segment hT b L hu0.le
  refine ⟨hmem, ?_⟩
  intro hfx
  have hle : u ≤ T.crossingUpper b L L := by
    have h := (firstCrossing_eq_iff hT hbL.1 (RealTree.right_mem_segment b L) hu0.le hu1).mp hfx
    exact h.2
  have hLb : L ≠ b := by
    intro h
    exact hbL.2 h.symm
  rw [crossingUpper_of_ne hLb] at hle
  have hLr : L ≠ T.root := by
    intro h
    have hbLmem : b ∈ RealTree.segment T.root L := hbL.1
    rw [h] at hbLmem
    have hb : b ∈ RealTree.segment T.root T.root := hbLmem
    have hb0 : dist T.root b = 0 := by
      have h0 : dist T.root b + dist b T.root = dist T.root T.root :=
        RealTree.mem_segment_iff.mp hb
      have hsym : dist b T.root = dist T.root b := dist_comm b T.root
      simp only [dist_self] at h0
      linarith [dist_nonneg (x := T.root) (y := b)]
    have hbeq : b = T.root := (dist_eq_zero.mp hb0).symm
    exact hbL.2 (hbeq.trans h.symm)
  rw [descendants_eq_singleton_of_isLeaf hL hLr, mass_singleton hT L] at hle
  linarith

/-- Equality of the crossing mass unless the crossing is a branchpoint. -/
theorem firstCrossing_mass_eq_of_not_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {b L : X} (hbL : IsStrictAncestor T.root b L) (hL : RealTree.IsLeaf L)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ T.mass (side b L))
    (hB : ¬ IsBranchpoint (T.firstCrossing b L u)) :
    T.mass (side (T.firstCrossing b L u) L) = u := by
  have hBmem := firstCrossing_mem_segment hT b L hu0
  have hq := ((firstCrossing_eq_iff hT hbL.1 hBmem hu0 hu1).mp rfl).2
  have hqp := crossingUpper_eq_crossingLower_of_not_isBranchpoint hT hbL hL hBmem hB
  have hp : T.mass (side (T.firstCrossing b L u) L) ≤ u := firstCrossing_mass_le hT b L hu0
  rw [crossingLower_def] at hqp
  rw [hqp] at hq
  exact le_antisymm hp hq

/-- A crossing at which the mass is strictly smaller than the appetite is a branchpoint. -/
theorem firstCrossing_isBranchpoint_of_mass_lt {T : RoutedTree X} (hT : T.IsGood)
    {b L : X} (hbL : IsStrictAncestor T.root b L) (hL : RealTree.IsLeaf L)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ T.mass (side b L))
    (hlt : T.mass (side (T.firstCrossing b L u) L) < u) :
    IsBranchpoint (T.firstCrossing b L u) := by
  by_contra hB
  exact ne_of_lt hlt (firstCrossing_mass_eq_of_not_isBranchpoint hT hbL hL hu0 hu1 hB)

/-- A non-stopping crossing is a branchpoint. -/
theorem firstCrossing_isBranchpoint_of_sub_ne_zero {T : RoutedTree X} (hT : T.IsGood)
    {b L : X} (hbL : IsStrictAncestor T.root b L) (hL : RealTree.IsLeaf L)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ T.mass (side b L))
    (hne : u - T.mass (side (T.firstCrossing b L u) L) ≠ 0) :
    IsBranchpoint (T.firstCrossing b L u) := by
  have hp := firstCrossing_mass_le hT b L hu0
  exact firstCrossing_isBranchpoint_of_mass_lt hT hbL hL hu0 hu1
    (lt_of_le_of_ne hp (fun h => hne (by rw [h, sub_self])))

end GoodTree

/-! ## Accessible spines and Pac-Man state invariants -/

section PacManInvariants

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The finite-prefix accessibility invariant of the spine description: from step `k` on, every
appetite `a + u` with `0 < u ≤ d` is active with position `b`, target `L` and residual
appetite `u`. -/
structure Accessible (T : RoutedTree X) (k : ℕ) (b L : X) (a d : ℝ) : Prop where
  /-- `b` is a strict ancestor of `L`. -/
  hbL : IsStrictAncestor T.root b L
  /-- `L` is a leaf. -/
  hL : RealTree.IsLeaf L
  /-- `d` is the mass of the side above `b`. -/
  hd : d = T.mass (side b L)
  /-- The side above `b` has positive mass. -/
  hdpos : 0 < d
  /-- The already-eaten mass `a` is nonnegative. -/
  ha : 0 ≤ a
  /-- The total remaining mass `a + d` is at most one. -/
  had : a + d ≤ 1
  /-- Every appetite `a + u` with `0 < u ≤ d` is active at step `k` with position `b`, target
  `L` and residual appetite `u`. -/
  hstate : ∀ u : ℝ, 0 < u → u ≤ d →
    (T.pacState (a + u) k).B = b ∧ (T.pacState (a + u) k).L = L ∧
      (T.pacState (a + u) k).H = u ∧ (T.pacState (a + u) k).stopped = false

/-- Root accessibility: at step `0`, Pac-Man is at `ρ`, targets `L₀`, has eaten `0` and has
remaining side mass `1`. -/
theorem accessible_root {T : RoutedTree X} (hT : T.IsGood) :
    Accessible T 0 T.root T.initialTarget 0 1 := by
  refine ⟨root_strictAncestor_initialTarget hT, hT.initialTarget_leaf.1, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [mass_side_root_initialTarget hT]
  · norm_num
  · norm_num
  · intro u _ _
    simp [RoutedTree.pacState_zero]

/-- The accessible-child invariant: at a branchpoint `x ∈ ⟦b, L⟧`, the child spine rooted at
`x` with target `Λ(oppSide x L)` starts after mass `p(x) = ν(side x L)` and has remaining mass
`q(x) - p(x)`. -/
theorem accessible_child {T : RoutedTree X} (hT : T.IsGood) {k : ℕ} {b L x : X} {a d : ℝ}
    (hacc : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L) (hxb : x ≠ b)
    (hbranch : IsBranchpoint x) :
    Accessible T (k + 1) x (T.Λ (oppSide T.root x L))
      (a + T.crossingLower L x) (T.crossingUpper b L x - T.crossingLower L x) := by
  let p := T.crossingLower L x
  let q := T.crossingUpper b L x
  let L' := T.Λ (oppSide T.root x L)
  change Accessible T (k + 1) x L' (a + p) (q - p)
  have hx_bL : x ∈ RealTree.segment b L := hx
  have hx_rL : x ∈ RealTree.segment T.root L :=
    mem_segment_of_mem_segment_right hacc.hbL.1 hx_bL
  have hxL : IsAncestor T.root x L := hx_rL
  have hx_ne_L : x ≠ L := by
    intro h
    exact (by
      have : IsBranchpoint L := h ▸ hbranch
      -- A leaf is not a branchpoint.
      have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
      have hdeg1 : RealTree.degree L = 1 :=
        (@isLeaf_iff_degree_eq_one X _ hT.tree hnt L).mp hacc.hL
      have hdeg3 : RealTree.degree L = 3 :=
        (isBranchpoint_iff_degree_eq_three hT.binary L).mp this
      norm_num [hdeg1] at hdeg3)
  have hxL_strict : IsStrictAncestor T.root x L := ⟨hxL, hx_ne_L⟩
  have hx_ne_root : x ≠ T.root := by
    intro h
    have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
    have hdeg1 : RealTree.degree T.root = 1 := hT.root_degree
    have hdeg3 : RealTree.degree T.root = 3 :=
      (isBranchpoint_iff_degree_eq_three hT.binary T.root).mp (h ▸ hbranch)
    norm_num [hdeg1] at hdeg3
  have hside : L' ∈ oppSide T.root x L \ {x} ∧ RealTree.IsLeaf L' := by
    have h := hT.side_image x L hbranch hxL_strict
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hL' : RealTree.IsLeaf L' := hside.2
  have hxL' : IsStrictAncestor T.root x L' := by
    refine ⟨?_, fun h => hside.1.2 h.symm⟩
    exact oppSide_subset_descendants T.root x L hside.1.1
  have hxb : x ≠ b := hxb
  have hb_x : IsStrictAncestor T.root b x := by
    refine ⟨mem_segment_of_mem_segment_left_of_mid hacc.hbL.1 hx_bL, hxb.symm⟩
  have hL'_not_side : L' ∉ side x L := by
    have hmem := hside.1.1
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
    rcases hmem with h | ⟨_, hnot⟩
    · exact (hside.1.2 h).elim
    · exact hnot
  have hdesc_union := descendants_eq_side_union hT.tree hT.binary hx_ne_root hbranch hxL_strict
    hxL' hL'_not_side
  have hdesc_inter := side_inter_side hT.tree hT.binary hx_ne_root hbranch hxL_strict
    hxL' hL'_not_side
  have hmeas_sideL : MeasurableSet (side x L) := (side_closed hT.tree hxL_strict).measurableSet
  have hmeas_sideL' : MeasurableSet (side x L') :=
    (side_closed hT.tree hxL').measurableSet
  have hmass_desc : T.mass (descendants T.root x) = T.mass (side x L) + T.mass (side x L') := by
    rw [hdesc_union]
    exact mass_union_of_inter_subset_singleton hT hmeas_sideL' (by rw [hdesc_inter])
  have hp_eq : p = T.mass (side x L) := crossingLower_def T L x
  have hq_eq : q = T.mass (descendants T.root x) := by
    simp [q, hxb]
  have hqp_eq : q - p = T.mass (side x L') := by
    rw [hp_eq, hq_eq, hmass_desc]
    ring
  have hp_pos : 0 < p := by
    rw [hp_eq]
    exact mass_side_pos_of_isStrictAncestor hT hxL_strict
  have hp_le_d : p ≤ d := by
    rw [hacc.hd, hp_eq]
    exact mass_mono T (side_subset_side_of_mem_segment hT.tree hx_bL)
  have hq_le_d : q ≤ d := by
    rw [hacc.hd, hq_eq]
    have hsub : descendants T.root x ⊆ side b L := by
      have hbL' : IsAncestor T.root x L := hxL
      exact descendants_subset_side_of_isStrictAncestor hT.tree hb_x hxL
    exact mass_mono T hsub
  have hside_pos : 0 < q - p := by
    rw [hqp_eq]
    exact mass_side_pos_of_isStrictAncestor hT hxL'
  refine ⟨hxL', hL', ?_, ?_, ?_, ?_, ?_⟩
  · exact hqp_eq
  · exact hside_pos
  · rw [hp_eq]
    exact add_nonneg hacc.ha (mass_nonneg T (side x L))
  · have hq_le := hq_le_d
    have had := hacc.had
    -- a + q ≤ a + d ≤ 1
    have hsum : (a + p) + (q - p) = a + q := by ring
    rw [hsum]
    linarith
  · intro u hu0 hud
    have hp0 : 0 ≤ p := le_of_lt hp_pos
    have hpu_pos : 0 < p + u := by linarith
    have hpu_le_q : p + u ≤ q := by linarith
    have hpu_le_d : p + u ≤ d := le_trans hpu_le_q hq_le_d
    have hpu_le_mass : p + u ≤ T.mass (side b L) := by
      rw [← hacc.hd]
      exact hpu_le_d
    have hstate := hacc.hstate (p + u) hpu_pos hpu_le_d
    have hfirst : T.firstCrossing b L (p + u) = x := by
      have hp_le : p ≤ p + u := by linarith
      exact (firstCrossing_eq_iff hT hacc.hbL.1 hx_bL (by linarith) hpu_le_mass).mpr
        ⟨hp_le, hpu_le_q⟩
    have hpeq : ((T.ν : Measure X) (side x L)).toReal = p := by
      rw [hp_eq]
      rfl
    have hstep :
        T.pacState (a + p + u) (k + 1) =
          ⟨x, L', u, (T.ν : Measure X) (side x L), false⟩ := by
      have harith : a + p + u = a + (p + u) := by ring
      rw [harith, RoutedTree.pacState_succ]
      have hB : (T.pacState (a + (p + u)) k).B = b := hstate.1
      have hLset : (T.pacState (a + (p + u)) k).L = L := hstate.2.1
      have hH : (T.pacState (a + (p + u)) k).H = p + u := hstate.2.2.1
      have hstop : (T.pacState (a + (p + u)) k).stopped = false := hstate.2.2.2
      rw [RoutedTree.pacStep_of_not_stopped _ _ hstop]
      rw [hB, hLset, hH, hfirst]
      have hsub : (p + u) - ((T.ν : Measure X) (side x L)).toReal = u := by
        rw [hpeq]; ring
      simp only [hsub]
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      simp [hu_ne, L']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep]
    · rw [hstep]
    · rw [hstep]
    · rw [hstep]

/-- The deterministic goodness invariant of a Pac-Man state on a good routed tree. -/
structure PacGood (T : RoutedTree X) (s : PacState X) : Prop where
  /-- The remaining appetite is nonnegative. -/
  hH0 : 0 ≤ s.H
  /-- An active state has a strict-ancestor position. -/
  hactive : s.stopped = false → IsStrictAncestor T.root s.B s.L
  /-- An active state targets a leaf. -/
  hleaf : s.stopped = false → RealTree.IsLeaf s.L
  /-- An active state has remaining appetite at most the mass of its current side. -/
  hHle : s.stopped = false → s.H ≤ T.mass (side s.B s.L)

/-- The initial state is good. -/
theorem pacGood_init {T : RoutedTree X} (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    PacGood T (T.pacState h 0) := by
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro _
    simpa [RoutedTree.pacState_zero] using root_strictAncestor_initialTarget hT
  · intro _
    simpa [RoutedTree.pacState_zero] using hT.initialTarget_leaf.1
  · intro _
    simp only [RoutedTree.pacState_zero_B, RoutedTree.pacState_zero_L,
      RoutedTree.pacState_zero_H]
    rw [mass_side_root_initialTarget hT]
    exact h1

/-- One Pac-Man step preserves the state invariant. -/
theorem pacStep_good {T : RoutedTree X} (hT : T.IsGood) {s : PacState X} (hs : PacGood T s) :
    PacGood T (T.pacStep s) := by
  by_cases hstop : s.stopped = true
  · have hstep : T.pacStep s = {s with meal := 0} := RoutedTree.pacStep_stopped T s hstop
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hstep] using hs.hH0
    · intro hact
      rw [hstep] at hact
      simp [hstop] at hact
    · intro hact
      rw [hstep] at hact
      simp [hstop] at hact
    · intro hact
      rw [hstep] at hact
      simp [hstop] at hact
  · have hs_active : s.stopped = false := Bool.eq_false_iff.mpr hstop
    let B' := T.firstCrossing s.B s.L s.H
    let m : ℝ := ((T.ν : Measure X) (side B' s.L)).toReal
    let H' := s.H - m
    have hm_eq : m = T.mass (side B' s.L) := rfl
    have hB'mem : B' ∈ RealTree.segment s.B s.L :=
      firstCrossing_mem_segment hT s.B s.L hs.hH0
    have hB'mass : m ≤ s.H := by
      rw [hm_eq]
      exact firstCrossing_mass_le hT s.B s.L hs.hH0
    have hH'0 : 0 ≤ H' := by
      dsimp [H']
      linarith
    by_cases hH'zero : H' = 0
    · have hstep : T.pacStep s = ⟨B', s.L, 0,
          (T.ν : Measure X) (side B' s.L), true⟩ := by
        simp [RoutedTree.pacStep, hs_active, B', m, H', hH'zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hstep]
      · intro hact; simp [hstep] at hact
      · intro hact; simp [hstep] at hact
      · intro hact; simp [hstep] at hact
    · have hH'pos : 0 < H' := lt_of_le_of_ne hH'0 (Ne.symm hH'zero)
      have hB'lt : m < s.H := by
        dsimp [H'] at hH'pos
        linarith
      have hB'_branch : IsBranchpoint B' := by
        refine firstCrossing_isBranchpoint_of_mass_lt hT (hs.hactive hs_active)
          (hs.hleaf hs_active) hs.hH0 (hs.hHle hs_active) ?_
        rw [← hm_eq]
        exact hB'lt
      have hB'ne_sB : B' ≠ s.B := by
        intro h
        have hle : s.H ≤ m := by
          rw [hm_eq, h]
          exact hs.hHle hs_active
        linarith
      have hB'ne_root : B' ≠ T.root := by
        intro h
        have hdeg3 : RealTree.degree T.root = 3 :=
          (isBranchpoint_iff_degree_eq_three hT.binary T.root).mp (h ▸ hB'_branch)
        norm_num [hT.root_degree] at hdeg3
      have hstrict : IsStrictAncestor T.root B' s.L := by
        have hB'L : B' ∈ RealTree.segment T.root s.L :=
          mem_segment_of_mem_segment_right (hs.hactive hs_active).1 hB'mem
        refine ⟨hB'L, ?_⟩
        intro hB'L_eq
        have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
        have hdeg1 : RealTree.degree s.L = 1 :=
          (@isLeaf_iff_degree_eq_one X _ hT.tree hnt s.L).mp (hs.hleaf hs_active)
        have hdeg3 : RealTree.degree s.L = 3 :=
          (isBranchpoint_iff_degree_eq_three hT.binary s.L).mp (hB'L_eq ▸ hB'_branch)
        norm_num [hdeg1] at hdeg3
      let L' := T.Λ (oppSide T.root B' s.L)
      have hside_image := hT.side_image B' s.L hB'_branch hstrict
      have hL'leaf : RealTree.IsLeaf L' := hside_image.2.2.2
      have hL'opp : L' ∈ oppSide T.root B' s.L \ {B'} := hside_image.2.2.1
      have hB'L' : IsStrictAncestor T.root B' L' := by
        refine ⟨oppSide_subset_descendants T.root B' s.L hL'opp.1, fun h => hL'opp.2 h.symm⟩
      have hq := ((firstCrossing_eq_iff hT (hs.hactive hs_active).1 hB'mem hs.hH0
        (hs.hHle hs_active)).mp rfl).2
      have hq' : s.H ≤ T.mass (descendants T.root B') := by
        simpa [RoutedTree.crossingUpper, hB'ne_sB] using hq
      have hL'_not_side : L' ∉ side B' s.L := by
        have hmem := hL'opp.1
        simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
        rcases hmem with h | ⟨_, hnot⟩
        · exact (hL'opp.2 h).elim
        · exact hnot
      have hdesc_union := descendants_eq_side_union hT.tree hT.binary hB'ne_root hB'_branch
        hstrict hB'L' hL'_not_side
      have hdesc_inter := side_inter_side hT.tree hT.binary hB'ne_root hB'_branch
        hstrict hB'L' hL'_not_side
      have hmass_desc : T.mass (descendants T.root B') =
          T.mass (side B' s.L) + T.mass (side B' L') := by
        rw [hdesc_union]
        exact mass_union_of_inter_subset_singleton hT
          ((side_closed hT.tree hB'L').measurableSet) (by rw [hdesc_inter])
      have hHstep_le : H' ≤ T.mass (side B' L') := by
        have hq'' : s.H ≤ T.mass (side B' s.L) + T.mass (side B' L') := by
          rw [← hmass_desc]
          exact hq'
        dsimp [H']
        rw [hm_eq]
        simp only [RoutedTree.mass] at hq'' ⊢
        linarith
      have hstep : T.pacStep s = ⟨B', L', H',
          (T.ν : Measure X) (side B' s.L), false⟩ := by
        simp [RoutedTree.pacStep, hs_active, B', m, H', L', hH'zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hstep]
        exact le_of_lt hH'pos
      · intro _
        simpa [hstep] using hB'L'
      · intro _
        simpa [hstep] using hL'leaf
      · intro _
        simpa [hstep] using hHstep_le

/-- Every Pac-Man state is good. -/
theorem pacState_good {T : RoutedTree X} (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∀ n : ℕ, PacGood T (T.pacState h n)
  | 0 => by simpa [RoutedTree.pacState_zero] using pacGood_init hT h0 h1
  | n + 1 => by
      rw [RoutedTree.pacState_succ]
      exact pacStep_good hT (pacState_good hT h0 h1 n)

/-! ### Step specifications and monotonicity of the appetite -/

theorem pacState_H_nonneg {T : RoutedTree X} (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (n : ℕ) : 0 ≤ (T.pacState h n).H :=
  (pacState_good hT h0 h1 n).hH0

theorem pacState_H_antitone {T : RoutedTree X} (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Antitone (fun n => (T.pacState h n).H) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  have hgood := pacState_good hT h0 h1 n
  by_cases hstop : (T.pacState h n).stopped = true
  · rw [T.pacState_succ_of_stopped h n hstop]
  · have hfalse : (T.pacState h n).stopped = false := Bool.eq_false_iff.mpr hstop
    let s := T.pacState h n
    change (T.pacStep s).H ≤ s.H
    rw [RoutedTree.pacStep_of_not_stopped T s hfalse]
    dsimp only
    split_ifs with hH'
    · exact hgood.hH0
    · dsimp only
      have hnonneg : 0 ≤ ((T.ν : Measure X) (side (T.firstCrossing s.B s.L s.H) s.L)).toReal :=
        ENNReal.toReal_nonneg
      linarith

omit [BorelSpace X] in
/-- Position update at an active Pac-Man state. -/
theorem pacState_succ_B {T : RoutedTree X} {h : ℝ} {n : ℕ}
    (hact : (T.pacState h n).stopped = false) :
    (T.pacState h (n + 1)).B =
      T.firstCrossing (T.pacState h n).B (T.pacState h n).L (T.pacState h n).H := by
  rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped T _ hact]
  dsimp only
  split_ifs <;> rfl

omit [BorelSpace X] in
/-- Meal update at an active Pac-Man state. -/
theorem pacState_succ_meal {T : RoutedTree X} {h : ℝ} {n : ℕ}
    (hact : (T.pacState h n).stopped = false) :
    (T.pacState h (n + 1)).meal =
      (T.ν : Measure X) (side (T.firstCrossing (T.pacState h n).B (T.pacState h n).L
        (T.pacState h n).H) (T.pacState h n).L) := by
  rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped T _ hact]
  dsimp only
  split_ifs <;> rfl

omit [BorelSpace X] in
/-- Appetite update at an active Pac-Man state. -/
theorem pacState_succ_H {T : RoutedTree X} {h : ℝ} {n : ℕ}
    (hact : (T.pacState h n).stopped = false) :
    (T.pacState h (n + 1)).H =
      (T.pacState h n).H - ((T.ν : Measure X) (side (T.firstCrossing (T.pacState h n).B
        (T.pacState h n).L (T.pacState h n).H) (T.pacState h n).L)).toReal := by
  rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped T _ hact]
  dsimp only
  split_ifs with hH
  · simp [hH]
  · rfl

omit [BorelSpace X] in
/-- Stopping criterion at an active Pac-Man state. -/
theorem pacState_succ_stopped_iff {T : RoutedTree X} {h : ℝ} {n : ℕ}
    (hact : (T.pacState h n).stopped = false) :
    (T.pacState h (n + 1)).stopped = true ↔
      (T.pacState h n).H - ((T.ν : Measure X) (side (T.firstCrossing (T.pacState h n).B
        (T.pacState h n).L (T.pacState h n).H) (T.pacState h n).L)).toReal = 0 := by
  rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped T _ hact]
  dsimp only
  split_ifs with hH
  · simp [hH]
  · simp [hH]

/-- The position of a non-stopping successor state is a branchpoint. -/
theorem pacState_succ_B_isBranchpoint_of_not_stopped {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ}
    (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    IsBranchpoint (T.pacState h (n + 1)).B := by
  have hgood := pacState_good hT h0 h1 n
  have hne : (T.pacState h n).H -
      ((T.ν : Measure X) (side (T.firstCrossing (T.pacState h n).B (T.pacState h n).L
        (T.pacState h n).H) (T.pacState h n).L)).toReal ≠ 0 := by
    intro h0
    have htrue := (pacState_succ_stopped_iff hact).mpr h0
    rw [hact'] at htrue
    exact Bool.noConfusion htrue
  have hne' : (T.pacState h n).H -
      T.mass (side (T.firstCrossing (T.pacState h n).B (T.pacState h n).L
        (T.pacState h n).H) (T.pacState h n).L) ≠ 0 := by
    simpa only [mass_eq_toReal] using hne
  have hbr := firstCrossing_isBranchpoint_of_sub_ne_zero hT (hgood.hactive hact)
    (hgood.hleaf hact) hgood.hH0 (hgood.hHle hact) hne'
  rwa [pacState_succ_B hact]

/-- The position of a non-stopping successor state is a strict ancestor of the old target. -/
theorem pacState_succ_B_strictAncestor_oldL {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ}
    (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    IsStrictAncestor T.root (T.pacState h (n + 1)).B (T.pacState h n).L := by
  have hgood := pacState_good hT h0 h1 n
  have hbr := pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1 hact hact'
  have hBmem : (T.pacState h (n + 1)).B ∈ RealTree.segment (T.pacState h n).B (T.pacState h n).L := by
    rw [pacState_succ_B hact]
    exact firstCrossing_mem_segment hT _ _ hgood.hH0
  have hB'L : (T.pacState h (n + 1)).B ∈ RealTree.segment T.root (T.pacState h n).L :=
    mem_segment_of_mem_segment_right (hgood.hactive hact).1 hBmem
  refine ⟨hB'L, ?_⟩
  intro hEq
  have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
  have hdeg1 : RealTree.degree (T.pacState h n).L = 1 :=
    (@isLeaf_iff_degree_eq_one X _ hT.tree hnt (T.pacState h n).L).mp (hgood.hleaf hact)
  have hdeg3 : RealTree.degree (T.pacState h n).L = 3 :=
    (isBranchpoint_iff_degree_eq_three hT.binary (T.pacState h n).L).mp (hEq ▸ hbr)
  norm_num [hdeg1] at hdeg3

omit [BorelSpace X] in
/-- The new target of a non-stopping step is a side image at a branchpoint on an opposite
side. -/
theorem pacState_succ_L_eq_Λ_oppSide {T : RoutedTree X} {h : ℝ} {n : ℕ}
    (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    (T.pacState h (n + 1)).L =
      T.Λ (oppSide T.root (T.pacState h (n + 1)).B (T.pacState h n).L) := by
  have hB := pacState_succ_B hact
  rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped T _ hact]
  dsimp only
  split_ifs with hH
  · exfalso
    have htrue := (pacState_succ_stopped_iff hact).mpr hH
    rw [hact'] at htrue
    exact Bool.noConfusion htrue
  · rfl

/-- Membership of the new target in the opposite side. -/
theorem pacState_succ_L_mem_oppSide {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ}
    (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    (T.pacState h (n + 1)).L ∈
      oppSide T.root (T.pacState h (n + 1)).B (T.pacState h n).L \
        {(T.pacState h (n + 1)).B} := by
  have hbr := pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1 hact hact'
  have hstrict := pacState_succ_B_strictAncestor_oldL hT h0 h1 hact hact'
  have hL := pacState_succ_L_eq_Λ_oppSide hact hact'
  rw [hL]
  exact (hT.side_image _ _ hbr hstrict).2.2.1

/-- The new target of a non-stopping step is a leaf. -/
theorem pacState_succ_L_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ}
    (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    RealTree.IsLeaf (T.pacState h (n + 1)).L := by
  have hbr := pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1 hact hact'
  have hstrict := pacState_succ_B_strictAncestor_oldL hT h0 h1 hact hact'
  have hL := pacState_succ_L_eq_Λ_oppSide hact hact'
  rw [hL]
  exact (hT.side_image _ _ hbr hstrict).2.2.2

/-- The new position is a strict ancestor of the new target. -/
theorem pacState_succ_B_lt_L {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ}
    (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    IsStrictAncestor T.root (T.pacState h (n + 1)).B (T.pacState h (n + 1)).L := by
  have hmem := pacState_succ_L_mem_oppSide hT h0 h1 hact hact'
  refine ⟨oppSide_subset_descendants T.root _ _ hmem.1, fun h => hmem.2 h.symm⟩

/-- An active successor position differs from the previous position. -/
theorem pacState_succ_B_ne_of_not_stopped {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ}
    (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    (T.pacState h (n + 1)).B ≠ (T.pacState h n).B := by
  intro hEq
  have hgood := pacState_good hT h0 h1 n
  have hHpos : 0 < (T.pacState h (n + 1)).H := by
    have hH0 := pacState_H_nonneg hT h0 h1 (n + 1)
    have hne : (T.pacState h (n + 1)).H ≠ 0 := by
      intro hzero
      have hstopped : (T.pacState h (n + 1)).stopped = true := by
        apply (pacState_succ_stopped_iff hact).mpr
        rw [← pacState_succ_H hact]
        exact hzero
      rw [hact'] at hstopped
      exact Bool.noConfusion hstopped
    exact lt_of_le_of_ne hH0 (Ne.symm hne)
  have hmass : T.mass (side (T.pacState h (n + 1)).B (T.pacState h n).L) ≤ (T.pacState h n).H := by
    have h := firstCrossing_mass_le hT (T.pacState h n).B (T.pacState h n).L hgood.hH0
    rw [pacState_succ_B hact]
    exact h
  have hle : (T.pacState h n).H ≤ T.mass (side (T.pacState h (n + 1)).B (T.pacState h n).L) := by
    rw [hEq]
    exact hgood.hHle hact
  have hHeq : (T.pacState h (n + 1)).H =
      (T.pacState h n).H - T.mass (side (T.pacState h (n + 1)).B (T.pacState h n).L) := by
    rw [pacState_succ_H hact, pacState_succ_B hact]
    rfl
  linarith

/-- At an active step the next remaining side is the opposite side. -/
theorem side_eq_oppSide_of_pacState {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {k : ℕ}
    (hact : (T.pacState h k).stopped = false)
    (hact' : (T.pacState h (k + 1)).stopped = false) :
    side (T.pacState h (k + 1)).B (T.pacState h (k + 1)).L =
      oppSide T.root (T.pacState h (k + 1)).B (T.pacState h k).L := by
  have hbr := pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1 hact hact'
  have hstrict := pacState_succ_B_strictAncestor_oldL hT h0 h1 hact hact'
  have hB'L' := pacState_succ_B_lt_L hT h0 h1 hact hact'
  have hmem := pacState_succ_L_mem_oppSide hT h0 h1 hact hact'
  have hsep : (T.pacState h (k + 1)).L ∉ side (T.pacState h (k + 1)).B (T.pacState h k).L := by
    have h := hmem.1
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at h
    rcases h with h | ⟨_, hnot⟩
    · exact (hmem.2 h).elim
    · exact hnot
  have hne_root : (T.pacState h (k + 1)).B ≠ T.root := by
    intro hEq
    have hdeg3 : RealTree.degree T.root = 3 :=
      (isBranchpoint_iff_degree_eq_three hT.binary T.root).mp (hEq ▸ hbr)
    norm_num [hT.root_degree] at hdeg3
  exact (oppSide_eq_side hT.tree hT.binary hne_root hbr hstrict hB'L' hsep).symm

/-- The remaining sides `side B_k L_k` are nested for `k ≥ i` whenever state `i` is active. -/
theorem pacState_remaining_side_subset_of_le {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {i k : ℕ} (hik : i ≤ k) :
    side (T.pacState h k).B (T.pacState h k).L ⊆
      side (T.pacState h i).B (T.pacState h i).L := by
  induction k, hik using Nat.le_induction with
  | base => exact subset_rfl
  | succ k hik ih =>
      by_cases hstop : (T.pacState h k).stopped = true
      · have hsucc := T.pacState_succ_of_stopped h k hstop
        intro z hz
        rw [hsucc] at hz
        exact ih (by simpa using hz)
      · have hactk : (T.pacState h k).stopped = false := Bool.eq_false_iff.mpr hstop
        by_cases hstop' : (T.pacState h (k + 1)).stopped = true
        · have hH' := (pacState_succ_stopped_iff hactk).mp hstop'
          have hBmem : (T.pacState h (k + 1)).B ∈
              RealTree.segment (T.pacState h k).B (T.pacState h k).L := by
            rw [pacState_succ_B hactk]
            exact firstCrossing_mem_segment hT _ _ (pacState_good hT h0 h1 k).hH0
          have hL : (T.pacState h (k + 1)).L = (T.pacState h k).L := by
            rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped T _ hactk]
            dsimp only
            simp [hH']
          intro z hz
          rw [hL] at hz
          exact ih (side_subset_side_of_mem_segment hT.tree hBmem hz)
        · have hactk' : (T.pacState h (k + 1)).stopped = false := Bool.eq_false_iff.mpr hstop'
          have hside := side_eq_oppSide_of_pacState hT h0 h1 hactk hactk'
          have hsub_desc : side (T.pacState h (k + 1)).B (T.pacState h (k + 1)).L ⊆
              descendants T.root (T.pacState h (k + 1)).B := by
            rw [hside]
            exact oppSide_subset_descendants _ _ _
          have hBmem : (T.pacState h (k + 1)).B ∈
              RealTree.segment (T.pacState h k).B (T.pacState h k).L := by
            rw [pacState_succ_B hactk]
            exact firstCrossing_mem_segment hT _ _ (pacState_good hT h0 h1 k).hH0
          have hBk_lt : IsStrictAncestor T.root (T.pacState h k).B (T.pacState h (k + 1)).B := by
            have hxm : (T.pacState h k).B ∈ RealTree.segment T.root (T.pacState h k).L :=
              ((pacState_good hT h0 h1 k).hactive hactk).1
            refine ⟨mem_segment_of_mem_segment_left_of_mid hxm hBmem, ?_⟩
            exact (pacState_succ_B_ne_of_not_stopped hT h0 h1 hactk hactk').symm
          have hBk1_Lk : IsAncestor T.root (T.pacState h (k + 1)).B (T.pacState h k).L :=
            (pacState_succ_B_strictAncestor_oldL hT h0 h1 hactk hactk').1
          have hsub := descendants_subset_side_of_isStrictAncestor hT.tree hBk_lt hBk1_Lk
          intro z hz
          exact ih (hsub (hsub_desc hz))

/-- The meal sides are nested: for `1 ≤ i < j`, the `j`-th meal side is contained in the
remaining side above `B_i` after the `i`-th meal. -/
theorem pacState_meal_sides_subset {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    side (T.pacState h j).B (T.pacState h (j - 1)).L ⊆
      side (T.pacState h i).B (T.pacState h i).L := by
  have hj : 1 ≤ j := le_trans hi (le_of_lt hij)
  have hk : i ≤ j - 1 := by omega
  have hstep : side (T.pacState h j).B (T.pacState h (j - 1)).L ⊆
      side (T.pacState h (j - 1)).B (T.pacState h (j - 1)).L := by
    apply side_subset_side_of_mem_segment hT.tree
    have hpred : j - 1 + 1 = j := Nat.sub_add_cancel hj
    by_cases hstop : (T.pacState h (j - 1)).stopped = true
    · have hsucc := T.pacState_succ_of_stopped h (j - 1) hstop
      have hBeq : (T.pacState h j).B = (T.pacState h (j - 1)).B := by
        rw [← hpred, hsucc]
        simp
      exact hBeq ▸ RealTree.left_mem_segment _ _
    · have hactive : (T.pacState h (j - 1)).stopped = false := Bool.eq_false_iff.mpr hstop
      have hB : (T.pacState h j).B = T.firstCrossing (T.pacState h (j - 1)).B
          (T.pacState h (j - 1)).L (T.pacState h (j - 1)).H := by
        rw [← hpred]
        exact pacState_succ_B hactive
      rw [hB]
      exact firstCrossing_mem_segment hT _ _ (pacState_good hT h0 h1 (j - 1)).hH0
  exact hstep.trans (pacState_remaining_side_subset_of_le hT h0 h1 hk)

/-- Distinct meal sides meet only at the earlier position. -/
theorem pacState_meal_sides_inter_subset_singleton {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hact : (T.pacState h i).stopped = false) :
    side (T.pacState h i).B (T.pacState h (i - 1)).L ∩
      side (T.pacState h j).B (T.pacState h (j - 1)).L ⊆ {(T.pacState h i).B} := by
  have hsub := pacState_meal_sides_subset hT h0 h1 hi hij
  have hpred : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hact_pred : (T.pacState h (i - 1)).stopped = false := by
    cases hval : (T.pacState h (i - 1)).stopped
    · rfl
    · exfalso
      have htrue : (T.pacState h i).stopped = true := by
        rw [← hpred, T.pacState_succ_of_stopped h (i - 1) hval]
        simpa using hval
      rw [hact] at htrue
      exact Bool.noConfusion htrue
  have hside_i := side_eq_oppSide_of_pacState hT h0 h1 hact_pred (by rw [hpred]; exact hact)
  rw [hpred] at hside_i
  have hinter : side (T.pacState h i).B (T.pacState h (i - 1)).L ∩
      side (T.pacState h i).B (T.pacState h i).L ⊆ {(T.pacState h i).B} := by
    rw [hside_i]
    intro z hz
    simp only [Set.mem_inter_iff, oppSide, mem_insert_iff, Set.mem_sdiff] at hz
    rcases hz with ⟨hz_side, hz_opp⟩
    rcases hz_opp with hzx | ⟨_, hz_not_side⟩
    · exact mem_singleton_iff.mpr hzx
    · exact (hz_not_side hz_side).elim
  intro z hz
  exact hinter ⟨hz.1, hsub hz.2⟩

/-- Distinct meal sides have additive real mass. -/
theorem pacState_meal_sides_mass_add {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hact : (T.pacState h i).stopped = false) :
    T.mass (side (T.pacState h i).B (T.pacState h (i - 1)).L ∪
      side (T.pacState h j).B (T.pacState h (j - 1)).L) =
    T.mass (side (T.pacState h i).B (T.pacState h (i - 1)).L) +
      T.mass (side (T.pacState h j).B (T.pacState h (j - 1)).L) :=
  mass_union_of_inter_subset_singleton hT (measurableSet_side hT.tree _ _)
    (pacState_meal_sides_inter_subset_singleton hT h0 h1 hi hij hact)

/-- Positivity of the lower fibre endpoint at a strict ancestor of a leaf. -/
theorem crossingLower_pos {T : RoutedTree X} (hT : T.IsGood) {x L : X}
    (hxL : IsStrictAncestor T.root x L) : 0 < T.crossingLower L x := by
  rw [crossingLower_def]
  exact mass_side_pos_of_isStrictAncestor hT hxL

/-- At `x ≠ b` on the spine, the fibre is nondegenerate exactly at branchpoints. -/
theorem crossingLower_lt_crossingUpper_iff_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {b L x : X} (hbL : IsStrictAncestor T.root b L) (hL : RealTree.IsLeaf L)
    (hx : x ∈ RealTree.segment b L) (hxb : x ≠ b) :
    T.crossingLower L x < T.crossingUpper b L x ↔ IsBranchpoint x := by
  constructor
  · intro hlt
    by_contra hnb
    have heq := crossingUpper_eq_crossingLower_of_not_isBranchpoint hT hbL hL hx hnb
    linarith
  · intro hbranch
    have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
    have hx_ne_L : x ≠ L := by
      intro hEq
      have hdeg3 : RealTree.degree L = 3 :=
        (isBranchpoint_iff_degree_eq_three hT.binary L).mp (hEq ▸ hbranch)
      have hdeg1 : RealTree.degree L = 1 :=
        (@isLeaf_iff_degree_eq_one X _ hT.tree hnt L).mp hL
      norm_num [hdeg1] at hdeg3
    have hx_ne_root : x ≠ T.root := by
      intro hEq
      have hdeg3 : RealTree.degree T.root = 3 :=
        (isBranchpoint_iff_degree_eq_three hT.binary T.root).mp (hEq ▸ hbranch)
      norm_num [hT.root_degree] at hdeg3
    have hx_rL : x ∈ RealTree.segment T.root L := mem_segment_of_mem_segment_right hbL.1 hx
    have hxL_strict : IsStrictAncestor T.root x L := ⟨hx_rL, hx_ne_L⟩
    let L' := T.Λ (oppSide T.root x L)
    have hside := hT.side_image x L hbranch hxL_strict
    have hL'opp : L' ∈ oppSide T.root x L \ {x} := hside.2.2.1
    have hxL' : IsStrictAncestor T.root x L' := by
      refine ⟨oppSide_subset_descendants T.root x L hL'opp.1, fun h => hL'opp.2 h.symm⟩
    have hL'_not_side : L' ∉ side x L := by
      have h := hL'opp.1
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at h
      rcases h with h | ⟨_, hnot⟩
      · exact (hL'opp.2 h).elim
      · exact hnot
    have hdesc_union := descendants_eq_side_union hT.tree hT.binary hx_ne_root hbranch
      hxL_strict hxL' hL'_not_side
    have hdesc_inter := side_inter_side hT.tree hT.binary hx_ne_root hbranch
      hxL_strict hxL' hL'_not_side
    have hmass_desc : T.mass (descendants T.root x) =
        T.mass (side x L) + T.mass (side x L') := by
      rw [hdesc_union]
      exact mass_union_of_inter_subset_singleton hT (measurableSet_side hT.tree x L')
        (by rw [hdesc_inter])
    have hpos : 0 < T.mass (side x L') :=
      mass_side_pos_of_isStrictAncestor hT hxL'
    rw [crossingLower_def, crossingUpper_of_ne hxb, hmass_desc]
    linarith

end PacManInvariants

end PacManCrossing

end AdditiveCoalescentCoupling
