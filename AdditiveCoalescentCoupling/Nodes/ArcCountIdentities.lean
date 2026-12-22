module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawArcs

/-!
# Elementary arc-count identities (Node R1d, Theorem 4.2)

For a fixed cut-rain source `(f, u, p)` with CRT `X = CRT f` and rain measure
`R = rainMeasure f u p`, write `N q x y = R (Icc 0 q ×ˢ ⟦x, y⟧)` for the rain count on the
closed arc `⟦x, y⟧` through time `q ≥ 0`. This file proves the deterministic counting
identities used in the count recovery of Theorem 4.2: triangle inequality, splitting at an
uncut point, endpoint replacement through a zero-count arc, symmetry, and monotonicity in time.
The bridge `arcCount_markTime_eq_N` identifies `N` at the marks with the library count
`arcCount` at the coding times.
-/

@[expose] public section

open MeasureTheory Set
open BGW.ContinuumTrees BGW.Fragmentation BGW.Fragmentation.BrownianCutDistanceLaw
open scoped unitInterval NNReal ENNReal

namespace AdditiveCoalescentCoupling.ArcCountIdentities

section FixedData

variable (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)

/-- The rain count `N_q(x,y) = R([0,q] × ⟦x,y⟧)` on the closed arc from `x` to `y` through time
`q`. The time strip is `Icc 0 q` in `ℝ≥0` (equivalently `Iic q`, matching `observe` and
`arcStrip` at nonnegative times). -/
noncomputable def N (q : ℝ≥0) (x y : CRT f) : ℝ≥0∞ :=
  rainMeasure f u p (Icc 0 q ×ˢ RealTree.segment x y)

/-- The closed subsegments of `⟦x, y⟧` cut at an intermediate point `z` meet in `{z}`. -/
private theorem segment_inter_split_eq_singleton {X : Type*} [MetricSpace X] {x y z : X}
    (hz : z ∈ RealTree.segment x y) :
    RealTree.segment x z ∩ RealTree.segment z y = {z} := by
  ext w
  constructor
  · intro hw
    rw [mem_singleton_iff]
    rw [mem_inter_iff, RealTree.mem_segment_iff, RealTree.mem_segment_iff] at hw
    rw [RealTree.mem_segment_iff] at hz
    have hw2 : dist w z + dist w y = dist z y := by
      rw [dist_comm w z]
      exact hw.2
    have htri : dist x y ≤ dist x w + dist w y := dist_triangle x w y
    have h0 : dist w z = 0 := by
      linarith [dist_nonneg (x := w) (y := z)]
    exact dist_eq_zero.mp h0
  · intro hw
    rw [mem_singleton_iff] at hw
    rw [hw]
    exact ⟨RealTree.right_mem_segment x z, RealTree.left_mem_segment z y⟩

/-- A degenerate closed arc `⟦x, x⟧` is the singleton `{x}`. -/
private theorem segment_self_eq_singleton {X : Type*} [MetricSpace X] (x : X) :
    RealTree.segment x x = {x} := by
  ext y
  rw [mem_singleton_iff]
  constructor
  · intro hy
    rw [RealTree.mem_segment_iff, dist_self] at hy
    have h0 : dist x y = 0 := by
      linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := x)]
    exact (dist_eq_zero.mp h0).symm
  · intro hy
    rw [hy]
    exact RealTree.right_mem_segment x x

/-- An uncut point at time `q` supports no rain in its time strip. -/
private theorem N_self_eq_zero {q : ℝ≥0} {z : CRT f}
    (hu : z ∉ cutSet f u p (q : ℝ)) :
    N f u p q z z = 0 := by
  unfold N
  rw [segment_self_eq_singleton]
  have hset : Icc (0 : ℝ≥0) q ×ˢ ({z} : Set (CRT f)) =
      {r : ℝ≥0 × CRT f | (r.1 : ℝ) ≤ (q : ℝ) ∧ r.2 = z} := by
    ext r
    simp only [mem_prod, mem_Icc, mem_singleton_iff, mem_ofPred_eq, zero_le, true_and,
      NNReal.coe_le_coe]
  rw [hset]
  by_contra hne
  exact hu ((mem_geometricRain_iff (Coding.fourPoint (codedExcursion f))
    (fun a b => (Coding.isRealTree (codedExcursion f) a b).1)
    (codedMarks f u) p (q : ℝ) z).mpr hne)

/-- Triangle inequality for arc counts: `N_q(x,y) ≤ N_q(x,z) + N_q(z,y)`. -/
theorem arcCount_triangle (q : ℝ≥0) (x y z : CRT f) :
    N f u p q x y ≤ N f u p q x z + N f u p q z y := by
  unfold N
  have hsub : RealTree.segment x y ⊆ RealTree.segment x z ∪ RealTree.segment z y :=
    segment_subset_union (Coding.isRealTree (codedExcursion f)) x y z
  have hprod : Icc (0 : ℝ≥0) q ×ˢ RealTree.segment x y ⊆
      (Icc (0 : ℝ≥0) q ×ˢ RealTree.segment x z) ∪
        (Icc (0 : ℝ≥0) q ×ˢ RealTree.segment z y) := by
    intro r hr
    rcases hsub hr.2 with h | h
    · exact Or.inl ⟨hr.1, h⟩
    · exact Or.inr ⟨hr.1, h⟩
  exact (measure_mono hprod).trans (measure_union_le _ _)

/-- Symmetry of the arc count: `N_q(x,y) = N_q(y,x)`. -/
theorem arcCount_symm (q : ℝ≥0) (x y : CRT f) :
    N f u p q x y = N f u p q y x := by
  unfold N
  rw [RealTree.segment_comm x y]

/-- Monotonicity of the arc count in the time horizon. -/
theorem arcCount_mono {q r : ℝ≥0} (hqr : q ≤ r) (x y : CRT f) :
    N f u p q x y ≤ N f u p r x y := by
  unfold N
  apply measure_mono
  rintro ⟨t, w⟩ ⟨ht, hw⟩
  exact ⟨⟨ht.1, ht.2.trans hqr⟩, hw⟩

/-- Splitting an arc count at an uncut intermediate point `z ∈ ⟦x, y⟧`: the two closed
subsegments meet in `{z}`, whose time strip has zero rain mass because `z ∉ cutSet f u p q`. -/
theorem arcCount_split {q : ℝ≥0} {x y z : CRT f}
    (hz : z ∈ RealTree.segment x y) (hu : z ∉ cutSet f u p (q : ℝ)) :
    N f u p q x y = N f u p q x z + N f u p q z y := by
  have hsplit : RealTree.segment x y = RealTree.segment x z ∪ RealTree.segment z y :=
    segment_split (Coding.isRealTree (codedExcursion f)) hz
  have hprod : Icc (0 : ℝ≥0) q ×ˢ RealTree.segment x y =
      (Icc (0 : ℝ≥0) q ×ˢ RealTree.segment x z) ∪
        (Icc (0 : ℝ≥0) q ×ˢ RealTree.segment z y) := by
    rw [hsplit, prod_union]
  have hmeas : MeasurableSet (Icc (0 : ℝ≥0) q ×ˢ RealTree.segment z y) :=
    measurableSet_Icc.prod (RealTree.measurableSet_segment z y)
  have hinter : (Icc (0 : ℝ≥0) q ×ˢ RealTree.segment x z) ∩
      (Icc (0 : ℝ≥0) q ×ˢ RealTree.segment z y) =
      Icc (0 : ℝ≥0) q ×ˢ ({z} : Set (CRT f)) := by
    have hseg : RealTree.segment x z ∩ RealTree.segment z y = {z} :=
      segment_inter_split_eq_singleton hz
    ext r
    constructor
    · rintro ⟨⟨hr1, hxz⟩, ⟨_, hzy⟩⟩
      refine ⟨hr1, ?_⟩
      have hmem : r.2 ∈ RealTree.segment x z ∩ RealTree.segment z y := ⟨hxz, hzy⟩
      rwa [hseg, mem_singleton_iff] at hmem
    · rintro ⟨hr1, hz'⟩
      rw [mem_singleton_iff] at hz'
      subst hz'
      exact ⟨⟨hr1, RealTree.right_mem_segment x r.2⟩,
        ⟨hr1, RealTree.left_mem_segment r.2 y⟩⟩
  have hzero : rainMeasure f u p (Icc (0 : ℝ≥0) q ×ˢ ({z} : Set (CRT f))) = 0 := by
    have hzz := N_self_eq_zero f u p hu
    unfold N at hzz
    rwa [segment_self_eq_singleton] at hzz
  unfold N
  have h := measure_union_add_inter (μ := rainMeasure f u p)
    (s := Icc (0 : ℝ≥0) q ×ˢ RealTree.segment x z)
    (t := Icc (0 : ℝ≥0) q ×ˢ RealTree.segment z y) hmeas
  rw [← hprod, hinter, hzero, add_zero] at h
  exact h

/-- Replacing a left endpoint along a zero-count arc does not change the arc count. -/
theorem arcCount_congr_left {q : ℝ≥0} {x x' y : CRT f}
    (h : N f u p q x x' = 0) :
    N f u p q x y = N f u p q x' y := by
  apply le_antisymm
  · calc N f u p q x y ≤ N f u p q x x' + N f u p q x' y :=
        arcCount_triangle f u p q x y x'
      _ = N f u p q x' y := by rw [h, zero_add]
  · calc N f u p q x' y ≤ N f u p q x' x + N f u p q x y :=
        arcCount_triangle f u p q x' y x
      _ = N f u p q x y := by
        rw [arcCount_symm f u p q x' x, h, zero_add]

/-- Replacing a right endpoint along a zero-count arc does not change the arc count. -/
theorem arcCount_congr_right {q : ℝ≥0} {x y y' : CRT f}
    (h : N f u p q y y' = 0) :
    N f u p q x y = N f u p q x y' := by
  apply le_antisymm
  · calc N f u p q x y ≤ N f u p q x y' + N f u p q y' y :=
        arcCount_triangle f u p q x y y'
      _ = N f u p q x y' := by
        rw [arcCount_symm f u p q y' y, h, add_zero]
  · calc N f u p q x y' ≤ N f u p q x y + N f u p q y y' :=
        arcCount_triangle f u p q x y' y
      _ = N f u p q x y := by rw [h, add_zero]

/-- The arc count `N` at the marks equals the library count `arcCount` at the coding times. -/
theorem arcCount_markTime_eq_N (i j : ℕ) (q : ℚ≥0) :
    arcCount f u p (markTime u i) (markTime u j) (q : ℝ) =
      N f u p (q : ℝ≥0) (crtMark f u i) (crtMark f u j) := by
  simp only [arcCount, N, rainMeasure, crtMark, projection_markTime]
  congr 1
  have hIcc : Icc (0 : ℝ≥0) (q : ℝ≥0) = Iic (q : ℝ≥0) := by
    ext t
    simp
  rw [hIcc]
  ext r
  simp only [arcStrip, mem_prod, mem_Iic, mem_ofPred_eq]
  norm_cast

end FixedData

end AdditiveCoalescentCoupling.ArcCountIdentities
