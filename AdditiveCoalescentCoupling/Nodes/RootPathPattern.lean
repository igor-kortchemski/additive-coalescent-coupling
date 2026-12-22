/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.LengthMeasure
public import BGW.ContinuumTrees.ReducedTree
public import Mathlib.Analysis.Matrix.Normed
public import BGW.Fragmentation.CayleyCutComparisonAuxGraph
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Root-path patterns and their lengths

For a finite rooted distance matrix, an index `a` and a finite pattern `A` of sampled indices,
we define the pattern length `rootPathPatternLength`. It is continuous in the matrix entries.
In a rooted real tree it equals the skeletal length of the set of points whose set of root paths
is exactly `A`. In a rooted finite tree whose edges have length `1 / √N`, it equals the number of
edges whose set of root paths is exactly `A`, divided by `√N`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace AdditiveCoalescentCoupling.Pattern

open BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure

noncomputable section

/-! ## The matrix formula and its continuity -/

/-- The root-based Gromov product `g_{ai}` of a rooted distance matrix with indices
`0, 1, ..., m`, where `0` is the root and `i.succ` is sample `i`. -/
def rootGromov {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (a i : Fin m) : ℝ :=
  (D 0 a.succ + D 0 i.succ - D a.succ i.succ) / 2

/-- The pattern length
`(min_{i ∈ A} g_{ai} - max ({0} ∪ {g_{aj} : j ∉ A}))_+`.
The fold defining the minimum starts at `g_{aa}`; when `a ∈ A` this is the minimum over `A`.
The fold defining the maximum attaches value `0` to every index in `A`, so it is
`max ({0} ∪ {g_{aj} : j ∉ A})`. -/
def rootPathPatternLength {m : ℕ}
    (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (A : Finset (Fin m)) (a : Fin m) : ℝ :=
  max 0 ((A.fold min (rootGromov D a a) (fun i => rootGromov D a i)) -
    (Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else rootGromov D a j)))

/-- For `a ∈ A`, the folded minimum agrees with the minimum over `A`. -/
theorem fold_min_eq_inf' {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (A : Finset (Fin m)) {a : Fin m} (ha : a ∈ A) :
    A.fold min (rootGromov D a a) (fun i => rootGromov D a i) =
      A.inf' ⟨a, ha⟩ (fun i => rootGromov D a i) := by
  apply le_antisymm
  · rw [Finset.fold_min_le]
    obtain ⟨i, hi, hinf⟩ := Finset.exists_mem_eq_inf' (s := A) ⟨a, ha⟩
      (fun i => rootGromov D a i)
    exact Or.inr ⟨i, hi, le_of_eq hinf.symm⟩
  · rw [Finset.le_fold_min]
    refine ⟨Finset.inf'_le _ ha, fun i hi => Finset.inf'_le _ hi⟩

/-- The maximum of `{0} ∪ {g_{aj} : j ∉ A}` is the folded maximum. -/
theorem fold_max_eq_max_outside {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (A : Finset (Fin m)) (a : Fin m) :
    (Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else rootGromov D a j)) =
      max 0 ((Finset.univ.filter (fun j => j ∉ A)).fold max 0
        (fun j => rootGromov D a j)) := by
  classical
  let L := Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else rootGromov D a j)
  let O := (Finset.univ.filter (fun j => j ∉ A)).fold max 0
    (fun j => rootGromov D a j)
  apply le_antisymm
  · refine (Finset.fold_max_le (c := max 0 O)).mpr ⟨le_max_left _ _, ?_⟩
    intro j _
    by_cases hj : j ∈ A
    · simp [hj]
    · simp only [hj, ite_false]
      exact (Finset.le_fold_max (c := rootGromov D a j)).mpr
        (Or.inr ⟨j, by simp [hj], le_rfl⟩) |>.trans (le_max_right _ _)
  · rw [max_le_iff]
    refine ⟨(Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl), ?_⟩
    refine (Finset.fold_max_le (c := L)).mpr ⟨?_, ?_⟩
    · exact (Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl)
    · intro j hj
      have hj' : j ∉ A := (Finset.mem_filter.mp hj).2
      exact (Finset.le_fold_max (c := rootGromov D a j)).mpr
        (Or.inr ⟨j, Finset.mem_univ _, by simp [hj']⟩)

private theorem continuous_finset_fold_max {ι β : Type*} [TopologicalSpace β]
    (s : Finset ι) (f : ι → β → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x : β => s.fold max 0 (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      have hfun : (fun x : β => (insert a s).fold max 0 (fun i => f i x)) =
          fun x => max (f a x) (s.fold max 0 (fun i => f i x)) := by
        funext x
        rw [Finset.fold_insert ha]
      rw [hfun]
      exact (hf a).max ih

private theorem continuous_finset_fold_min {ι β : Type*} [TopologicalSpace β]
    (s : Finset ι) (b : β → ℝ) (hb : Continuous b) (f : ι → β → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x : β => s.fold min (b x) (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
      have hfun : (fun x : β => (insert a s).fold min (b x) (fun i => f i x)) =
          fun x => min (f a x) (s.fold min (b x) (fun i => f i x)) := by
        funext x
        rw [Finset.fold_insert ha]
      rw [hfun]
      exact (hf a).min ih

/-- The root-based matrix Gromov product is continuous in the matrix entries. -/
theorem continuous_rootGromov {m : ℕ} (a i : Fin m) :
    Continuous (fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => rootGromov D a i) := by
  unfold rootGromov
  fun_prop

/-- The pattern length is continuous in all entries of the distance matrix, including where
the pattern disappears. -/
theorem continuous_rootPathPatternLength {m : ℕ} (A : Finset (Fin m)) (a : Fin m) :
    Continuous (fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      rootPathPatternLength D A a) := by
  unfold rootPathPatternLength
  apply Continuous.max continuous_const
  apply Continuous.sub
  · apply continuous_finset_fold_min
    · exact continuous_rootGromov a a
    · intro i
      exact continuous_rootGromov a i
  · apply continuous_finset_fold_max
    intro j
    by_cases hj : j ∈ A
    · simpa [hj] using (continuous_const : Continuous fun _ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => (0 : ℝ))
    · simpa [hj] using continuous_rootGromov (m := m) a j

/-! ## Real-tree geometry of root paths -/

/-- A rooted distance matrix obtained from a root `ρ` and `m` sample points. -/
def rootedDistanceMatrix {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (ρ : X) (x : Fin m → X) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  distanceMatrix (m + 1) (Fin.cons ρ x)

/-- The matrix Gromov product is the metric Gromov product based at the root. -/
@[simp] theorem rootGromov_rootedDistanceMatrix {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (ρ : X) (x : Fin m → X) (a i : Fin m) :
    rootGromov (rootedDistanceMatrix ρ x) a i = gromovProduct ρ (x a) (x i) := by
  simp [rootGromov, rootedDistanceMatrix, distanceMatrix, gromovProduct_eq]

/-- The pattern of a point `z` for a root `ρ` and samples `x`: the indices of root paths
containing `z`. -/
noncomputable def rootPathPattern {X : Type*} [MetricSpace X] {m : ℕ}
    (ρ : X) (x : Fin m → X) (z : X) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => z ∈ segment ρ (x i))

/-- Two geodesics from the same root agree up to their Gromov product. -/
private theorem segment_gromovProduct_eq {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    {r x y : X} {γ δ : ℝ → X} (hγ : IsSegment r x γ) (hδ : IsSegment r y δ) :
    γ (gromovProduct r x y) = δ (gromovProduct r x y) := by
  set g := gromovProduct r x y
  have hgx : g ∈ Icc 0 (dist r x) :=
    ⟨gromovProduct_nonneg r x y, gromovProduct_le_dist_left r x y⟩
  have hgy : g ∈ Icc 0 (dist r y) :=
    ⟨gromovProduct_nonneg r x y, gromovProduct_le_dist_right r x y⟩
  set p := γ g
  set q := δ g
  have hpr : dist r p = g := hγ.dist_left hgx
  have hpx : dist p x = dist r x - g := hγ.dist_right hgx
  have hqr : dist r q = g := hδ.dist_left hgy
  have hqy : dist q y = dist r y - g := hδ.dist_right hgy
  have hxy : dist x y = dist r x + dist r y - 2 * g := by
    simp only [g, gromovProduct_eq]
    ring
  have hxq_le : dist x q ≤ dist r x - g := by
    have h := h4 r y x q
    rw [dist_comm y q, hqy, hqr, dist_comm y x, hxy] at h
    rcases le_max_iff.mp h with h | h <;> nlinarith
  have hxq_ge : dist r x - g ≤ dist x q := by
    have h := dist_triangle r q x
    rw [hqr, dist_comm q x] at h
    linarith
  have hxq : dist x q = dist r x - g := le_antisymm hxq_le hxq_ge
  have hyp_le : dist y p ≤ dist r y - g := by
    have h := h4 r x y p
    rw [dist_comm x p, hpx, hpr, hxy] at h
    rcases le_max_iff.mp h with h | h <;> nlinarith
  have hyp_ge : dist r y - g ≤ dist y p := by
    have h := dist_triangle r p y
    rw [hpr, dist_comm p y] at h
    linarith
  have hyp : dist y p = dist r y - g := le_antisymm hyp_le hyp_ge
  have hpq : dist p q = 0 := by
    have h := h4 x y p q
    rw [dist_comm x p, hpx, dist_comm y q, hqy, hxq, hyp, hxy] at h
    rcases le_max_iff.mp h with h | h <;> nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.mp hpq

/-- On the common initial segment of two geodesics, their parametrizations coincide. -/
private theorem segment_eq_of_le_gromovProduct {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    {r x y : X} {γ δ : ℝ → X} (hγ : IsSegment r x γ) (hδ : IsSegment r y δ)
    {t : ℝ} (ht : t ∈ Icc 0 (gromovProduct r x y)) :
    γ t = δ t := by
  set g := gromovProduct r x y
  have hgx : g ∈ Icc 0 (dist r x) :=
    ⟨gromovProduct_nonneg r x y, gromovProduct_le_dist_left r x y⟩
  have hgy : g ∈ Icc 0 (dist r y) :=
    ⟨gromovProduct_nonneg r x y, gromovProduct_le_dist_right r x y⟩
  have hγg : IsSegment r (γ g) γ := by
    rw [IsSegment, hγ.dist_left hgx]
    refine ⟨hγ.1, rfl, fun a ha b hb => hγ.2.2 a
      ⟨ha.1, ha.2.trans hgx.2⟩ b ⟨hb.1, hb.2.trans hgx.2⟩⟩
  have hδg : IsSegment r (δ g) δ := by
    rw [IsSegment, hδ.dist_left hgy]
    refine ⟨hδ.1, rfl, fun a ha b hb => hδ.2.2 a
      ⟨ha.1, ha.2.trans hgy.2⟩ b ⟨hb.1, hb.2.trans hgy.2⟩⟩
  have heq : γ g = δ g := segment_gromovProduct_eq h4 hγ hδ
  rw [← heq] at hδg
  have ht' : t ∈ Icc 0 (dist r (γ g)) := by
    simpa [hγ.dist_left hgx] using ht
  exact (segment_unique h4 hγg hδg) ht'

/-- A point of the geodesic from `r` to `x` at height `t` lies on the geodesic from `r` to `y`
exactly when `t` is at most the root Gromov product of `x` and `y`. -/
private theorem mem_segment_iff_le_gromovProduct {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) {r x y : X} {γ δ : ℝ → X}
    (hγ : IsSegment r x γ) (hδ : IsSegment r y δ)
    {t : ℝ} (ht : t ∈ Icc 0 (dist r x)) :
    γ t ∈ segment r y ↔ t ≤ gromovProduct r x y := by
  set g := gromovProduct r x y
  have hgy : g ∈ Icc 0 (dist r y) :=
    ⟨gromovProduct_nonneg r x y, gromovProduct_le_dist_right r x y⟩
  constructor
  · intro hmem
    by_contra hle
    have hdist_eq : dist r (γ t) + dist (γ t) y = dist r y := mem_segment_iff.mp hmem
    have hty : t ≤ dist r y := by
      rw [hγ.dist_left ht] at hdist_eq
      linarith [dist_nonneg (x := γ t) (y := y)]
    have hδt : δ t = γ t := by
      have := eq_of_dist_add_dist h4 hδ hdist_eq
      rwa [hγ.dist_left ht] at this
    have htri := dist_triangle x (γ t) y
    have hxγ : dist x (γ t) = dist r x - t := by
      rw [dist_comm]
      exact hγ.dist_right ht
    have hγy : dist (γ t) y = dist r y - t := by
      rw [← hδt]
      exact hδ.dist_right ⟨ht.1, hty⟩
    have hxy : dist x y = dist r x + dist r y - 2 * g := by
      simp only [g, gromovProduct_eq]
      ring
    rw [hxγ, hγy, hxy] at htri
    linarith
  · intro hle
    have htg : t ∈ Icc 0 g := ⟨ht.1, hle⟩
    have hty : t ∈ Icc 0 (dist r y) := ⟨ht.1, hle.trans hgy.2⟩
    have heq : γ t = δ t := segment_eq_of_le_gromovProduct h4 hγ hδ htg
    rw [heq, segment_eq_image h4 hδ]
    exact ⟨t, hty, rfl⟩

private theorem lengthMeasure_singleton_realTree {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (z : X) : lengthMeasure X ({z} : Set X) = 0 := by
  have hsegself : segment z z = ({z} : Set X) := by
    ext w
    simp only [mem_segment_iff, mem_singleton_iff]
    constructor
    · intro h
      rw [dist_self] at h
      have h1 : dist z w = 0 := by
        linarith [dist_nonneg (x := z) (y := w), dist_nonneg (x := w) (y := z)]
      exact (dist_eq_zero.mp h1).symm
    · intro h
      subst h
      simp
  rw [← hsegself]
  have := lengthMeasure_segment h4 (hseg z z)
  simpa using this

/-- The real-tree identity: the skeletal length of the set of points with root-path pattern
`A` equals the matrix pattern length. -/
theorem rootPathPattern_length_realTree {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (ρ : X) (x : Fin m → X) (A : Finset (Fin m)) (_hA : A.Nonempty) {a : Fin m} (ha : a ∈ A) :
    lengthMeasure X {z | rootPathPattern ρ x z = A} =
      ENNReal.ofReal (rootPathPatternLength (rootedDistanceMatrix ρ x) A a) := by
  classical
  let D := rootedDistanceMatrix ρ x
  let g : Fin m → ℝ := fun i => gromovProduct ρ (x a) (x i)
  let L : ℝ := Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else g j)
  let U : ℝ := A.fold min (g a) (fun i => g i)
  let P : Set X := {z | rootPathPattern ρ x z = A}
  have hD : ∀ i, rootGromov D a i = g i := by
    intro i; simp [D, g]
  have hlam : rootPathPatternLength D A a = max 0 (U - L) := by
    simp only [rootPathPatternLength, U, L, hD]
  have hga : g a = dist ρ (x a) := by simp [g]
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i => gromovProduct_nonneg ρ (x a) (x i)
  have hL_nonneg : 0 ≤ L := by
    change 0 ≤ Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else g j)
    exact (Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl)
  have hL_out : ∀ j, j ∉ A → g j ≤ L := by
    intro j hj
    change g j ≤ Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else g j)
    exact (Finset.le_fold_max (c := g j)).mpr
      (Or.inr ⟨j, Finset.mem_univ _, by simp [hj]⟩)
  have hU_le : ∀ i, i ∈ A → U ≤ g i := by
    intro i hi
    change A.fold min (g a) (fun i => g i) ≤ g i
    exact (Finset.fold_min_le (c := g i)).mpr (Or.inr ⟨i, hi, le_rfl⟩)
  have hU_le_a : U ≤ g a := by
    change A.fold min (g a) (fun i => g i) ≤ g a
    exact (Finset.fold_min_le (c := g a)).mpr (Or.inl le_rfl)
  obtain ⟨γ, hγ⟩ := hseg ρ (x a)
  -- Any point of `P` lies on the geodesic to `x a` and its height lies between `L` and `U`.
  have hP_height : ∀ z ∈ P, ∃ t ∈ Icc L U, z = γ t := by
    intro z hz
    have hza : z ∈ segment ρ (x a) := by
      have hmem : a ∈ rootPathPattern ρ x z := by
        rw [hz]; exact ha
      simpa [rootPathPattern] using hmem
    rw [segment_eq_image h4 hγ] at hza
    obtain ⟨t, ht, rfl⟩ := hza
    have hpat : ∀ i, γ t ∈ segment ρ (x i) ↔ i ∈ A := by
      intro i
      have hiff : i ∈ rootPathPattern ρ x (γ t) ↔ i ∈ A := by
        rw [show rootPathPattern ρ x (γ t) = A from hz]
      simpa [rootPathPattern] using hiff
    have hti : ∀ i ∈ A, t ≤ g i := by
      intro i hi
      obtain ⟨δ, hδ⟩ := hseg ρ (x i)
      have := (mem_segment_iff_le_gromovProduct h4 hγ hδ ht).mp ((hpat i).mpr hi)
      simpa [g] using this
    have htj : ∀ j ∉ A, g j < t := by
      intro j hj
      obtain ⟨δ, hδ⟩ := hseg ρ (x j)
      have hnot : γ t ∉ segment ρ (x j) := by
        rw [hpat j]; exact hj
      have hle_not : ¬ t ≤ g j :=
        fun hle => hnot ((mem_segment_iff_le_gromovProduct h4 hγ hδ ht).mpr hle)
      exact lt_of_not_ge hle_not
    have htU : t ≤ U := by
      change t ≤ A.fold min (g a) (fun i => g i)
      exact (Finset.le_fold_min (c := t)).mpr ⟨hti a ha, hti⟩
    have hLt : L ≤ t := by
      change Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else g j) ≤ t
      refine (Finset.fold_max_le (c := t)).mpr ⟨ht.1, ?_⟩
      intro j _
      by_cases hj : j ∈ A
      · simp [hj, ht.1]
      · simp [hj]
        exact (htj j hj).le
    exact ⟨t, ⟨hLt, htU⟩, rfl⟩
  -- Conversely, every height strictly between `L` and `U` gives a point of pattern `A`.
  have hheight_P : ∀ t, L < t → t ≤ U → γ t ∈ P := by
    intro t hLt htU
    have ht_da : t ∈ Icc 0 (dist ρ (x a)) := by
      refine ⟨(hL_nonneg.trans_lt hLt).le, ?_⟩
      exact htU.trans (hU_le_a.trans_eq hga)
    have hpat : ∀ i, γ t ∈ segment ρ (x i) ↔ i ∈ A := by
      intro i
      obtain ⟨δ, hδ⟩ := hseg ρ (x i)
      rw [mem_segment_iff_le_gromovProduct h4 hγ hδ ht_da]
      constructor
      · intro hle
        by_contra hi
        have := hL_out i hi
        linarith
      · intro hi
        exact htU.trans (hU_le i hi)
    ext i
    simp [rootPathPattern, hpat i]
  have hsing : lengthMeasure X ({γ L} : Set X) = 0 :=
    lengthMeasure_singleton_realTree h4 hseg (γ L)
  by_cases hLU : U ≤ L
  · -- Degenerate case: the region is contained in a single point.
    have hsub : P ⊆ {γ L} := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := hP_height z hz
      have htL : t = L := le_antisymm (ht.2.trans hLU) ht.1
      simp [htL]
    have hzero : lengthMeasure X P = 0 :=
      measure_mono_null hsub (by rw [hsing])
    rw [hlam, max_eq_left (by linarith [hLU] : U - L ≤ 0), ENNReal.ofReal_zero]
    exact hzero
  · -- Nondegenerate case: `P` is a segment up to its lower endpoint.
    have hLU' : L < U := lt_of_not_ge hLU
    have hLmem : L ∈ Icc 0 (dist ρ (x a)) :=
      ⟨hL_nonneg, hLU'.le.trans (hU_le_a.trans_eq hga)⟩
    have hUmem : U ∈ Icc 0 (dist ρ (x a)) :=
      ⟨hL_nonneg.trans hLU'.le, hU_le_a.trans_eq hga⟩
    have hdistLU : dist (γ L) (γ U) = U - L := by
      have h := hγ.2.2 L hLmem U hUmem
      rw [abs_of_nonpos (by linarith : L - U ≤ 0)] at h
      linarith
    let S : Set X := segment (γ L) (γ U)
    have hdist_sub : ∀ a b : ℝ, a ∈ Icc L U → b ∈ Icc L U →
        dist (γ a) (γ b) = |a - b| := by
      intro a' b' ha' hb'
      have ha0 : a' ∈ Icc 0 (dist ρ (x a)) :=
        ⟨hL_nonneg.trans ha'.1, ha'.2.trans (hU_le_a.trans_eq hga)⟩
      have hb0 : b' ∈ Icc 0 (dist ρ (x a)) :=
        ⟨hL_nonneg.trans hb'.1, hb'.2.trans (hU_le_a.trans_eq hga)⟩
      exact hγ.2.2 a' ha0 b' hb0
    have hPS : P ⊆ S := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := hP_height z hz
      rw [mem_segment_iff]
      have h1 := hdist_sub L t ⟨le_rfl, hLU'.le⟩ ht
      have h2 := hdist_sub t U ht ⟨hLU'.le, le_rfl⟩
      rw [abs_of_nonpos (by linarith [ht.1] : L - t ≤ 0)] at h1
      rw [abs_of_nonpos (by linarith [ht.2] : t - U ≤ 0)] at h2
      rw [hdistLU]
      linarith
    have hSP : S \ P ⊆ {γ L} := by
      intro z hz
      rcases hz with ⟨hzS, hzP⟩
      change z ∈ segment (γ L) (γ U) at hzS
      let γ' : ℝ → X := fun s => γ (L + s)
      have hγ' : IsSegment (γ L) (γ U) γ' := by
        refine ⟨?_, ?_, ?_⟩
        · simp [γ']
        · simp [γ', hdistLU]
        · intro a' ha' b' hb'
          have ha0 : L + a' ∈ Icc 0 (dist ρ (x a)) := by
            have h := ha'.2
            rw [hdistLU] at h
            exact ⟨by linarith [hL_nonneg, ha'.1], by linarith [hU_le_a.trans_eq hga]⟩
          have hb0 : L + b' ∈ Icc 0 (dist ρ (x a)) := by
            have h := hb'.2
            rw [hdistLU] at h
            exact ⟨by linarith [hL_nonneg, hb'.1], by linarith [hU_le_a.trans_eq hga]⟩
          have h := hγ.2.2 (L + a') ha0 (L + b') hb0
          simpa [γ', add_sub_add_left_eq_sub] using h
      rw [segment_eq_image h4 hγ'] at hzS
      obtain ⟨s, hs, rfl⟩ := hzS
      have hsU : s ≤ U - L := by simpa [hdistLU] using hs.2
      by_cases hs0 : s = 0
      · simp [γ', hs0]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have hP : γ' s ∈ P := by
          apply hheight_P (L + s)
          · linarith [hs_pos]
          · linarith [hsU]
        exact (hzP hP).elim
    have hSsub : S ⊆ P ∪ {γ L} := by
      intro z hz
      by_cases hzP : z ∈ P
      · exact Or.inl hzP
      · exact Or.inr (hSP ⟨hz, hzP⟩)
    have hmeasS_le : lengthMeasure X S ≤ lengthMeasure X P := by
      calc
        lengthMeasure X S ≤ lengthMeasure X (P ∪ {γ L}) := measure_mono hSsub
        _ ≤ lengthMeasure X P + lengthMeasure X ({γ L} : Set X) := measure_union_le _ _
        _ = lengthMeasure X P := by rw [hsing, add_zero]
    have hmeasP_le : lengthMeasure X P ≤ lengthMeasure X S := measure_mono hPS
    have hmeas : lengthMeasure X P = lengthMeasure X S := le_antisymm hmeasP_le hmeasS_le
    rw [hmeas, lengthMeasure_segment h4 (hseg (γ L) (γ U)), hdistLU, hlam,
      max_eq_right (by linarith : 0 ≤ U - L)]


/-! ## Finite trees -/

section FiniteTree

open SimpleGraph

/-- The pattern of an edge in a finite rooted tree: the sampled root paths containing it. -/
noncomputable def finiteEdgePattern {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (e : G.edgeSet) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => e.val ∈ (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x i)).val.edges)

/-- The number of edges of a finite rooted tree with pattern `A`. -/
noncomputable def finiteEdgePatternCount {α : Type*} {G : SimpleGraph α}
    (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α) (A : Finset (Fin m)) : ℕ :=
  Nat.card {e : G.edgeSet // finiteEdgePattern hG r x e = A}

/-- The vertex pattern in a finite rooted tree: samples whose root path passes through `v`. -/
def finiteVertexPattern {α : Type*} (G : SimpleGraph α) {m : ℕ}
    (r : α) (x : Fin m → α) (v : α) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => G.dist r v + G.dist v (x i) = G.dist r (x i))

private theorem path_length_eq_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist a b
  have he := (hG.isAcyclic.subsingleton_path a b).elim (⟨p, hp⟩ : G.Path a b) ⟨q, hq⟩
  have he' : p = q := congrArg Subtype.val he
  exact he' ▸ hlen

private theorem mem_treePath_support_iff_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b z : α} :
    z ∈ (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG a b).val.support ↔
      G.dist a z + G.dist z b = G.dist a b := by
  classical
  let p := BGW.Fragmentation.CayleyCutComparisonAux.treePath hG a b
  constructor
  · intro hz
    obtain ⟨q, r, hq, hr, hpqr⟩ := p.property.mem_support_iff_exists_append.mp hz
    rw [← path_length_eq_dist hG q hq, ← path_length_eq_dist hG r hr, ← Walk.length_append,
      ← hpqr, path_length_eq_dist hG p.val p.property]
  · intro hz
    obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist a z
    obtain ⟨r, hr⟩ := hG.connected.exists_walk_length_eq_dist z b
    have hlen : (q.append r).length = G.dist a b := by rwa [Walk.length_append, hq, hr]
    exact p.val.mem_support_iff_exists_append.mpr ⟨q, r, congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path a b).elim ⟨p.val, p.property⟩
        ⟨q.append r, (q.append r).isPath_of_length_eq_dist hlen⟩)⟩

private theorem path_getVert_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) {j : ℕ} (hj : j ≤ p.length) :
    G.dist a (p.getVert j) = j := by
  have htake : (p.take j).IsPath := hp.take j
  have hlen := path_length_eq_dist hG (p.take j) htake
  simpa [Walk.take_length, Nat.min_eq_left hj] using hlen.symm

private theorem rootedEdge_mem_treePath_iff {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {r y : α} (v : {v : α // v ≠ r}) :
    (BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r v).val ∈
        (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r y).val.edges ↔
      G.dist r v.val + G.dist v.val y = G.dist r y := by
  classical
  let z := v.val
  let p := (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r z).val
  let w := p.penultimate
  have he : (BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r v).val = s(w,z) :=
    BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv_val hG r v
  have hmemv : s(w,z) ∈ p.edges := by
    simpa [p, z] using (Walk.mk_penultimate_end_mem_edges
      (p := p) (Walk.not_nil_of_ne (p := p) (Ne.symm v.property)))
  have hpend := (BGW.Fragmentation.CayleyCutComparisonAux.mem_pathEdges_iff hG p
    (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r z).property).mp hmemv
  have hadj : G.Adj w z := hpend.1
  have hdwz : G.dist w z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hpar : G.dist r w + 1 = G.dist r z := by
    have := hpend.2.1
    rwa [hdwz] at this
  constructor
  · intro hm
    rw [he] at hm
    exact ((BGW.Fragmentation.CayleyCutComparisonAux.mem_treePathEdges_iff hG).mp hm).2.2
  · intro hzy
    change G.dist r z + G.dist z y = G.dist r y at hzy
    rw [he, BGW.Fragmentation.CayleyCutComparisonAux.mem_treePathEdges_iff hG]
    refine ⟨hadj, ?_, hzy⟩
    have htri1 : G.dist w y ≤ G.dist w z + G.dist z y := hG.connected.dist_triangle
    rw [hdwz] at htri1
    have htri2 : G.dist r y ≤ G.dist r w + G.dist w y := hG.connected.dist_triangle
    omega

private theorem finiteEdgePattern_rootedEdgeEquiv {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (v : {v : α // v ≠ r}) :
    finiteEdgePattern hG r x
        (BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r v) =
      finiteVertexPattern G r x v.val := by
  classical
  ext i
  simp only [finiteEdgePattern, finiteVertexPattern, Finset.mem_filter, Finset.mem_univ, true_and]
  exact rootedEdge_mem_treePath_iff hG v


private theorem fin2_ne_add_mod_two {a b : Fin 2} (h : a ≠ b) :
    ((a : ℕ) + (b : ℕ)) % 2 = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem walk_color_mod_two {α : Type*} {G : SimpleGraph α} (hG : G.IsTree) (r : α)
    {u v : α} (p : G.Walk u v) :
    let c := hG.coloringTwoOfVert r
    ((c u : ℕ) + (c v : ℕ)) % 2 = p.length % 2 := by
  intro c
  induction p with
  | nil =>
      dsimp
      have := (c u).isLt
      omega
  | @cons a b d hab p ih =>
      have hsum : ((c a : ℕ) + (c b : ℕ)) % 2 = 1 :=
        fin2_ne_add_mod_two (c.valid hab)
      simp only [Walk.length_cons]
      omega

private theorem tree_dist_mod_two {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (r u v : α) :
    G.dist u v % 2 = (G.dist r u + G.dist r v) % 2 := by
  let c := hG.coloringTwoOfVert r
  let p := (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG u v).val
  have h := walk_color_mod_two hG r p
  change ((c u : ℕ) + (c v : ℕ)) % 2 = p.length % 2 at h
  have hp : p.length = G.dist u v :=
    path_length_eq_dist hG p (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG u v).property
  rw [hp] at h
  have hc : ∀ x : α, (c x : ℕ) = G.dist r x % 2 := fun x => rfl
  rw [hc, hc] at h
  omega

private def graphRootGromov {α : Type*} (G : SimpleGraph α) {m : ℕ}
    (r : α) (x : Fin m → α) (a i : Fin m) : ℕ :=
  (G.dist r (x a) + G.dist r (x i) - G.dist (x a) (x i)) / 2

private theorem two_mul_graphRootGromov {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (a i : Fin m) :
    2 * graphRootGromov G r x a i =
      G.dist r (x a) + G.dist r (x i) - G.dist (x a) (x i) := by
  unfold graphRootGromov
  have hpar := tree_dist_mod_two hG r (x a) (x i)
  have htri : G.dist (x a) (x i) ≤ G.dist r (x a) + G.dist r (x i) := by
    have := hG.connected.dist_triangle (u := x a) (v := r) (w := x i)
    simpa [SimpleGraph.dist_comm] using this
  omega

/-- The vertex at depth `d` on the root path to `x a` lies on the root path to `x i`
exactly when `d ≤ graphRootGromov G r x a i`. -/
private theorem graph_gromovProduct_criterion {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (a i : Fin m) {d : ℕ}
    (hdA : d ≤ G.dist r (x a)) :
    let p := (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x a)).val
    G.dist r (p.getVert d) + G.dist (p.getVert d) (x i) = G.dist r (x i) ↔
      d ≤ graphRootGromov G r x a i := by
  classical
  intro p
  let q := (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x i)).val
  have hp : p.IsPath :=
    (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x a)).property
  have hq : q.IsPath :=
    (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x i)).property
  have hp_len : p.length = G.dist r (x a) := path_length_eq_dist hG p hp
  have hq_len : q.length = G.dist r (x i) := path_length_eq_dist hG q hq
  have hd_p : d ≤ p.length := hp_len ▸ hdA
  let C := p.support.toFinset ∩ q.support.toFinset
  let k := C.sup (fun v => G.dist r v)
  have hCne : C.Nonempty := by
    refine ⟨r, ?_⟩
    simp [C, p, q]
  obtain ⟨m0, hmC, hmk0⟩ := Finset.exists_mem_eq_sup C hCne (fun v => G.dist r v)
  have hmk : G.dist r m0 = k := hmk0.symm
  have hmemp : m0 ∈ p.support := by
    simpa [C, p, q] using (Finset.mem_inter.mp hmC).1
  have hmemq : m0 ∈ q.support := by
    simpa [C, p, q] using (Finset.mem_inter.mp hmC).2
  let pm := p.takeUntil m0 hmemp
  let qm := q.takeUntil m0 hmemq
  let ps := p.dropUntil m0 hmemp
  let qs := q.dropUntil m0 hmemq
  have hpm_path : pm.IsPath := hp.takeUntil hmemp
  have hqm_path : qm.IsPath := hq.takeUntil hmemq
  have hps_path : ps.IsPath := hp.dropUntil hmemp
  have hqs_path : qs.IsPath := hq.dropUntil hmemq
  have hpm_le : pm.length ≤ p.length := Walk.length_takeUntil_le_length p hmemp
  have hpm_get : p.getVert pm.length = m0 := p.getVert_length_takeUntil hmemp
  have hpm_len : pm.length = k := by
    have hdist := path_getVert_dist hG p hp hpm_le
    rw [hpm_get] at hdist
    exact hdist.symm.trans hmk
  have hqm_le : qm.length ≤ q.length := Walk.length_takeUntil_le_length q hmemq
  have hqm_get : q.getVert qm.length = m0 := q.getVert_length_takeUntil hmemq
  have hqm_len : qm.length = k := by
    have hdist := path_getVert_dist hG q hq hqm_le
    rw [hqm_get] at hdist
    exact hdist.symm.trans hmk
  have hpmqm : pm = qm := by
    have heq := (hG.isAcyclic.subsingleton_path r m0).elim
      (⟨pm, hpm_path⟩ : G.Path r m0) ⟨qm, hqm_path⟩
    exact congrArg Subtype.val heq
  have hdist_rm : G.dist r m0 = k := hmk
  have hdist_m_xa : G.dist m0 (x a) = p.length - k := by
    have hmem := mem_treePath_support_iff_dist (G := G) hG (a := r) (b := x a) |>.mp hmemp
    rw [hdist_rm] at hmem
    omega
  have hdist_m_xi : G.dist m0 (x i) = q.length - k := by
    have hmem := mem_treePath_support_iff_dist (G := G) hG (a := r) (b := x i) |>.mp hmemq
    rw [hdist_rm] at hmem
    omega
  have hps_len : ps.length = G.dist r (x a) - k := by
    have hlen := path_length_eq_dist hG ps hps_path
    have hm : G.dist m0 (x a) = G.dist r (x a) - k := by
      rw [← hp_len]; exact hdist_m_xa
    exact hlen.trans hm
  have hqs_len : qs.length = G.dist r (x i) - k := by
    have hlen := path_length_eq_dist hG qs hqs_path
    have hm : G.dist m0 (x i) = G.dist r (x i) - k := by
      rw [← hq_len]; exact hdist_m_xi
    exact hlen.trans hm
  -- The reversed suffix to `x a` and the suffix to `x i` form the tree path between them.
  let w := ps.reverse.append qs
  have hqs_nodup : qs.support.Nodup := (Walk.isPath_def qs).mp hqs_path
  have hdisj : ps.reverse.support.Disjoint qs.support.tail := by
    rw [Walk.support_reverse]
    rw [List.disjoint_left]
    intro z hzp hzq_tail
    have hzq : z ∈ qs.support := List.mem_of_mem_tail hzq_tail
    have hzp_ps : z ∈ ps.support := by
      simpa using (List.mem_reverse.mp hzp)
    have hzneq : z ≠ m0 := by
      intro hzm
      subst z
      have hn := hqs_nodup
      rw [← Walk.cons_tail_support qs] at hn
      exact (List.nodup_cons.mp hn).1 hzq_tail
    have hzp_p : z ∈ p.support := by
      have := (Walk.support_subset_support_append_right pm ps) hzp_ps
      have htake := p.take_spec hmemp
      rwa [htake] at this
    have hzq_q : z ∈ q.support := by
      have := (Walk.support_subset_support_append_right qm qs) hzq
      have htake := q.take_spec hmemq
      rwa [htake] at this
    have hzC : z ∈ C := by simp [C, List.mem_toFinset, hzp_p, hzq_q]
    have hle : G.dist r z ≤ k := Finset.le_sup (f := fun v => G.dist r v) hzC
    have hmem_ps : z ∈ (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG m0 (x a)).val.support := by
      have heq : ps = (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG m0 (x a)).val := by
        exact congrArg Subtype.val ((hG.isAcyclic.subsingleton_path m0 (x a)).elim
          (⟨ps, hps_path⟩ : G.Path m0 (x a))
          ⟨(BGW.Fragmentation.CayleyCutComparisonAux.treePath hG m0 (x a)).val,
            (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG m0 (x a)).property⟩)
      rw [← heq]
      exact hzp_ps
    have hdist_ps : G.dist m0 z + G.dist z (x a) = G.dist m0 (x a) :=
      (mem_treePath_support_iff_dist (G := G) hG (a := m0) (b := x a)).mp hmem_ps
    have hdist_pz : G.dist r z + G.dist z (x a) = G.dist r (x a) :=
      (mem_treePath_support_iff_dist (G := G) hG (a := r) (b := x a)).mp hzp_p
    have hdist_pm : G.dist r m0 + G.dist m0 (x a) = G.dist r (x a) :=
      (mem_treePath_support_iff_dist (G := G) hG (a := r) (b := x a)).mp hmemp
    have hdist_r_eq : G.dist r z = k + G.dist m0 z := by
      rw [← hp_len] at hdist_pz hdist_pm
      rw [hdist_rm] at hdist_pm
      rw [hdist_m_xa] at hdist_pm hdist_ps
      omega
    have hgz : G.dist m0 z = 0 := by omega
    have hzm0 : z = m0 := by
      have : G.Reachable m0 z := hG.connected m0 z
      have hd0 : G.dist m0 z = 0 := hgz
      exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (by intro hnr; exact hnr this) |>.symm
    exact hzneq hzm0
  have hw_path : w.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨?_, hqs_path.tail, hdisj⟩
    exact (Walk.isPath_reverse_iff ps).mpr hps_path
  have hw_len : w.length = (G.dist r (x a) - k) + (G.dist r (x i) - k) := by
    simp [w, Walk.length_append, Walk.length_reverse, hps_len, hqs_len]
  have hw_dist : G.dist (x a) (x i) = (G.dist r (x a) - k) + (G.dist r (x i) - k) := by
    have := path_length_eq_dist hG w hw_path
    rw [← this, hw_len]
  have hk_eq : k = graphRootGromov G r x a i := by
    have h2 := two_mul_graphRootGromov (G := G) hG r x a i
    have htri : G.dist (x a) (x i) ≤ G.dist r (x a) + G.dist r (x i) := by
      have ht := hG.connected.dist_triangle (u := x a) (v := r) (w := x i)
      simpa [SimpleGraph.dist_comm] using ht
    omega
  have hd_dist : G.dist r (p.getVert d) = d := path_getVert_dist hG p hp hd_p
  constructor
  · intro hmem
    by_contra hnot
    have hdk : ¬ d ≤ k := by
      rwa [← hk_eq] at hnot
    have hgt : k < d := lt_of_not_ge hdk
    have hmemq_d : p.getVert d ∈ q.support := by
      exact (mem_treePath_support_iff_dist (G := G) hG (a := r) (b := x i)).mpr hmem
    have hp_mem : p.getVert d ∈ p.support := Walk.getVert_mem_support p d
    have hCmem : p.getVert d ∈ C := by
      simp [C, List.mem_toFinset, hp_mem, hmemq_d]
    have hle : G.dist r (p.getVert d) ≤ k :=
      Finset.le_sup (f := fun v => G.dist r v) hCmem
    omega
  · intro hdk
    have hdk' : d ≤ k := hdk.trans_eq hk_eq.symm
    have hd_pm : d ≤ pm.length := by omega
    have hget : p.getVert d = pm.getVert d := (p.getVert_takeUntil hmemp hd_pm).symm
    have hmem_pm : pm.getVert d ∈ qm.support := by
      rw [← hpmqm]
      exact Walk.getVert_mem_support pm d
    have hmem_q : pm.getVert d ∈ q.support :=
      (Walk.support_takeUntil_subset_support q hmemq) hmem_pm
    rw [← hget] at hmem_q
    exact (mem_treePath_support_iff_dist (G := G) hG (a := r) (b := x i)).mp hmem_q


private theorem getVert_dist_eq_of_mem_support {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {r y z : α} (hz : z ∈ (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r y).val.support) :
    (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r y).val.getVert (G.dist r z) = z := by
  classical
  let p := (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r y).val
  have hp := (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r y).property
  have hz' : z ∈ p.support := hz
  let j := p.support.idxOf z
  have hjlt : j < p.support.length := List.idxOf_lt_length_of_mem hz'
  have hjle : j ≤ p.length := by
    rw [Walk.length_support] at hjlt
    omega
  have hdist := path_getVert_dist hG p hp hjle
  have hget := p.getVert_support_idxOf hz'
  rw [hget] at hdist
  change p.getVert (G.dist r z) = z
  rw [hdist]
  exact hget

private theorem getVert_dist_eq_of_finiteVertexPattern {α : Type*} {G : SimpleGraph α}
    (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α) (A : Finset (Fin m))
    {a : Fin m} (ha : a ∈ A) (v : {v : α // v ≠ r})
    (hv : finiteVertexPattern G r x v.val = A) :
    (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x a)).val.getVert
        (G.dist r v.val) = v.val := by
  classical
  have hmem_a : a ∈ finiteVertexPattern G r x v.val := by rw [hv]; exact ha
  have hdist_a : G.dist r v.val + G.dist v.val (x a) = G.dist r (x a) := by
    simpa [finiteVertexPattern] using hmem_a
  have hsupp : v.val ∈ (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x a)).val.support :=
    (mem_treePath_support_iff_dist (G := G) hG (a := r) (b := x a)).mpr hdist_a
  exact getVert_dist_eq_of_mem_support hG hsupp

/-- The number of edges with pattern `A` is the number of integers in the pattern interval. -/
private theorem finiteEdgePatternCount_eq_card_Ioc {α : Type*} {G : SimpleGraph α}
    (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α) (A : Finset (Fin m))
    {a : Fin m} (ha : a ∈ A) :
    finiteEdgePatternCount hG r x A =
      (Finset.Ioc
        (Finset.univ.fold max 0 (fun j =>
          if j ∈ A then 0 else graphRootGromov G r x a j))
        (A.fold min (graphRootGromov G r x a a)
          (fun i => graphRootGromov G r x a i))).card := by
  classical
  let L : ℕ := Finset.univ.fold max 0 (fun j =>
    if j ∈ A then 0 else graphRootGromov G r x a j)
  let U : ℕ := A.fold min (graphRootGromov G r x a a)
    (fun i => graphRootGromov G r x a i)
  let p := (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x a)).val
  have hp : p.IsPath :=
    (BGW.Fragmentation.CayleyCutComparisonAux.treePath hG r (x a)).property
  have hp_len : p.length = G.dist r (x a) := path_length_eq_dist hG p hp
  have hgaa : graphRootGromov G r x a a = G.dist r (x a) := by
    have h := two_mul_graphRootGromov (G := G) hG r x a a
    simp only [SimpleGraph.dist_self, Nat.sub_zero] at h
    omega
  have hL_nonneg : 0 ≤ L := by
    change 0 ≤ Finset.univ.fold max 0 (fun j =>
      if j ∈ A then 0 else graphRootGromov G r x a j)
    exact (Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl)
  have hL_out : ∀ j, j ∉ A → graphRootGromov G r x a j ≤ L := by
    intro j hj
    change graphRootGromov G r x a j ≤ Finset.univ.fold max 0 (fun j =>
      if j ∈ A then 0 else graphRootGromov G r x a j)
    exact (Finset.le_fold_max (c := graphRootGromov G r x a j)).mpr
      (Or.inr ⟨j, Finset.mem_univ _, by simp [hj]⟩)
  have hU_le : ∀ i, i ∈ A → U ≤ graphRootGromov G r x a i := by
    intro i hi
    change A.fold min (graphRootGromov G r x a a)
      (fun i => graphRootGromov G r x a i) ≤ graphRootGromov G r x a i
    exact (Finset.fold_min_le (c := graphRootGromov G r x a i)).mpr (Or.inr ⟨i, hi, le_rfl⟩)
  have hU_le_a : U ≤ G.dist r (x a) := by
    have h := hU_le a ha
    rwa [hgaa] at h
  let e1 : {e : G.edgeSet // finiteEdgePattern hG r x e = A} ≃
      {v : {v : α // v ≠ r} // finiteVertexPattern G r x v.val = A} :=
    { toFun := fun e => ⟨(BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r).symm e.1, by
        let v' := (BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r).symm e.1
        have he : BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r v' = e.1 :=
          (BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r).apply_symm_apply e.1
        rw [← finiteEdgePattern_rootedEdgeEquiv hG r x v', he]
        exact e.2⟩
      invFun := fun v => ⟨BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r v.1, by
        rw [finiteEdgePattern_rootedEdgeEquiv hG r x v.1]
        exact v.2⟩
      left_inv := fun e => by
        apply Subtype.ext
        exact (BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r).apply_symm_apply e.1
      right_inv := fun v => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg Subtype.val
          ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv hG r).symm_apply_apply v.1) }
  let e2 : {v : {v : α // v ≠ r} // finiteVertexPattern G r x v.val = A} ≃
      {d : ℕ // d ∈ Finset.Ioc L U} :=
    { toFun := fun v =>
        ⟨G.dist r v.1.val, by
          let d := G.dist r v.1.val
          have hvpat : finiteVertexPattern G r x v.1.val = A := v.2
          have hmem_a : a ∈ finiteVertexPattern G r x v.1.val := by rw [hvpat]; exact ha
          have hdist_a : G.dist r v.1.val + G.dist v.1.val (x a) = G.dist r (x a) := by
            simpa [finiteVertexPattern] using hmem_a
          have hdA : d ≤ G.dist r (x a) := by omega
          have hgetv : p.getVert d = v.1.val :=
            getVert_dist_eq_of_finiteVertexPattern (G := G) hG r x A ha v.1 hvpat
          have hcrit : ∀ i, i ∈ finiteVertexPattern G r x v.1.val ↔
              d ≤ graphRootGromov G r x a i := by
            intro i
            have hmem : i ∈ finiteVertexPattern G r x v.1.val ↔
                G.dist r v.1.val + G.dist v.1.val (x i) = G.dist r (x i) := by
              simp [finiteVertexPattern]
            rw [hmem]
            change G.dist r v.1.val + G.dist v.1.val (x i) = G.dist r (x i) ↔
              d ≤ graphRootGromov G r x a i
            rw [← hgetv]
            exact graph_gromovProduct_criterion (G := G) hG r x a i hdA
          have hdpos : 0 < d := by
            by_contra h0
            have hd0 : G.dist r v.1.val = 0 := by omega
            rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0 with h | hnr
            · exact v.1.property h.symm
            · exact hnr (hG.connected r v.1.val)
          have hdU : d ≤ U := by
            change d ≤ A.fold min (graphRootGromov G r x a a)
              (fun i => graphRootGromov G r x a i)
            refine (Finset.le_fold_min (c := d)).mpr ?_
            constructor
            · have h := (hcrit a).mp (by rw [hvpat]; exact ha)
              exact h
            · intro i hi
              exact (hcrit i).mp (by rw [hvpat]; exact hi)
          have hLd : L < d := by
            change Finset.univ.fold max 0 (fun j =>
              if j ∈ A then 0 else graphRootGromov G r x a j) < d
            refine (Finset.fold_max_lt (c := d)).mpr ⟨hdpos, ?_⟩
            intro j _
            by_cases hj : j ∈ A
            · simp [hj, hdpos]
            · simp only [hj, ite_false]
              have hnotmem : j ∉ finiteVertexPattern G r x v.1.val := by
                rw [hvpat]; exact hj
              have hnotle : ¬ d ≤ graphRootGromov G r x a j := by
                intro hle
                exact hnotmem ((hcrit j).mpr hle)
              omega
          exact Finset.mem_Ioc.mpr ⟨hLd, hdU⟩⟩
      invFun := fun d =>
        let z := p.getVert d.1
        have hdmem := Finset.mem_Ioc.mp d.2
        have hLd : L < d.1 := hdmem.1
        have hdU : d.1 ≤ U := hdmem.2
        have hdA : d.1 ≤ G.dist r (x a) := by
          have := hdU.trans hU_le_a
          exact this
        have hd_p : d.1 ≤ p.length := by rwa [hp_len]
        have hd_dist : G.dist r z = d.1 := path_getVert_dist hG p hp hd_p
        have hz_ne : z ≠ r := by
          intro hzr
          rw [hzr, SimpleGraph.dist_self] at hd_dist
          omega
        ⟨⟨z, hz_ne⟩, by
          ext i
          simp only [finiteVertexPattern, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcrit := graph_gromovProduct_criterion (G := G) hG r x a i hdA
          change G.dist r (p.getVert d.1) + G.dist (p.getVert d.1) (x i) =
            G.dist r (x i) ↔ d.1 ≤ graphRootGromov G r x a i at hcrit
          rw [hcrit]
          constructor
          · intro hle
            by_contra hi
            have h := hL_out i hi
            omega
          · intro hi
            exact hdU.trans (hU_le i hi)⟩
      left_inv := fun v => by
        apply Subtype.ext
        apply Subtype.ext
        exact getVert_dist_eq_of_finiteVertexPattern (G := G) hG r x A ha v.1 v.2
      right_inv := fun d => by
        apply Subtype.ext
        have hdU : d.1 ≤ U := (Finset.mem_Ioc.mp d.2).2
        have hdA : d.1 ≤ G.dist r (x a) := hdU.trans hU_le_a
        have hd_p : d.1 ≤ p.length := by rwa [hp_len]
        exact path_getVert_dist hG p hp hd_p }
  calc
    finiteEdgePatternCount hG r x A = Nat.card {e : G.edgeSet // finiteEdgePattern hG r x e = A} := rfl
    _ = Nat.card {v : {v : α // v ≠ r} // finiteVertexPattern G r x v.val = A} :=
      Nat.card_congr e1
    _ = Nat.card {d : ℕ // d ∈ Finset.Ioc L U} := Nat.card_congr e2
    _ = (Finset.Ioc L U).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]



private theorem fold_min_natCast {ι : Type*} (s : Finset ι) (b : ℕ) (f : ι → ℕ) :
    ((s.fold min b f : ℕ) : ℝ) = s.fold min (b : ℝ) (fun i => (f i : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha, Nat.cast_min, ih]

private theorem fold_max_natCast {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((s.fold max 0 f : ℕ) : ℝ) = s.fold max 0 (fun i => (f i : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha, Nat.cast_max, ih]

private theorem fold_min_mul_pos {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) {c : ℝ}
    (hc : 0 < c) :
    s.fold min (b * c) (fun i => f i * c) = (s.fold min b f) * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha, ih,
        min_mul_of_nonneg _ _ hc.le]

private theorem fold_max_mul_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ}
    (hc : 0 < c) :
    s.fold max 0 (fun i => f i * c) = (s.fold max 0 f) * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha, ih,
        max_mul_of_nonneg _ _ hc.le]


/-- The finite-tree identity: when every edge has length `1 / √N`, the number of edges
with root-path pattern `A` divided by `√N` equals the matrix pattern length. -/
theorem rootPathPattern_length_finiteTree {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (A : Finset (Fin m)) (_hA : A.Nonempty)
    {a : Fin m} (ha : a ∈ A) {N : ℕ} (hN : 0 < N) :
    (finiteEdgePatternCount hG r x A : ℝ) / Real.sqrt N =
      rootPathPatternLength
        (fun i j : Fin (m + 1) =>
          (G.dist ((Fin.cons r x : Fin (m + 1) → α) i) ((Fin.cons r x : Fin (m + 1) → α) j) : ℝ) / Real.sqrt N) A a := by
  classical
  let L : ℕ := Finset.univ.fold max 0 (fun j =>
    if j ∈ A then 0 else graphRootGromov G r x a j)
  let U : ℕ := A.fold min (graphRootGromov G r x a a)
    (fun i => graphRootGromov G r x a i)
  let c : ℝ := (Real.sqrt N)⁻¹
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i j => (G.dist ((Fin.cons r x : Fin (m + 1) → α) i) ((Fin.cons r x : Fin (m + 1) → α) j) : ℝ) / Real.sqrt N
  change (finiteEdgePatternCount hG r x A : ℝ) / Real.sqrt N =
    rootPathPatternLength D A a
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrtpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hc : 0 < c := inv_pos.mpr hsqrtpos
  have hcard : finiteEdgePatternCount hG r x A = U - L := by
    rw [finiteEdgePatternCount_eq_card_Ioc (G := G) hG r x A ha]
    change (Finset.Ioc L U).card = U - L
    simp
  have htri : ∀ i, G.dist (x a) (x i) ≤ G.dist r (x a) + G.dist r (x i) := by
    intro i
    have ht := hG.connected.dist_triangle (u := x a) (v := r) (w := x i)
    simpa [SimpleGraph.dist_comm] using ht
  have hroot : ∀ i, rootGromov D a i = (graphRootGromov G r x a i : ℝ) * c := by
    intro i
    have h2 := two_mul_graphRootGromov (G := G) hG r x a i
    have h2R : (G.dist r (x a) : ℝ) + (G.dist r (x i) : ℝ) -
        (G.dist (x a) (x i) : ℝ) = 2 * (graphRootGromov G r x a i : ℝ) := by
      have hcast : ((G.dist r (x a) + G.dist r (x i) - G.dist (x a) (x i) : ℕ) : ℝ) =
          (G.dist r (x a) : ℝ) + (G.dist r (x i) : ℝ) - (G.dist (x a) (x i) : ℝ) := by
        rw [Nat.cast_sub (htri i)]
        push_cast
        ring
      have h2rn : 2 * (graphRootGromov G r x a i : ℝ) =
          ((G.dist r (x a) + G.dist r (x i) - G.dist (x a) (x i) : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [h2rn, hcast]
    have hD0a : D 0 a.succ = (G.dist r (x a) : ℝ) * c := by
      simp [D, c, Fin.cons_zero, Fin.cons_succ, div_eq_mul_inv]
    have hD0i : D 0 i.succ = (G.dist r (x i) : ℝ) * c := by
      simp [D, c, Fin.cons_zero, Fin.cons_succ, div_eq_mul_inv]
    have hDai : D a.succ i.succ = (G.dist (x a) (x i) : ℝ) * c := by
      simp [D, c, Fin.cons_succ, div_eq_mul_inv]
    unfold rootGromov
    rw [hD0a, hD0i, hDai]
    calc
      (((G.dist r (x a) : ℝ) * c + (G.dist r (x i) : ℝ) * c -
          (G.dist (x a) (x i) : ℝ) * c) / 2) =
          (((G.dist r (x a) : ℝ) + (G.dist r (x i) : ℝ) -
            (G.dist (x a) (x i) : ℝ)) / 2) * c := by ring
      _ = (graphRootGromov G r x a i : ℝ) * c := by rw [h2R]; ring
  have hU_cast : (U : ℝ) =
      A.fold min (graphRootGromov G r x a a : ℝ)
        (fun i => (graphRootGromov G r x a i : ℝ)) := by
    dsimp [U]
    exact fold_min_natCast A (graphRootGromov G r x a a)
      (fun i => graphRootGromov G r x a i)
  have hL_cast : (L : ℝ) =
      Finset.univ.fold max 0 (fun j =>
        if j ∈ A then (0 : ℝ) else (graphRootGromov G r x a j : ℝ)) := by
    dsimp [L]
    rw [fold_max_natCast]
    apply Finset.fold_congr
    intro j _
    by_cases hj : j ∈ A <;> simp [hj]
  have hU_scaled : A.fold min (rootGromov D a a) (fun i => rootGromov D a i) =
      (U : ℝ) * c := by
    have h1 := fold_min_mul_pos A (graphRootGromov G r x a a)
      (fun i => graphRootGromov G r x a i) hc
    rw [hU_cast, ← h1, hroot a]
    exact Finset.fold_congr (fun i _ => hroot i)
  have hL_scaled :
      Finset.univ.fold max 0 (fun j => if j ∈ A then 0 else rootGromov D a j) =
        (L : ℝ) * c := by
    have h1 := fold_max_mul_pos (Finset.univ : Finset (Fin m))
      (fun j => if j ∈ A then 0 else graphRootGromov G r x a j) hc
    rw [hL_cast, ← h1]
    apply Finset.fold_congr
    intro j _
    by_cases hj : j ∈ A
    · simp [hj]
    · simp [hj, hroot j]
  have hlambda : rootPathPatternLength D A a = ((U - L : ℕ) : ℝ) * c := by
    unfold rootPathPatternLength
    rw [hU_scaled, hL_scaled]
    by_cases hUL : L ≤ U
    · have hcast : (U : ℝ) - L = ((U - L : ℕ) : ℝ) := (Nat.cast_sub hUL).symm
      rw [← sub_mul, hcast, max_eq_right (mul_nonneg (Nat.cast_nonneg _) hc.le)]
    · have hlt : U < L := Nat.lt_of_not_ge hUL
      have hsub : U - L = 0 := Nat.sub_eq_zero_of_le hlt.le
      have hneg : (U : ℝ) * c - (L : ℝ) * c ≤ 0 := by
        rw [← sub_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hlt.le)) hc.le
      rw [max_eq_left hneg, hsub, Nat.cast_zero, zero_mul]
  rw [hlambda, ← hcard, div_eq_mul_inv]

end FiniteTree

end

end AdditiveCoalescentCoupling.Pattern
