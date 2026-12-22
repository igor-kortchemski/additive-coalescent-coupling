module

public import AdditiveCoalescentCoupling.Nodes.PacTarget
public import AdditiveCoalescentCoupling.Nodes.PacMassBound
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
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The deterministic push-forward identity for Pac-Man

This file contains the deterministic part of Lemma 3.13 (`lem:measure`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace PacPushforward

open RoutedTree PacTarget PacManCrossing PacManRecord PacManExhaustion RecordConvergence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The exceptional target leaves form a countable set. -/
theorem countable_targetLeaves {T : RoutedTree X} (hT : T.IsGood) :
    T.targetLeaves.Countable := by
  rw [RoutedTree.targetLeaves]
  let pacPushforwardCountableBranchpoints : Countable {x : X | IsBranchpoint x} :=
    hT.countable_branchpoints
  exact ((Set.to_countable {x : X | IsBranchpoint x}).image
    T.outgoingTarget).insert T.initialTarget

/-- The exceptional target leaves have zero mass. -/
theorem targetLeaves_measure_zero {T : RoutedTree X} (hT : T.IsGood) :
    (T.ν : Measure X) T.targetLeaves = 0 := by
  let pacPushforwardNullSingleton : NullSingletonClass (T.ν : Measure X) :=
    ⟨hT.no_atoms⟩
  exact @Set.Countable.measure_zero _ _ _ (countable_targetLeaves hT) _
    pacPushforwardNullSingleton

omit [BorelSpace X] in
/-- The Pac-Man interval associated with a non-branchpoint has length equal to the mass of its
descendant cone. -/
theorem h₁_sub_h₀ {T : RoutedTree X} {x : X} (hx : ¬ IsBranchpoint x) :
    T.h₁ x - T.h₀ x = T.mass (descendants T.root x) := by
  simp [RoutedTree.h₀, hx]

/-- The descendant cones form a π-system containing the whole space. -/
theorem cone_piSystem (T : RoutedTree X) (hT : T.IsGood) :
    IsPiSystem (Set.range (fun x : X => descendants T.root x)) :=
  isPiSystem_descendants_range hT.tree T.root

/-- Every nontrivial metric segment in a real tree has an interior point. -/
theorem exists_mem_openSegment {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {x y : Z} (hxy : x ≠ y) :
    ∃ z, z ∈ RealTree.openSegment x y := by
  obtain ⟨γ, hγ⟩ := (ht x y).1
  have h4 : RealTree.FourPoint Z :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have htmem : dist x y / 2 ∈ Icc (0 : ℝ) (dist x y) := by
    constructor <;> linarith
  refine ⟨γ (dist x y / 2), RealTree.mem_openSegment_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨dist x y / 2, htmem, rfl⟩
  · intro heq
    have hleft := hγ.dist_left htmem
    rw [heq] at hleft
    simp only [dist_self] at hleft
    linarith
  · intro heq
    have hright := hγ.dist_right htmem
    rw [heq] at hright
    simp only [dist_self] at hright
    linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- A strict descendant lies in the interior of its ancestor's cone. -/
theorem mem_interior_descendants {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {r z x : Z} (hzx : IsStrictAncestor r z x) :
    x ∈ interior (descendants r z) := by
  have hxmem : x ∈ side z x \ {z} := by
    refine ⟨?_, by simp [Ne.symm hzx.2]⟩
    rw [mem_side_iff ht z x x]
    refine Or.inr (fun hseg => hzx.2 ?_)
    rw [RealTree.mem_segment_iff] at hseg
    have hsym : dist x z = dist z x := dist_comm x z
    have hzero : dist z x = 0 := by
      simp only [dist_self] at hseg
      linarith
    exact dist_eq_zero.mp hzero
  exact interior_maximal
    (fun _ hw => side_subset_descendants ht hzx.1 hw.1) (strict_side_open ht hzx) hxmem

omit [MeasurableSpace X] [BorelSpace X] in
/-- Two distinct points are separated by a cone, with one of them in the cone's interior. -/
theorem cone_strong_separator {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) (r : Z) {x y : Z} (hxy : x ≠ y) :
    ∃ z, (x ∈ interior (descendants r z) ∧ y ∉ descendants r z) ∨
      (y ∈ interior (descendants r z) ∧ x ∉ descendants r z) := by
  by_cases hanc : IsAncestor r x y
  · obtain ⟨z, hz⟩ := exists_mem_openSegment ht hxy
    rw [RealTree.mem_openSegment_iff] at hz
    have hzx : IsStrictAncestor r z y := by
      refine ⟨segment_suffix ht hanc hz.1, hz.2.2⟩
    refine ⟨z, Or.inr ⟨mem_interior_descendants ht hzx, ?_⟩⟩
    intro hx
    change z ∈ RealTree.segment r x at hx
    change x ∈ RealTree.segment r y at hanc
    have hy := hzx.1
    change z ∈ RealTree.segment r y at hy
    rw [RealTree.mem_segment_iff] at hx hy hanc hz
    have hzx0 : dist x z = 0 := by
      have hsym : dist x z = dist z x := dist_comm x z
      linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := y)]
    exact hz.2.1 (dist_eq_zero.mp hzx0).symm
  · have hmx : meet r x y ≠ x := fun h => hanc ((meet_eq_left_iff ht r x y).mp h)
    obtain ⟨z, hz⟩ := exists_mem_openSegment ht hmx
    rw [RealTree.mem_openSegment_iff] at hz
    have hzx : IsStrictAncestor r z x := by
      refine ⟨segment_suffix ht (meet_mem_left ht r x y) hz.1, hz.2.2⟩
    refine ⟨z, Or.inl ⟨mem_interior_descendants ht hzx, ?_⟩⟩
    intro hy
    change z ∈ RealTree.segment r y at hy
    have hzr : z ∈ RealTree.segment r (meet r x y) := by
      have hzmem : z ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨hzx.1, hy⟩
      rwa [meet_spec ht r x y] at hzmem
    have hmxanc : IsAncestor r (meet r x y) x := meet_mem_left ht r x y
    change meet r x y ∈ RealTree.segment r x at hmxanc
    rw [RealTree.mem_segment_iff] at hzr hz hmxanc
    have hzm0 : dist (meet r x y) z = 0 := by
      have hzrx : z ∈ RealTree.segment r x := hzx.1
      rw [RealTree.mem_segment_iff] at hzrx
      have hsym : dist (meet r x y) z = dist z (meet r x y) := dist_comm _ _
      linarith [dist_nonneg (x := meet r x y) (y := z),
        dist_nonneg (x := z) (y := x)]
    exact hz.2.1 (dist_eq_zero.mp hzm0).symm

omit [MeasurableSpace X] [BorelSpace X] in
/-- Removing the base point from a descendant cone gives an open set. -/
theorem isOpen_descendants_diff {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) (r z : Z) :
    IsOpen (descendants r z \ {z}) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hzx : IsStrictAncestor r z x := ⟨hx.1, Ne.symm hx.2⟩
  refine ⟨side z x \ {z}, ?_, strict_side_open ht hzx, ?_⟩
  · intro y hy
    exact ⟨side_subset_descendants ht hzx.1 hy.1, hy.2⟩
  · refine ⟨?_, by simp [Ne.symm hzx.2]⟩
    rw [mem_side_iff ht z x x]
    refine Or.inr (fun hseg => hzx.2 ?_)
    rw [RealTree.mem_segment_iff] at hseg
    have hsym : dist x z = dist z x := dist_comm x z
    have hzero : dist z x = 0 := by
      simp only [dist_self] at hseg
      linarith
    exact dist_eq_zero.mp hzero

omit [MeasurableSpace X] [BorelSpace X] in
/-- The strong cone separator, with the interior point recorded as a non-base point. -/
theorem cone_strong_separator_diff {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) (r : Z) {x y : Z} (hxy : x ≠ y) :
    ∃ z, (x ∈ descendants r z \ {z} ∧ y ∉ descendants r z) ∨
      (y ∈ descendants r z \ {z} ∧ x ∉ descendants r z) := by
  by_cases hanc : IsAncestor r x y
  · obtain ⟨z, hz⟩ := exists_mem_openSegment ht hxy
    rw [RealTree.mem_openSegment_iff] at hz
    have hzx : IsStrictAncestor r z y := ⟨segment_suffix ht hanc hz.1, hz.2.2⟩
    refine ⟨z, Or.inr ⟨⟨hzx.1, by simp [Ne.symm hzx.2]⟩, ?_⟩⟩
    intro hx
    change z ∈ RealTree.segment r x at hx
    change x ∈ RealTree.segment r y at hanc
    have hy := hzx.1
    change z ∈ RealTree.segment r y at hy
    rw [RealTree.mem_segment_iff] at hx hy hanc hz
    have hzx0 : dist x z = 0 := by
      have hsym : dist x z = dist z x := dist_comm x z
      linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := y)]
    exact hz.2.1 (dist_eq_zero.mp hzx0).symm
  · have hmx : meet r x y ≠ x := fun h => hanc ((meet_eq_left_iff ht r x y).mp h)
    obtain ⟨z, hz⟩ := exists_mem_openSegment ht hmx
    rw [RealTree.mem_openSegment_iff] at hz
    have hzx : IsStrictAncestor r z x :=
      ⟨segment_suffix ht (meet_mem_left ht r x y) hz.1, hz.2.2⟩
    refine ⟨z, Or.inl ⟨⟨hzx.1, by simp [Ne.symm hzx.2]⟩, ?_⟩⟩
    intro hy
    change z ∈ RealTree.segment r y at hy
    have hzr : z ∈ RealTree.segment r (meet r x y) := by
      have hzmem : z ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨hzx.1, hy⟩
      rwa [meet_spec ht r x y] at hzmem
    have hmxanc : IsAncestor r (meet r x y) x := meet_mem_left ht r x y
    change meet r x y ∈ RealTree.segment r x at hmxanc
    rw [RealTree.mem_segment_iff] at hzr hz hmxanc
    have hzm0 : dist (meet r x y) z = 0 := by
      have hzrx : z ∈ RealTree.segment r x := hzx.1
      rw [RealTree.mem_segment_iff] at hzrx
      have hsym : dist (meet r x y) z = dist z (meet r x y) := dist_comm _ _
      linarith [dist_nonneg (x := meet r x y) (y := z),
        dist_nonneg (x := z) (y := x)]
    exact hz.2.1 (dist_eq_zero.mp hzm0).symm

/-- Cone-generated measurable sets separate a point from any compact set avoiding it. -/
theorem exists_cone_measurable_of_compact {T : RoutedTree X} (hT : T.IsGood)
    {K : Set X} (hK : IsCompact K) {x : X} (hxK : x ∉ K) :
    ∃ V : Set X, MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] V ∧ x ∈ V ∧ V ⊆ Kᶜ := by
  classical
  let C : Set (Set X) := Set.range (fun z : X => descendants T.root z)
  have hxy : ∀ y : K, x ≠ y.1 := fun y hy => hxK (hy ▸ y.2)
  choose z hz using fun y : K => cone_strong_separator hT.tree T.root (hxy y)
  let V : K → Set X := fun y =>
    if x ∈ interior (descendants T.root (z y)) then descendants T.root (z y)
    else (descendants T.root (z y))ᶜ
  let W : K → Set X := fun y =>
    if x ∈ interior (descendants T.root (z y)) then (descendants T.root (z y))ᶜ
    else interior (descendants T.root (z y))
  have hVmeas : ∀ y, MeasurableSet[MeasurableSpace.generateFrom C] (V y) := by
    intro y
    dsimp [V]
    split_ifs
    · apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨z y, rfl⟩
    · apply MeasurableSet.compl
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨z y, rfl⟩
  have hWopen : ∀ y, IsOpen (W y) := by
    intro y
    dsimp [W]
    split_ifs
    · exact (isClosed_descendants hT.tree T.root (z y)).isOpen_compl
    · exact isOpen_interior
  have hxV : ∀ y, x ∈ V y := by
    intro y
    rcases hz y with h | h
    · simp [V, h.1, interior_subset h.1]
    · have hn : x ∉ interior (descendants T.root (z y)) :=
        fun hmem => h.2 (interior_subset hmem)
      simp [V, hn, h.2]
  have hyW : ∀ y : K, y.1 ∈ W y := by
    intro y
    rcases hz y with h | h
    · simp [W, h.1, h.2]
    · have hn : x ∉ interior (descendants T.root (z y)) :=
        fun hmem => h.2 (interior_subset hmem)
      simp [W, hn, h.1]
  have hVW : ∀ y, Disjoint (V y) (W y) := by
    intro y
    dsimp [V, W]
    split_ifs with h
    · exact disjoint_compl_right
    · exact (disjoint_compl_left).mono_right interior_subset
  have hcover : K ⊆ ⋃ y : K, W y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hWopen hcover
  refine ⟨⋂ y ∈ s, V y, ?_, ?_, ?_⟩
  · change MeasurableSet[MeasurableSpace.generateFrom C] (⋂ y ∈ s, V y)
    exact MeasurableSet.biInter s.countable_toSet (fun y _ => hVmeas y)
  · exact mem_iInter₂.mpr (fun y _ => hxV y)
  · intro y hyV hyK
    obtain ⟨j, hj, hyWj⟩ := mem_iUnion₂.mp (hs hyK)
    exact (hVW j).le_bot ⟨mem_iInter₂.mp hyV j hj, hyWj⟩

/-- Every singleton is measurable in the σ-algebra generated by descendant cones. -/
theorem measurableSet_singleton_cones {T : RoutedTree X} (hT : T.IsGood) (x : X) :
    MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] {x} := by
  have hrad : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := by
    intro n
    positivity
  have hV : ∀ n : ℕ, ∃ V : Set X, MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] V ∧ x ∈ V ∧
      V ⊆ Metric.ball x (1 / (n + 1 : ℝ)) := by
    intro n
    let K : Set X := Set.univ \ Metric.ball x (1 / (n + 1 : ℝ))
    have hK : IsCompact K := hT.compact.diff Metric.isOpen_ball
    have hxK : x ∉ K := by
      intro hx
      exact hx.2 (Metric.mem_ball_self (hrad n))
    obtain ⟨V, hV, hxV, hVK⟩ := exists_cone_measurable_of_compact hT hK hxK
    refine ⟨V, hV, hxV, fun y hyV => ?_⟩
    by_contra hy
    exact hVK hyV ⟨mem_univ _, hy⟩
  choose V hVmeas hxV hVball using hV
  have heq : (⋂ n, V n) = {x} := by
    ext y
    constructor
    · intro hy
      by_contra hyx
      have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      have hyb := hVball n (mem_iInter.mp hy n)
      rw [Metric.mem_ball'] at hyb
      exact (not_lt_of_ge (le_of_lt hyb)) hn
    · intro hy
      rw [mem_singleton_iff] at hy
      subst y
      exact mem_iInter.mpr hxV
  rw [← heq]
  exact MeasurableSet.iInter hVmeas

/-- A point and a compact set avoiding it have disjoint open neighborhoods, with the point's
neighborhood contained in a cone-generated measurable set disjoint from the compact set. -/
theorem exists_cone_open_separation {T : RoutedTree X} (hT : T.IsGood)
    {K : Set X} (hK : IsCompact K) {x : X} (hxK : x ∉ K) :
    ∃ V N O : Set X, MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] V ∧
      IsOpen N ∧ x ∈ N ∧ N ⊆ V ∧ IsOpen O ∧ K ⊆ O ∧ Disjoint V O := by
  classical
  let C : Set (Set X) := Set.range (fun z : X => descendants T.root z)
  have hxy : ∀ y : K, x ≠ y.1 := fun y hy => hxK (hy ▸ y.2)
  choose z hz using fun y : K => cone_strong_separator_diff hT.tree T.root (hxy y)
  let V : K → Set X := fun y =>
    if x ∈ descendants T.root (z y) \ {z y} then descendants T.root (z y)
    else (descendants T.root (z y))ᶜ
  let N : K → Set X := fun y =>
    if x ∈ descendants T.root (z y) \ {z y} then descendants T.root (z y) \ {z y}
    else (descendants T.root (z y))ᶜ
  let W : K → Set X := fun y =>
    if x ∈ descendants T.root (z y) \ {z y} then (descendants T.root (z y))ᶜ
    else descendants T.root (z y) \ {z y}
  have hVmeas : ∀ y, MeasurableSet[MeasurableSpace.generateFrom C] (V y) := by
    intro y
    dsimp [V]
    split_ifs
    · apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨z y, rfl⟩
    · apply MeasurableSet.compl
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨z y, rfl⟩
  have hNopen : ∀ y, IsOpen (N y) := by
    intro y
    dsimp [N]
    split_ifs
    · exact isOpen_descendants_diff hT.tree T.root (z y)
    · exact (isClosed_descendants hT.tree T.root (z y)).isOpen_compl
  have hWopen : ∀ y, IsOpen (W y) := by
    intro y
    dsimp [W]
    split_ifs
    · exact (isClosed_descendants hT.tree T.root (z y)).isOpen_compl
    · exact isOpen_descendants_diff hT.tree T.root (z y)
  have hxN : ∀ y, x ∈ N y := by
    intro y
    rcases hz y with h | h
    · unfold N
      rw [ite_eq_left h.1]
      exact h.1
    · have hn : x ∉ descendants T.root (z y) \ {z y} := fun hmem => h.2 hmem.1
      unfold N
      rw [ite_eq_right hn]
      exact h.2
  have hNV : ∀ y, N y ⊆ V y := by
    intro y
    dsimp [N, V]
    split_ifs
    · exact sdiff_subset
    · exact Subset.rfl
  have hyW : ∀ y : K, y.1 ∈ W y := by
    intro y
    rcases hz y with h | h
    · unfold W
      rw [ite_eq_left h.1]
      exact h.2
    · have hn : x ∉ descendants T.root (z y) \ {z y} := fun hmem => h.2 hmem.1
      unfold W
      rw [ite_eq_right hn]
      exact h.1
  have hVW : ∀ y, Disjoint (V y) (W y) := by
    intro y
    dsimp [V, W]
    split_ifs with h
    · exact disjoint_compl_right
    · exact (disjoint_compl_left).mono_right sdiff_subset
  have hcover : K ⊆ ⋃ y : K, W y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hWopen hcover
  refine ⟨⋂ y ∈ s, V y, ⋂ y ∈ s, N y, ⋃ y ∈ s, W y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change MeasurableSet[MeasurableSpace.generateFrom C] (⋂ y ∈ s, V y)
    exact MeasurableSet.biInter s.countable_toSet (fun y _ => hVmeas y)
  · exact isOpen_biInter_finset (fun y _ => hNopen y)
  · exact mem_iInter₂.mpr (fun y _ => hxN y)
  · exact iInter₂_mono (fun y _ => hNV y)
  · exact isOpen_biUnion (fun y _ => hWopen y)
  · exact hs
  · refine disjoint_left.mpr (fun z hzV hzO => ?_)
    obtain ⟨y, hy, hzWy⟩ := mem_iUnion₂.mp hzO
    exact (hVW y).le_bot ⟨mem_iInter₂.mp hzV y hy, hzWy⟩

/-- Two disjoint compact sets are separated by a cone-generated measurable set. -/
theorem exists_cone_measurable_between_compact {T : RoutedTree X} (hT : T.IsGood)
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) (hKL : Disjoint K L) :
    ∃ S : Set X, MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] S ∧ L ⊆ S ∧ S ⊆ Kᶜ := by
  classical
  have hsep : ∀ x : L, ∃ V N O : Set X, MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] V ∧
      IsOpen N ∧ x.1 ∈ N ∧ N ⊆ V ∧ IsOpen O ∧ K ⊆ O ∧ Disjoint V O := by
    intro x
    exact exists_cone_open_separation hT hK (fun hx => hKL.le_bot ⟨hx, x.2⟩)
  choose V N O hVmeas hNopen hxN hNV hOopen hKO hVO using hsep
  have hcover : L ⊆ ⋃ x : L, N x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover N hNopen hcover
  refine ⟨⋃ x ∈ s, V x, ?_, ?_, ?_⟩
  · exact MeasurableSet.biUnion s.countable_toSet (fun x _ => hVmeas x)
  · intro x hxL
    obtain ⟨y, hy, hxNy⟩ := mem_iUnion₂.mp (hs hxL)
    exact mem_iUnion₂.mpr ⟨y, hy, hNV y hxNy⟩
  · intro x hxS hxK
    obtain ⟨y, hy, hxVy⟩ := mem_iUnion₂.mp hxS
    exact (hVO y).le_bot ⟨hxVy, hKO y hxK⟩

/-- Closed sets are measurable in the σ-algebra generated by descendant cones. -/
theorem measurableSet_closed_cones {T : RoutedTree X} (hT : T.IsGood)
    {K : Set X} (hK : IsClosed K) :
    MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] K := by
  rw [← compl_compl K]
  apply MeasurableSet.compl
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp only [compl_empty]
    exact MeasurableSet.univ
  have hrad : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := by
    intro n
    positivity
  have hS : ∀ n : ℕ, ∃ S : Set X, MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z))] S ∧
      (Set.univ \ Metric.thickening (1 / (n + 1 : ℝ)) K) ⊆ S ∧ S ⊆ Kᶜ := by
    intro n
    let L : Set X := Set.univ \ Metric.thickening (1 / (n + 1 : ℝ)) K
    have hL : IsCompact L := hT.compact.diff Metric.isOpen_thickening
    have hKL : Disjoint K L := by
      refine disjoint_right.mpr (fun x hxL hxK => ?_)
      exact hxL.2 (Metric.self_subset_thickening (hrad n) K hxK)
    have hKcompact : IsCompact K := hT.compact.of_isClosed_subset hK (subset_univ _)
    obtain ⟨S, hS, hLS, hSK⟩ :=
      exists_cone_measurable_between_compact hT hKcompact hL hKL
    exact ⟨S, hS, hLS, hSK⟩
  choose S hSmeas hLS hSK using hS
  have heq : Kᶜ = ⋃ n, S n := by
    apply Subset.antisymm
    · intro x hxK
      have hd : 0 < Metric.infDist x K := (hK.notMem_iff_infDist_pos hKne).mp hxK
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      have hxL : x ∈ Set.univ \ Metric.thickening (1 / (n + 1 : ℝ)) K := by
        refine ⟨mem_univ _, fun hx => ?_⟩
        rw [Metric.mem_thickening_iff_infDist_lt hKne] at hx
        exact (not_lt_of_ge (le_of_lt hx)) hn
      exact mem_iUnion.mpr ⟨n, hLS n hxL⟩
    · exact iUnion_subset hSK
  rw [heq]
  exact MeasurableSet.iUnion hSmeas

/-- Descendant cones generate the Borel σ-algebra of a good real tree. -/
theorem borel_eq_generateFrom_cones {T : RoutedTree X} (hT : T.IsGood) :
    borel X = MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z)) := by
  apply le_antisymm
  · rw [borel_eq_generateFrom_isClosed]
    exact MeasurableSpace.generateFrom_le (fun _ hs => measurableSet_closed_cones hT hs)
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨z, rfl⟩
    rw [borel_eq_generateFrom_isClosed]
    exact MeasurableSpace.measurableSet_generateFrom
      (isClosed_descendants hT.tree T.root z)

/-- The ambient measurable space is generated by descendant cones. -/
theorem measurableSpace_eq_generateFrom_cones {T : RoutedTree X} (hT : T.IsGood) :
    (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom
      (Set.range (fun z : X => descendants T.root z)) :=
  BorelSpace.measurable_eq.trans (borel_eq_generateFrom_cones hT)

/-- Away from the root, each point can be approached along its root segment by points of
the paper's skeleton. -/
private theorem exists_skeleton_ancestor_dist_lt {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x ≠ T.root) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ paperSkeleton X, IsAncestor T.root z x ∧ dist z x < ε := by
  let d := dist T.root x
  have hd : 0 < d := dist_pos.mpr (Ne.symm hx)
  obtain ⟨γ, hγ⟩ := (hT.tree T.root x).1
  let J := Ioo (max 0 (d - ε)) d
  have hJ : J ⊆ Icc 0 d :=
    fun _ ht => ⟨((le_max_left _ _).trans ht.1.le), ht.2.le⟩
  have hγinj : InjOn γ J := by
    intro a ha b hb hab
    rw [← hγ.dist_left (hJ ha), ← hγ.dist_left (hJ hb), hab]
  have hbad : (J ∩ γ ⁻¹' {z | IsBranchpoint z}).Countable := by
    let pacPushforwardCountableBranchpoints : Countable {z : X | IsBranchpoint z} :=
      hT.countable_branchpoints
    exact (show MapsTo γ (J ∩ γ ⁻¹' {z | IsBranchpoint z}) {z | IsBranchpoint z}
      from fun _ ht => ht.2).countable_of_injOn
        (hγinj.mono inter_subset_left) (Set.to_countable _)
  have hsub : ¬ J ⊆ J ∩ γ ⁻¹' {z | IsBranchpoint z} := by
    intro h
    have hzero := (hbad.mono h).measure_zero (volume : Measure ℝ)
    have hpos : 0 < volume J := by
      rw [show J = Ioo (max 0 (d - ε)) d from rfl, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hd (by linarith)))
    exact hpos.ne' hzero
  obtain ⟨t, ht, htbad⟩ := not_subset.mp hsub
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht.1
  have hleft := hγ.dist_left (hJ ht)
  have hright := hγ.dist_right (hJ ht)
  have hseg : IsAncestor T.root (γ t) x := by
    rw [IsAncestor, RealTree.mem_segment_iff, hleft, hright]
    exact add_sub_cancel t d
  refine ⟨γ t, ⟨?_, fun hb => htbad ⟨ht, hb⟩⟩, hseg, ?_⟩
  · intro hleaf
    rcases hleaf T.root x hseg with heq | heq
    · rw [heq, dist_self] at hleft
      exact ht0.ne' hleft.symm
    · rw [heq, dist_self] at hright
      exact (sub_pos.mpr ht.2).ne' hright.symm
  · rw [hright]
    linarith [(le_max_right 0 (d - ε)).trans_lt ht.1]

private theorem descendants_eq_iInter_skeleton {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x ≠ T.root) :
    ∃ z : ℕ → X, (∀ n, z n ∈ paperSkeleton X) ∧
      descendants T.root x = ⋂ n, descendants T.root (z n) := by
  choose z hz hzanc hzdist using fun n : ℕ =>
    exists_skeleton_ancestor_dist_lt hT hx (ε := 1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨z, hz, Subset.antisymm ?_ ?_⟩
  · intro y hy
    exact mem_iInter.mpr fun n => isAncestor_trans hT.tree (hzanc n) hy
  · intro y hy
    change x ∈ RealTree.segment T.root y
    rw [← (RealTree.isClosed_segment T.root y).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨z n, mem_iInter.mp hy n, by rw [dist_comm]; exact (hzdist n).trans hn⟩

/-- The Borel σ-algebra is generated by cones rooted at points of the paper's skeleton. -/
theorem measurableSpace_eq_generateFrom_skeleton_cones {T : RoutedTree X} (hT : T.IsGood) :
    (inferInstance : MeasurableSpace X) =
      MeasurableSpace.generateFrom (Set.range fun x : paperSkeleton X =>
        descendants T.root x) := by
  apply le_antisymm
  · rw [measurableSpace_eq_generateFrom_cones hT]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨x, rfl⟩
    change MeasurableSet[MeasurableSpace.generateFrom
      (Set.range fun z : paperSkeleton X => descendants T.root z)] (descendants T.root x)
    by_cases hx : x = T.root
    · rw [hx, descendants_root]
      exact MeasurableSet.univ
    · obtain ⟨z, hz, heq⟩ := descendants_eq_iInter_skeleton hT hx
      rw [heq]
      exact MeasurableSet.iInter fun n =>
        MeasurableSpace.measurableSet_generateFrom ⟨⟨z n, hz n⟩, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨x, rfl⟩
    exact (isClosed_descendants hT.tree T.root x).measurableSet

private theorem skeleton_cone_piSystem {T : RoutedTree X} (hT : T.IsGood) :
    IsPiSystem (Set.range fun x : paperSkeleton X => descendants T.root x) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨z, hz⟩
  rcases isAncestor_total_of_ancestor hT.tree hz.1 hz.2 with hxy | hyx
  · exact ⟨y, (descendants_inter_eq_of_isAncestor hT.tree hxy).symm⟩
  · exact ⟨x, (descendants_inter_eq_of_isAncestor hT.tree hyx).symm.trans (inter_comm _ _)⟩

private theorem mem_preimage_skeleton_cone_iff {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x ∈ paperSkeleton X) {h : I} (hh : h ≠ 0) :
    h ∈ T.pacPoint ⁻¹' descendants T.root x ↔ (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) := by
  have hpos : 0 < (h : ℝ) :=
    lt_of_le_of_ne h.2.1 (fun heq => hh (Subtype.ext heq.symm))
  exact ⟨PacMassBound.mem_Ioc_of_pacPoint_mem_descendants hT hx hpos,
    ((hT.pacPoint_target x).1 hx).1 h⟩

/-- The preimage of a skeleton cone is its appetite interval almost everywhere. -/
theorem preimage_skeleton_cone_ae_eq {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x ∈ paperSkeleton X) :
    T.pacPoint ⁻¹' descendants T.root x =ᵐ[(volume : Measure I)]
      ((↑) : I → ℝ) ⁻¹' Ioc (T.h₀ x) (T.h₁ x) := by
  filter_upwards [(volume : Measure I).ae_ne (0 : I)] with h hh
  exact propext (mem_preimage_skeleton_cone_iff hT hx hh)

/-- The Pac-Man target map is measurable for the Borel σ-algebra of a good tree. -/
theorem measurable_pacPoint {T : RoutedTree X} (hT : T.IsGood) :
    Measurable T.pacPoint := by
  apply Measurable.of_le_map
  refine (measurableSpace_eq_generateFrom_skeleton_cones hT).le.trans ?_
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨x, rfl⟩
  let A := T.pacPoint ⁻¹' descendants T.root x
  let J := ((↑) : I → ℝ) ⁻¹' Ioc (T.h₀ x) (T.h₁ x)
  have hJ : MeasurableSet J := measurable_subtype_coe measurableSet_Ioc
  have hzero : (A ∩ {0}).Countable := (countable_singleton 0).mono inter_subset_right
  have heq : A = (J \ {0}) ∪ (A ∩ {0}) := by
    ext h
    by_cases hh : h = 0
    · simp [hh]
    · simp only [mem_union, Set.mem_sdiff, mem_inter_iff, mem_singleton_iff, hh,
        not_false_eq_true, and_true, and_false, or_false]
      exact mem_preimage_skeleton_cone_iff hT x.2 hh
  change MeasurableSet A
  rw [heq]
  exact (hJ.diff (measurableSet_singleton 0)).union hzero.measurableSet

/-- The appetite interval for a skeleton cone has Lebesgue measure equal to its mass. -/
theorem volume_preimage_skeleton_cone {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x ∈ paperSkeleton X) :
    (volume : Measure I) (T.pacPoint ⁻¹' descendants T.root x) =
      (T.ν : Measure X) (descendants T.root x) := by
  obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_not_isLeaf hT hx.1
  have h₁I := h₁_mem_I_of_not_isLeaf hT hstop hx.1
  have h₀nonneg : 0 ≤ T.h₀ x := by
    rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx.1, recordPrefixSum]
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h₀le : T.h₀ x ≤ T.h₁ x := by
    rw [T.h₀_of_not_isBranchpoint x hx.2]
    exact sub_le_self _ (mass_nonneg _ _)
  let a : I := ⟨T.h₀ x, h₀nonneg, h₀le.trans h₁I.2⟩
  let b : I := ⟨T.h₁ x, h₁I⟩
  rw [measure_congr (preimage_skeleton_cone_ae_eq hT hx)]
  change (volume : Measure I) (Ioc a b) = (T.ν : Measure X) (descendants T.root x)
  rw [unitInterval.volume_Ioc]
  change ENNReal.ofReal (T.h₁ x - T.h₀ x) = (T.ν : Measure X) (descendants T.root x)
  rw [h₁_sub_h₀ hx.2, RoutedTree.mass, ofReal_measureReal]

end PacPushforward

/-- The deterministic push-forward identity of Lemma 3.13 (`lem:measure`). -/
theorem RoutedTree.IsGood.map_pacPoint_eq
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : RoutedTree X} (hT : T.IsGood) :
    AEMeasurable T.pacPoint (volume : Measure I) ∧
      (volume : Measure I).map T.pacPoint = (T.ν : Measure X) := by
  have hm := PacPushforward.measurable_pacPoint hT
  refine ⟨hm.aemeasurable, ?_⟩
  apply MeasureTheory.ext_of_generate_finite _
    (PacPushforward.measurableSpace_eq_generateFrom_skeleton_cones hT)
    (PacPushforward.skeleton_cone_piSystem hT)
  · rintro _ ⟨x, rfl⟩
    rw [Measure.map_apply hm (isClosed_descendants hT.tree T.root x).measurableSet]
    exact PacPushforward.volume_preimage_skeleton_cone hT x.2
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]

end AdditiveCoalescentCoupling
