module

public import AdditiveCoalescentCoupling.Nodes.BridgeData

/-!
# The descendant-mass/clock product near a leaf

Deterministic part of Lemma 3.8 (`lem:leaf`).
-/

public section

open MeasureTheory Set Filter Topology
open BGW.ContinuumTrees BGW.MetricMeasure
open scoped ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace MassClockProduct

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem segment_self (x : X) : RealTree.segment x x = {x} := by
  ext y
  rw [RealTree.mem_segment_iff]
  constructor
  · intro h
    rw [dist_self] at h
    have hcomm : dist y x = dist x y := dist_comm y x
    have hy : dist y x = 0 := by linarith [dist_nonneg (x := y) (y := x)]
    exact dist_eq_zero.mp hy
  · rintro rfl
    simp

private theorem lengthMeasure_singleton (ht : RealTree.IsRealTree X) (x : X) :
    RealTree.lengthMeasure X ({x} : Set X) = 0 := by
  have h4 : RealTree.FourPoint X := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  rw [← segment_self x, RealTree.lengthMeasure_segment h4 (ht x x).1]
  simp

omit [MeasurableSpace X] [BorelSpace X] in
private theorem inter_segment_left_segment_eq_singleton (ht : RealTree.IsRealTree X)
    {r x z : X} (hzx : z ∈ RealTree.segment r x) :
    RealTree.segment r z ∩ RealTree.segment z x = {z} := by
  apply Subset.antisymm
  · intro y hy
    rw [mem_singleton_iff]
    have hyz : y ∈ RealTree.segment r z := hy.1
    have hyx : y ∈ RealTree.segment z x := hy.2
    have hy_rx : y ∈ RealTree.segment r x := segment_prefix ht hzx hyz
    rw [RealTree.mem_segment_iff] at hyz hyx hy_rx hzx
    have hcomm : dist y z = dist z y := dist_comm y z
    have : dist y z = 0 := by linarith
    exact dist_eq_zero.mp this
  · intro y hy
    rw [mem_singleton_iff] at hy
    rw [hy]
    exact ⟨RealTree.right_mem_segment r z, RealTree.left_mem_segment z x⟩

/-- The clock increment along an ancestral segment is bounded by length divided by the
mass of the terminal descendant cone. -/
private theorem clock_le_add_inv_mul_dist (ht : RealTree.IsRealTree X) (r : X)
    (ν : Measure X) {z x : X} (hzx : IsAncestor r z x) :
    clock r ν x ≤ clock r ν z + (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist z x) := by
  have h4 : RealTree.FourPoint X := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  by_cases hzx_eq : z = x
  · subst z
    simp
  have hsplit1 : RealTree.segment r x =
      RealTree.segment r z ∪ (RealTree.segment z x \ {z}) := by
    rw [segment_split ht hzx]
    ext y
    constructor
    · intro hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · by_cases hyz : y = z
        · exact Or.inl (hyz ▸ RealTree.right_mem_segment r z)
        · exact Or.inr ⟨hy, hyz⟩
    · rintro (hy | ⟨hy, _⟩)
      · exact Or.inl hy
      · exact Or.inr hy
  have hdisj1 : Disjoint (RealTree.segment r z) (RealTree.segment z x \ {z}) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have hy : y ∈ RealTree.segment r z ∩ RealTree.segment z x := ⟨hy1, hy2.1⟩
    rw [inter_segment_left_segment_eq_singleton ht hzx] at hy
    exact hy2.2 (by simpa using hy)
  have hsplit2 : RealTree.segment z x \ {z} = RealTree.openSegment z x ∪ {x} := by
    ext y
    simp only [RealTree.openSegment, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_union, not_or]
    constructor
    · rintro ⟨hy, hyz⟩
      by_cases hyx : y = x
      · exact Or.inr hyx
      · exact Or.inl ⟨hy, hyz, hyx⟩
    · rintro (⟨hy, hyz, _⟩ | hyx)
      · exact ⟨hy, hyz⟩
      · subst y
        exact ⟨RealTree.right_mem_segment z x, fun h => hzx_eq h.symm⟩
  have hdisj2 : Disjoint (RealTree.openSegment z x) ({x} : Set X) := by
    rw [Set.disjoint_singleton_right]
    simp [RealTree.openSegment]
  have hzero : ∫⁻ y in ({x} : Set X), (ν (descendants r y))⁻¹
      ∂(RealTree.lengthMeasure X) = 0 :=
    setLIntegral_measure_zero _ _ (lengthMeasure_singleton ht x)
  have hclock : clock r ν x = clock r ν z +
      ∫⁻ y in RealTree.openSegment z x, (ν (descendants r y))⁻¹
        ∂(RealTree.lengthMeasure X) := by
    change (∫⁻ y in RealTree.segment r x, (ν (descendants r y))⁻¹
      ∂(RealTree.lengthMeasure X)) = _
    rw [hsplit1,
      lintegral_union ((RealTree.measurableSet_segment z x).diff (measurableSet_singleton z)) hdisj1,
      hsplit2, lintegral_union (measurableSet_singleton x) hdisj2, hzero, add_zero]
    rfl
  rw [hclock]
  apply add_le_add (le_refl _)
  have hbound : ∀ y ∈ RealTree.openSegment z x,
      (ν (descendants r y))⁻¹ ≤ (ν (descendants r x))⁻¹ := by
    intro y hy
    have hy_rx : y ∈ RealTree.segment r x :=
      segment_suffix ht hzx (RealTree.mem_openSegment_iff.mp hy).1
    have hsub : descendants r x ⊆ descendants r y := fun u hu => isAncestor_trans ht hy_rx hu
    exact ENNReal.inv_le_inv' (measure_mono hsub)
  have hae : ∀ᵐ y ∂((RealTree.lengthMeasure X).restrict (RealTree.openSegment z x)),
      (ν (descendants r y))⁻¹ ≤ (ν (descendants r x))⁻¹ := by
    filter_upwards [ae_restrict_mem (RealTree.measurableSet_openSegment z x)] with y hy
    exact hbound y hy
  calc
    (∫⁻ y in RealTree.openSegment z x, (ν (descendants r y))⁻¹
        ∂(RealTree.lengthMeasure X))
        ≤ ∫⁻ _ in RealTree.openSegment z x, (ν (descendants r x))⁻¹
            ∂(RealTree.lengthMeasure X) := lintegral_mono_ae hae
    _ = (ν (descendants r x))⁻¹ * RealTree.lengthMeasure X (RealTree.openSegment z x) := by
      rw [setLIntegral_const]
    _ = (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist z x) := by
      rw [RealTree.lengthMeasure_openSegment h4 (ht z x).1]


omit [MeasurableSpace X] [BorelSpace X] in
private theorem eventually_isAncestor_of_mem_segment (ht : RealTree.IsRealTree X)
    {r ℓ z : X} (hz : z ∈ RealTree.segment r ℓ) (hzℓ : z ≠ ℓ) :
    ∀ᶠ x in 𝓝 ℓ, IsAncestor r z x := by
  have hpos : 0 < dist z ℓ := dist_pos.mpr hzℓ
  filter_upwards [Metric.ball_mem_nhds ℓ hpos] with x hx
  have hxdist : dist x ℓ < dist z ℓ := by simpa [dist_comm] using hx
  let y := meet r x ℓ
  have hyℓ : y ∈ RealTree.segment r ℓ := meet_mem_right ht r x ℓ
  have hyx : IsAncestor r y x := meet_le_left ht r x ℓ
  have hydist : dist y ℓ ≤ dist x ℓ := by
    have hmem := meet_mem_segment_xy ht r x ℓ
    rw [RealTree.mem_segment_iff] at hmem
    linarith [dist_nonneg (x := x) (y := y)]
  rcases isAncestor_total_of_ancestor ht hz hyℓ with hzy | hyz
  · exact isAncestor_trans ht hzy hyx
  · exfalso
    change y ∈ RealTree.segment r z at hyz
    have hz_yℓ : z ∈ RealTree.segment y ℓ := by
      rw [RealTree.mem_segment_iff] at hyz hz hyℓ ⊢
      linarith
    rw [RealTree.mem_segment_iff] at hz_yℓ
    linarith [dist_nonneg (x := y) (y := z)]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_nonleaf_ancestor_near (ht : RealTree.IsRealTree X) {r ℓ : X}
    (hℓr : ℓ ≠ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : X, IsAncestor r z ℓ ∧ ¬ RealTree.IsLeaf z ∧ dist z ℓ < ε := by
  obtain ⟨γ, hγ⟩ := (ht r ℓ).1
  have hL : 0 < dist r ℓ := dist_pos.mpr (Ne.symm hℓr)
  let δ := min (dist r ℓ / 2) (ε / 2)
  let t := dist r ℓ - δ
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδL : δ ≤ dist r ℓ / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have ht0 : 0 < t := by dsimp [t]; linarith
  have htL : t < dist r ℓ := by dsimp [t]; linarith
  have htmem : t ∈ Set.Icc (0 : ℝ) (dist r ℓ) := ⟨ht0.le, htL.le⟩
  refine ⟨γ t, ?_, ?_, ?_⟩
  · change γ t ∈ RealTree.segment r ℓ
    rw [RealTree.segment_eq_image (RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ]
    exact ⟨t, htmem, rfl⟩
  · intro hleaf
    have hzseg : γ t ∈ RealTree.segment r ℓ := by
      rw [RealTree.segment_eq_image (RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ]
      exact ⟨t, htmem, rfl⟩
    rcases hleaf r ℓ hzseg with hz | hz
    · have hd := hγ.dist_left htmem
      rw [hz] at hd
      simp at hd
      linarith
    · have hd := hγ.dist_right htmem
      rw [hz] at hd
      simp at hd
      linarith
  · rw [hγ.dist_right htmem]
    dsimp [t]
    linarith

end MassClockProduct

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Lemma 3.8 (`lem:leaf`), key inequality.** If `z` is an ancestor of `x`, then
`ν(𝒞_x) τ_x ≤ ν(𝒞_x) τ_z + d(z,x)`. -/
theorem IsGood.mass_mul_clock_le_of_isAncestor {T : RoutedTree X} (hT : T.IsGood)
    {z x : X} (hzx : IsAncestor T.root z x) :
    (T.ν : Measure X) (descendants T.root x) * T.τ x ≤
      (T.ν : Measure X) (descendants T.root x) * T.τ z + ENNReal.ofReal (dist z x) := by
  have hclock := MassClockProduct.clock_le_add_inv_mul_dist hT.tree T.root
    (T.ν : Measure X) hzx
  change T.τ x ≤ T.τ z + ((T.ν : Measure X) (descendants T.root x))⁻¹ *
    ENNReal.ofReal (dist z x) at hclock
  calc
    (T.ν : Measure X) (descendants T.root x) * T.τ x
        ≤ (T.ν : Measure X) (descendants T.root x) *
          (T.τ z + ((T.ν : Measure X) (descendants T.root x))⁻¹ *
            ENNReal.ofReal (dist z x)) := by gcongr
    _ ≤ (T.ν : Measure X) (descendants T.root x) * T.τ z +
          ENNReal.ofReal (dist z x) := by
      by_cases hm : (T.ν : Measure X) (descendants T.root x) = 0
      · simp [hm]
      · rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel hm (measure_ne_top _ _), one_mul]


/-- The mass/clock product is bounded by the height above the root. -/
theorem IsGood.mass_mul_clock_le_dist_root {T : RoutedTree X} (hT : T.IsGood) (x : X) :
    (T.ν : Measure X) (descendants T.root x) * T.τ x ≤
      ENNReal.ofReal (dist T.root x) := by
  by_cases hm : (T.ν : Measure X) (descendants T.root x) = 0
  · simp [hm]
  calc
    (T.ν : Measure X) (descendants T.root x) * T.τ x
        ≤ (T.ν : Measure X) (descendants T.root x) *
          (ENNReal.ofReal (dist T.root x) /
            (T.ν : Measure X) (descendants T.root x)) := by
      gcongr
      exact hT.clock_le_div_mass x
    _ = ENNReal.ofReal (dist T.root x) := by
      rw [mul_comm, ENNReal.div_mul_cancel hm (measure_ne_top _ _)]

/-- **Lemma 3.8 (`lem:leaf`), deterministic form.** On a good routed tree, the product
`ν(𝒞_x) τ_x` tends to zero at every leaf, including the root. -/
theorem IsGood.tendsto_mass_mul_clock {T : RoutedTree X} (hT : T.IsGood) {ℓ : X}
    (hℓ : RealTree.IsLeaf ℓ) :
    Tendsto (fun x => (T.ν : Measure X) (descendants T.root x) * T.τ x) (𝓝 ℓ) (𝓝 0) := by
  by_cases hℓr : ℓ = T.root
  · subst ℓ
    have hc : Continuous (fun x : X => dist T.root x) := continuous_const.dist continuous_id
    have hd : Tendsto (fun x => ENNReal.ofReal (dist T.root x)) (𝓝 T.root) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hc.tendsto T.root)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hd ε hε] with x hx
    exact (hT.mass_mul_clock_le_dist_root x).trans hx
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hhalf : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεtop (by norm_num)
  have hhalfpos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hη : 0 < (ε / 2).toReal := ENNReal.toReal_pos hhalfpos.ne' hhalf
  obtain ⟨z, hzℓ, hzleaf, hzdist⟩ :=
    MassClockProduct.exists_nonleaf_ancestor_near hT.tree hℓr hη
  have hzℓ_ne : z ≠ ℓ := by
    intro h
    subst z
    exact hzleaf hℓ
  have hanc := MassClockProduct.eventually_isAncestor_of_mem_segment hT.tree hzℓ hzℓ_ne
  have hm := hT.tendsto_descendants_mass_of_isLeaf hℓ hℓr
  have hmt : Tendsto (fun x => (T.ν : Measure X) (descendants T.root x) * T.τ z)
      (𝓝 ℓ) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hm (Or.inr (hT.finite_clock z hzleaf))
  have hd : Tendsto (fun x => ENNReal.ofReal (dist z x)) (𝓝 ℓ)
      (𝓝 (ENNReal.ofReal (dist z ℓ))) :=
    ENNReal.tendsto_ofReal ((continuous_const.dist continuous_id).tendsto ℓ)
  have hzdist' : ENNReal.ofReal (dist z ℓ) < ε / 2 := by
    calc
      ENNReal.ofReal (dist z ℓ) < ENNReal.ofReal ((ε / 2).toReal) := by
        rwa [ENNReal.ofReal_lt_ofReal_iff hη]
      _ = ε / 2 := ENNReal.ofReal_toReal hhalf
  filter_upwards [hanc, ENNReal.tendsto_nhds_zero.mp hmt (ε / 2) hhalfpos,
    hd.eventually (Iio_mem_nhds hzdist')] with x hzx hmx hdx
  calc
    (T.ν : Measure X) (descendants T.root x) * T.τ x
        ≤ (T.ν : Measure X) (descendants T.root x) * T.τ z +
          ENNReal.ofReal (dist z x) := hT.mass_mul_clock_le_of_isAncestor hzx
    _ ≤ ε / 2 + ε / 2 := add_le_add hmx hdx.le
    _ = ε := ENNReal.add_halves ε

end RoutedTree

end AdditiveCoalescentCoupling
