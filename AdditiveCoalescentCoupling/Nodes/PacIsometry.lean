module

public import AdditiveCoalescentCoupling.Nodes.RecoveryGood
public import AdditiveCoalescentCoupling.Nodes.TrajectoryMatching
public import AdditiveCoalescentCoupling.Nodes.PacTarget
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.Unfolding
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Isometry and measure recovery from the Pac-Man path (Proposition 4.3, X3b)

For two good routed trees `T` on `X` and `U` on `Y` with equal Pac-Man paths, we close the graph
of the matched positive appetites `{ (π_T h, π_U h) : 0 < h ≤ 1 }` and prove that its projections
are full-measure closed sets, hence whole spaces by full support, and that its fibres are
singletons by preservation of pairwise distances.  This yields the unique isometry equivalence
`X ≃ᵢ Y` sending `T.pacPoint h` to `U.pacPoint h` for every `h : I`, and preserving the root and
the mass measures.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace PacIsometry

open RoutedTree PacManCrossing PacManExhaustion PacManRecord PacTarget

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

variable {T : RoutedTree X} {U : RoutedTree Y}

/-! ## Normalization and continuity at zero -/

/-- Normalization at `0`: the Pac-Man point at appetite `0` is the initial target. -/
theorem pacPoint_zero (hT : T.IsGood) : T.pacPoint (0 : I) = T.initialTarget :=
  PacManExhaustion.pacPoint_zero hT

/-- Normalization at `1`: the Pac-Man point at appetite `1` is the root. -/
theorem pacPoint_one (hT : T.IsGood) : T.pacPoint (1 : I) = T.root :=
  PacManExhaustion.pacPoint_one hT

/-- The volume of `(0, 1]` in the unit interval is `1`. -/
private theorem volume_Ioi_zero : (volume : Measure I) (Set.Ioi (0 : I)) = 1 := by
  rw [unitInterval.volume_Ioi]
  norm_num

omit [BorelSpace X] in
/-- A point `x` strictly inside the initial segment `⟦root, L₀⟧` is not a leaf. -/
private theorem not_isLeaf_of_mem_openSegment {T : RoutedTree X} {x : X}
    (hx : x ∈ RealTree.openSegment T.root T.initialTarget) : ¬ RealTree.IsLeaf x := by
  rw [RealTree.mem_openSegment_iff] at hx
  intro hleaf
  rcases hleaf T.root T.initialTarget hx.1 with h | h
  · exact hx.2.1 h
  · exact hx.2.2 h

/-- The backward record of a point strictly inside the initial segment stops after one step. -/
private theorem recordStopsAt_one_of_mem_openSegment (hT : T.IsGood) {x : X}
    (hx : x ∈ RealTree.openSegment T.root T.initialTarget) : RecordStopsAt T x 1 := by
  rw [RealTree.mem_openSegment_iff] at hx
  have hmeet : meet T.root x T.initialTarget = x :=
    (meet_eq_left_iff hT.tree T.root x T.initialTarget).mpr hx.1
  have hs0 : (T.recordState x 0).stopped = false := rfl
  have hstop1 : (T.recordState x 1).stopped = true :=
    (recordState_succ_stopped_iff T x hs0).mpr (by simpa using hmeet)
  refine ⟨hstop1, ?_⟩
  intro k hk
  interval_cases k
  rfl

/-- For a point strictly inside the initial segment, `h₁` is the mass of the side toward the
initial target. -/
private theorem h₁_eq_mass_side_of_mem_openSegment (hT : T.IsGood) {x : X}
    (hx : x ∈ RealTree.openSegment T.root T.initialTarget) :
    T.h₁ x = T.mass (side x T.initialTarget) := by
  rw [RealTree.mem_openSegment_iff] at hx
  have hstop := recordStopsAt_one_of_mem_openSegment hT (RealTree.mem_openSegment_iff.mpr hx)
  have hmeet : meet T.root x T.initialTarget = x :=
    (meet_eq_left_iff hT.tree T.root x T.initialTarget).mpr hx.1
  rw [h₁_eq_recordPrefixSum_of_recordStopsAt hstop]
  simp only [recordPrefixSum, Finset.range_one, Finset.sum_singleton, zero_add]
  have hmeal := recordState_succ_meal_of_not_stopped T x (n := 0) (by rfl)
  simp only [recordState_zero_B, recordState_zero_L] at hmeal
  rw [hmeal, hmeet]
  rfl

/-- For a point strictly inside the initial segment, `h₀ = 0`. -/
private theorem h₀_eq_zero_of_mem_openSegment (hT : T.IsGood) {x : X}
    (hx : x ∈ RealTree.openSegment T.root T.initialTarget) : T.h₀ x = 0 := by
  have hstop := recordStopsAt_one_of_mem_openSegment hT hx
  rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop (not_isLeaf_of_mem_openSegment hx)]
  simp [recordPrefixSum]

/-- The incoming target at a point strictly inside the initial segment is the initial target. -/
private theorem incomingTarget_eq_initialTarget_of_mem_openSegment (hT : T.IsGood) {x : X}
    (hx : x ∈ RealTree.openSegment T.root T.initialTarget) :
    T.incomingTarget x = T.initialTarget := by
  have hstop := recordStopsAt_one_of_mem_openSegment hT hx
  have hex : ∃ n, (T.recordState x n).stopped = true := ⟨1, hstop.1⟩
  have hfind : Nat.find hex = 1 := natFind_eq_of_recordStopsAt hstop
  rw [T.incomingTarget_spec x hex, hfind]
  rfl

/-- There is a point strictly inside the initial segment whose whole descendant cone lies in any
prescribed ball around the initial target. -/
private theorem exists_openSegment_descendants_subset_ball (hT : T.IsGood) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ RealTree.openSegment T.root T.initialTarget,
      descendants T.root x ⊆ Metric.ball T.initialTarget ε := by
  set r := T.root
  set L := T.initialTarget
  have hd_pos : 0 < dist r L := dist_pos.mpr hT.initialTarget_leaf.2.symm
  obtain ⟨γ, hγ⟩ := (hT.tree r L).1
  by_contra hcon
  push Not at hcon
  have hno : ∀ a : ℝ, 0 < a → a < dist r L →
      ∃ y ∈ descendants r (γ a), ε ≤ dist y L := by
    intro a ha0 had
    have haI : a ∈ Icc 0 (dist r L) := ⟨ha0.le, had.le⟩
    have hγa_open : γ a ∈ RealTree.openSegment r L := by
      rw [RealTree.mem_openSegment_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [RealTree.mem_segment_iff]
        rw [hγ.dist_left haI, hγ.dist_right haI]
        ring
      · intro hre
        have hdist := hγ.dist_left haI
        rw [hre, dist_self] at hdist
        linarith
      · intro heq
        have hdist := hγ.dist_right haI
        rw [heq, dist_self] at hdist
        linarith
    have hnot : ¬ descendants r (γ a) ⊆ Metric.ball L ε := hcon (γ a) hγa_open
    rw [Set.not_subset] at hnot
    obtain ⟨y, hycone, hyball⟩ := hnot
    refine ⟨y, hycone, ?_⟩
    rw [Metric.mem_ball, not_lt] at hyball
    exact hyball
  let a : ℕ → ℝ := fun n => dist r L - dist r L / (n + 2 : ℝ)
  have ha_pos : ∀ n, 0 < a n := by
    intro n
    have hden : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hlt : dist r L / (n + 2 : ℝ) < dist r L := by
      apply div_lt_self hd_pos
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    dsimp [a]
    linarith
  have ha_lt : ∀ n, a n < dist r L := by
    intro n
    have hden : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hpos : 0 < dist r L / (n + 2 : ℝ) := div_pos hd_pos hden
    dsimp [a]
    linarith
  have ha_tendsto : Tendsto a atTop (𝓝 (dist r L)) := by
    have hzero : Tendsto (fun n : ℕ => dist r L / (n + 2 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (dist r L)).comp
        (tendsto_add_atTop_nat 2)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h
    simpa [a] using tendsto_const_nhds.sub hzero
  choose y hycone hyfar using fun n => hno (a n) (ha_pos n) (ha_lt n)
  obtain ⟨y₀, -, φ, hφ, hy_lim⟩ :=
    hT.compact.tendsto_subseq (s := Set.univ) (x := y) (fun n => mem_univ _)
  have ha_sub : Tendsto (a ∘ φ) atTop (𝓝 (dist r L)) :=
    ha_tendsto.comp hφ.tendsto_atTop
  have hx_sub : Tendsto (fun n => γ (a (φ n))) atTop (𝓝 L) := by
    rw [← hγ.2.1]
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hev : ∀ᶠ n : ℕ in atTop, |a (φ n) - dist r L| < δ := by
      have h := (Metric.tendsto_nhds.mp ha_sub) δ hδ
      filter_upwards [h] with n hn
      simpa [Real.dist_eq] using hn
    filter_upwards [hev] with n hn
    have hmem : a (φ n) ∈ Icc (0 : ℝ) (dist r L) := ⟨(ha_pos (φ n)).le, (ha_lt (φ n)).le⟩
    have hdist := hγ.2.2 (a (φ n)) hmem (dist r L) ⟨hd_pos.le, le_rfl⟩
    rwa [hdist]
  have hdist_eq : ∀ n, dist r (y (φ n)) =
      dist r (γ (a (φ n))) + dist (γ (a (φ n))) (y (φ n)) := by
    intro n
    exact (RealTree.mem_segment_iff.mp (hycone (φ n))).symm
  have h1 : Tendsto (fun n => dist r (y (φ n))) atTop (𝓝 (dist r y₀)) :=
    (continuous_const.dist continuous_id).tendsto y₀ |>.comp hy_lim
  have hLdist : Tendsto (fun n => dist r (γ (a (φ n)))) atTop (𝓝 (dist r L)) :=
    (continuous_const.dist continuous_id).tendsto L |>.comp hx_sub
  have hLR : Tendsto (fun n => dist (γ (a (φ n))) (y (φ n))) atTop (𝓝 (dist L y₀)) :=
    hx_sub.dist hy_lim
  have hsum : Tendsto (fun n => dist r (γ (a (φ n))) + dist (γ (a (φ n))) (y (φ n)))
      atTop (𝓝 (dist r L + dist L y₀)) := hLdist.add hLR
  have h2 : Tendsto (fun n => dist r (y (φ n))) atTop (𝓝 (dist r L + dist L y₀)) :=
    hsum.congr (fun n => (hdist_eq n).symm)
  have hlim_eq : dist r y₀ = dist r L + dist L y₀ := tendsto_nhds_unique h1 h2
  have hLmem : L ∈ RealTree.segment r y₀ := RealTree.mem_segment_iff.mpr hlim_eq.symm
  have hy_eq : y₀ = L := by
    rcases hT.initialTarget_leaf.1 r y₀ hLmem with h | h
    · exact absurd h hT.initialTarget_leaf.2
    · exact h.symm
  have hdist_lim : Tendsto (fun n => dist (y (φ n)) L) atTop (𝓝 (dist y₀ L)) :=
    hy_lim.dist tendsto_const_nhds
  have hε_le : ε ≤ dist y₀ L :=
    ge_of_tendsto hdist_lim (Eventually.of_forall fun n => hyfar (φ n))
  rw [hy_eq, dist_self] at hε_le
  linarith

/-- The right-continuity of `pacPoint` at appetite `0`: as `h → 0`, Pac-Man's final position
approaches the initial target leaf. -/
theorem pacPoint_tendsto_initialTarget {T : RoutedTree X} (hT : T.IsGood) :
    Tendsto T.pacPoint (𝓝 (0 : I)) (𝓝 T.initialTarget) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hxopen, hxsub⟩ := exists_openSegment_descendants_subset_ball hT hε
  have hh₁_eq := h₁_eq_mass_side_of_mem_openSegment hT hxopen
  have hh₁_pos : 0 < T.h₁ x := by
    rw [hh₁_eq]
    rw [RealTree.mem_openSegment_iff] at hxopen
    exact mass_side_pos_of_isStrictAncestor hT ⟨hxopen.1, hxopen.2.2⟩
  have hh₀_zero := h₀_eq_zero_of_mem_openSegment hT hxopen
  have hclose : ∀ᶠ h : I in 𝓝 (0 : I), (h : ℝ) < T.h₁ x := by
    have hball : Metric.ball (0 : I) (T.h₁ x) ∈ 𝓝 (0 : I) := Metric.ball_mem_nhds _ hh₁_pos
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hh
    change |(h : ℝ) - 0| < T.h₁ x at hh
    rwa [sub_zero, abs_of_nonneg h.2.1] at hh
  filter_upwards [hclose] with h hhlt
  by_cases hh0 : (h : ℝ) = 0
  · have hzero : h = (0 : I) := Subtype.ext hh0
    rw [hzero, pacPoint_zero hT]
    simpa using hε
  · have hhpos : 0 < (h : ℝ) := lt_of_le_of_ne h.2.1 (Ne.symm hh0)
    have hmemdesc : T.pacPoint h ∈ descendants T.root x := by
      have hIoc : (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) := by
        rw [hh₀_zero]
        exact ⟨hhpos, le_of_lt hhlt⟩
      by_cases hxb : IsBranchpoint x
      · have hmem := ((hT.pacPoint_target x).2 hxb).1 h hIoc
        have hin := incomingTarget_eq_initialTarget_of_mem_openSegment hT hxopen
        rw [hin] at hmem
        exact side_subset_descendants hT.tree (RealTree.mem_openSegment_iff.mp hxopen).1 hmem
      · have hxskel : x ∈ paperSkeleton X := ⟨not_isLeaf_of_mem_openSegment hxopen, hxb⟩
        exact ((hT.pacPoint_target x).1 hxskel).1 h hIoc
    exact hxsub hmemdesc

/-! ## Closure of the matched graph -/

/-- The graph of positive-appetite Pac-Man points. -/
def pacGraph (T : RoutedTree X) (U : RoutedTree Y) : Set (X × Y) :=
  {p | ∃ h : I, 0 < (h : ℝ) ∧ p = (T.pacPoint h, U.pacPoint h)}

/-- The closed relation generated by the matched positive-appetite Pac-Man points. -/
def pacRelation (T : RoutedTree X) (U : RoutedTree Y) : Set (X × Y) :=
  closure (pacGraph T U)

omit [BorelSpace X] [BorelSpace Y] in
/-- Every matched point with positive appetite belongs to the closed relation. -/
theorem mem_pacRelation_of_pos {T : RoutedTree X} {U : RoutedTree Y} {h : I}
    (hh : 0 < (h : ℝ)) : (T.pacPoint h, U.pacPoint h) ∈ pacRelation T U :=
  subset_closure ⟨h, hh, rfl⟩

/-- The equality of pairwise distances on the positive-appetite graph survives closure. -/
theorem dist_eq_on_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) {p q : X × Y}
    (hp : p ∈ pacRelation T U) (hq : q ∈ pacRelation T U) :
    dist p.1 q.1 = dist p.2 q.2 := by
  let K : Set ((X × Y) × (X × Y)) :=
    {pq | dist pq.1.1 pq.2.1 = dist pq.1.2 pq.2.2}
  have hK : IsClosed K := by
    have h1 : Continuous (fun pq : (X × Y) × (X × Y) => dist pq.1.1 pq.2.1) := by fun_prop
    have h2 : Continuous (fun pq : (X × Y) × (X × Y) => dist pq.1.2 pq.2.2) := by fun_prop
    exact isClosed_eq h1 h2
  have hsub : pacGraph T U ×ˢ pacGraph T U ⊆ K := by
    rintro ⟨p, q⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact TrajectoryMatching.dist_pacPoint_root hT hU heq hu hv
  have hpK : (p, q) ∈ closure (pacGraph T U ×ˢ pacGraph T U) := by
    rw [closure_prod_eq]
    exact ⟨hp, hq⟩
  exact closure_minimal hsub hK hpK

/-- The relation is compact (and closed). -/
private theorem isCompact_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood) :
    IsCompact (pacRelation T U) := by
  let _pacIsometryCompactX : CompactSpace X := isCompact_univ_iff.mp hT.isGood.compact
  let _pacIsometryCompactY : CompactSpace Y := isCompact_univ_iff.mp hU.isGood.compact
  exact isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)

/-- The first projection of the closed relation is closed. -/
theorem isClosed_fst_image_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood) :
    IsClosed (Prod.fst '' pacRelation T U) := by
  let _pacIsometryCompactX : CompactSpace X := isCompact_univ_iff.mp hT.isGood.compact
  let _pacIsometryCompactY : CompactSpace Y := isCompact_univ_iff.mp hU.isGood.compact
  exact ((isCompact_pacRelation hT hU).image continuous_fst).isClosed

/-- The second projection of the closed relation is closed. -/
theorem isClosed_snd_image_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood) :
    IsClosed (Prod.snd '' pacRelation T U) := by
  let _pacIsometryCompactX : CompactSpace X := isCompact_univ_iff.mp hT.isGood.compact
  let _pacIsometryCompactY : CompactSpace Y := isCompact_univ_iff.mp hU.isGood.compact
  exact ((isCompact_pacRelation hT hU).image continuous_snd).isClosed

/-- The first projection of the closed relation has full `T.ν`-measure. -/
theorem measure_fst_image_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood) :
    (T.ν : Measure X) (Prod.fst '' pacRelation T U) = 1 := by
  have hclosed := isClosed_fst_image_pacRelation hT hU
  have hmeas : MeasurableSet (Prod.fst '' pacRelation T U) := hclosed.measurableSet
  have hsub : Set.Ioi (0 : I) ⊆ T.pacPoint ⁻¹' (Prod.fst '' pacRelation T U) := by
    intro h hh
    exact ⟨(T.pacPoint h, U.pacPoint h), mem_pacRelation_of_pos (T := T) (U := U) hh, rfl⟩
  have hvol : (volume : Measure I) (T.pacPoint ⁻¹' (Prod.fst '' pacRelation T U)) = 1 := by
    apply le_antisymm
    · calc (volume : Measure I) (T.pacPoint ⁻¹' (Prod.fst '' pacRelation T U))
          ≤ (volume : Measure I) univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    · rw [← volume_Ioi_zero]
      exact measure_mono hsub
  calc
    (T.ν : Measure X) (Prod.fst '' pacRelation T U)
        = ((volume : Measure I).map T.pacPoint) (Prod.fst '' pacRelation T U) := by
            rw [hT.map_pacPoint]
      _ = (volume : Measure I) (T.pacPoint ⁻¹' (Prod.fst '' pacRelation T U)) := by
            rw [Measure.map_apply_of_aemeasurable hT.aemeasurable_pacPoint hmeas]
      _ = 1 := hvol

/-- The second projection of the closed relation has full `U.ν`-measure. -/
theorem measure_snd_image_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood) :
    (U.ν : Measure Y) (Prod.snd '' pacRelation T U) = 1 := by
  have hclosed := isClosed_snd_image_pacRelation hT hU
  have hmeas : MeasurableSet (Prod.snd '' pacRelation T U) := hclosed.measurableSet
  have hsub : Set.Ioi (0 : I) ⊆ U.pacPoint ⁻¹' (Prod.snd '' pacRelation T U) := by
    intro h hh
    exact ⟨(T.pacPoint h, U.pacPoint h), mem_pacRelation_of_pos (T := T) (U := U) hh, rfl⟩
  have hvol : (volume : Measure I) (U.pacPoint ⁻¹' (Prod.snd '' pacRelation T U)) = 1 := by
    apply le_antisymm
    · calc (volume : Measure I) (U.pacPoint ⁻¹' (Prod.snd '' pacRelation T U))
          ≤ (volume : Measure I) univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    · rw [← volume_Ioi_zero]
      exact measure_mono hsub
  calc
    (U.ν : Measure Y) (Prod.snd '' pacRelation T U)
        = ((volume : Measure I).map U.pacPoint) (Prod.snd '' pacRelation T U) := by
            rw [hU.map_pacPoint]
      _ = (volume : Measure I) (U.pacPoint ⁻¹' (Prod.snd '' pacRelation T U)) := by
            rw [Measure.map_apply_of_aemeasurable hU.aemeasurable_pacPoint hmeas]
      _ = 1 := hvol

/-- Surjectivity of the second projection: each `x : X` is paired with some `y : Y` in the
closed relation. -/
theorem exists_snd_mem_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (x : X) :
    ∃ y : Y, (x, y) ∈ pacRelation T U := by
  by_contra hx
  have hxcompl : x ∈ (Prod.fst '' pacRelation T U)ᶜ := by
    rintro ⟨⟨x', y⟩, hxy, rfl⟩
    exact hx ⟨y, hxy⟩
  have hclosed := isClosed_fst_image_pacRelation hT hU
  have hpos : 0 < (T.ν : Measure X) (Prod.fst '' pacRelation T U)ᶜ :=
    hT.isGood.full_support _ hclosed.isOpen_compl ⟨x, hxcompl⟩
  have hzero : (T.ν : Measure X) (Prod.fst '' pacRelation T U)ᶜ = 0 := by
    have hmeas : MeasurableSet (Prod.fst '' pacRelation T U) := hclosed.measurableSet
    rw [measure_compl hmeas (measure_ne_top _ _),
      measure_fst_image_pacRelation hT hU, measure_univ, tsub_self]
  exact (ne_of_gt hpos) hzero

/-- Surjectivity of the first projection: each `y : Y` is paired with some `x : X` in the
closed relation. -/
theorem exists_fst_mem_pacRelation (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (y : Y) :
    ∃ x : X, (x, y) ∈ pacRelation T U := by
  by_contra hy
  have hycompl : y ∈ (Prod.snd '' pacRelation T U)ᶜ := by
    rintro ⟨⟨x, y'⟩, hxy, rfl⟩
    exact hy ⟨x, hxy⟩
  have hclosed := isClosed_snd_image_pacRelation hT hU
  have hpos : 0 < (U.ν : Measure Y) (Prod.snd '' pacRelation T U)ᶜ :=
    hU.isGood.full_support _ hclosed.isOpen_compl ⟨y, hycompl⟩
  have hzero : (U.ν : Measure Y) (Prod.snd '' pacRelation T U)ᶜ = 0 := by
    have hmeas : MeasurableSet (Prod.snd '' pacRelation T U) := hclosed.measurableSet
    rw [measure_compl hmeas (measure_ne_top _ _),
      measure_snd_image_pacRelation hT hU, measure_univ, tsub_self]
  exact (ne_of_gt hpos) hzero

/-- Distance preservation makes every fibre of the closed relation a singleton. -/
theorem eq_of_mem_pacRelation_same_fst (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) {x : X} {y₁ y₂ : Y}
    (h₁ : (x, y₁) ∈ pacRelation T U) (h₂ : (x, y₂) ∈ pacRelation T U) : y₁ = y₂ := by
  have hd := dist_eq_on_pacRelation hT hU heq h₁ h₂
  simp only [dist_self] at hd
  exact dist_eq_zero.mp hd.symm

/-! ## The isometry equivalence -/

/-- The isometry map `X → Y` obtained by choosing the unique partner in the closed relation. -/
noncomputable def isometryMap (hT : T.RecoveryGood) (hU : U.RecoveryGood) : X → Y :=
  fun x => Classical.choose (exists_snd_mem_pacRelation hT hU x)

theorem isometryMap_mem (hT : T.RecoveryGood) (hU : U.RecoveryGood) (x : X) :
    (x, isometryMap hT hU x) ∈ pacRelation T U :=
  Classical.choose_spec (exists_snd_mem_pacRelation hT hU x)

theorem isometryMap_eq_of_mem (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) {x : X} {y : Y}
    (hxy : (x, y) ∈ pacRelation T U) : isometryMap hT hU x = y :=
  eq_of_mem_pacRelation_same_fst hT hU heq (isometryMap_mem hT hU x) hxy

theorem isometryMap_isometry (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) : Isometry (isometryMap hT hU) :=
  Isometry.of_dist_eq fun x x' =>
    (dist_eq_on_pacRelation hT hU heq (isometryMap_mem hT hU x)
      (isometryMap_mem hT hU x')).symm

theorem isometryMap_injective (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) : Function.Injective (isometryMap hT hU) :=
  (isometryMap_isometry hT hU heq).injective

theorem isometryMap_surjective (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) : Function.Surjective (isometryMap hT hU) := by
  intro y
  obtain ⟨x, hx⟩ := exists_fst_mem_pacRelation hT hU y
  exact ⟨x, isometryMap_eq_of_mem hT hU heq hx⟩

/-- The isometry equivalence between the two carriers. -/
noncomputable def isometryEquiv (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) : X ≃ᵢ Y :=
  { toEquiv := Equiv.ofBijective (isometryMap hT hU)
      ⟨isometryMap_injective hT hU heq, isometryMap_surjective hT hU heq⟩
    isometry_toFun := isometryMap_isometry hT hU heq }

@[simp] theorem isometryEquiv_apply (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) (x : X) :
    isometryEquiv hT hU heq x = isometryMap hT hU x := rfl

/-- Agreement on positive appetites. -/
theorem isometryMap_pacPoint_of_pos (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) {h : I} (hh : 0 < (h : ℝ)) :
    isometryMap hT hU (T.pacPoint h) = U.pacPoint h :=
  isometryMap_eq_of_mem hT hU heq (mem_pacRelation_of_pos (T := T) (U := U) hh)

/-- Agreement at appetite `0`, by continuity at `0`. -/
theorem isometryMap_pacPoint_zero (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    isometryMap hT hU (T.pacPoint (0 : I)) = U.pacPoint (0 : I) := by
  rw [pacPoint_zero hT.isGood, pacPoint_zero hU.isGood]
  have hf_cont : Continuous (isometryMap hT hU) :=
    (isometryMap_isometry hT hU heq).continuous
  have hTendT : Tendsto T.pacPoint (𝓝 (0 : I)) (𝓝 T.initialTarget) :=
    pacPoint_tendsto_initialTarget hT.isGood
  have hTendU : Tendsto U.pacPoint (𝓝 (0 : I)) (𝓝 U.initialTarget) :=
    pacPoint_tendsto_initialTarget hU.isGood
  have hTendF_nhds : Tendsto (fun h : I => isometryMap hT hU (T.pacPoint h))
      (𝓝 (0 : I)) (𝓝 (isometryMap hT hU T.initialTarget)) :=
    (hf_cont.tendsto T.initialTarget).comp hTendT
  have hTendF_punct : Tendsto (fun h : I => isometryMap hT hU (T.pacPoint h))
      (𝓝[≠] (0 : I)) (𝓝 U.initialTarget) := by
    have hU_punct : Tendsto (fun h : I => U.pacPoint h) (𝓝[≠] (0 : I)) (𝓝 U.initialTarget) :=
      hTendU.mono_left nhdsWithin_le_nhds
    have hev : (fun h : I => U.pacPoint h) =ᶠ[𝓝[≠] (0 : I)]
        (fun h : I => isometryMap hT hU (T.pacPoint h)) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hpos : 0 < (h : ℝ) := by
        refine lt_of_le_of_ne h.2.1 ?_
        intro h0
        exact hh (Subtype.ext h0.symm)
      exact (isometryMap_pacPoint_of_pos hT hU heq hpos).symm
    exact hU_punct.congr' hev
  have hTendF_punct' : Tendsto (fun h : I => isometryMap hT hU (T.pacPoint h))
      (𝓝[≠] (0 : I)) (𝓝 (isometryMap hT hU T.initialTarget)) :=
    hTendF_nhds.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hTendF_punct' hTendF_punct

/-- Agreement at every appetite. -/
theorem isometryEquiv_pacPoint (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) (h : I) :
    isometryEquiv hT hU heq (T.pacPoint h) = U.pacPoint h := by
  rcases eq_or_lt_of_le h.2.1 with h0 | hpos
  · rw [show h = (0 : I) from Subtype.ext h0.symm, isometryEquiv_apply]
    exact isometryMap_pacPoint_zero hT hU heq
  · rw [isometryEquiv_apply]
    exact isometryMap_pacPoint_of_pos hT hU heq hpos

/-- Agreement at the root. -/
theorem isometryEquiv_root (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    isometryEquiv hT hU heq T.root = U.root := by
  rw [← pacPoint_one hT.isGood, ← pacPoint_one hU.isGood]
  exact isometryEquiv_pacPoint hT hU heq (1 : I)

/-- Preservation of the mass measures. -/
theorem isometryEquiv_map_measure (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    (T.ν : Measure X).map (isometryEquiv hT hU heq) = (U.ν : Measure Y) := by
  have hf_meas : Measurable (isometryEquiv hT hU heq) :=
    (isometryEquiv hT hU heq).continuous.measurable
  have hcomp : (isometryEquiv hT hU heq) ∘ T.pacPoint = U.pacPoint := by
    funext h
    exact isometryEquiv_pacPoint hT hU heq h
  calc
    (T.ν : Measure X).map (isometryEquiv hT hU heq)
        = ((volume : Measure I).map T.pacPoint).map (isometryEquiv hT hU heq) := by
            rw [hT.map_pacPoint]
      _ = (volume : Measure I).map ((isometryEquiv hT hU heq) ∘ T.pacPoint) := by
            rw [AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable
              hT.aemeasurable_pacPoint]
      _ = (volume : Measure I).map U.pacPoint := by rw [hcomp]
      _ = (U.ν : Measure Y) := hU.map_pacPoint

/-- **Proposition 4.3, X3b**: equality of the Pac-Man paths of two good routed trees on possibly
different carriers defines a unique isometry equivalence sending matched Pac-Man points to each
other, the root to the root, and the mass measures to each other. -/
theorem exists_isometry_of_pacPath_eq (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    ∃ f : X ≃ᵢ Y, (∀ h : I, f (T.pacPoint h) = U.pacPoint h) ∧ f T.root = U.root ∧
      (T.ν : Measure X).map f = (U.ν : Measure Y) :=
  ⟨isometryEquiv hT hU heq,
    isometryEquiv_pacPoint hT hU heq,
    isometryEquiv_root hT hU heq,
    isometryEquiv_map_measure hT hU heq⟩

end PacIsometry

end AdditiveCoalescentCoupling
