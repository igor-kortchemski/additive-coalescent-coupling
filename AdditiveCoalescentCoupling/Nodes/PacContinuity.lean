module

public import AdditiveCoalescentCoupling.Nodes.PacValueLipschitz

/-!
# Deterministic continuity in Proposition 3.4 (`prop:continuity`)

On an accessible spine, the mass of the side towards the target and the mass of the descendant
cone give the two endpoints of a crossing fibre. These coincide at skeleton points. At a
branchpoint the outgoing spine starts at the lower endpoint and is exhausted at the upper one.
An infinite run is controlled by its remaining sides near its limiting leaf.
-/

public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace PacContinuity

open RoutedTree PacManCrossing PacManExhaustion PacManRecord PacTarget

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X} (hT : T.IsGood)
include hT

private theorem pacValueENN_ne_top (h : I) : T.pacValueENN h ≠ ⊤ := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall T.root).mp hT.compact.isBounded
  have hle : treeHeight T.root ≤ ENNReal.ofReal C := by
    apply iSup_le
    intro x
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal (hC (mem_univ x))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_iSup T.pacValueENN h).trans (hT.iSup_pacValueENN_le_treeHeight.trans hle))

omit hT [MeasurableSpace X] [BorelSpace X] in
/-- Compactness controls distances to `x` on a closed set whose meet fibre over `x` is a singleton. -/
private theorem near_of_meet_ne {r L x : X} (ht : RealTree.IsRealTree X)
    (hc : IsCompact (univ : Set X)) {K : Set X} (hK : IsClosed K)
    (hsep : ∀ y ∈ K, meet r L y = x → y = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ K, dist (meet r L y) x < δ → dist y x < ε := by
  let S := K ∩ (Metric.ball x ε)ᶜ
  have hS : IsCompact S := hc.of_isClosed_subset (hK.inter Metric.isOpen_ball.isClosed_compl)
    (subset_univ _)
  have hopen : IsOpen ((meet r L '' S)ᶜ) :=
    (hS.image (meet_continuous_right ht r L)).isClosed.isOpen_compl
  have hx : x ∈ (meet r L '' S)ᶜ := by
    rintro ⟨y, ⟨hy, hybad⟩, h⟩
    exact hybad (hsep y hy h ▸ Metric.mem_ball_self hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  exact ⟨δ, hδ, fun y hy hd => by
    by_contra! hbad
    exact hball hd ⟨y, ⟨hy, not_lt.mpr hbad⟩, rfl⟩⟩

omit hT [MeasurableSpace X] [BorelSpace X] in
private theorem exists_near_on_segment (ht : RealTree.IsRealTree X) {x y : X}
    (hxy : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ RealTree.segment x y, z ≠ x ∧ z ≠ y ∧ dist z x < ε := by
  obtain ⟨γ, hγ⟩ := (ht x y).1
  let s := min (dist x y) ε / 2
  have hs : 0 < s := half_pos (lt_min (dist_pos.mpr hxy) hε)
  have hsd : s < dist x y := by
    dsimp [s]
    linarith [min_le_left (dist x y) ε, dist_pos.mpr hxy]
  have hse : s < ε := by
    dsimp [s]
    linarith [min_le_right (dist x y) ε]
  have hm : s ∈ Icc 0 (dist x y) := ⟨hs.le, hsd.le⟩
  have hd := hγ.dist_left hm
  refine ⟨γ s, ?_, ?_, ?_, (dist_comm _ _).trans_lt (hd.trans_lt hse)⟩
  · rw [RealTree.segment_eq_image
      (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ]
    exact ⟨s, hm, rfl⟩
  · intro h
    rw [h, dist_self] at hd
    linarith
  · intro h
    rw [h] at hd
    linarith

omit hT [BorelSpace X] in
private theorem spine_state {k : ℕ} {b L : X} {a d : ℝ}
    (A : Accessible T k b L a d) {h : I} (hh : (h : ℝ) ∈ Ioc a (a + d)) :
    (T.pacState h k).B = b ∧ (T.pacState h k).L = L ∧
      (T.pacState h k).H = (h : ℝ) - a ∧ (T.pacState h k).stopped = false := by
  have H := A.hstate ((h : ℝ) - a) (sub_pos.mpr hh.1) (by linarith [hh.2])
  rwa [show a + ((h : ℝ) - a) = h by ring] at H

private theorem spine_crossing {k : ℕ} {b L : X} {a d : ℝ}
    (A : Accessible T k b L a d) {h : I} (hh : (h : ℝ) ∈ Ioc a (a + d)) :
    let c := (T.pacState h (k + 1)).B
    c ∈ RealTree.segment b L ∧
      T.crossingLower L c ≤ (h : ℝ) - a ∧
      (h : ℝ) - a ≤ T.crossingUpper b L c ∧
      ((T.pacState h (k + 1)).stopped = true ↔ (h : ℝ) = a + T.crossingLower L c) := by
  obtain ⟨hB, hL, hH, hact⟩ := spine_state A hh
  have hc := pacState_succ_B hact
  rw [hB, hL, hH] at hc
  have hu : 0 ≤ (h : ℝ) - a := sub_nonneg.mpr hh.1.le
  have hmass : (h : ℝ) - a ≤ T.mass (side b L) := by rw [← A.hd]; linarith [hh.2]
  have hmem := firstCrossing_mem_segment hT b L hu
  have ⟨hp, hq⟩ := (firstCrossing_eq_iff hT A.hbL.1 hmem hu hmass).mp rfl
  have hstop := pacState_succ_stopped_iff hact
  rw [hH, hB, hL, ← hc, ← mass_eq_toReal, ← crossingLower_def] at hstop
  exact ⟨hc ▸ hmem, hc ▸ hp, hc ▸ hq, hstop.trans (by constructor <;> intro H <;> linarith)⟩

private theorem spine_point {k : ℕ} {b L x : X} {a d : ℝ}
    (A : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L)
    {h : I} (hh : (h : ℝ) ∈ Ioc a (a + d))
    (he : (h : ℝ) = a + T.crossingLower L x) :
    T.pacPoint h = x := by
  obtain ⟨hB, hL, hH, hact⟩ := spine_state A hh
  have hc := pacState_succ_B hact
  rw [hB, hL, hH] at hc
  have hu : 0 ≤ (h : ℝ) - a := sub_nonneg.mpr hh.1.le
  have hud : (h : ℝ) - a ≤ T.mass (side b L) := by rw [← A.hd]; linarith [hh.2]
  have hpx : T.crossingLower L x = (h : ℝ) - a := by linarith
  have hcx := (firstCrossing_eq_iff hT A.hbL.1 hx hu hud).mpr
    ⟨hpx.le, hpx ▸ crossingLower_le_crossingUpper hT
      (mem_segment_of_mem_segment_right A.hbL.1 hx)⟩
  have hs := (spine_crossing hT A hh).2.2.2
  rw [hc, hcx] at hs
  rw [T.pacPoint_of_stopped h (k + 1) (hs.mpr he), hc, hcx]

private theorem spine_point_below {k : ℕ} {b L x : X} {a d : ℝ}
    (A : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L)
    {h : I} (hh : (h : ℝ) ∈ Ioc a (a + d))
    (he : (h : ℝ) < a + T.crossingLower L x) :
    T.pacPoint h ∈ side x L ∧ IsStrictAncestor T.root x (T.pacPoint h) := by
  let c := (T.pacState h (k + 1)).B
  obtain ⟨hc, hp, hq, _⟩ := spine_crossing hT A hh
  change c ∈ RealTree.segment b L at hc
  change T.crossingLower L c ≤ (h : ℝ) - a at hp
  have hxL := mem_segment_of_mem_segment_right A.hbL.1 hx
  have hcL := mem_segment_of_mem_segment_right A.hbL.1 hc
  have hxc : IsStrictAncestor T.root x c := by
    have hne : c ≠ x := fun H => by rw [H] at hp; linarith
    rcases isAncestor_total_of_ancestor hT.tree hxL hcL with H | H
    · exact ⟨H, hne.symm⟩
    · have hlt := crossingUpper_lt_crossingLower_of_isStrictAncestor hT A.hbL.1 hc hx ⟨H, hne⟩
      have hle := crossingLower_le_crossingUpper (b := b) hT hxL
      linarith
  have hcy := isAncestor_pacState_B_pacPoint hT h.2.1 h.2.2 (k + 1)
  exact ⟨descendants_subset_side_of_isStrictAncestor hT.tree hxc hcL hcy,
    ⟨isAncestor_trans hT.tree hxc.1 hcy, fun heq =>
      hxc.2 (isAncestor_antisymm hT.tree hxc.1 (heq ▸ hcy))⟩⟩

private theorem spine_point_above {k : ℕ} {b L x : X} {a d : ℝ}
    (A : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L)
    {h : I} (hh : (h : ℝ) ∈ Ioc a (a + d))
    (he : a + T.crossingUpper b L x < (h : ℝ)) :
    T.pacPoint h ∉ descendants T.root x := by
  let c := (T.pacState h (k + 1)).B
  obtain ⟨hc, hp, hq, _⟩ := spine_crossing hT A hh
  change c ∈ RealTree.segment b L at hc
  change (h : ℝ) - a ≤ T.crossingUpper b L c at hq
  have hxL := mem_segment_of_mem_segment_right A.hbL.1 hx
  have hcL := mem_segment_of_mem_segment_right A.hbL.1 hc
  have hcx : IsStrictAncestor T.root c x := by
    have hne : c ≠ x := fun H => by rw [H] at hq; linarith
    rcases isAncestor_total_of_ancestor hT.tree hcL hxL with H | H
    · exact ⟨H, hne⟩
    · have hlt := crossingUpper_lt_crossingLower_of_isStrictAncestor hT A.hbL.1 hx hc
        ⟨H, hne.symm⟩
      have hle := crossingLower_le_crossingUpper (b := b) hT hxL
      linarith
  intro hy
  have hyside := descendants_subset_side_of_isStrictAncestor hT.tree hcx hxL hy
  by_cases hs : (T.pacState h (k + 1)).stopped = true
  · rw [T.pacPoint_of_stopped h (k + 1) hs] at hy
    exact hcx.2 (isAncestor_antisymm hT.tree hcx.1 hy)
  · have hact := (spine_state A hh).2.2.2
    have hs' := Bool.eq_false_of_not_eq_true hs
    have hside := side_eq_oppSide_of_pacState hT h.2.1 h.2.2 hact hs'
    rw [(spine_state A hh).2.1] at hside
    have hmem : T.pacPoint h ∈ side c (T.pacState h (k + 1)).L := by
      refine (side_closed hT.tree (pacState_succ_B_lt_L hT h.2.1 h.2.2 hact hs')).mem_of_tendsto
        (pacState_tendsto_B hT h.2.1 h.2.2) ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      exact pacState_B_mem_remaining_side_of_le hT h.2.1 h.2.2 hn
    rw [hside] at hmem
    rcases mem_insert_iff.mp hmem with heq | hd
    · exact hcx.2 (isAncestor_antisymm hT.tree hcx.1 (show c ∈ descendants T.root x by simpa only [heq] using hy))
    · exact hd.2 hyside

private theorem spine_lower_mem {k : ℕ} {b L x : X} {a d : ℝ}
    (A : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L) (hxL : x ≠ L) :
    a + T.crossingLower L x ∈ Ioc a (a + d) := by
  have hpos := mass_side_pos_of_isStrictAncestor hT
    (show IsStrictAncestor T.root x L from
      ⟨mem_segment_of_mem_segment_right A.hbL.1 hx, hxL⟩)
  have hle := mass_mono T (side_subset_side_of_mem_segment hT.tree hx)
  rw [← A.hd] at hle
  exact ⟨by simpa only [crossingLower_def, lt_add_iff_pos_right] using hpos,
    add_le_add_right hle a⟩

private theorem spine_value {k : ℕ} {b L x : X} {a d : ℝ}
    (A : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L)
    {g h : I} (hg : (g : ℝ) = a) (hh : (h : ℝ) ∈ Ioc a (a + d))
    (he : (h : ℝ) = a + T.crossingLower L x) :
    T.pacValue h = T.pacValue g + (T.τ x).toReal * T.mass (side x L) := by
  obtain ⟨hB, hL, hH, hact⟩ := spine_state A hh
  have hc := pacState_succ_B hact
  rw [hB, hL, hH] at hc
  have hu : 0 ≤ (h : ℝ) - a := sub_nonneg.mpr hh.1.le
  have hud : (h : ℝ) - a ≤ T.mass (side b L) := by rw [← A.hd]; linarith [hh.2]
  have hpx : T.crossingLower L x = (h : ℝ) - a := by linarith
  have hcx := (firstCrossing_eq_iff hT A.hbL.1 hx hu hud).mpr
    ⟨hpx.le, hpx ▸ crossingLower_le_crossingUpper hT
      (mem_segment_of_mem_segment_right A.hbL.1 hx)⟩
  have hxc : (T.pacState h (k + 1)).B = x := hc.trans hcx
  have hs := (spine_crossing hT A hh).2.2.2
  rw [hxc] at hs
  have hmeal := pacState_succ_meal hact
  rw [hB, hL, hH, hcx] at hmeal
  have haI : a ∈ Icc (0 : ℝ) 1 := hg ▸ g.2
  have hsum := (accessible_meal_sum hT A haI).2 ((h : ℝ) - a) (sub_pos.mpr hh.1)
    (by linarith [hh.2])
  rw [show a + ((h : ℝ) - a) = h by ring] at hsum
  have hge : (⟨a, haI⟩ : I) = g := Subtype.ext hg.symm
  rw [hge] at hsum
  have hval := pacValueENN_of_stopped (T := T) h.2 (hs.mpr he)
  rw [Finset.sum_range_succ, ← hsum, hxc, hmeal] at hval
  have hfin : T.τ x * (T.ν : Measure X) (side x L) ≠ ⊤ := by
    intro ht
    exact pacValueENN_ne_top hT h (by rw [hval, ht, add_top])
  simp only [RoutedTree.pacValue, hval, ENNReal.toReal_add (pacValueENN_ne_top hT g) hfin,
    ENNReal.toReal_mul, mass_eq_toReal]

private theorem meet_ne_on_side {x L y : X}
    (hy : y ∈ side x L) (hm : meet T.root L y = x) : y = x := by
  rcases (mem_side_iff hT.tree x L y).mp hy with h | h
  · exact h
  · exact (h (hm ▸ (RealTree.segment_comm L y ▸ meet_mem_segment_xy hT.tree T.root L y))).elim

private theorem clock_ne_top_of_strict {x y : X} (hxy : IsStrictAncestor T.root x y) :
    T.τ x ≠ ⊤ := by
  by_cases hx : x = T.root
  · rw [hx, τ_root hT]
    exact ENNReal.zero_ne_top
  · exact hT.finite_clock x fun hl =>
      hxy.2 (eq_of_isLeaf_of_isAncestor_of_ne_root hl hx hxy.1).symm

private def LeftControl (T : RoutedTree X) (h : I) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h' : I, (h : ℝ) - δ < h' → (h' : ℝ) < h →
    |T.pacValue h - T.pacValue h'| < ε

private def RightControl (T : RoutedTree X) (h : I) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h' : I, (h : ℝ) < h' → (h' : ℝ) < (h : ℝ) + δ →
    |T.pacValue h - T.pacValue h'| < ε

omit hT in
private theorem continuousAt_of_control {h : I}
    (hl : LeftControl T h) (hr : RightControl T h) : ContinuousAt T.pacValue h := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δl, hδl, Hl⟩ := hl ε hε
  obtain ⟨δr, hδr, Hr⟩ := hr ε hε
  refine ⟨min δl δr, lt_min hδl hδr, ?_⟩
  intro h' hd
  change dist (h' : ℝ) (h : ℝ) < _ at hd
  rw [Real.dist_eq] at hd
  have hdl := abs_lt.mp (lt_of_lt_of_le hd (min_le_left δl δr))
  have hdr := abs_lt.mp (lt_of_lt_of_le hd (min_le_right δl δr))
  rw [Real.dist_eq, abs_sub_comm]
  rcases lt_trichotomy h' h with hlt | rfl | hgt
  · exact Hl h' (by linarith [hdl.1]) hlt
  · simpa using hε
  · exact Hr h' hgt (by linarith [hdr.2])

/-- From below a lower crossing endpoint, the target stays on the current side of the spine. -/
private theorem spine_left {k : ℕ} {b L x : X} {a d : ℝ}
    (A : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L) (hxL : x ≠ L)
    {h : I} (he : (h : ℝ) = a + T.crossingLower L x) :
    LeftControl T h := by
  intro ε hε
  have hxLa : IsStrictAncestor T.root x L :=
    ⟨mem_segment_of_mem_segment_right A.hbL.1 hx, hxL⟩
  have hh : (h : ℝ) ∈ Ioc a (a + d) := he ▸ spine_lower_mem hT A hx hxL
  have hπ := spine_point hT A hx hh he
  obtain ⟨η, hη, H⟩ := near_of_meet_ne hT.tree hT.compact (side_closed hT.tree hxLa)
    (fun _ hy hm => meet_ne_on_side hT hy hm) (half_pos hε)
  obtain ⟨v, hv, hvx, _, hvd⟩ := exists_near_on_segment hT.tree hxL hη
  have hvbL := mem_segment_of_mem_segment_right hx hv
  have hxv : IsStrictAncestor T.root x v :=
    ⟨mem_segment_of_mem_segment_left_of_mid hxLa.1 hv, hvx.symm⟩
  have hgap := crossingUpper_lt_crossingLower_of_isStrictAncestor hT A.hbL.1 hx hvbL hxv
  let C := (T.τ x).toReal
  let δ := min ((h : ℝ) - a) (min ((h : ℝ) - (a + T.crossingUpper b L v))
    (ε / (2 * (C + 1))))
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hden : 0 < 2 * (C + 1) := by positivity
  refine ⟨δ, lt_min (sub_pos.mpr hh.1) (lt_min (by linarith) (div_pos hε hden)), ?_⟩
  intro h' hnear hlt
  have hδa : δ ≤ (h : ℝ) - a := min_le_left _ _
  have hδv : δ ≤ (h : ℝ) - (a + T.crossingUpper b L v) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδe : δ ≤ ε / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hh' : (h' : ℝ) ∈ Ioc a (a + d) := ⟨by linarith, hlt.le.trans hh.2⟩
  obtain ⟨hy, hxy⟩ := spine_point_below hT A hx hh' (he ▸ hlt)
  have hyn := spine_point_above hT A hvbL hh' (by linarith)
  let m := meet T.root L (T.pacPoint h')
  have hxm : IsAncestor T.root x m :=
    (isAncestor_meet_iff hT.tree _ _ _ _).mpr ⟨hxLa.1, hxy.1⟩
  have hmv : IsAncestor T.root m v := by
    rcases isAncestor_total_of_ancestor hT.tree (meet_le_left hT.tree _ _ _)
      (mem_segment_of_mem_segment_right hxLa.1 hv) with hm | hm
    · exact hm
    · exact (hyn (isAncestor_trans hT.tree hm (meet_le_right hT.tree _ _ _))).elim
  have hmd : dist m x < η := by
    have := RealTree.mem_segment_iff.mp (mem_segment_of_isAncestor_trans hxm hmv)
    linarith [dist_comm m x, dist_comm v x, dist_nonneg (x := m) (y := v)]
  have hyd := H _ hy hmd
  have hf := hT.pacValue_sub_le x (T.pacPoint h') hxy h h' hπ rfl
  rw [abs_of_pos (sub_pos.mpr hlt), dist_comm] at hf
  have hdiff : (h : ℝ) - h' < ε / (2 * (C + 1)) := by linarith
  have hmul := (lt_div_iff₀ hden).mp hdiff
  change _ ≤ C * ((h : ℝ) - h') + _ at hf
  linarith

/-- From above an upper crossing endpoint, use a nearby ancestor on the current spine. -/
private theorem spine_right_upper {k : ℕ} {b L x : X} {a d : ℝ}
    (A : Accessible T k b L a d) (hx : x ∈ RealTree.segment b L)
    (hxb : x ≠ b) (hxL : x ≠ L) {h : I}
    (he : (h : ℝ) = a + T.crossingUpper b L x) (hπ : T.pacPoint h = x) :
    RightControl T h := by
  intro ε hε
  have hxLa : IsStrictAncestor T.root x L :=
    ⟨mem_segment_of_mem_segment_right A.hbL.1 hx, hxL⟩
  let K := (descendants T.root x \ {x})ᶜ
  have hK : IsClosed K := by
    apply IsOpen.isClosed_compl
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    have hxz : IsStrictAncestor T.root x z := ⟨hz.1, Ne.symm hz.2⟩
    refine ⟨side x z \ {x}, fun y hy => ⟨side_subset_descendants hT.tree hxz.1 hy.1, hy.2⟩,
      strict_side_open hT.tree hxz, ?_⟩
    exact ⟨segment_subset_side hT.tree (RealTree.right_mem_segment x z), hz.2⟩
  obtain ⟨η, hη, H⟩ := near_of_meet_ne hT.tree hT.compact hK (r := T.root) (L := L) (fun y hy hm => by
    by_contra hn
    exact hy ⟨(show y ∈ descendants T.root x by rw [← hm]; exact meet_le_right hT.tree T.root L y), hn⟩) (show 0 < ε / 8 by positivity)
  obtain ⟨u, hus, hux, hut, hum⟩ := tendsto_mass_side_approach_left hT A.hbL.1 hx hxb
  let C := (T.τ x).toReal
  let γ := ε / (8 * (C + 1))
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hclose : ∀ᶠ n in atTop, dist (u n) x < min η (ε / 8) :=
    Metric.tendsto_nhds.mp hut _ (lt_min hη (by positivity))
  have hmass : ∀ᶠ n in atTop, T.mass (side (u n) L) <
      T.mass (descendants T.root x) + γ :=
    (tendsto_order.mp hum).2 _ (lt_add_of_pos_right _ hγ)
  obtain ⟨n, hn, hmn⟩ := (hclose.and hmass).exists
  let z := u n
  have hzseg : z ∈ RealTree.segment b L := segment_prefix hT.tree hx (hus n)
  have hzx : IsStrictAncestor T.root z x :=
    ⟨mem_segment_of_mem_segment_right (mem_segment_of_mem_segment_left_of_mid A.hbL.1 hx)
      (hus n), hux n⟩
  have hzL : z ≠ L := (isStrictAncestor_trans hT.tree hzx hxLa).2
  have gap := crossingUpper_lt_crossingLower_of_isStrictAncestor hT A.hbL.1 hzseg hx hzx
  let p := a + T.crossingLower L z
  have hp := spine_lower_mem hT A hzseg hzL
  let g : I := ⟨p, ⟨A.ha.trans hp.1.le, hp.2.trans A.had⟩⟩
  have hg := spine_point hT A hzseg (h := g) hp rfl
  have hδ : 0 < p - (h : ℝ) := sub_pos.mpr (he ▸ add_lt_add_right gap a)
  have hsmall : p - (h : ℝ) < γ := by
    rw [crossingUpper_of_ne hxb] at he
    change a + T.mass (side z L) - (h : ℝ) < γ
    linarith
  refine ⟨p - (h : ℝ), hδ, ?_⟩
  intro h' hgt hlt
  have hh' : (h' : ℝ) ∈ Ioc a (a + d) := by
    refine ⟨?_, ?_⟩
    · have hp0 := mass_side_pos_of_isStrictAncestor hT hxLa
      have hpq := crossingLower_le_crossingUpper (b := b) hT hxLa.1
      rw [crossingLower_def] at hpq
      linarith
    · linarith [hp.2]
  obtain ⟨_, hzy⟩ := spine_point_below hT A hzseg hh' (by linarith)
  have hyn := spine_point_above hT A hx hh' (he ▸ hgt)
  have hyK : T.pacPoint h' ∈ K := fun hhK => hyn hhK.1
  let m := meet T.root L (T.pacPoint h')
  have hzm : IsAncestor T.root z m := (isAncestor_meet_iff hT.tree _ _ _ _).mpr
    ⟨mem_segment_of_mem_segment_right A.hbL.1 hzseg, hzy.1⟩
  have hmx : IsAncestor T.root m x := by
    rcases isAncestor_total_of_ancestor hT.tree (meet_le_left hT.tree _ _ _) hxLa.1 with h | h
    · exact h
    · exact (hyn (isAncestor_trans hT.tree h (meet_le_right hT.tree _ _ _))).elim
  have hmd : dist m x < η := by
    have := RealTree.mem_segment_iff.mp (mem_segment_of_isAncestor_trans hzm hmx)
    linarith [(lt_min_iff.mp hn).1, dist_nonneg (x := z) (y := m)]
  have hyd := H _ hyK hmd
  have hclock : (T.τ z).toReal ≤ C :=
    ENNReal.toReal_mono (clock_ne_top_of_strict hT hxLa) (hT.clock_mono z x hzx.1)
  have h1 := hT.pacValue_sub_le z x hzx g h hg hπ
  have h2 := hT.pacValue_sub_le z (T.pacPoint h') hzy g h' hg rfl
  change _ ≤ (T.τ z).toReal * |p - (h : ℝ)| + dist z x at h1
  change _ ≤ (T.τ z).toReal * |p - (h' : ℝ)| + dist z (T.pacPoint h') at h2
  rw [abs_of_pos hδ] at h1
  rw [abs_of_pos (show 0 < p - (h' : ℝ) by linarith)] at h2
  have hmul1 := (mul_le_mul_of_nonneg_right hclock hδ.le)
  have hmul2 := mul_le_mul_of_nonneg_left (show p - (h' : ℝ) ≤ p - (h : ℝ) by linarith) hC
  have hmul3 := mul_le_mul_of_nonneg_right hclock (show 0 ≤ p - (h' : ℝ) by linarith)
  have hprod : C * (p - (h : ℝ)) < ε / 8 := by
    have ht := (lt_div_iff₀ (show 0 < 8 * (C + 1) by positivity)).mp hsmall
    linarith
  have hdist := dist_triangle z x (T.pacPoint h')
  have htri := abs_sub_le (T.pacValue h) (T.pacValue g) (T.pacValue h')
  rw [abs_sub_comm (T.pacValue h) (T.pacValue g)] at htri
  have hzxSmall := (lt_min_iff.mp hn).2
  change dist z x < ε / 8 at hzxSmall
  linarith [dist_comm x (T.pacPoint h')]

private theorem leaf_cones_small {ℓ : X} (hl : RealTree.IsLeaf ℓ) (hlr : ℓ ≠ T.root)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z, IsAncestor T.root z ℓ → dist z ℓ < η →
      ∀ y ∈ descendants T.root z, dist y ℓ < ε := by
  obtain ⟨η, hη, H⟩ := near_of_meet_ne hT.tree hT.compact isClosed_univ
    (r := T.root) (L := ℓ) (fun y _ hm =>
      eq_of_isLeaf_of_isAncestor_of_ne_root hl hlr (hm ▸ meet_le_right hT.tree T.root ℓ y)) hε
  refine ⟨η, hη, fun z hz hzd y hy => H y (mem_univ _) ?_⟩
  let m := meet T.root ℓ y
  have hzm : IsAncestor T.root z m :=
    (isAncestor_meet_iff hT.tree _ _ _ _).mpr ⟨hz, hy⟩
  have hml := meet_le_left hT.tree T.root ℓ y
  have hd := RealTree.mem_segment_iff.mp (mem_segment_of_isAncestor_trans hzm hml)
  linarith [dist_nonneg (x := z) (y := m)]

private theorem leaf_clock_small {ℓ : X} (hl : RealTree.IsLeaf ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 ℓ, (T.τ z).toReal * T.mass (descendants T.root z) < ε := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hT.tendsto_mass_mul_clock hl)
  simpa only [Function.comp_apply, ENNReal.toReal_zero, ENNReal.toReal_mul, mass_eq_toReal,
    mul_comm] using ((tendsto_order.mp ht).2 ε hε)

/-- At the start of a spine, compare with a crossing near its target leaf. The weighted
contribution before entering the spine is constant. -/
private theorem spine_right_lower {k : ℕ} {b L : X} {a d : ℝ}
    (A : Accessible T k b L a d) {h : I} (he : (h : ℝ) = a) :
    RightControl T h := by
  intro ε hε
  have hLr : L ≠ T.root := by
    intro heq
    have H := A.hbL
    rw [heq] at H
    exact H.2 (isAncestor_antisymm hT.tree H.1 (RealTree.left_mem_segment T.root b))
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨η, hη, H⟩ := leaf_cones_small hT A.hL hLr hε4
  have hsmall := leaf_clock_small hT A.hL hε4
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨z, hz, hzL, _, hzd⟩ :=
    exists_near_on_segment hT.tree A.hbL.2.symm (lt_min hε4 (lt_min hη hδ))
  rw [RealTree.segment_comm] at hz
  have hzLa := mem_segment_of_mem_segment_right A.hbL.1 hz
  have hdistε := (lt_min_iff.mp hzd).1
  have hdistη := (lt_min_iff.mp (lt_min_iff.mp hzd).2).1
  have hdistδ := (lt_min_iff.mp (lt_min_iff.mp hzd).2).2
  have hzclock : (T.τ z).toReal * T.mass (descendants T.root z) < ε / 4 :=
    hball hdistδ
  let p := a + T.crossingLower L z
  have hp := spine_lower_mem hT A hz hzL
  let g : I := ⟨p, ⟨A.ha.trans hp.1.le, hp.2.trans A.had⟩⟩
  have hπ := spine_point hT A hz (h := g) hp rfl
  have hg := spine_value hT A hz he (h := g) hp rfl
  have hpos : 0 < p - (h : ℝ) := by linarith [hp.1]
  refine ⟨p - (h : ℝ), hpos, ?_⟩
  intro h' hgt hlt
  have hh' : (h' : ℝ) ∈ Ioc a (a + d) := ⟨he ▸ hgt, by linarith [hp.2]⟩
  obtain ⟨_, hzy⟩ := spine_point_below hT A hz hh' (by linarith)
  have hy := H z hzLa hdistη _ hzy.1
  have hmass := mass_mono T (side_subset_descendants hT.tree hzLa)
  have hmul := mul_le_mul_of_nonneg_left hmass (ENNReal.toReal_nonneg (a := T.τ z))
  have hdiff : p - (h' : ℝ) ≤ T.mass (side z L) := by
    change a + T.mass (side z L) - (h' : ℝ) ≤ _
    linarith
  have hmul' := mul_le_mul_of_nonneg_left hdiff (ENNReal.toReal_nonneg (a := T.τ z))
  have hf := hT.pacValue_sub_le z (T.pacPoint h') hzy g h' hπ rfl
  change _ ≤ (T.τ z).toReal * |p - (h' : ℝ)| + _ at hf
  rw [abs_of_pos (show 0 < p - (h' : ℝ) by linarith)] at hf
  have htri := abs_sub_le (T.pacValue h) (T.pacValue g) (T.pacValue h')
  have hdist := dist_triangle z L (T.pacPoint h')
  have hbase : |T.pacValue h - T.pacValue g| =
      (T.τ z).toReal * T.mass (side z L) := by
    rw [hg, abs_of_nonpos] <;> nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := T.τ z))
      (show 0 ≤ T.mass (side z L) from ENNReal.toReal_nonneg)]
  linarith [dist_comm L (T.pacPoint h'), hε]

private theorem spine_advance {k : ℕ} {b L : X} {a d : ℝ}
    (A : Accessible T k b L a d) {h : I} (hh : (h : ℝ) ∈ Ioc a (a + d))
    (hs : (T.pacState h (k + 1)).stopped = false) :
    let c := (T.pacState h (k + 1)).B
    let p := T.crossingLower L c
    let q := T.crossingUpper b L c
    Accessible T (k + 1) c (T.pacState h (k + 1)).L (a + p) (q - p) ∧
      (h : ℝ) ∈ Ioc (a + p) (a + p + (q - p)) := by
  obtain ⟨hb, hL, _, ha⟩ := spine_state A hh
  obtain ⟨hc, hp, hq, hstop⟩ := spine_crossing hT A hh
  have hcb := pacState_succ_B_ne_of_not_stopped hT h.2.1 h.2.2 ha hs
  rw [hb] at hcb
  have hbranch := pacState_succ_B_isBranchpoint_of_not_stopped hT h.2.1 h.2.2 ha hs
  have hnext := pacState_succ_L_eq_Λ_oppSide ha hs
  rw [hL] at hnext
  refine ⟨?_, ?_, by linarith⟩
  · rw [hnext]
    exact accessible_child hT A hc hcb hbranch
  · have hne := mt hstop.mpr (by rw [hs]; decide)
    exact lt_of_le_of_ne (by linarith) (Ne.symm hne)

private theorem active_spine {h : I} (hpos : 0 < (h : ℝ)) (k : ℕ)
    (hs : (T.pacState h k).stopped = false) :
    ∃ a d, Accessible T k (T.pacState h k).B (T.pacState h k).L a d ∧
      (h : ℝ) ∈ Ioc a (a + d) ∧
      ∃ g : I, (g : ℝ) = a ∧ (k = 0 ∨ T.pacPoint g = (T.pacState h k).B) := by
  induction k with
  | zero =>
      exact ⟨0, 1, accessible_root hT, ⟨hpos, by simpa using h.2.2⟩, 0, rfl, Or.inl rfl⟩
  | succ k ih =>
      have hs0 : (T.pacState h k).stopped = false := by
        apply Bool.eq_false_of_not_eq_true
        intro H
        rw [T.pacState_succ_of_stopped _ _ H, H] at hs
        contradiction
      obtain ⟨a, d, A, hh, _⟩ := ih hs0
      obtain ⟨A', hh'⟩ := spine_advance hT A hh hs
      obtain ⟨hc, _, _, _⟩ := spine_crossing hT A hh
      have hcl := pacState_succ_B_strictAncestor_oldL hT h.2.1 h.2.2 hs0 hs
      have hp := spine_lower_mem hT A hc hcl.2
      let g : I := ⟨_, ⟨A.ha.trans hp.1.le, hp.2.trans A.had⟩⟩
      exact ⟨_, _, A', hh', g, rfl, Or.inr (spine_point hT A hc hp rfl)⟩

private theorem pacPoint_isLeaf_of_active {h : I}
    (hs : ∀ n, (T.pacState h n).stopped = false) : RealTree.IsLeaf (T.pacPoint h) := by
  have hne (n : ℕ) : T.pacPoint h ≠ (T.pacState h n).B := by
    intro heq
    have H := isAncestor_pacState_B_pacPoint hT h.2.1 h.2.2 (n + 1)
    rw [heq] at H
    have hlt := pacState_B_strictAncestor hT h.2.1 h.2.2 (hs n) (hs (n + 1))
    exact hlt.2 (isAncestor_antisymm hT.tree hlt.1 H)
  have hm (n : ℕ) : meet (T.pacState h n).B (T.pacPoint h) (T.pacState h n).L =
      (T.pacState h (n + 1)).B := by
    have hnc := pacState_B_mono_ancestor hT h.2.1 h.2.2 n
    have hcy := isAncestor_pacState_B_pacPoint hT h.2.1 h.2.2 (n + 1)
    have hcL := (pacState_succ_B_strictAncestor_oldL hT h.2.1 h.2.2 (hs n) (hs (n+1))).1
    have hy := pacPoint_mem_remaining_side_of_all_active hT h.2.1 h.2.2 hs (n + 1)
    rw [side_eq_oppSide_of_pacState hT h.2.1 h.2.2 (hs n) (hs (n + 1))] at hy
    refine PacManExhaustion.meet_eq_of_isAncestor_of_mem_segment hT.tree
      (mem_segment_of_isAncestor_trans hnc hcy) (mem_segment_of_isAncestor_trans hnc hcL) ?_
    rcases mem_insert_iff.mp hy with H | H
    · exact (hne _ H).elim
    · by_contra hn
      exact H.2 ((mem_side_iff hT.tree _ _ _).mpr (Or.inr hn))
  exact (hT.isLeaf_and_tendsto_of_recordLength_eq_top (T.pacPoint h)
    (recordLength_eq_top_of_meet hT h.2.1 h.2.2 hs hne hm)).1

private theorem continuousAt_of_active {h : I} (hpos : 0 < (h : ℝ))
    (hs : ∀ n, (T.pacState h n).stopped = false) : ContinuousAt T.pacValue h := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let ℓ := T.pacPoint h
  have hleaf := pacPoint_isLeaf_of_active hT hs
  have hlr : ℓ ≠ T.root := by
    intro he
    have hh := (pacPoint_eq_root_iff hT h).mp he
    have ht := pacState_one_stopped_one hT
    have hfalse := hs 1
    rw [hh] at hfalse
    change (T.pacState (1 : ℝ) 1).stopped = false at hfalse
    rw [hfalse] at ht
    contradiction
  have hε4 : 0 < ε / 8 := by positivity
  obtain ⟨η, hη, H⟩ := leaf_cones_small hT hleaf hlr hε4
  have ht := pacState_tendsto_B hT h.2.1 h.2.2
  have hd : ∀ᶠ n in atTop, dist (T.pacState h n).B ℓ < min η (ε / 8) :=
    Metric.tendsto_nhds.mp ht _ (lt_min hη hε4)
  obtain ⟨n, hn, hdn, hcn⟩ := ((eventually_ge_atTop 1).and
    (hd.and (ht.eventually (leaf_clock_small hT hleaf hε4)))).exists
  obtain ⟨a, d, A, hh, g, hg, hgb⟩ := active_spine hT hpos n (hs n)
  have hπg := hgb.resolve_left (by omega)
  let b := (T.pacState h n).B
  have hbL : b ∈ RealTree.segment b (T.pacState h n).L := RealTree.left_mem_segment _ _
  have hbval : a + T.crossingLower (T.pacState h n).L b = a + d := by rw [crossingLower_def, A.hd]
  have hlt : (h : ℝ) < a + d := by
    refine lt_of_le_of_ne hh.2 ?_
    intro he
    have hbx := spine_point hT A hbL hh (hbval.symm ▸ he)
    have hlt := pacState_B_strictAncestor hT h.2.1 h.2.2 (hs n) (hs (n + 1))
    have hac := isAncestor_pacState_B_pacPoint hT h.2.1 h.2.2 (n + 1)
    rw [hbx] at hac
    exact hlt.2 (isAncestor_antisymm hT.tree hlt.1 hac)
  let δ := min ((h : ℝ) - a) (a + d - (h : ℝ))
  have hδa : δ ≤ (h : ℝ) - a := min_le_left _ _
  have hδd : δ ≤ a + d - (h : ℝ) := min_le_right _ _
  refine ⟨δ, lt_min (sub_pos.mpr hh.1) (sub_pos.mpr hlt), ?_⟩
  have hest (h' : I) (h'a : a < (h' : ℝ)) (h'd : (h' : ℝ) < a + d) :
      |T.pacValue g - T.pacValue h'| < ε / 2 := by
    have ⟨_, hb'⟩ := spine_point_below hT A hbL ⟨h'a, h'd.le⟩ (hbval.symm ▸ h'd)
    have hbℓ := isAncestor_pacState_B_pacPoint hT h.2.1 h.2.2 n
    have hy := H b hbℓ (lt_min_iff.mp hdn).1 _ hb'.1
    have hdist := dist_triangle b ℓ (T.pacPoint h')
    have hbound := hT.pacValue_sub_le b (T.pacPoint h') hb' g h' hπg rfl
    have hmass := mass_mono T (side_subset_descendants hT.tree A.hbL.1)
    rw [hg, abs_of_neg (sub_neg.mpr h'a), neg_sub] at hbound
    have hmul := mul_le_mul_of_nonneg_left (show (h' : ℝ) - a ≤
        T.mass (descendants T.root b) by linarith [A.hd]) (ENNReal.toReal_nonneg (a := T.τ b))
    change (T.τ b).toReal * T.mass (descendants T.root b) < ε / 8 at hcn
    have hbd : dist b ℓ < ε / 8 := (lt_min_iff.mp hdn).2
    -- The estimate uses the distance from the base to the leaf and then to the new target.
    linarith [dist_comm ℓ (T.pacPoint h')]
  intro h' hnear
  change dist (h' : ℝ) (h : ℝ) < δ at hnear
  rw [Real.dist_eq, abs_lt] at hnear
  have h1 := hest h hh.1 hlt
  have h2 := hest h' (by linarith [hnear.1]) (by linarith [hnear.2])
  rw [Real.dist_eq]
  have htri := abs_sub_le (T.pacValue h') (T.pacValue g) (T.pacValue h)
  rw [abs_sub_comm (T.pacValue h') (T.pacValue g)] at htri
  linarith

private theorem continuousAt_of_stops {h : I} (hpos : 0 < (h : ℝ))
    (hstops : ∃ n, (T.pacState h n).stopped = true) : ContinuousAt T.pacValue h := by
  classical
  have hn : (Nat.find hstops) ≠ 0 := by
    intro heq
    have H := Nat.find_spec hstops
    rw [heq] at H
    simp at H
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hs : (T.pacState h (k + 1)).stopped = true := by
    change (T.pacState h k.succ).stopped = true
    rw [← hk]
    exact Nat.find_spec hstops
  have ha : (T.pacState h k).stopped = false :=
    Bool.eq_false_of_not_eq_true (Nat.find_min hstops (by omega))
  obtain ⟨a, d, A, hh, _⟩ := active_spine hT hpos k ha
  let b := (T.pacState h k).B
  let L := (T.pacState h k).L
  let x := (T.pacState h (k + 1)).B
  obtain ⟨hx, _, _, hstop⟩ := spine_crossing hT A hh
  have he : (h : ℝ) = a + T.crossingLower L x := hstop.mp hs
  have hxL : x ≠ L := by
    intro heq
    have he' := he
    rw [heq, crossingLower_def, mass_side_self hT, add_zero] at he'
    exact hh.1.ne he'.symm
  have hπ : T.pacPoint h = x := T.pacPoint_of_stopped h (k + 1) hs
  apply continuousAt_of_control (spine_left hT A hx hxL he)
  by_cases hxb : x = b
  · -- Stopping at the base exhausts the current spine.
    cases k with
    | zero =>
        have hh1 : (h : ℝ) = 1 := by
          have hc := (spine_crossing hT (accessible_root hT) (h := h)
            ⟨hpos, by simpa using h.2.2⟩).2.2.2.mp hs
          change x = (T.pacState h 0).B at hxb
          rw [show (T.pacState h 0).B = T.root from rfl] at hxb
          rw [show (T.pacState h 1).B = T.root from hxb, crossingLower_def,
            mass_side_root_initialTarget hT, zero_add] at hc
          exact hc
        intro ε hε
        refine ⟨1, zero_lt_one, fun h' hgt _ => ?_⟩
        linarith [h'.2.2]
    | succ j =>
        have haj : (T.pacState h j).stopped = false :=
          Bool.eq_false_of_not_eq_true (Nat.find_min hstops (by omega))
        obtain ⟨a₀, d₀, A₀, hh₀, _⟩ := active_spine hT hpos j haj
        obtain ⟨A₁, hh₁⟩ := spine_advance hT A₀ hh₀ ha
        obtain ⟨hb, _, _, _⟩ := spine_crossing hT A₀ hh₀
        have hbb := pacState_succ_B_ne_of_not_stopped hT h.2.1 h.2.2 haj ha
        have hbL := pacState_succ_B_strictAncestor_oldL hT h.2.1 h.2.2 haj ha
        have h₁ := (spine_crossing hT A₁ hh₁).2.2.2.mp hs
        rw [show (T.pacState h (j + 1 + 1)).B = b from hxb] at h₁
        have hmass : T.crossingLower (T.pacState h (j + 1)).L b = _ := A₁.hd.symm
        rw [hmass] at h₁
        have heq : (h : ℝ) = a₀ + T.crossingUpper (T.pacState h j).B (T.pacState h j).L b := by
          linarith
        exact spine_right_upper hT A₀ hb hbb hbL.2 heq (hπ.trans hxb)
  · by_cases hbranch : IsBranchpoint x
    · exact spine_right_lower hT (accessible_child hT A hx hxb hbranch) he
    · rw [← crossingUpper_eq_crossingLower_of_not_isBranchpoint hT A.hbL A.hL hx hbranch]
        at he
      exact spine_right_upper hT A hx hxb hxL he hπ

private theorem continuous_pacValue : Continuous T.pacValue := by
  rw [continuous_iff_continuousAt]
  intro h
  rcases eq_or_lt_of_le h.2.1 with h0 | hpos
  · have hl : LeftControl T h := by
      intro ε hε
      exact ⟨1, zero_lt_one, fun h' _ hlt => (hlt.not_ge (h0 ▸ h'.2.1)).elim⟩
    exact continuousAt_of_control hl (spine_right_lower hT (accessible_root hT) h0.symm)
  · by_cases hs : ∃ n, (T.pacState h n).stopped = true
    · exact continuousAt_of_stops hT hpos hs
    · exact continuousAt_of_active hT hpos fun n =>
        Bool.eq_false_of_not_eq_true fun H => hs ⟨n, H⟩

end PacContinuity

/-- Proposition 3.4 (`prop:continuity`), deterministically on a good routed tree. -/
theorem RoutedTree.IsGood.pacValue_continuous
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : RoutedTree X} (hT : T.IsGood) :
    (∀ h : I, T.pacValueENN h ≠ ⊤) ∧ Continuous T.pacValue :=
  ⟨PacContinuity.pacValueENN_ne_top hT, PacContinuity.continuous_pacValue hT⟩



end AdditiveCoalescentCoupling
