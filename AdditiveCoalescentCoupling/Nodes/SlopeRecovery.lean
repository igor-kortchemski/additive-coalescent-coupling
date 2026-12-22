module

public import AdditiveCoalescentCoupling.Nodes.SpineFibres
public import AdditiveCoalescentCoupling.Nodes.PacContinuity

/-!
# Slope recovery along an accessible spine (Proposition 4.3, P1b)

For a good routed tree `T` and an accessible spine `Accessible T k b L a d`, this module
supplies the slope fields of `Spine.AccessibleSpine` through `CrossingFibres.toAccessibleSpine`:
the real clock `τ` along the normalized geodesic, its continuity and strict monotonicity on
`[0, 1)`, the clamped Pac-Man path `F`, and the slope identities

* `τ (c u) * u ≤ F (a + u) - F (a)` for `0 < u ≤ d` (from F4 exhaustion and monotonicity of the
  clock along descendants),
* `F (a + p s) - F (a) = τ s * p s` and `F (a + q s) - F (a) = τ s * q s` for `s ∈ [0, 1)`.

Consequently the running minimum of slopes `D_{F,a}(u)` equals `τ (c u)`, and its level sets are
exactly the crossing fibres `[p(c u), q(c u)] ∩ (0, d]`. All statements are deterministic on
`T.IsGood`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling.SlopeRecovery

open RoutedTree PacManCrossing PacManExhaustion PacManRecord SpineFibres

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X} {k : ℕ} {b L : X} {a d : ℝ}

/-! ## The clock and the clamped Pac-Man path -/

/-- The real clock along the normalized geodesic from `b` to `L`. -/
noncomputable def slopeClock (hT : T.IsGood) (b L : X) (s : ℝ) : ℝ :=
  (T.τ (param hT.tree b L s)).toReal

/-- The Pac-Man path `F` as a function of a real appetite, clamped to `[0, 1]`. -/
noncomputable def pacF (T : RoutedTree X) (t : ℝ) : ℝ :=
  T.pacValue (Set.projIcc (0 : ℝ) 1 zero_le_one t)

@[simp] theorem slopeClock_apply (hT : T.IsGood) (b L : X) (s : ℝ) :
    slopeClock hT b L s = (T.τ (param hT.tree b L s)).toReal := rfl

theorem pacF_eq (T : RoutedTree X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pacF T t = T.pacValue ⟨t, ht⟩ := by
  simp [pacF, Set.projIcc_of_mem zero_le_one ht]

/-! ## Elementary properties of the spine parameterization -/

private theorem param_mem_segment' {hT : T.IsGood} {hacc : Accessible T k b L a d} {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    param hT.tree b L s ∈ RealTree.segment b L ∧ param hT.tree b L s ≠ L ∧
      IsAncestor T.root (param hT.tree b L s) L := by
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hmem : param hT.tree b L s ∈ RealTree.segment b L := param_mem_segment hT.tree hsIcc
  have hne : param hT.tree b L s ≠ L := by
    intro hEq
    have hEq' : param hT.tree b L s = param hT.tree b L 1 := by rw [hEq, param_one]
    exact (ne_of_lt hs.2) (param_injOn hT.tree hacc.hbL.2 hsIcc ⟨zero_le_one, le_rfl⟩ hEq')
  exact ⟨hmem, hne, mem_segment_of_mem_segment_right hacc.hbL.1 hmem⟩

omit [BorelSpace X] in
/-- A point of `[b, L)` is either the root or is not a leaf. -/
private theorem eq_root_or_not_isLeaf_of_mem_segment {hacc : Accessible T k b L a d}
    {x : X} (hx : x ∈ RealTree.segment b L) (hxL : x ≠ L) :
    x = T.root ∨ ¬ RealTree.IsLeaf x := by
  by_cases hxr : x = T.root
  · exact Or.inl hxr
  · right
    intro hleaf
    have hxroot : x ∈ RealTree.segment T.root L :=
      mem_segment_of_mem_segment_right hacc.hbL.1 hx
    rcases hleaf T.root L hxroot with h | h
    · exact hxr h
    · exact hxL h

/-- The clock at a point of `[b, L)` is finite. -/
private theorem tau_ne_top_of_mem_segment {hT : T.IsGood} {hacc : Accessible T k b L a d}
    {x : X} (hx : x ∈ RealTree.segment b L) (hxL : x ≠ L) : T.τ x ≠ ⊤ := by
  rcases eq_root_or_not_isLeaf_of_mem_segment (hacc := hacc) hx hxL with hroot | hnl
  · rw [hroot, τ_root hT]
    simp
  · exact hT.finite_clock x hnl

/-- The clock at `param s`, `s ∈ [0, 1)`, is finite. -/
private theorem tau_param_ne_top {hT : T.IsGood} {hacc : Accessible T k b L a d} {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : T.τ (param hT.tree b L s) ≠ ⊤ := by
  obtain ⟨hmem, hne, _⟩ := param_mem_segment' (hT := hT) (hacc := hacc) hs
  exact tau_ne_top_of_mem_segment (hT := hT) (hacc := hacc) hmem hne

/-- Monotonicity of the real clock along descendants, provided the upper point is not a leaf
(or is the root). -/
private theorem toReal_clock_le_of_isAncestor (hT : T.IsGood) {x y : X}
    (hxy : IsAncestor T.root x y) (hy : y = T.root ∨ ¬ RealTree.IsLeaf y) :
    (T.τ x).toReal ≤ (T.τ y).toReal := by
  rcases hy with rfl | hnl
  · have hx : x = T.root := by
      rw [IsAncestor, RealTree.mem_segment_iff] at hxy
      simp only [dist_self] at hxy
      have hsym : dist T.root x = dist x T.root := dist_comm T.root x
      have hnonneg : 0 ≤ dist T.root x := dist_nonneg
      exact (dist_eq_zero.mp (by linarith)).symm
    rw [hx]
  · exact ENNReal.toReal_mono (hT.finite_clock y hnl) (hT.clock_mono x y hxy)

/-! ## Continuity and strict monotonicity of the clock -/

/-- The clock along the spine is continuous on `[b, L)`. -/
theorem slopeClock_continuousOn (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    ContinuousOn (slopeClock hT b L) (Ico (0 : ℝ) 1) := by
  intro s0 hs0
  -- Choose an auxiliary point strictly beyond `s0` on the spine.
  set s1 : ℝ := (s0 + 1) / 2 with hs1def
  have hs0_lt_s1 : s0 < s1 := by dsimp [s1]; linarith [hs0.2]
  have hs1_lt_one : s1 < 1 := by dsimp [s1]; linarith [hs0.2]
  have hs1Icc : s1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs0.1, hs0_lt_s1], hs1_lt_one.le⟩
  set x1 : X := param hT.tree b L s1 with hx1def
  have hx1mem_bL : x1 ∈ RealTree.segment b L := param_mem_segment hT.tree hs1Icc
  have hx1mem : x1 ∈ RealTree.segment T.root L :=
    mem_segment_of_mem_segment_right hacc.hbL.1 hx1mem_bL
  have hx1_ne_root : x1 ≠ T.root := by
    intro hEq
    have hb_eq_root : b = T.root := by
      have hroot_mem : T.root ∈ RealTree.segment b L := by
        rw [← hEq]
        exact hx1mem_bL
      have hb_mem : b ∈ RealTree.segment T.root L := hacc.hbL.1
      rw [RealTree.mem_segment_iff] at hroot_mem hb_mem
      have hsym : dist T.root b = dist b T.root := dist_comm T.root b
      have h0 : dist T.root b = 0 := by linarith [dist_nonneg (x := T.root) (y := b)]
      exact (dist_eq_zero.mp h0).symm
    have hs10 : s1 = 0 := by
      have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      apply param_injOn hT.tree hacc.hbL.2 hs1Icc h0mem
      rw [param_zero, ← hx1def, hEq, hb_eq_root]
    linarith [hs0_lt_s1, hs0.1, hs10]
  have hx1_ne_L : x1 ≠ L := by
    intro hEq
    have hEq' : param hT.tree b L s1 = param hT.tree b L 1 := by
      rw [← hx1def, hEq, param_one]
    exact (ne_of_lt hs1_lt_one) (param_injOn hT.tree hacc.hbL.2 hs1Icc ⟨zero_le_one, le_rfl⟩ hEq')
  have hx1_not_leaf : ¬ RealTree.IsLeaf x1 := by
    intro hleaf
    rcases hleaf T.root L hx1mem with h | h
    · exact hx1_ne_root h
    · exact hx1_ne_L h
  have hcont := hT.continuousOn_τ_toReal hx1_not_leaf
  have hparam_cont : ContinuousWithinAt (param hT.tree b L) (Ico (0 : ℝ) 1 ∩ Iic s1) s0 := by
    have hc : ContinuousWithinAt (param hT.tree b L) (Icc (0 : ℝ) 1) s0 :=
      (continuousOn_param hT.tree b L).mono (fun s hs => ⟨hs.1, hs.2⟩) s0 ⟨hs0.1, hs0.2.le⟩
    exact hc.mono (fun s hs => ⟨hs.1.1, hs.2.trans hs1_lt_one.le⟩)
  have hcomp : ContinuousWithinAt ((fun y => (T.τ y).toReal) ∘ param hT.tree b L)
      (Ico (0 : ℝ) 1 ∩ Iic s1) s0 := by
    have hb_x1 : IsAncestor T.root b x1 := by
      have h := param_isAncestor hT hacc (s := 0) (t := s1) ⟨le_rfl, zero_le_one⟩ hs1Icc hs1Icc.1
      simpa [hx1def, param_zero] using h
    have hcont_at : ContinuousWithinAt (fun y => (T.τ y).toReal) (RealTree.segment T.root x1)
        (param hT.tree b L s0) := by
      refine hcont _ ?_
      have hs0Icc : s0 ∈ Icc (0 : ℝ) 1 := ⟨hs0.1, hs0.2.le⟩
      have hmem_bx1 : param hT.tree b L s0 ∈ RealTree.segment b x1 :=
        param_mem_segment_left hT.tree hs0Icc hs1Icc hs0_lt_s1.le
      exact mem_segment_of_mem_segment_right hb_x1 hmem_bx1
    refine hcont_at.comp hparam_cont ?_
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1, hs.2.trans hs1_lt_one.le⟩
    have hmem_bx1 : param hT.tree b L s ∈ RealTree.segment b x1 :=
      param_mem_segment_left hT.tree hsIcc hs1Icc hs.2
    exact mem_segment_of_mem_segment_right hb_x1 hmem_bx1
  have hnhds : Ico (0 : ℝ) 1 ∩ Iic s1 ∈ 𝓝[Ico (0 : ℝ) 1] s0 :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds hs0_lt_s1)
  exact hcomp.mono_of_mem_nhdsWithin hnhds

/-- The clock along the spine is strictly increasing on `[b, L)`. -/
theorem slopeClock_strictMonoOn (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    StrictMonoOn (slopeClock hT b L) (Ico (0 : ℝ) 1) := by
  intro s hs s' hs' hss'
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hs'Icc : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.le⟩
  have hstrict : IsStrictAncestor T.root (param hT.tree b L s) (param hT.tree b L s') :=
    param_isStrictAncestor hT hacc hsIcc hs'Icc hss'
  have hs'_not_leaf : ¬ RealTree.IsLeaf (param hT.tree b L s') := by
    obtain ⟨hmem, hne, _⟩ := param_mem_segment' (hT := hT) (hacc := hacc) hs'
    rcases eq_root_or_not_isLeaf_of_mem_segment (hacc := hacc) hmem hne with hroot | hnl
    · exfalso
      have hmem' : param hT.tree b L s ∈ RealTree.segment T.root T.root := by
        have h1 := hstrict.1
        rw [hroot] at h1
        exact h1
      have hseg_eq : param hT.tree b L s = T.root := by
        rw [RealTree.mem_segment_iff] at hmem'
        simp only [dist_self] at hmem'
        have hsym : dist T.root (param hT.tree b L s) =
            dist (param hT.tree b L s) T.root := dist_comm _ _
        have h0 : dist T.root (param hT.tree b L s) = 0 := by
          linarith [dist_nonneg (x := T.root) (y := param hT.tree b L s)]
        exact (dist_eq_zero.mp h0).symm
      exact hstrict.2 (hseg_eq.trans hroot.symm)
    · exact hnl
  have hlt : T.τ (param hT.tree b L s) < T.τ (param hT.tree b L s') :=
    hT.clock_lt hs'_not_leaf (RealTree.right_mem_segment T.root (param hT.tree b L s')) hstrict
  rw [slopeClock_apply, slopeClock_apply]
  have hfin1 : T.τ (param hT.tree b L s) ≠ ⊤ :=
    tau_param_ne_top (hT := hT) (hacc := hacc) hs
  have hfin2 : T.τ (param hT.tree b L s') ≠ ⊤ :=
    tau_param_ne_top (hT := hT) (hacc := hacc) hs'
  exact (ENNReal.toReal_lt_toReal hfin1 hfin2).mpr hlt

/-! ## Bounds on the fibre endpoints -/

omit [BorelSpace X] in
private theorem a_mem_Icc (hacc : Accessible T k b L a d) : a ∈ Icc (0 : ℝ) 1 :=
  ⟨hacc.ha, by linarith [hacc.hdpos, hacc.had]⟩

private theorem crossingLower_le_of_mem_segment (hT : T.IsGood)
    {hacc : Accessible T k b L a d} {x : X} (hx : x ∈ RealTree.segment b L) :
    T.crossingLower L x ≤ d := by
  rw [crossingLower_def, hacc.hd]
  exact mass_mono T (side_subset_side_of_mem_segment hT.tree hx)

private theorem crossingUpper_le_of_mem_segment (hT : T.IsGood)
    {hacc : Accessible T k b L a d} {x : X} (hx : x ∈ RealTree.segment b L) :
    T.crossingUpper b L x ≤ d := by
  by_cases hxb : x = b
  · subst hxb
    rw [crossingUpper_of_eq, hacc.hd]
  · rw [crossingUpper_of_ne hxb, hacc.hd]
    have hbx : IsStrictAncestor T.root b x := by
      refine ⟨mem_segment_of_mem_segment_left_of_mid hacc.hbL.1 hx, fun h => hxb h.symm⟩
    have hxL : IsAncestor T.root x L := mem_segment_of_mem_segment_right hacc.hbL.1 hx
    exact mass_mono T (descendants_subset_side_of_isStrictAncestor hT.tree hbx hxL)

private theorem add_crossingLower_mem_Icc (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {x : X} (hxmem : x ∈ RealTree.segment b L) (hxL : x ≠ L) :
    a + T.crossingLower L x ∈ Icc (0 : ℝ) 1 := by
  have hxroot : IsAncestor T.root x L := mem_segment_of_mem_segment_right hacc.hbL.1 hxmem
  have hp0 : 0 < T.crossingLower L x := crossingLower_pos hT ⟨hxroot, hxL⟩
  refine ⟨by linarith [hacc.ha, hp0], ?_⟩
  calc a + T.crossingLower L x ≤ a + d := by
        linarith [crossingLower_le_of_mem_segment (hT := hT) (hacc := hacc) hxmem]
    _ ≤ 1 := hacc.had

private theorem add_crossingUpper_mem_Icc (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {x : X} (hxmem : x ∈ RealTree.segment b L) (hxL : x ≠ L) :
    a + T.crossingUpper b L x ∈ Icc (0 : ℝ) 1 := by
  have hxroot : IsAncestor T.root x L := mem_segment_of_mem_segment_right hacc.hbL.1 hxmem
  have hp0 : 0 < T.crossingLower L x := crossingLower_pos hT ⟨hxroot, hxL⟩
  have hpq : T.crossingLower L x ≤ T.crossingUpper b L x :=
    crossingLower_le_crossingUpper hT hxroot
  refine ⟨by linarith [hacc.ha, hp0, hpq], ?_⟩
  calc a + T.crossingUpper b L x ≤ a + d := by
        linarith [crossingUpper_le_of_mem_segment (hT := hT) (hacc := hacc) hxmem]
    _ ≤ 1 := hacc.had

/-! ## Exact values at the lower and upper fibre endpoints -/

/-- At the lower fibre endpoint `p(x)`, Pac-Man stops at `x` and the value difference is
`τ_x * p(x)`. -/
private theorem pacF_crossingLower_eq (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {x : X} (hxmem : x ∈ RealTree.segment b L) (hxL : x ≠ L) :
    pacF T (a + T.crossingLower L x) - pacF T a = (T.τ x).toReal * T.crossingLower L x := by
  set p := T.crossingLower L x with hpdef
  have hxroot : IsAncestor T.root x L := mem_segment_of_mem_segment_right hacc.hbL.1 hxmem
  have hp0 : 0 < p := by rw [hpdef]; exact crossingLower_pos hT ⟨hxroot, hxL⟩
  have hpd : p ≤ d := by
    rw [hpdef]; exact crossingLower_le_of_mem_segment (hT := hT) (hacc := hacc) hxmem
  have hI : a + p ∈ Icc (0 : ℝ) 1 := by
    rw [hpdef]; exact add_crossingLower_mem_Icc hT hacc hxmem hxL
  have haI : a ∈ Icc (0 : ℝ) 1 := a_mem_Icc hacc
  have hstate := hacc.hstate p hp0 hpd
  have hBk : (T.pacState (a + p) k).B = b := hstate.1
  have hLk : (T.pacState (a + p) k).L = L := hstate.2.1
  have hHk : (T.pacState (a + p) k).H = p := hstate.2.2.1
  have hstopk : (T.pacState (a + p) k).stopped = false := hstate.2.2.2
  have hfc : T.firstCrossing b L p = x := by
    apply (firstCrossing_eq_iff' hT hacc ⟨hp0, hpd⟩ hxmem).2
    refine ⟨le_rfl, ?_⟩
    rw [hpdef]
    exact crossingLower_le_crossingUpper hT hxroot
  have hB1 : (T.pacState (a + p) (k + 1)).B = x := by
    rw [pacState_succ_B hstopk, hBk, hLk, hHk, hfc]
  have hmeal1 : (T.pacState (a + p) (k + 1)).meal = (T.ν : Measure X) (side x L) := by
    rw [pacState_succ_meal hstopk, hBk, hLk, hHk, hfc]
  have hp_mass : ((T.ν : Measure X) (side x L)).toReal = p := by
    rw [← mass_eq_toReal, hpdef, crossingLower_def]
  have hH1 : (T.pacState (a + p) (k + 1)).H = 0 := by
    rw [pacState_succ_H hstopk, hBk, hLk, hHk, hfc, hp_mass, sub_self]
  have hstop1 : (T.pacState (a + p) (k + 1)).stopped = true := by
    apply (pacState_succ_stopped_iff hstopk).2
    rw [hBk, hLk, hHk, hfc, hp_mass, sub_self]
  have hval := PacManRecord.pacValueENN_of_stopped (T := T) (h := a + p) hI hstop1
  have haccval := (accessible_meal_sum hT hacc haI).2 p hp0 hpd
  rw [Finset.sum_range_succ] at hval
  rw [← haccval, hB1, hmeal1] at hval
  have hne1 : T.pacValueENN ⟨a + p, hI⟩ ≠ ⊤ := (hT.pacValue_continuous).1 _
  have hne0 : T.pacValueENN ⟨a, haI⟩ ≠ ⊤ := (hT.pacValue_continuous).1 _
  have hx_fin : T.τ x ≠ ⊤ := tau_ne_top_of_mem_segment (hT := hT) (hacc := hacc) hxmem hxL
  have hterm_fin : T.τ x * (T.ν : Measure X) (side x L) ≠ ⊤ :=
    ENNReal.mul_ne_top hx_fin (measure_ne_top _ _)
  have hreal : T.pacValue ⟨a + p, hI⟩ = T.pacValue ⟨a, haI⟩ + (T.τ x).toReal * p := by
    rw [RoutedTree.pacValue_def, hval, ENNReal.toReal_add hne0 hterm_fin,
      ENNReal.toReal_mul, ← RoutedTree.pacValue_def, hp_mass]
  rw [pacF_eq T hI, pacF_eq T haI]
  linarith [hreal, hpdef]

/-- At the upper fibre endpoint `q(x)`, the value difference is `τ_x * q(x)`. -/
private theorem pacF_crossingUpper_eq (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {x : X} (hxmem : x ∈ RealTree.segment b L) (hxL : x ≠ L) :
    pacF T (a + T.crossingUpper b L x) - pacF T a = (T.τ x).toReal * T.crossingUpper b L x := by
  have hxroot : IsAncestor T.root x L := mem_segment_of_mem_segment_right hacc.hbL.1 hxmem
  have hp0 : 0 < T.crossingLower L x := crossingLower_pos hT ⟨hxroot, hxL⟩
  have hpq : T.crossingLower L x ≤ T.crossingUpper b L x :=
    crossingLower_le_crossingUpper hT hxroot
  have hpd : T.crossingLower L x ≤ d :=
    crossingLower_le_of_mem_segment (hT := hT) (hacc := hacc) hxmem
  have hqd : T.crossingUpper b L x ≤ d :=
    crossingUpper_le_of_mem_segment (hT := hT) (hacc := hacc) hxmem
  by_cases hpq_eq : T.crossingLower L x = T.crossingUpper b L x
  · rw [← hpq_eq]
    exact pacF_crossingLower_eq hT hacc hxmem hxL
  · have hpq_lt : T.crossingLower L x < T.crossingUpper b L x :=
      lt_of_le_of_ne hpq hpq_eq
    have hxb : x ≠ b := by
      intro hxb
      subst hxb
      rw [crossingLower_def, crossingUpper_of_eq] at hpq_eq
      exact hpq_eq rfl
    have hbranch : IsBranchpoint x :=
      (crossingLower_lt_crossingUpper_iff_isBranchpoint hT hacc.hbL hacc.hL hxmem hxb).mp hpq_lt
    set p := T.crossingLower L x with hpdef
    set q := T.crossingUpper b L x with hqdef
    have hp0' : 0 < p := by rw [hpdef]; exact hp0
    have hpq' : p ≤ q := by rw [hpdef, hqdef]; exact hpq
    have hq0 : 0 < q := lt_of_lt_of_le hp0' hpq'
    -- The child spine at `x`.
    set L' := T.Λ (oppSide T.root x L) with hL'def
    have hacc' : Accessible T (k + 1) x L' (a + p) (q - p) := by
      have h := PacManCrossing.accessible_child hT hacc hxmem hxb hbranch
      simpa [L', hpdef, hqdef] using h
    have hcross : T.crossingLower L' x = q - p := by
      rw [crossingLower_def]
      exact hacc'.hd.symm
    -- Increments at the parent base and at the child base.
    have hlow := pacF_crossingLower_eq hT hacc hxmem hxL
    have hchild := pacF_crossingLower_eq hT hacc' (RealTree.left_mem_segment x L') hacc'.hbL.2
    rw [hcross] at hchild
    have hq_eq : (a + p) + (q - p) = a + q := by ring
    rw [hq_eq] at hchild
    have hlow' : pacF T (a + p) - pacF T a = (T.τ x).toReal * p := by
      simpa [hpdef] using hlow
    have hchild' : pacF T (a + q) - pacF T (a + p) = (T.τ x).toReal * (q - p) := hchild
    have hsum : pacF T (a + q) - pacF T a =
        (pacF T (a + q) - pacF T (a + p)) + (pacF T (a + p) - pacF T a) := by ring
    have hfinal : (T.τ x).toReal * (q - p) + (T.τ x).toReal * p = (T.τ x).toReal * q := by ring
    linarith [hsum, hchild', hlow', hfinal]

/-! ## The slope lower bound from F4 exhaustion -/

/-- A non-stopped Pac-Man step whose meal is nonzero lands either at the root or at a non-leaf. -/
private theorem pacState_succ_B_root_or_nonleaf (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ}
    (hmeal : (T.pacState h (n + 1)).meal ≠ 0) :
    (T.pacState h (n + 1)).B = T.root ∨ ¬ RealTree.IsLeaf (T.pacState h (n + 1)).B := by
  by_cases hstop : (T.pacState h n).stopped = true
  · rw [T.pacState_succ_of_stopped h n hstop] at hmeal
    simp at hmeal
  · have hact : (T.pacState h n).stopped = false := Bool.eq_false_of_not_eq_true hstop
    have hgood := pacState_good hT h0 h1 n
    set Bn := (T.pacState h n).B with hBndef
    set Ln := (T.pacState h n).L with hLndef
    have hLleaf : RealTree.IsLeaf Ln := hgood.hleaf hact
    have hBltL : IsStrictAncestor T.root Bn Ln := hgood.hactive hact
    have hBmem : (T.pacState h (n + 1)).B ∈ RealTree.segment Bn Ln := by
      rw [pacState_succ_B hact]
      exact firstCrossing_mem_segment hT Bn Ln hgood.hH0
    have hmeal_eq : (T.pacState h (n + 1)).meal =
        (T.ν : Measure X) (side (T.pacState h (n + 1)).B Ln) := by
      rw [pacState_succ_meal hact, ← pacState_succ_B hact]
    by_contra hnot
    rcases not_or.mp hnot with ⟨hne_root, hleafB⟩
    have hleafB' : RealTree.IsLeaf (T.pacState h (n + 1)).B := not_not.mp hleafB
    rcases hleafB' Bn Ln hBmem with hEq | hEq
    · rw [hEq] at hleafB'
      rcases hleafB' T.root Ln hBltL.1 with hroot | hLn
      · exact hne_root (hEq.trans hroot)
      · exact hBltL.2 hLn
    · have hzero : (T.pacState h (n + 1)).meal = 0 := by
        rw [hmeal_eq, hEq, side_self]
        exact hT.no_atoms Ln
      exact hmeal hzero

omit [BorelSpace X] in
/-- At step `k + 1` of the appetite `a + u`, the Pac-Man position is the first crossing. -/
private theorem pacState_crossing_succ_B {hacc : Accessible T k b L a d}
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    (T.pacState (a + u) (k + 1)).B = T.firstCrossing b L u := by
  have hstate := hacc.hstate u hu.1 hu.2
  have hBk : (T.pacState (a + u) k).B = b := hstate.1
  have hLk : (T.pacState (a + u) k).L = L := hstate.2.1
  have hHk : (T.pacState (a + u) k).H = u := hstate.2.2.1
  have hstopk : (T.pacState (a + u) k).stopped = false := hstate.2.2.2
  rw [pacState_succ_B hstopk, hBk, hLk, hHk]

/-- Every position from step `k + 1` on is a descendant of the first crossing. -/
private theorem pacState_B_mem_descendants_crossing {hT : T.IsGood}
    {hacc : Accessible T k b L a d} {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) {m : ℕ}
    (hkm : k + 1 ≤ m) :
    (T.pacState (a + u) m).B ∈ descendants T.root (T.firstCrossing b L u) := by
  have h0 : 0 ≤ a + u := by linarith [hacc.ha, hu.1]
  have h1 : a + u ≤ 1 := by linarith [hu.2, hacc.had]
  set x := T.firstCrossing b L u with hxdef
  have hstate := hacc.hstate u hu.1 hu.2
  have hBk : (T.pacState (a + u) k).B = b := hstate.1
  have hLk : (T.pacState (a + u) k).L = L := hstate.2.1
  have hHk : (T.pacState (a + u) k).H = u := hstate.2.2.1
  have hstopk : (T.pacState (a + u) k).stopped = false := hstate.2.2.2
  have hB1 : (T.pacState (a + u) (k + 1)).B = x := by
    rw [pacState_succ_B hstopk, hBk, hLk, hHk]
  have hxd := firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1 (by
    rw [← hacc.hd]; exact hu.2)
  have hxmem : x ∈ RealTree.segment b L := hxd.1
  have hxL : x ≠ L := hxd.2
  have hxroot : IsAncestor T.root x L := mem_segment_of_mem_segment_right hacc.hbL.1 hxmem
  have hxL1 : IsAncestor T.root x (T.pacState (a + u) (k + 1)).L := by
    by_cases hstop1 : (T.pacState (a + u) (k + 1)).stopped = true
    · have hL1 : (T.pacState (a + u) (k + 1)).L = L := by
        have hH0 : u - ((T.ν : Measure X) (side x L)).toReal = 0 := by
          have h := (pacState_succ_stopped_iff hstopk).mp hstop1
          rwa [hBk, hLk, hHk] at h
        have hstep : T.pacState (a + u) (k + 1) =
            ⟨x, L, 0, (T.ν : Measure X) (side x L), true⟩ := by
          rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped T _ hstopk]
          rw [hBk, hLk, hHk]
          dsimp only
          split_ifs with hH'
          · rfl
          · exact absurd hH0 hH'
        rw [hstep]
      rw [hL1]
      exact hxroot
    · have hact1 : (T.pacState (a + u) (k + 1)).stopped = false :=
        Bool.eq_false_of_not_eq_true hstop1
      have hlt := pacState_succ_B_lt_L hT h0 h1 hstopk hact1
      rw [hB1] at hlt
      exact hlt.1
  have hsub := pacState_remaining_side_subset_of_le hT h0 h1 (i := k + 1) (k := m) hkm
  have hmem : (T.pacState (a + u) m).B ∈ side x (T.pacState (a + u) (k + 1)).L := by
    have hmem0 : (T.pacState (a + u) m).B ∈
        side (T.pacState (a + u) m).B (T.pacState (a + u) m).L :=
      mem_insert_iff.mpr (Or.inl rfl)
    have hmem1 := hsub hmem0
    rwa [hB1] at hmem1
  exact side_subset_descendants hT.tree hxL1 hmem

/-- The tail-sum lower bound for the Pac-Man value difference. -/
private theorem pacValue_sub_ge_crossing (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    (T.τ (T.firstCrossing b L u)).toReal * u ≤
      T.pacValue ⟨a + u, ⟨by linarith [hacc.ha, hu.1], by linarith [hu.2, hacc.had]⟩⟩ -
        T.pacValue ⟨a, a_mem_Icc hacc⟩ := by
  set h := a + u with hhdef
  set x := T.firstCrossing b L u with hxdef
  have h0 : 0 ≤ h := by rw [hhdef]; linarith [hacc.ha, hu.1]
  have h1 : h ≤ 1 := by rw [hhdef]; linarith [hu.2, hacc.had]
  have hI : h ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
  have haI : a ∈ Icc (0 : ℝ) 1 := a_mem_Icc hacc
  -- State at step `k`.
  have hstate := hacc.hstate u hu.1 hu.2
  have hBk : (T.pacState h k).B = b := by rw [hhdef]; exact hstate.1
  have hLk : (T.pacState h k).L = L := by rw [hhdef]; exact hstate.2.1
  have hHk : (T.pacState h k).H = u := by rw [hhdef]; exact hstate.2.2.1
  have hstopk : (T.pacState h k).stopped = false := by rw [hhdef]; exact hstate.2.2.2
  -- The first `k` meals contribute `F(a)`.
  have hval_a : T.pacValueENN ⟨a, haI⟩ =
      ∑ i ∈ Finset.range k, T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal :=
    (accessible_meal_sum hT hacc haI).2 u hu.1 hu.2
  have hne_a : T.pacValueENN ⟨a, haI⟩ ≠ ⊤ := (hT.pacValue_continuous).1 _
  have hsum_ne_top : (∑ i ∈ Finset.range k,
      T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) ≠ ⊤ := by
    rw [← hval_a]; exact hne_a
  have hsum_fin : ∀ i ∈ Finset.range k,
      T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal ≠ ⊤ :=
    fun i hi => ENNReal.sum_ne_top.mp hsum_ne_top i hi
  have hhead : T.pacValue ⟨a, haI⟩ =
      ∑ i ∈ Finset.range k,
        (T.τ (T.pacState h (i + 1)).B).toReal * (T.pacState h (i + 1)).meal.toReal := by
    rw [RoutedTree.pacValue_def, hval_a, ENNReal.toReal_sum hsum_fin]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
  -- Tail meals sum to `u - H_N`.
  have htail_meal : ∀ N : ℕ, k ≤ N →
      u - (T.pacState h N).H =
        ∑ i ∈ Finset.Ico k N, (T.pacState h (i + 1)).meal.toReal := by
    intro N hkN
    have hN := pacState_meal_sum_toReal_eq (T := T) h N
    have hk := pacState_meal_sum_toReal_eq (T := T) h k
    rw [Finset.sum_Ico_eq_sub (fun i => (T.pacState h (i + 1)).meal.toReal) hkN, hN, hk, hHk]
    ring
  -- Termwise lower bound in the tail.
  have hterm : ∀ (N : ℕ) (i : ℕ), i ∈ Finset.Ico k N →
      (T.τ x).toReal * (T.pacState h (i + 1)).meal.toReal ≤
        (T.τ (T.pacState h (i + 1)).B).toReal * (T.pacState h (i + 1)).meal.toReal := by
    intro N i hi
    have hkm : k + 1 ≤ i + 1 := Nat.succ_le_succ (Finset.mem_Ico.mp hi).1
    have hmem := pacState_B_mem_descendants_crossing (hT := hT) (hacc := hacc) (u := u) hu hkm
    rw [← hhdef, ← hxdef] at hmem
    -- Wait: `hmem` is stated for `a + u`, matching `h`; `x` is firstCrossing.
    by_cases hmeal0 : (T.pacState h (i + 1)).meal = 0
    · have hmeal0' : (T.pacStep (T.pacState h i)).meal = 0 := hmeal0
      simp only [RoutedTree.pacState_succ, hmeal0', ENNReal.toReal_zero, mul_zero]
      exact le_rfl
    · have hpos_or := pacState_succ_B_root_or_nonleaf hT h0 h1 hmeal0
      have hle : (T.τ x).toReal ≤ (T.τ (T.pacState h (i + 1)).B).toReal :=
        toReal_clock_le_of_isAncestor hT hmem hpos_or
      exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
  -- Partial sums bound.
  have hpartial : ∀ N : ℕ, k ≤ N →
      T.pacValue ⟨a, haI⟩ + (T.τ x).toReal * (u - (T.pacState h N).H) ≤
        ∑ i ∈ Finset.range N,
          (T.τ (T.pacState h (i + 1)).B).toReal * (T.pacState h (i + 1)).meal.toReal := by
    intro N hkN
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun i => (T.τ (T.pacState h (i + 1)).B).toReal * (T.pacState h (i + 1)).meal.toReal)
      hkN
    have htail : (T.τ x).toReal * (u - (T.pacState h N).H) ≤
        ∑ i ∈ Finset.Ico k N,
          (T.τ (T.pacState h (i + 1)).B).toReal * (T.pacState h (i + 1)).meal.toReal := by
      rw [htail_meal N hkN, Finset.mul_sum]
      exact Finset.sum_le_sum (hterm N)
    rw [← hsplit, ← hhead]
    exact add_le_add_right htail (T.pacValue ⟨a, haI⟩)
  -- Limit of the partial sums.
  have hne_h : T.pacValueENN ⟨h, hI⟩ ≠ ⊤ := (hT.pacValue_continuous).1 _
  have hG_fin : ∀ i : ℕ,
      T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal ≠ ⊤ :=
    fun i => ENNReal.ne_top_of_tsum_ne_top (by
      rw [← RoutedTree.pacValueENN_def T ⟨h, hI⟩]; exact hne_h) i
  have htend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
        (T.τ (T.pacState h (i + 1)).B).toReal * (T.pacState h (i + 1)).meal.toReal)
      atTop (𝓝 (T.pacValue ⟨h, hI⟩)) := by
    have h1 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
        T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal)
        atTop (𝓝 (∑' i, T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal)) :=
      ENNReal.summable.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N,
        T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal).toReal) atTop
        (𝓝 ((∑' i, T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal).toReal)) :=
      (ENNReal.tendsto_toReal (by
        rw [← RoutedTree.pacValueENN_def T ⟨h, hI⟩]; exact hne_h)).comp h1
    have h2' : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N,
        T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal).toReal) atTop
        (𝓝 (T.pacValue ⟨h, hI⟩)) := by
      simpa [RoutedTree.pacValue_def, RoutedTree.pacValueENN_def] using h2
    refine h2'.congr fun N => ?_
    rw [ENNReal.toReal_sum (fun i _ => hG_fin i)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
  have hH_tend : Tendsto (fun N : ℕ => (T.pacState h N).H) atTop (𝓝 0) :=
    pacState_H_tendsto_zero hT h0 h1
  have hRHS_tend : Tendsto (fun N : ℕ =>
        T.pacValue ⟨a, haI⟩ + (T.τ x).toReal * (u - (T.pacState h N).H))
      atTop (𝓝 (T.pacValue ⟨a, haI⟩ + (T.τ x).toReal * u)) := by
    have hsub : Tendsto (fun N : ℕ => u - (T.pacState h N).H) atTop (𝓝 (u - 0)) :=
      tendsto_const_nhds.sub hH_tend
    have hmul := hsub.const_mul (T.τ x).toReal
    simpa using tendsto_const_nhds.add hmul
  have hmain := le_of_tendsto_of_tendsto hRHS_tend htend
    (Filter.eventually_atTop.mpr ⟨k, fun N hN => hpartial N hN⟩)
  linarith [hmain]

/-! ## Public slope fields -/

/-- Equality at the lower fibre endpoint: `F (a + p s) - F a = τ s * p s`. -/
theorem slope_at_p (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 →
      pacF T (a + (crossingFibres hT hacc).p s) - pacF T a =
        slopeClock hT b L s * (crossingFibres hT hacc).p s := by
  intro s hs
  rw [crossingFibres_p]
  have h := param_mem_segment' (hT := hT) (hacc := hacc) hs
  simpa [slopeClock_apply, lower] using pacF_crossingLower_eq hT hacc h.1 h.2.1

/-- Equality at the upper fibre endpoint: `F (a + q s) - F a = τ s * q s`. -/
theorem slope_at_q (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 →
      pacF T (a + (crossingFibres hT hacc).q s) - pacF T a =
        slopeClock hT b L s * (crossingFibres hT hacc).q s := by
  intro s hs
  rw [crossingFibres_q]
  have h := param_mem_segment' (hT := hT) (hacc := hacc) hs
  simpa [slopeClock_apply, upper] using pacF_crossingUpper_eq hT hacc h.1 h.2.1

/-- The slope lower bound `τ (c u) * u ≤ F (a + u) - F a` for `0 < u ≤ d`. -/
theorem slope_ge (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    ∀ ⦃u : ℝ⦄, u ∈ Ioc (0 : ℝ) d →
      slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p u) * u ≤
        pacF T (a + u) - pacF T a := by
  intro u hu
  have hmain := pacValue_sub_ge_crossing hT hacc hu
  have hx : T.firstCrossing b L u =
      param hT.tree b L (Spine.crossParamOf (crossingFibres hT hacc).p u) := by
    have h := firstCrossing_eq_cross hT hacc hu
    simpa [CrossingFibres.cross, CrossingFibres.crossParam, crossingFibres_pt,
      crossingFibres_p] using h
  have hI : a + u ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hacc.ha, hu.1], by linarith [hu.2, hacc.had]⟩
  have haI : a ∈ Icc (0 : ℝ) 1 := a_mem_Icc hacc
  rw [pacF_eq T hI, pacF_eq T haI, slopeClock_apply, ← hx]
  exact hmain

/-- The five slope fields of `CrossingFibres.toAccessibleSpine` collected in one statement. -/
theorem slope_fields (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    ContinuousOn (slopeClock hT b L) (Ico (0 : ℝ) 1) ∧
    StrictMonoOn (slopeClock hT b L) (Ico (0 : ℝ) 1) ∧
    (∀ ⦃u : ℝ⦄, u ∈ Ioc (0 : ℝ) d →
      slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p u) * u ≤
        pacF T (a + u) - pacF T a) ∧
    (∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 →
      pacF T (a + (crossingFibres hT hacc).p s) - pacF T a =
        slopeClock hT b L s * (crossingFibres hT hacc).p s) ∧
    (∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 →
      pacF T (a + (crossingFibres hT hacc).q s) - pacF T a =
        slopeClock hT b L s * (crossingFibres hT hacc).q s) :=
  ⟨slopeClock_continuousOn hT hacc, slopeClock_strictMonoOn hT hacc,
    fun _ hu => slope_ge hT hacc hu, fun _ hs => slope_at_p hT hacc hs,
    fun _ hs => slope_at_q hT hacc hs⟩

/-- Complete the P1a crossing profile to `Spine.AccessibleSpine` using the P1b slope fields; the
metric distance bounds are left as explicit hypotheses for P1c. -/
noncomputable def toAccessibleSpine (hT : T.IsGood) (hacc : Accessible T k b L a d)
    (distLower : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
      (crossingFibres hT hacc).p s' * (slopeClock hT b L s' - slopeClock hT b L s) ≤
        dist ((crossingFibres hT hacc).pt s) ((crossingFibres hT hacc).pt s'))
    (distUpper : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
      dist ((crossingFibres hT hacc).pt s) ((crossingFibres hT hacc).pt s') ≤
        (crossingFibres hT hacc).p s * (slopeClock hT b L s' - slopeClock hT b L s)) :
    Spine.AccessibleSpine X :=
  (crossingFibres hT hacc).toAccessibleSpine (slopeClock hT b L)
    (slopeClock_continuousOn hT hacc) (slopeClock_strictMonoOn hT hacc) (pacF T)
    (fun _ hu => slope_ge hT hacc hu) (fun _ hs => slope_at_p hT hacc hs)
    (fun _ hs => slope_at_q hT hacc hs) (fun _ _ hs hs' hss' => distLower hs hs' hss')
    (fun _ _ hs hs' hss' => distUpper hs hs' hss')

/-! ## Recovery of the clock from the running minimum of slopes -/

/-- The running minimum of slopes along the crossing window:
`D_{F,a}(u) = inf_{0 < v ≤ u} (F (a + v) - F a) / v`. -/
noncomputable def slopeValue (T : RoutedTree X) (a u : ℝ) : ℝ :=
  sInf ((fun v : ℝ => (pacF T (a + v) - pacF T a) / v) '' Ioc (0 : ℝ) u)

private theorem crossParam_le_of_le (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Spine.crossParamOf (lower hT b L) v ≤ Spine.crossParamOf (lower hT b L) u := by
  set W := crossingFibres hT hacc with hWdef
  have h1 : W.crossParam v ≤ W.crossParam u := by
    unfold CrossingFibres.crossParam Spine.crossParamOf
    apply csInf_le_csInf (W.crossParam_bddBelow (u := v))
    · exact W.crossParam_nonempty hu
    · intro s hs
      exact ⟨hs.1, le_trans hs.2 huv⟩
  simpa [W, CrossingFibres.crossParam] using h1

/-- The running minimum of slopes is attained at the lower fibre endpoint and equals the clock
at the first crossing: `D_{F,a}(u) = τ (c u)`. -/
theorem isLeast_slopeValue (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    IsLeast ((fun v : ℝ => (pacF T (a + v) - pacF T a) / v) '' Ioc (0 : ℝ) u)
      (slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p u)) := by
  set W := crossingFibres hT hacc with hWdef
  set s := Spine.crossParamOf W.p u with hsdef
  have hs : s ∈ Ico (0 : ℝ) 1 := by
    have h := CrossingFibres.crossParam_mem (W := W) hu
    simpa [s, CrossingFibres.crossParam] using h
  constructor
  · -- The value at `v = p s` attains the clock.
    refine ⟨W.p s, ⟨lower_pos hT hacc hs, ?_⟩, ?_⟩
    · have h := CrossingFibres.p_crossParam_le (W := W) hu
      simpa [s, CrossingFibres.crossParam] using h
    · have hsp := slope_at_p hT hacc hs
      have hpos : 0 < (crossingFibres hT hacc).p s := lower_pos hT hacc hs
      change (pacF T (a + (crossingFibres hT hacc).p s) - pacF T a) /
        (crossingFibres hT hacc).p s = slopeClock hT b L s
      rw [hsp, mul_div_cancel_right₀ _ hpos.ne']
  · intro r hr
    rcases hr with ⟨v, hv, rfl⟩
    have hvIoc : v ∈ Ioc (0 : ℝ) d := ⟨hv.1, le_trans hv.2 hu.2⟩
    have hge := slope_ge hT hacc hvIoc
    set s' := Spine.crossParamOf W.p v with hs'def
    have hs' : s' ∈ Ico (0 : ℝ) 1 := by
      have h := CrossingFibres.crossParam_mem (W := W) hvIoc
      simpa [s', CrossingFibres.crossParam] using h
    have hss' : s ≤ s' := by
      have h := crossParam_le_of_le hT hacc hv.1 hv.2
      simpa [s, s', W, CrossingFibres.crossParam] using h
    have hτ : slopeClock hT b L s ≤ slopeClock hT b L s' :=
      (StrictMonoOn.monotoneOn (slopeClock_strictMonoOn hT hacc)) hs hs' hss'
    have hge' : slopeClock hT b L s' ≤ (pacF T (a + v) - pacF T a) / v := by
      rw [le_div_iff₀ hv.1]
      simpa [s', W, CrossingFibres.crossParam] using hge
    exact hτ.trans hge'

/-- `D_{F,a}(u) = τ (c u)`. -/
theorem slopeValue_eq_clock (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    slopeValue T a u = slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p u) :=
  (isLeast_slopeValue hT hacc hu).csInf_eq

/-- The level sets of the crossing clock are exactly the crossing fibres `[p(x), q(x)] ∩ (0, d]`:
for `u, v ∈ (0, d]`, `τ (c u) = τ (c v)` iff `p(c u) ≤ v ≤ q(c u)`. -/
theorem clock_eq_iff_fiber (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hv : v ∈ Ioc (0 : ℝ) d) :
    slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p u) =
        slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p v) ↔
      (crossingFibres hT hacc).p (Spine.crossParamOf (crossingFibres hT hacc).p u) ≤ v ∧
        v ≤ (crossingFibres hT hacc).q (Spine.crossParamOf (crossingFibres hT hacc).p u) := by
  set W := crossingFibres hT hacc with hWdef
  set s := Spine.crossParamOf W.p u with hsdef
  set s' := Spine.crossParamOf W.p v with hs'def
  have hs : s ∈ Ico (0 : ℝ) 1 := by
    have h := CrossingFibres.crossParam_mem (W := W) hu
    simpa [s, CrossingFibres.crossParam] using h
  have hs' : s' ∈ Ico (0 : ℝ) 1 := by
    have h := CrossingFibres.crossParam_mem (W := W) hv
    simpa [s', CrossingFibres.crossParam] using h
  have hcross_u : T.firstCrossing b L u = param hT.tree b L s := by
    have h := firstCrossing_eq_cross hT hacc hu
    simpa [W, s, CrossingFibres.cross, CrossingFibres.crossParam, crossingFibres_pt,
      crossingFibres_p] using h
  have hcross_v : T.firstCrossing b L v = param hT.tree b L s' := by
    have h := firstCrossing_eq_cross hT hacc hv
    simpa [W, s', CrossingFibres.cross, CrossingFibres.crossParam, crossingFibres_pt,
      crossingFibres_p] using h
  have hfib := firstCrossing_param_eq_iff hT hacc hv hs
  have hpq : W.p s = lower hT b L s ∧ W.q s = upper hT b L s := by
    simp [W]
  constructor
  · intro hclock
    have hs_eq : s = s' :=
      (StrictMonoOn.injOn (slopeClock_strictMonoOn hT hacc)) hs hs' hclock
    have h1 : T.firstCrossing b L v = param hT.tree b L s := by
      rw [hcross_v, hs_eq]
    have h2 := hfib.mp h1
    rw [hpq.1, hpq.2]
    exact h2
  · rintro ⟨hpv, hvq⟩
    rw [hpq.1] at hpv
    rw [hpq.2] at hvq
    have h1 : T.firstCrossing b L v = param hT.tree b L s := hfib.mpr ⟨hpv, hvq⟩
    have hs_eq : s = s' := by
      apply param_injOn hT.tree hacc.hbL.2 ⟨hs.1, hs.2.le⟩ ⟨hs'.1, hs'.2.le⟩
      exact h1.symm.trans hcross_v
    rw [hs_eq]

/-- Away from the base, a spine point is a branchpoint iff its crossing fibre is nondegenerate. -/
theorem branchpoint_iff_fiber_nondegenerate (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs0 : s ≠ 0) :
    IsBranchpoint (param hT.tree b L s) ↔
      (crossingFibres hT hacc).p s < (crossingFibres hT hacc).q s := by
  rw [crossingFibres_p, crossingFibres_q]
  exact (lower_lt_upper_iff_isBranchpoint hT hacc hs hs0).symm

/-- Two appetites in `(0, d]` cross at the same point iff their crossing clocks coincide. -/
theorem clock_eq_iff_crossParam_eq (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hv : v ∈ Ioc (0 : ℝ) d) :
    slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p u) =
        slopeClock hT b L (Spine.crossParamOf (crossingFibres hT hacc).p v) ↔
      Spine.crossParamOf (crossingFibres hT hacc).p u =
        Spine.crossParamOf (crossingFibres hT hacc).p v := by
  set W := crossingFibres hT hacc with hWdef
  constructor
  · intro hclock
    have hs : Spine.crossParamOf W.p u ∈ Ico (0 : ℝ) 1 := by
      have h := CrossingFibres.crossParam_mem (W := W) hu
      simpa [CrossingFibres.crossParam] using h
    have hs' : Spine.crossParamOf W.p v ∈ Ico (0 : ℝ) 1 := by
      have h := CrossingFibres.crossParam_mem (W := W) hv
      simpa [CrossingFibres.crossParam] using h
    exact (StrictMonoOn.injOn (slopeClock_strictMonoOn hT hacc)) hs hs' hclock
  · intro h
    rw [h]
