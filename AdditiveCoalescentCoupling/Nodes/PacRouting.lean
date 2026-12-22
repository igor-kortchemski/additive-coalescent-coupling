module

public import AdditiveCoalescentCoupling.Nodes.PacIsometry
public import AdditiveCoalescentCoupling.Nodes.HalfAgreement
public import AdditiveCoalescentCoupling.Nodes.PacTarget
public import AdditiveCoalescentCoupling.Nodes.SpineFibres
public import AdditiveCoalescentCoupling.Nodes.SpineMatching
public import AdditiveCoalescentCoupling.Nodes.TrajectoryMatching
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# Routing preservation for the recovered isometry (Proposition 4.3, X3c)

For two good routed trees `T` on `X` and `U` on `Y` with equal Pac-Man paths, let
`e := PacIsometry.isometryEquiv hT hU heq`.  We prove that `e` preserves the initial target,
meets, and the outgoing target at every branchpoint, and hence packages the isomorphism
`(half T).IsIsomorphic (half U)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace PacRouting

open RoutedTree PacManCrossing PacManExhaustion PacManRecord PacTarget SpineFibres
open AdditiveCoalescentCoupling.Spine.AccessibleSpine
open PacIsometry

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

variable {T : RoutedTree X} {U : RoutedTree Y}

/-! ## Initial target and meets -/

/-- The recovered isometry sends the initial target to the initial target. -/
theorem isometryEquiv_initialTarget (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    isometryEquiv hT hU heq T.initialTarget = U.initialTarget := by
  rw [← PacIsometry.pacPoint_zero hT.isGood, ← PacIsometry.pacPoint_zero hU.isGood]
  exact isometryEquiv_pacPoint hT hU heq (0 : I)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
/-- An isometry equivalence maps metric segments onto metric segments. -/
theorem isometryEquiv_image_segment (f : X ≃ᵢ Y) (a b : X) :
    f '' RealTree.segment a b = RealTree.segment (f a) (f b) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [RealTree.mem_segment_iff] at hw ⊢
    simpa only [f.isometry.dist_eq, dist_comm] using hw
  · intro hz
    refine ⟨f.symm z, ?_, by simp⟩
    rw [RealTree.mem_segment_iff] at hz ⊢
    have h1 : dist a (f.symm z) = dist (f a) z := by
      simpa only [f.apply_symm_apply] using (f.isometry.dist_eq (x := a) (y := f.symm z)).symm
    have h2 : dist (f.symm z) b = dist z (f b) := by
      simpa only [f.apply_symm_apply] using (f.isometry.dist_eq (x := f.symm z) (y := b)).symm
    rw [h1, h2]
    simpa only [f.isometry.dist_eq, dist_comm] using hz

/-- An isometry equivalence preserves meets based at any root. -/
theorem isometryEquiv_meet (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) (a x y : X) :
    isometryEquiv hT hU heq (meet a x y) =
      meet (isometryEquiv hT hU heq a) (isometryEquiv hT hU heq x)
        (isometryEquiv hT hU heq y) := by
  let e := isometryEquiv hT hU heq
  have hmeet := meet_spec hT.isGood.tree a x y
  have himg :
      e '' (RealTree.segment a x ∩ RealTree.segment a y) =
        RealTree.segment (e a) (e x) ∩ RealTree.segment (e a) (e y) := by
    rw [Set.image_inter e.injective, isometryEquiv_image_segment, isometryEquiv_image_segment]
  rw [hmeet, isometryEquiv_image_segment] at himg
  exact meet_unique hU.isGood.tree himg.symm

/-- The recovered isometry preserves meets based at the root. -/
theorem isometryEquiv_meet_root (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) (x y : X) :
    isometryEquiv hT hU heq (meet T.root x y) =
      meet U.root (isometryEquiv hT hU heq x) (isometryEquiv hT hU heq y) := by
  simpa only [isometryEquiv_root hT hU heq] using isometryEquiv_meet hT hU heq T.root x y

/-! ## Crossings and Pac-Man points -/

/-- The lower fibre endpoint of the first crossing is strictly positive and at most `d`. -/
theorem crossingLower_firstCrossing_mem_Ioc {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    T.crossingLower L (T.firstCrossing b L u) ∈ Ioc (0 : ℝ) d := by
  have hx := firstCrossing_mem hT hacc hu
  have hx_strict : IsStrictAncestor T.root (T.firstCrossing b L u) L :=
    ⟨mem_segment_of_mem_segment_right hacc.hbL.1 hx.1, hx.2⟩
  have hp_pos : 0 < T.crossingLower L (T.firstCrossing b L u) :=
    crossingLower_pos hT hx_strict
  have hle := (firstCrossing_eq_iff' hT hacc hu hx.1).mp rfl
  exact ⟨hp_pos, le_trans hle.1 hu.2⟩

/-- The offset `a + p` at the lower fibre endpoint lies in the unit interval. -/
theorem add_crossingLower_mem_Icc {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    a + T.crossingLower L (T.firstCrossing b L u) ∈ Icc (0 : ℝ) 1 := by
  have hp := crossingLower_firstCrossing_mem_Ioc hT hacc hu
  exact ⟨by linarith [hacc.ha, hp.1], by linarith [hacc.had, hp.2]⟩

/-- At appetite `a + p(x)`, Pac-Man stops at the crossing point `x`. -/
theorem pacPoint_eq_firstCrossing_of_crossingLower {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    T.pacPoint ⟨a + T.crossingLower L (T.firstCrossing b L u),
        add_crossingLower_mem_Icc hT hacc hu⟩ = T.firstCrossing b L u := by
  let x := T.firstCrossing b L u
  let p := T.crossingLower L x
  have hx := firstCrossing_mem hT hacc hu
  have hx_strict : IsStrictAncestor T.root x L :=
    ⟨mem_segment_of_mem_segment_right hacc.hbL.1 hx.1, hx.2⟩
  have hp_pos : 0 < p := crossingLower_pos hT hx_strict
  have hle := (firstCrossing_eq_iff' hT hacc hu hx.1).mp rfl
  have hp_le_d : p ≤ d := le_trans hle.1 hu.2
  have hp_mem : p ∈ Ioc (0 : ℝ) d := ⟨hp_pos, hp_le_d⟩
  have hx_eq : T.firstCrossing b L p = x :=
    (firstCrossing_eq_iff' hT hacc hp_mem hx.1).mpr ⟨le_rfl, le_trans hle.1 hle.2⟩
  have hstate := hacc.hstate p hp_pos hp_le_d
  have hBk : (T.pacState (a + p) k).B = b := hstate.1
  have hLk : (T.pacState (a + p) k).L = L := hstate.2.1
  have hHk : (T.pacState (a + p) k).H = p := hstate.2.2.1
  have hstopk : (T.pacState (a + p) k).stopped = false := hstate.2.2.2
  have hB1 : (T.pacState (a + p) (k + 1)).B = x := by
    rw [pacState_succ_B hstopk, hBk, hLk, hHk, hx_eq]
  have hstop1 : (T.pacState (a + p) (k + 1)).stopped = true := by
    refine (pacState_succ_stopped_iff hstopk).mpr ?_
    rw [hBk, hLk, hHk, hx_eq]
    exact sub_eq_zero.mpr rfl
  have hpoint := T.pacPoint_of_stopped
    (⟨a + p, add_crossingLower_mem_Icc hT hacc hu⟩ : I) (k + 1) hstop1
  exact hpoint.trans hB1

/-! ## Correspondence of crossings and targets under the recovered isometry -/

/-- Matched accessible spines have corresponding crossings under the recovered isometry. -/
theorem isometryEquiv_firstCrossing_eq (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT.isGood hacc)
      (MetricRecovery.accessibleSpine hU.isGood hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    isometryEquiv hT hU heq (T.firstCrossing b L u) = U.firstCrossing b' L' u := by
  let e := isometryEquiv hT hU heq
  let x := T.firstCrossing b L u
  let x' := U.firstCrossing b' L' u
  let p := T.crossingLower L x
  have hp : p = U.crossingLower L' x' :=
    TrajectoryMatching.crossingLower_eq_of_matched hT.isGood hU.isGood hM hu
  let h : I := ⟨a + p, add_crossingLower_mem_Icc hT.isGood hacc hu⟩
  have hTpoint : T.pacPoint h = x :=
    pacPoint_eq_firstCrossing_of_crossingLower hT.isGood hacc hu
  have hUpoint' :
      U.pacPoint ⟨a + U.crossingLower L' x', add_crossingLower_mem_Icc hU.isGood hacc' hu⟩ = x' :=
    pacPoint_eq_firstCrossing_of_crossingLower hU.isGood hacc' hu
  have hUpoint : U.pacPoint h = x' := by
    have hsub : h = (⟨a + U.crossingLower L' x',
        add_crossingLower_mem_Icc hU.isGood hacc' hu⟩ : I) := by
      apply Subtype.ext
      dsimp only [h]
      rw [hp]
    rw [hsub]
    exact hUpoint'
  calc
    e x = e (T.pacPoint h) := by rw [hTpoint]
    _ = U.pacPoint h := isometryEquiv_pacPoint hT hU heq h
    _ = x' := hUpoint

/-- If the first crossing is not the base, then the appetite is strictly below `d`. -/
theorem lt_of_firstCrossing_ne_base {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hxb : T.firstCrossing b L u ≠ b) : u < d := by
  refine lt_of_le_of_ne hu.2 ?_
  intro hEq
  apply hxb
  have hp : T.crossingLower L b = d := by
    rw [RoutedTree.crossingLower_def, ← hacc.hd]
  have hq : T.crossingUpper b L b = d := by
    rw [RoutedTree.crossingUpper_of_eq, ← hacc.hd]
  exact (firstCrossing_eq_iff' hT hacc hu (RealTree.left_mem_segment b L)).mpr
    (by rw [hp, hq, hEq]; exact ⟨le_rfl, le_rfl⟩)

/-- A branchpoint crossing on a matched spine maps to a branchpoint crossing. -/
theorem isometryEquiv_firstCrossing_isBranchpoint (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT.isGood hacc)
      (MetricRecovery.accessibleSpine hU.isGood hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d)
    (hxb : T.firstCrossing b L u ≠ b)
    (hbranch : IsBranchpoint (T.firstCrossing b L u)) :
    IsBranchpoint (U.firstCrossing b' L' u) := by
  let x := T.firstCrossing b L u
  let x' := U.firstCrossing b' L' u
  have hxmem := firstCrossing_mem hT.isGood hacc hu
  have hx'mem := firstCrossing_mem hU.isGood hacc' hu
  have hp : T.crossingLower L x = U.crossingLower L' x' :=
    TrajectoryMatching.crossingLower_eq_of_matched hT.isGood hU.isGood hM hu
  have hq : T.crossingUpper b L x = U.crossingUpper b' L' x' :=
    TrajectoryMatching.crossingUpper_eq_of_matched hT.isGood hU.isGood hM hu
  have hlt : T.crossingLower L x < T.crossingUpper b L x :=
    (crossingLower_lt_crossingUpper_iff_isBranchpoint hT.isGood hacc.hbL hacc.hL hxmem.1 hxb).mpr
      hbranch
  have hx'b : x' ≠ b' := by
    intro hEq
    have hpd : T.crossingLower L x = d := by
      rw [hp, hEq, RoutedTree.crossingLower_def, ← hacc'.hd]
    have hle := (firstCrossing_eq_iff' hT.isGood hacc hu hxmem.1).mp rfl
    have hult : u < d := lt_of_firstCrossing_ne_base hT.isGood hacc hu hxb
    linarith [hle.1]
  exact (crossingLower_lt_crossingUpper_iff_isBranchpoint hU.isGood hacc'.hbL hacc'.hL hx'mem.1
    hx'b).mp (by rw [← hp, ← hq]; exact hlt)

/-- As `u → 0+`, the first crossing approaches the target leaf. -/
theorem tendsto_firstCrossing_target {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d)
    {u : ℕ → ℝ} (hu_mem : ∀ n, u n ∈ Ioc (0 : ℝ) d) (hu_lim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => T.firstCrossing b L (u n)) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose a point `y ∈ [b, L)` close enough to `L`.
  have hdist_pos : 0 < dist b L := dist_pos.mpr hacc.hbL.2
  have hlim_div : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ) * dist b L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
        (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (1 : ℝ)).comp
          (tendsto_add_atTop_nat 2)
    simpa using h1.mul tendsto_const_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim_div) ε hε)
  have hN' : (1 : ℝ) / (N + 2 : ℝ) * dist b L < ε := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let s : ℝ := 1 - (1 : ℝ) / (N + 2 : ℝ)
  have hs_pos : 0 < s := by
    dsimp [s]
    have hpos : (0 : ℝ) < 1 / (N + 2 : ℝ) := by positivity
    have hle : (1 : ℝ) / (N + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hs_lt : s < 1 := by
    dsimp [s]
    have hpos : (0 : ℝ) < 1 / (N + 2 : ℝ) := by positivity
    linarith
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs_lt.le⟩
  let y := param hT.tree b L s
  have hy_mem : y ∈ RealTree.segment b L := param_mem_segment hT.tree hs_mem
  have hy_ne_L : y ≠ L := by
    intro hEq
    have hEq' : param hT.tree b L s = param hT.tree b L 1 := by
      rw [param_one]
      exact hEq
    exact (ne_of_lt hs_lt) (param_injOn hT.tree hacc.hbL.2 hs_mem ⟨zero_le_one, le_rfl⟩ hEq')
  have hy_strict : IsStrictAncestor T.root y L :=
    ⟨mem_segment_of_mem_segment_right hacc.hbL.1 hy_mem, hy_ne_L⟩
  have hpy : 0 < T.mass (side y L) := mass_side_pos_of_isStrictAncestor hT hy_strict
  have hdist_y : dist y L < ε := by
    dsimp only [y]
    rw [dist_right_param hT.tree hs_mem]
    have hrep : (1 - s) * dist b L = (1 / (N + 2 : ℝ)) * dist b L := by
      dsimp only [s]
      ring
    rw [hrep]
    exact hN'
  filter_upwards [hu_lim.eventually (eventually_lt_nhds hpy)] with n hn
  let x := T.firstCrossing b L (u n)
  have hx_mem := firstCrossing_mem hT hacc (hu_mem n)
  have hx_mass : T.mass (side x L) ≤ u n :=
    firstCrossing_mass_le hT b L (le_of_lt (hu_mem n).1)
  have hx_lt : T.mass (side x L) < T.mass (side y L) := lt_of_le_of_lt hx_mass hn
  have hx_in_yL : x ∈ RealTree.segment y L := by
    by_contra hnot
    have hx_bL : x ∈ RealTree.segment b L := hx_mem.1
    have hsplit := segment_split hT.tree (x := b) (y := L) (z := y) hy_mem
    have hx_bL' : x ∈ RealTree.segment b y ∪ RealTree.segment y L := by
      rw [← hsplit]; exact hx_bL
    have hx_by : x ∈ RealTree.segment b y := hx_bL'.resolve_right hnot
    have hy_split := segment_split hT.tree (x := b) (y := L) (z := x) hx_bL
    have hy_mem' : y ∈ RealTree.segment b x ∪ RealTree.segment x L := by
      rw [← hy_split]; exact hy_mem
    rcases hy_mem' with hy_bx | hy_xL
    · have hx_by' : x ∈ RealTree.segment y b := by
        rwa [RealTree.segment_comm] at hx_by
      have hy_bx' : y ∈ RealTree.segment x b := by
        rwa [RealTree.segment_comm] at hy_bx
      have hxy : x = y := eq_of_mem_segment_swap hx_by' hy_bx'
      rw [hxy] at hx_lt
      exact lt_irrefl _ hx_lt
    · have hsub : side y L ⊆ side x L := side_subset_side_of_mem_segment hT.tree hy_xL
      have hm : T.mass (side y L) ≤ T.mass (side x L) := mass_mono T hsub
      linarith
  have hdist_x : dist x L ≤ dist y L := by
    have h := RealTree.mem_segment_iff.mp hx_in_yL
    linarith [dist_nonneg (x := y) (y := x)]
  exact lt_of_le_of_lt hdist_x hdist_y

/-- Matched accessible spines have corresponding target leaves under the recovered isometry. -/
theorem isometryEquiv_target_eq (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT.isGood hacc)
      (MetricRecovery.accessibleSpine hU.isGood hacc')) :
    isometryEquiv hT hU heq L = L' := by
  let e := isometryEquiv hT hU heq
  let u : ℕ → ℝ := fun n => d / ((n : ℝ) + 2)
  have hu_mem : ∀ n, u n ∈ Ioc (0 : ℝ) d := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨div_pos hacc.hdpos hn, ?_⟩
    rw [div_le_iff₀ hn]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [hacc.hdpos, h2]
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
        (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (1 : ℝ)).comp
          (tendsto_add_atTop_nat 2)
    have h2 : Tendsto (fun n : ℕ => d * ((1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h1
    simpa [u, div_eq_mul_inv, one_div] using h2
  have hTlim : Tendsto (fun n => T.firstCrossing b L (u n)) atTop (𝓝 L) :=
    tendsto_firstCrossing_target hT.isGood hacc hu_mem hu_lim
  have hUlim : Tendsto (fun n => U.firstCrossing b' L' (u n)) atTop (𝓝 L') :=
    tendsto_firstCrossing_target hU.isGood hacc' hu_mem hu_lim
  have hTlim_e : Tendsto (fun n => e (T.firstCrossing b L (u n))) atTop (𝓝 (e L)) :=
    (e.continuous.tendsto L).comp hTlim
  have hfun : (fun n => e (T.firstCrossing b L (u n))) =
      fun n => U.firstCrossing b' L' (u n) := by
    funext n
    exact isometryEquiv_firstCrossing_eq hT hU heq hM (hu_mem n)
  rw [hfun] at hTlim_e
  exact tendsto_nhds_unique hTlim_e hUlim

/-- A branchpoint crossing on a matched spine has corresponding side images under the isometry. -/
theorem isometryEquiv_sideImage_eq (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT.isGood hacc)
      (MetricRecovery.accessibleSpine hU.isGood hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d)
    (hxb : T.firstCrossing b L u ≠ b)
    (hbranch : IsBranchpoint (T.firstCrossing b L u)) :
    isometryEquiv hT hU heq
        (T.Λ (oppSide T.root (T.firstCrossing b L u) L)) =
      U.Λ (oppSide U.root (U.firstCrossing b' L' u) L') := by
  let x := T.firstCrossing b L u
  let x' := U.firstCrossing b' L' u
  let p := T.crossingLower L x
  let q := T.crossingUpper b L x
  have hxmem := firstCrossing_mem hT.isGood hacc hu
  have hx'mem := firstCrossing_mem hU.isGood hacc' hu
  have hp : p = U.crossingLower L' x' :=
    TrajectoryMatching.crossingLower_eq_of_matched hT.isGood hU.isGood hM hu
  have hq : q = U.crossingUpper b' L' x' :=
    TrajectoryMatching.crossingUpper_eq_of_matched hT.isGood hU.isGood hM hu
  have hxbranch' : IsBranchpoint x' :=
    isometryEquiv_firstCrossing_isBranchpoint hT hU hM hu hxb hbranch
  have hx'b : x' ≠ b' := by
    intro hEq
    have hpd : p = d := by
      rw [hp, hEq, RoutedTree.crossingLower_def, ← hacc'.hd]
    have hle := (firstCrossing_eq_iff' hT.isGood hacc hu hxmem.1).mp rfl
    have hult : u < d := lt_of_firstCrossing_ne_base hT.isGood hacc hu hxb
    linarith [hle.1]
  have hcT : Accessible T (k + 1) x (T.Λ (oppSide T.root x L)) (a + p) (q - p) :=
    accessible_child hT.isGood hacc hxmem.1 hxb hbranch
  have hcU0 : Accessible U (k + 1) x' (U.Λ (oppSide U.root x' L'))
      (a + U.crossingLower L' x') (U.crossingUpper b' L' x' - U.crossingLower L' x') :=
    accessible_child hU.isGood hacc' hx'mem.1 hx'b hxbranch'
  have hcU : Accessible U (k + 1) x' (U.Λ (oppSide U.root x' L')) (a + p) (q - p) := by
    simpa only [← hp, ← hq] using hcU0
  have hMchild : MatchedSpines (MetricRecovery.accessibleSpine hT.isGood hcT)
      (MetricRecovery.accessibleSpine hU.isGood hcU) :=
    TrajectoryMatching.matchedSpines_accessible hT.isGood hU.isGood
      (TrajectoryMatching.pacF_eq_of_pacPath_eq hT hU heq) (hacc := hcT) (hacc' := hcU)
  exact isometryEquiv_target_eq hT hU heq hMchild


/-! ## The U-side record induction -/

/-- Along the backward record sequence of a branchpoint `b`, the backward record sequence of
`e b` in `U` is the image of the record sequence of `b` in `T`, and it carries the corresponding
accessible spines. -/
theorem recordState_image_eq (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) {b : X} (hb : IsBranchpoint b)
    {N : ℕ} (hstops : RecordStopsAt T b N) :
    ∀ k ≤ N,
      (U.recordState (isometryEquiv hT hU heq b) k).B =
          isometryEquiv hT hU heq ((T.recordState b k).B) ∧
        (U.recordState (isometryEquiv hT hU heq b) k).L =
          isometryEquiv hT hU heq ((T.recordState b k).L) ∧
        (U.recordState (isometryEquiv hT hU heq b) k).stopped =
          (T.recordState b k).stopped ∧
        (k < N →
          Accessible U k (isometryEquiv hT hU heq ((T.recordState b k).B))
            (isometryEquiv hT hU heq ((T.recordState b k).L))
            (recordPrefixSum T b k)
            (T.mass (side (T.recordState b k).B (T.recordState b k).L))) := by
  let e := isometryEquiv hT hU heq
  have hb_nl : ¬ RealTree.IsLeaf b := fun hL => isLeaf_not_isBranchpoint hT.isGood hL hb
  intro k
  induction k with
  | zero =>
      intro _hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [isometryEquiv_root hT hU heq]
      · simp [isometryEquiv_initialTarget hT hU heq]
      · rfl
      · intro _h0
        have hroot := PacManCrossing.accessible_root hU.isGood
        rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L,
          isometryEquiv_root hT hU heq, isometryEquiv_initialTarget hT hU heq,
          mass_side_root_initialTarget hT.isGood]
        simpa [recordPrefixSum] using hroot
  | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      obtain ⟨hBk_eq, hLk_eq, hstopk_eq, haccU_prev⟩ := ih (Nat.le_of_lt hk_lt)
      let Bk := (T.recordState b k).B
      let Lk := (T.recordState b k).L
      let Bk1 := (T.recordState b (k+1)).B
      let Lk1 := (T.recordState b (k+1)).L
      let ak := recordPrefixSum T b k
      let dk := T.mass (side Bk Lk)
      have hstopT_k : (T.recordState b k).stopped = false := hstops.2 k hk_lt
      have hstopU_k : (U.recordState (e b) k).stopped = false := by
        rw [hstopk_eq, hstopT_k]
      have haccT_k : Accessible T k Bk Lk ak dk :=
        accessible_recordState_of_lt hT.isGood hstops hb_nl hk_lt
      have haccU_k : Accessible U k (e Bk) (e Lk) ak dk := haccU_prev hk_lt
      have hM_k : MatchedSpines (MetricRecovery.accessibleSpine hT.isGood haccT_k)
          (MetricRecovery.accessibleSpine hU.isGood haccU_k) :=
        TrajectoryMatching.matchedSpines_accessible hT.isGood hU.isGood
          (TrajectoryMatching.pacF_eq_of_pacPath_eq hT hU heq)
          (hacc := haccT_k) (hacc' := haccU_k)
      have hstepB : Bk1 = meet Bk b Lk := by
        dsimp only [Bk1, Bk, Lk]
        exact recordState_succ_B_of_not_stopped T b hstopT_k
      have hBk_lt_Bk1 : IsStrictAncestor T.root Bk Bk1 :=
        recordState_B_step_strict hT.isGood hstops hb hk_lt
      have hxmem : Bk1 ∈ RealTree.segment Bk Lk := by
        rw [hstepB]
        exact meet_mem_right hT.isGood.tree Bk b Lk
      have hx_ne_Bk : Bk1 ≠ Bk := hBk_lt_Bk1.2.symm
      have hdec := recordState_decomp hT.isGood hstops.1 hstops.2 hb hk_lt
      have hbranch : IsBranchpoint Bk1 := by simpa [Bk1] using hdec.hbranch
      have hBk1_lt_Lk : IsStrictAncestor T.root Bk1 Lk := by
        simpa [Bk1, Lk] using hdec.hLk_strict
      have hLk1_eq : Lk1 = T.Λ (oppSide T.root Bk1 Lk) := by
        simpa [Bk1, Lk1, Lk] using hdec.hLk1_eq
      have hmass_desc : T.mass (descendants T.root Bk1) =
          T.mass (side Bk1 Lk) + T.mass (side Bk1 Lk1) := by
        simpa [Bk1, Lk1, Lk] using hdec.hmass_desc
      let p := T.crossingLower Lk Bk1
      let q := T.crossingUpper Bk Lk Bk1
      have hp_pos : 0 < p := crossingLower_pos hT.isGood hBk1_lt_Lk
      have hp_le_d : p ≤ dk :=
        mass_mono T (side_subset_side_of_mem_segment hT.isGood.tree hxmem)
      have hp_mem : p ∈ Ioc (0 : ℝ) dk := ⟨hp_pos, hp_le_d⟩
      have hq_eq : q = T.mass (descendants T.root Bk1) := by
        dsimp only [q]
        exact crossingUpper_of_ne hx_ne_Bk
      have hq_ge_p : p ≤ q := by
        rw [hq_eq]
        exact mass_mono T (side_subset_descendants hT.isGood.tree hBk1_lt_Lk.1)
      have hx_eq : T.firstCrossing Bk Lk p = Bk1 :=
        (firstCrossing_eq_iff' hT.isGood haccT_k hp_mem hxmem).mpr ⟨le_rfl, hq_ge_p⟩
      let x' := U.firstCrossing (e Bk) (e Lk) p
      have hx'_eq : e Bk1 = x' := by
        rw [← hx_eq]
        exact isometryEquiv_firstCrossing_eq hT hU heq hM_k hp_mem
      have hUB1 : (U.recordState (e b) (k+1)).B = e Bk1 := by
        rw [recordState_succ_B_of_not_stopped U (e b) hstopU_k, hBk_eq, hLk_eq,
          ← isometryEquiv_meet hT hU heq Bk b Lk, ← hstepB]
      have hUstop1 : (U.recordState (e b) (k+1)).stopped =
          (T.recordState b (k+1)).stopped := by
        have hiff : (U.recordState (e b) (k+1)).stopped = true ↔
            (T.recordState b (k+1)).stopped = true := by
          rw [recordState_succ_stopped_iff U (e b) hstopU_k,
            recordState_succ_stopped_iff T b hstopT_k]
          rw [hBk_eq, hLk_eq, ← isometryEquiv_meet hT hU heq Bk b Lk, ← hstepB]
          constructor
          · intro h
            exact e.injective h
          · intro h
            rw [h]
        cases hU : (U.recordState (e b) (k+1)).stopped <;>
          cases hT' : (T.recordState b (k+1)).stopped <;> simp_all
      have hsideImage : e (T.Λ (oppSide T.root Bk1 Lk)) =
          U.Λ (oppSide U.root x' (e Lk)) := by
        have h := isometryEquiv_sideImage_eq hT hU heq hM_k hp_mem
          (by rw [hx_eq]; exact hx_ne_Bk) (by rw [hx_eq]; exact hbranch)
        simpa only [hx_eq, x'] using h
      have hx'mem : x' ∈ RealTree.segment (e Bk) (e Lk) :=
        (firstCrossing_mem hU.isGood haccU_k hp_mem).1
      have hx'ne : x' ≠ e Bk := by
        rw [← hx'_eq]
        exact fun h => hx_ne_Bk (e.injective h)
      have hbranch' : IsBranchpoint x' := by
        dsimp only [x']
        exact isometryEquiv_firstCrossing_isBranchpoint hT hU hM_k hp_mem
          (by rwa [hx_eq]) (by rwa [hx_eq])
      have hsideImage' : U.Λ (oppSide U.root (e Bk1) (e Lk)) = e Lk1 := by
        have h' : e (T.Λ (oppSide T.root Bk1 Lk)) =
            U.Λ (oppSide U.root (e Bk1) (e Lk)) := by
          simpa only [hx'_eq.symm] using hsideImage
        rw [← h', ← hLk1_eq]
      have hUL1 : (U.recordState (e b) (k+1)).L = e Lk1 := by
        have hbranch_meet' : IsBranchpoint (meet (U.recordState (e b) k).B (e b)
            (U.recordState (e b) k).L) := by
          rw [hBk_eq, hLk_eq, ← isometryEquiv_meet hT hU heq Bk b Lk, ← hstepB]
          rw [hx'_eq]
          exact hbranch'
        rw [recordState_succ_L_eq_Λ_of_isBranchpoint U (e b) hstopU_k hbranch_meet']
        rw [hBk_eq, hLk_eq, ← isometryEquiv_meet hT hU heq Bk b Lk, ← hstepB]
        exact hsideImage'
      have haccU1 : k + 1 < N →
          Accessible U (k+1) (e Bk1) (e Lk1)
            (recordPrefixSum T b (k+1))
            (T.mass (side Bk1 Lk1)) := by
        intro _hk1
        have hpU : p = U.crossingLower (e Lk) (e Bk1) := by
          have h := TrajectoryMatching.crossingLower_eq_of_matched hT.isGood hU.isGood hM_k hp_mem
          rw [hx_eq] at h
          rw [hx'_eq]
          simpa only [x'] using h
        have hqU : q = U.crossingUpper (e Bk) (e Lk) (e Bk1) := by
          have h := TrajectoryMatching.crossingUpper_eq_of_matched hT.isGood hU.isGood hM_k hp_mem
          rw [hx_eq] at h
          rw [hx'_eq]
          simpa only [x'] using h
        have hmeal_toReal : (T.recordState b (k+1)).meal.toReal = p := by
          simpa only [p, Bk1, Lk, RoutedTree.crossingLower_def] using
            recordState_succ_meal_toReal_eq (T := T) (x := b) hstopT_k
        have hoff : ak + p = recordPrefixSum T b (k+1) := by
          rw [recordPrefixSum_succ T b k, hmeal_toReal]
        have hwidth : q - p = T.mass (side Bk1 Lk1) := by
          rw [hq_eq, hmass_desc]
          have hp_def : p = T.mass (side Bk1 Lk) := rfl
          rw [hp_def]
          ring
        have hcU := accessible_child hU.isGood haccU_k hx'mem hx'ne hbranch'
        simpa only [hx'_eq.symm, hsideImage', ← hpU, ← hqU, hoff, hwidth] using hcU
      exact ⟨hUB1, hUL1, hUstop1, haccU1⟩

/-- The recovered isometry preserves the outgoing target at every branchpoint. -/
theorem isometryEquiv_outgoingTarget (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) {b : X} (hb : IsBranchpoint b) :
    isometryEquiv hT hU heq (T.outgoingTarget b) =
      U.outgoingTarget (isometryEquiv hT hU heq b) := by
  let e := isometryEquiv hT hU heq
  obtain ⟨N, hstops⟩ := exists_recordStopsAt_of_isBranchpoint hT.isGood hb
  have hrec := recordState_image_eq hT hU heq hb hstops
  have hN := hrec N le_rfl
  have hB_N : (U.recordState (e b) N).B = e ((T.recordState b N).B) := hN.1
  have hL_N : (U.recordState (e b) N).L = e ((T.recordState b N).L) := hN.2.1
  have hstop_N : (U.recordState (e b) N).stopped = (T.recordState b N).stopped := hN.2.2.1
  have hstopU_N : (U.recordState (e b) N).stopped = true := by
    rw [hstop_N, hstops.1]
  have hminU : ∀ k < N, (U.recordState (e b) k).stopped = false := by
    intro k hk
    have h := (recordState_image_eq hT hU heq hb hstops k (le_of_lt hk)).2.2.1
    rw [h, hstops.2 k hk]
  have hstopsU : RecordStopsAt U (e b) N := ⟨hstopU_N, hminU⟩
  rw [← recordState_L_eq_outgoingTarget hstops, ← recordState_L_eq_outgoingTarget hstopsU]
  exact hL_N.symm


/-- **Proposition 4.3, X3**: equality of Pac-Man paths gives an isomorphism of half-routed
trees. -/
theorem half_isIsomorphic_of_pacPath_eq (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    (HalfAgreement.half T).IsIsomorphic (HalfAgreement.half U) := by
  refine ⟨isometryEquiv hT hU heq, ?_, ?_, ?_, ?_⟩
  · exact isometryEquiv_root hT hU heq
  · exact isometryEquiv_initialTarget hT hU heq
  · intro b hb
    exact isometryEquiv_outgoingTarget hT hU heq hb
  · exact isometryEquiv_map_measure hT hU heq

/-- Collected form of the routing-preservation results for the recovered isometry. -/
theorem exists_isometryEquiv_routing (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    ∃ f : X ≃ᵢ Y, (∀ h : I, f (T.pacPoint h) = U.pacPoint h) ∧
      f T.root = U.root ∧ f T.initialTarget = U.initialTarget ∧
      (∀ x y : X, f (meet T.root x y) = meet U.root (f x) (f y)) ∧
      (∀ b : X, IsBranchpoint b → f (T.outgoingTarget b) = U.outgoingTarget (f b)) ∧
      (T.ν : Measure X).map f = (U.ν : Measure Y) := by
  let f := isometryEquiv hT hU heq
  refine ⟨f, isometryEquiv_pacPoint hT hU heq, isometryEquiv_root hT hU heq,
    isometryEquiv_initialTarget hT hU heq, isometryEquiv_meet_root hT hU heq, ?_,
    isometryEquiv_map_measure hT hU heq⟩
  intro b hb
  exact isometryEquiv_outgoingTarget hT hU heq hb

end PacRouting

end AdditiveCoalescentCoupling
