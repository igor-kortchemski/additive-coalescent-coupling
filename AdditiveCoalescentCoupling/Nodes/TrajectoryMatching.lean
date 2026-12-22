module

public import AdditiveCoalescentCoupling.Nodes.RecoveryGood
public import AdditiveCoalescentCoupling.Nodes.MetricRecovery
public import AdditiveCoalescentCoupling.Nodes.TrajectoryMatchingSeparation
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# Matched finite Pac-Man trajectories (Proposition 4.3, X3a)

For two good routed trees `T` on `X` and `U` on `Y` with equal Pac-Man paths, and matched
accessible spines `W` in `T` and `W'` in `U` (same step `k`, offset `a` and width `d`), we prove
the finite-trajectory distance identity (3):

`d_X(B_W(n, u), B_W(m, v)) = d_Y(B_W'(n, u), B_W'(m, v))`

for `0 < u, v ≤ d` and all `n, m`. The proof is an induction on `n + m` after the first
crossing: equal active crossings recurse into the matched child spine, while distinct crossings
are separated by the real-tree lemma `dist_eq_of_mem_oppSide`. The root case is the statement
needed by X3b; the pointwise version with `T.pacPoint` follows by taking limits.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open BGW.ContinuumTrees
open AdditiveCoalescentCoupling
open AdditiveCoalescentCoupling.PacManCrossing
open AdditiveCoalescentCoupling.Spine
open AdditiveCoalescentCoupling.Spine.AccessibleSpine
open AdditiveCoalescentCoupling.PacManExhaustion
open AdditiveCoalescentCoupling.SpineFibres
open AdditiveCoalescentCoupling.SlopeRecovery
open AdditiveCoalescentCoupling.MetricRecovery

namespace AdditiveCoalescentCoupling.TrajectoryMatching

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X} {k : ℕ} {b L : X} {a d : ℝ}

/-- The position of Pac-Man at step `k + n` for the appetite `a + u` on the spine starting at
step `k` with offset `a`. -/
noncomputable def B (T : RoutedTree X) (k : ℕ) (a : ℝ) (n : ℕ) (u : ℝ) : X :=
  (T.pacState (a + u) (k + n)).B

/-- The two clamped Pac-Man paths agree when the continuous paths `pacPath` agree. -/
theorem pacF_eq_of_pacPath_eq {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : RoutedTree X} {U : RoutedTree Y}
    (hT : T.RecoveryGood) (hU : U.RecoveryGood) (heq : T.pacPath = U.pacPath) :
    SlopeRecovery.pacF T = SlopeRecovery.pacF U := by
  funext t
  unfold SlopeRecovery.pacF
  let h : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t
  have hT' : T.pacValue h = T.pacPath h :=
    (RoutedTree.pacPath_apply_of_continuous T hT.pacValue_continuous h).symm
  have hU' : U.pacValue h = U.pacPath h :=
    (RoutedTree.pacPath_apply_of_continuous U hU.pacValue_continuous h).symm
  rw [hT', hU', heq]

/-- The base point of the abstract spine is the real base point. -/
@[simp] theorem accessibleSpine_b (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    (MetricRecovery.accessibleSpine hT hacc).b = b := rfl

/-- The offset of the abstract spine is the real offset. -/
@[simp] theorem accessibleSpine_a (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    (MetricRecovery.accessibleSpine hT hacc).a = a := rfl

/-- The width of the abstract spine is the real width. -/
@[simp] theorem accessibleSpine_d (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    (MetricRecovery.accessibleSpine hT hacc).d = d := rfl

/-- The Pac-Man path of the abstract spine is `pacF`. -/
@[simp] theorem accessibleSpine_F (hT : T.IsGood) (hacc : Accessible T k b L a d) :
    (MetricRecovery.accessibleSpine hT hacc).F = SlopeRecovery.pacF T := rfl

/-- Root-spine base point. -/
@[simp] theorem accessibleSpine_root_b (hT : T.IsGood) :
    (MetricRecovery.accessibleSpine_root hT).b = T.root := rfl

/-- Root-spine offset. -/
@[simp] theorem accessibleSpine_root_a (hT : T.IsGood) :
    (MetricRecovery.accessibleSpine_root hT).a = 0 := rfl

/-- Root-spine width. -/
@[simp] theorem accessibleSpine_root_d (hT : T.IsGood) :
    (MetricRecovery.accessibleSpine_root hT).d = 1 := rfl

/-- Root-spine Pac-Man path. -/
@[simp] theorem accessibleSpine_root_F (hT : T.IsGood) :
    (MetricRecovery.accessibleSpine_root hT).F = SlopeRecovery.pacF T := rfl

/-- The crossing of the abstract spine is the real first crossing. -/
theorem accessibleSpine_cross_eq_firstCrossing (hT : T.IsGood)
    (hacc : Accessible T k b L a d) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    (MetricRecovery.accessibleSpine hT hacc).cross u = T.firstCrossing b L u := by
  change (crossingFibres hT hacc).cross u = T.firstCrossing b L u
  exact (firstCrossing_eq_cross hT hacc hu).symm

/-- The lower endpoint `p` of the crossing fibre of the abstract spine is `crossingLower`. -/
theorem accessibleSpine_p_cross (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    (MetricRecovery.accessibleSpine hT hacc).p
      ((MetricRecovery.accessibleSpine hT hacc).crossParam u) =
      T.crossingLower L (T.firstCrossing b L u) := by
  have hx : T.firstCrossing b L u = (crossingFibres hT hacc).cross u :=
    firstCrossing_eq_cross hT hacc hu
  change T.crossingLower L (param hT.tree b L
    (Spine.crossParamOf (lower hT b L) u)) = _
  rw [hx]
  rfl

/-- The upper endpoint `q` of the crossing fibre of the abstract spine is `crossingUpper`. -/
theorem accessibleSpine_q_cross (hT : T.IsGood) (hacc : Accessible T k b L a d)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    (MetricRecovery.accessibleSpine hT hacc).q
      ((MetricRecovery.accessibleSpine hT hacc).crossParam u) =
      T.crossingUpper b L (T.firstCrossing b L u) := by
  have hx : T.firstCrossing b L u = (crossingFibres hT hacc).cross u :=
    firstCrossing_eq_cross hT hacc hu
  change T.crossingUpper b L (param hT.tree b L
    (Spine.crossParamOf (lower hT b L) u)) = _
  rw [hx]
  rfl

/-- Any two accessible spines with the same step, offset, width and equal global Pac-Man paths
are matched. -/
theorem matchedSpines_accessible {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d} :
    MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc') where
  offset_eq := rfl
  width_eq := rfl
  base_eq := by
    simp [accessibleSpine_F, hF]
  path_eq := by
    intro u hu
    simp [accessibleSpine_F, hF]

omit [BorelSpace X] in
/-- Index identity after descending into a child spine. -/
theorem B_child (T : RoutedTree X) (k : ℕ) (a p u : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    B T k a n u = B T (k + 1) (a + p) (n - 1) (u - p) := by
  unfold B
  have hr : (a + p) + (u - p) = a + u := by ring
  have hn' : (k + 1) + (n - 1) = k + n := by omega
  rw [hr, hn']

omit [MeasurableSpace X] [BorelSpace X] in
/-- The distance from the base to a crossing depends only on the matched pair. -/
theorem dist_base_cross {Y : Type*} [MetricSpace Y]
    {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    dist W.b (W.cross u) = dist W'.b (W'.cross u) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hs : W.crossParam u ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hd := W.dist_eq_of_matched h h0 hs (by linarith [hs.1])
  have hm0 : matchParam W W' 0 = 0 := W.matchParam_zero h
  have hms : matchParam W W' (W.crossParam u) = W'.crossParam u :=
    W.matchParam_crossParam h hu
  rw [hm0, hms] at hd
  simpa [AccessibleSpine.cross, W.pt_zero, W'.pt_zero] using hd

/-- After the first step, if the residual appetite equals the lower fibre endpoint, the
trajectory is stopped at the first crossing. -/
theorem B_eq_firstCrossing_of_eq_lower (_hT : T.IsGood)
    (hacc : Accessible T k b L a d) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d)
    (hueq : u = T.crossingLower L (T.firstCrossing b L u)) {n : ℕ} (hn : 1 ≤ n) :
    B T k a n u = T.firstCrossing b L u := by
  let x := T.firstCrossing b L u
  have hstate := hacc.hstate u hu.1 hu.2
  have hBk : (T.pacState (a + u) k).B = b := hstate.1
  have hLk : (T.pacState (a + u) k).L = L := hstate.2.1
  have hHk : (T.pacState (a + u) k).H = u := hstate.2.2.1
  have hstopk : (T.pacState (a + u) k).stopped = false := hstate.2.2.2
  have hB1 : (T.pacState (a + u) (k + 1)).B = x := by
    rw [pacState_succ_B hstopk, hBk, hLk, hHk]
  have hsub0 : (T.pacState (a + u) k).H -
      ((T.ν : Measure X) (side (T.firstCrossing (T.pacState (a + u) k).B
        (T.pacState (a + u) k).L (T.pacState (a + u) k).H)
        (T.pacState (a + u) k).L)).toReal = 0 := by
    rw [hBk, hLk, hHk]
    exact sub_eq_zero.mpr (hueq.trans (by rw [RoutedTree.crossingLower_def, mass_eq_toReal]))
  have hstop1 : (T.pacState (a + u) (k + 1)).stopped = true :=
    (pacState_succ_stopped_iff hstopk).mpr hsub0
  have hkn : k + 1 ≤ k + n := by omega
  have hBmn := T.pacState_B_of_stopped_of_le (a + u) hstop1 hkn
  unfold B
  rw [hBmn, hB1]

/-- From the first step on, the trajectory lies in the opposite side at the first crossing. -/
theorem B_mem_oppSide_firstCrossing (hT : T.IsGood)
    (hacc : Accessible T k b L a d) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d)
    {n : ℕ} (hn : 1 ≤ n) :
    B T k a n u ∈ oppSide T.root (T.firstCrossing b L u) L := by
  let x := T.firstCrossing b L u
  have h0 : 0 ≤ a + u := by linarith [hacc.ha, hu.1]
  have h1 : a + u ≤ 1 := by linarith [hu.2, hacc.had]
  have hstate := hacc.hstate u hu.1 hu.2
  have hBk : (T.pacState (a + u) k).B = b := hstate.1
  have hLk : (T.pacState (a + u) k).L = L := hstate.2.1
  have hHk : (T.pacState (a + u) k).H = u := hstate.2.2.1
  have hstopk : (T.pacState (a + u) k).stopped = false := hstate.2.2.2
  have hB1 : (T.pacState (a + u) (k + 1)).B = x := by
    rw [pacState_succ_B hstopk, hBk, hLk, hHk]
  by_cases hstop1 : (T.pacState (a + u) (k + 1)).stopped = true
  · have hkn : k + 1 ≤ k + n := by omega
    have hBmn := T.pacState_B_of_stopped_of_le (a + u) hstop1 hkn
    unfold B
    rw [hBmn, hB1]
    exact self_mem_oppSide T.root x L
  · have hact1 : (T.pacState (a + u) (k + 1)).stopped = false :=
      Bool.eq_false_of_not_eq_true hstop1
    have hside := PacManCrossing.side_eq_oppSide_of_pacState hT h0 h1 hstopk hact1
    rw [hLk, hB1] at hside
    have hkn : k + 1 ≤ k + n := by omega
    have hmem := pacState_B_mem_remaining_side_of_le hT h0 h1 hkn
    rw [hB1] at hmem
    rw [hside] at hmem
    unfold B
    exact hmem

omit [BorelSpace X] in
/-- Additivity of distance from the base through a crossing point. -/
theorem dist_base_eq_add_of_mem_oppSide
    (hacc : Accessible T k b L a d) {x z : X} (hx : x ∈ RealTree.segment b L)
    (hz : z ∈ oppSide T.root x L) :
    dist b z = dist b x + dist x z := by
  have hbx : IsAncestor T.root b x :=
    mem_segment_of_mem_segment_left_of_mid hacc.hbL.1 hx
  have hxz : IsAncestor T.root x z := oppSide_subset_descendants T.root x L hz
  have hxseg : x ∈ RealTree.segment b z :=
    PacManCrossing.mem_segment_of_isAncestor_trans hbx hxz
  exact (RealTree.mem_segment_iff.mp hxseg).symm



/-- Data and facts after an active first crossing on a matched accessible-spine pair. -/
structure MatchedStep {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : RoutedTree X} {U : RoutedTree Y}
    (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d)
    (hlt : T.crossingLower L (T.firstCrossing b L u) < u) where
  x : X := T.firstCrossing b L u
  x' : Y := U.firstCrossing b' L' u
  p : ℝ := T.crossingLower L x
  q : ℝ := T.crossingUpper b L x
  hp : p = U.crossingLower L' x'
  hq : q = U.crossingUpper b' L' x'
  hxmem : x ∈ RealTree.segment b L
  hxmem' : x' ∈ RealTree.segment b' L'
  hxb : x ≠ b
  hxb' : x' ≠ b'
  hbranch : IsBranchpoint x
  hbranch' : IsBranchpoint x'
  hacc_child : Accessible T (k + 1) x (T.Λ (oppSide T.root x L)) (a + p) (q - p)
  hacc'_child : Accessible U (k + 1) x' (U.Λ (oppSide U.root x' L')) (a + p) (q - p)
  hM_child : MatchedSpines (MetricRecovery.accessibleSpine hT hacc_child)
    (MetricRecovery.accessibleSpine hU hacc'_child)
  hu_child : u - p ∈ Ioc (0 : ℝ) (q - p)

/-- Construct the child-spine data at an active crossing. -/
noncomputable def matchedStep {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d)
    (hlt : T.crossingLower L (T.firstCrossing b L u) < u) :
    MatchedStep hT hU hF hM hu hlt where
  x := T.firstCrossing b L u
  x' := U.firstCrossing b' L' u
  p := T.crossingLower L (T.firstCrossing b L u)
  q := T.crossingUpper b L (T.firstCrossing b L u)
  hp := by
    have h := matched_p_eq hM hu
    have hTp := accessibleSpine_p_cross hT hacc hu
    have hUp := accessibleSpine_p_cross hU hacc' hu
    rw [hTp, hUp] at h
    exact h
  hq := by
    have h := matched_q_eq hM hu
    have hTq := accessibleSpine_q_cross hT hacc hu
    have hUq := accessibleSpine_q_cross hU hacc' hu
    rw [hTq, hUq] at h
    exact h
  hxmem := (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
    (by rw [← hacc.hd]; exact hu.2)).1
  hxmem' := (firstCrossing_mem_segment_and_ne_target hU hacc'.hbL hacc'.hL hu.1
    (by rw [← hacc'.hd]; exact hu.2)).1
  hxb := by
    intro hxb
    have hpd : T.crossingLower L (T.firstCrossing b L u) = d := by
      rw [hxb, RoutedTree.crossingLower_def, ← hacc.hd]
    linarith [hu.2, hlt, hpd]
  hxb' := by
    intro hxb'
    have hpd : U.crossingLower L' (U.firstCrossing b' L' u) = d := by
      rw [hxb', RoutedTree.crossingLower_def, ← hacc'.hd]
    have hp' : T.crossingLower L (T.firstCrossing b L u) =
        U.crossingLower L' (U.firstCrossing b' L' u) := by
      have h := matched_p_eq hM hu
      have hTp := accessibleSpine_p_cross hT hacc hu
      have hUp := accessibleSpine_p_cross hU hacc' hu
      rw [hTp, hUp] at h
      exact h
    linarith [hu.2, hlt, hp', hpd]
  hbranch := by
    have hlt_mass : T.mass (side (T.firstCrossing b L u) L) < u := by
      simpa [RoutedTree.crossingLower_def] using hlt
    exact firstCrossing_isBranchpoint_of_mass_lt hT hacc.hbL hacc.hL hu.1.le
      (by rw [← hacc.hd]; exact hu.2) hlt_mass
  hbranch' := by
    have hp' : T.crossingLower L (T.firstCrossing b L u) =
        U.crossingLower L' (U.firstCrossing b' L' u) := by
      have h := matched_p_eq hM hu
      have hTp := accessibleSpine_p_cross hT hacc hu
      have hUp := accessibleSpine_p_cross hU hacc' hu
      rw [hTp, hUp] at h
      exact h
    have hlt' : U.mass (side (U.firstCrossing b' L' u) L') < u := by
      have : U.crossingLower L' (U.firstCrossing b' L' u) < u := by
        rw [← hp']; exact hlt
      simpa [RoutedTree.crossingLower_def] using this
    exact firstCrossing_isBranchpoint_of_mass_lt hU hacc'.hbL hacc'.hL hu.1.le
      (by rw [← hacc'.hd]; exact hu.2) hlt'
  hacc_child := by
    have hlt_mass : T.mass (side (T.firstCrossing b L u) L) < u := by
      simpa [RoutedTree.crossingLower_def] using hlt
    have hxmem : T.firstCrossing b L u ∈ RealTree.segment b L :=
      (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
        (by rw [← hacc.hd]; exact hu.2)).1
    have hxb : T.firstCrossing b L u ≠ b := by
      intro hxb
      have hpd : T.crossingLower L (T.firstCrossing b L u) = d := by
        rw [hxb, RoutedTree.crossingLower_def, ← hacc.hd]
      linarith [hu.2, hlt, hpd]
    have hbranch : IsBranchpoint (T.firstCrossing b L u) :=
      firstCrossing_isBranchpoint_of_mass_lt hT hacc.hbL hacc.hL hu.1.le
        (by rw [← hacc.hd]; exact hu.2) hlt_mass
    exact accessible_child hT hacc hxmem hxb hbranch
  hacc'_child := by
    have hp' : T.crossingLower L (T.firstCrossing b L u) =
        U.crossingLower L' (U.firstCrossing b' L' u) := by
      have h := matched_p_eq hM hu
      have hTp := accessibleSpine_p_cross hT hacc hu
      have hUp := accessibleSpine_p_cross hU hacc' hu
      rw [hTp, hUp] at h
      exact h
    have hq' : T.crossingUpper b L (T.firstCrossing b L u) =
        U.crossingUpper b' L' (U.firstCrossing b' L' u) := by
      have h := matched_q_eq hM hu
      have hTq := accessibleSpine_q_cross hT hacc hu
      have hUq := accessibleSpine_q_cross hU hacc' hu
      rw [hTq, hUq] at h
      exact h
    have hxmem' : U.firstCrossing b' L' u ∈ RealTree.segment b' L' :=
      (firstCrossing_mem_segment_and_ne_target hU hacc'.hbL hacc'.hL hu.1
        (by rw [← hacc'.hd]; exact hu.2)).1
    have hxb' : U.firstCrossing b' L' u ≠ b' := by
      intro hxb'
      have hpd : U.crossingLower L' (U.firstCrossing b' L' u) = d := by
        rw [hxb', RoutedTree.crossingLower_def, ← hacc'.hd]
      linarith [hu.2, hlt, hp', hpd]
    have hlt' : U.mass (side (U.firstCrossing b' L' u) L') < u := by
      have : U.crossingLower L' (U.firstCrossing b' L' u) < u := by
        rw [← hp']; exact hlt
      simpa [RoutedTree.crossingLower_def] using this
    have hbranch' : IsBranchpoint (U.firstCrossing b' L' u) :=
      firstCrossing_isBranchpoint_of_mass_lt hU hacc'.hbL hacc'.hL hu.1.le
        (by rw [← hacc'.hd]; exact hu.2) hlt'
    have hU0 := accessible_child hU hacc' hxmem' hxb' hbranch'
    have hrew : Accessible U (k + 1) (U.firstCrossing b' L' u)
        (U.Λ (oppSide U.root (U.firstCrossing b' L' u) L'))
        (a + T.crossingLower L (T.firstCrossing b L u))
        (T.crossingUpper b L (T.firstCrossing b L u) -
          T.crossingLower L (T.firstCrossing b L u)) := by
      rw [hp', hq']
      exact hU0
    exact hrew
  hM_child := by
    have hp' : T.crossingLower L (T.firstCrossing b L u) =
        U.crossingLower L' (U.firstCrossing b' L' u) := by
      have h := matched_p_eq hM hu
      have hTp := accessibleSpine_p_cross hT hacc hu
      have hUp := accessibleSpine_p_cross hU hacc' hu
      rw [hTp, hUp] at h
      exact h
    have hq' : T.crossingUpper b L (T.firstCrossing b L u) =
        U.crossingUpper b' L' (U.firstCrossing b' L' u) := by
      have h := matched_q_eq hM hu
      have hTq := accessibleSpine_q_cross hT hacc hu
      have hUq := accessibleSpine_q_cross hU hacc' hu
      rw [hTq, hUq] at h
      exact h
    have hxmem : T.firstCrossing b L u ∈ RealTree.segment b L :=
      (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
        (by rw [← hacc.hd]; exact hu.2)).1
    have hxb : T.firstCrossing b L u ≠ b := by
      intro hxb
      have hpd : T.crossingLower L (T.firstCrossing b L u) = d := by
        rw [hxb, RoutedTree.crossingLower_def, ← hacc.hd]
      linarith [hu.2, hlt, hpd]
    have hlt_mass : T.mass (side (T.firstCrossing b L u) L) < u := by
      simpa [RoutedTree.crossingLower_def] using hlt
    have hbranch : IsBranchpoint (T.firstCrossing b L u) :=
      firstCrossing_isBranchpoint_of_mass_lt hT hacc.hbL hacc.hL hu.1.le
        (by rw [← hacc.hd]; exact hu.2) hlt_mass
    have hxmem' : U.firstCrossing b' L' u ∈ RealTree.segment b' L' :=
      (firstCrossing_mem_segment_and_ne_target hU hacc'.hbL hacc'.hL hu.1
        (by rw [← hacc'.hd]; exact hu.2)).1
    have hxb' : U.firstCrossing b' L' u ≠ b' := by
      intro hxb'
      have hpd : U.crossingLower L' (U.firstCrossing b' L' u) = d := by
        rw [hxb', RoutedTree.crossingLower_def, ← hacc'.hd]
      linarith [hu.2, hlt, hp', hpd]
    have hlt' : U.mass (side (U.firstCrossing b' L' u) L') < u := by
      have : U.crossingLower L' (U.firstCrossing b' L' u) < u := by
        rw [← hp']; exact hlt
      simpa [RoutedTree.crossingLower_def] using this
    have hbranch' : IsBranchpoint (U.firstCrossing b' L' u) :=
      firstCrossing_isBranchpoint_of_mass_lt hU hacc'.hbL hacc'.hL hu.1.le
        (by rw [← hacc'.hd]; exact hu.2) hlt'
    have hcT := accessible_child hT hacc hxmem hxb hbranch
    have hcU := accessible_child hU hacc' hxmem' hxb' hbranch'
    have hrew : Accessible U (k + 1) (U.firstCrossing b' L' u)
        (U.Λ (oppSide U.root (U.firstCrossing b' L' u) L'))
        (a + T.crossingLower L (T.firstCrossing b L u))
        (T.crossingUpper b L (T.firstCrossing b L u) -
          T.crossingLower L (T.firstCrossing b L u)) := by
      rw [hp', hq']
      exact hcU
    exact matchedSpines_accessible hT hU hF (hacc := hcT) (hacc' := hrew)
  hu_child := by
    have hxmem : T.firstCrossing b L u ∈ RealTree.segment b L :=
      (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
        (by rw [← hacc.hd]; exact hu.2)).1
    have hle : T.crossingLower L (T.firstCrossing b L u) ≤ u ∧
        u ≤ T.crossingUpper b L (T.firstCrossing b L u) :=
      (firstCrossing_eq_iff hT hacc.hbL.1 hxmem hu.1.le (by rw [← hacc.hd]; exact hu.2)).mp rfl
    exact ⟨by linarith [hle.1, hlt], by linarith [hle.2]⟩

/-- Matched spines have the same lower crossing endpoint. -/
theorem crossingLower_eq_of_matched {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    T.crossingLower L (T.firstCrossing b L u) =
      U.crossingLower L' (U.firstCrossing b' L' u) := by
  have h := matched_p_eq hM hu
  have hTp := accessibleSpine_p_cross hT hacc hu
  have hUp := accessibleSpine_p_cross hU hacc' hu
  rw [hTp, hUp] at h
  exact h

/-- Matched spines have the same upper crossing endpoint. -/
theorem crossingUpper_eq_of_matched {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    T.crossingUpper b L (T.firstCrossing b L u) =
      U.crossingUpper b' L' (U.firstCrossing b' L' u) := by
  have h := matched_q_eq hM hu
  have hTq := accessibleSpine_q_cross hT hacc hu
  have hUq := accessibleSpine_q_cross hU hacc' hu
  rw [hTq, hUq] at h
  exact h

/-- Matched spines have equal base-to-crossing distances. -/
theorem dist_base_firstCrossing {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    dist b (T.firstCrossing b L u) = dist b' (U.firstCrossing b' L' u) := by
  have h := dist_base_cross hM hu
  rw [accessibleSpine_cross_eq_firstCrossing hT hacc hu,
    accessibleSpine_cross_eq_firstCrossing hU hacc' hu] at h
  exact h


/-- Matched spines preserve equality of crossing parameters. -/
theorem crossParam_eq_iff_of_matched {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hv : v ∈ Ioc (0 : ℝ) d) :
    (MetricRecovery.accessibleSpine hT hacc).crossParam u =
        (MetricRecovery.accessibleSpine hT hacc).crossParam v ↔
      (MetricRecovery.accessibleSpine hU hacc').crossParam u =
        (MetricRecovery.accessibleSpine hU hacc').crossParam v := by
  let W := MetricRecovery.accessibleSpine hT hacc
  let W' := MetricRecovery.accessibleSpine hU hacc'
  have huW : u ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hu
  have hvW : v ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hv
  constructor
  · intro heq
    rw [← W.matchParam_crossParam hM huW, ← W.matchParam_crossParam hM hvW, heq]
  · intro heq
    have hsu : W.crossParam u ∈ Ico (0 : ℝ) 1 := W.crossParam_mem huW
    have hsv : W.crossParam v ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hvW
    apply W.τ_strictMono.injOn hsu hsv
    have hcu := W.matchParam_clock hM hsu
    have hcv := W.matchParam_clock hM hsv
    rw [W.matchParam_crossParam hM huW] at hcu
    rw [W.matchParam_crossParam hM hvW] at hcv
    rw [← hcu, ← hcv, heq]

/-- Matched spines preserve equality of crossing points. -/
theorem firstCrossing_eq_iff_of_matched {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hv : v ∈ Ioc (0 : ℝ) d) :
    T.firstCrossing b L u = T.firstCrossing b L v ↔
      U.firstCrossing b' L' u = U.firstCrossing b' L' v := by
  let W := MetricRecovery.accessibleSpine hT hacc
  let W' := MetricRecovery.accessibleSpine hU hacc'
  have huW : u ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hu
  have hvW : v ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hv
  have huW' : u ∈ Ioc (0 : ℝ) W'.d := by simpa [W'] using hu
  have hvW' : v ∈ Ioc (0 : ℝ) W'.d := by simpa [W'] using hv
  have hxu : W.cross u = T.firstCrossing b L u :=
    accessibleSpine_cross_eq_firstCrossing hT hacc hu
  have hxv : W.cross v = T.firstCrossing b L v :=
    accessibleSpine_cross_eq_firstCrossing hT hacc hv
  have hx'u : W'.cross u = U.firstCrossing b' L' u :=
    accessibleSpine_cross_eq_firstCrossing hU hacc' hu
  have hx'v : W'.cross v = U.firstCrossing b' L' v :=
    accessibleSpine_cross_eq_firstCrossing hU hacc' hv
  rw [← hxu, ← hxv, ← hx'u, ← hx'v]
  have hsu : W.crossParam u ∈ Icc (0 : ℝ) 1 :=
    ⟨(W.crossParam_mem huW).1, (W.crossParam_mem huW).2.le⟩
  have hsv : W.crossParam v ∈ Icc (0 : ℝ) 1 :=
    ⟨(W.crossParam_mem hvW).1, (W.crossParam_mem hvW).2.le⟩
  have hsu' : W'.crossParam u ∈ Icc (0 : ℝ) 1 :=
    ⟨(W'.crossParam_mem huW').1, (W'.crossParam_mem huW').2.le⟩
  have hsv' : W'.crossParam v ∈ Icc (0 : ℝ) 1 :=
    ⟨(W'.crossParam_mem hvW').1, (W'.crossParam_mem hvW').2.le⟩
  constructor
  · intro h
    have hcp : W.crossParam u = W.crossParam v := W.pt_inj hsu hsv h
    have hcp' : W'.crossParam u = W'.crossParam v :=
      (crossParam_eq_iff_of_matched hT hU hM hu hv).mp hcp
    simp [AccessibleSpine.cross, hcp']
  · intro h
    have hcp' : W'.crossParam u = W'.crossParam v := W'.pt_inj hsu' hsv' h
    have hcp : W.crossParam u = W.crossParam v :=
      (crossParam_eq_iff_of_matched hT hU hM hu hv).mpr hcp'
    simp [AccessibleSpine.cross, hcp]

/-- Matched spines preserve strict order of crossing parameters. -/
theorem crossParam_lt_iff_of_matched {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hv : v ∈ Ioc (0 : ℝ) d) :
    (MetricRecovery.accessibleSpine hT hacc).crossParam u <
        (MetricRecovery.accessibleSpine hT hacc).crossParam v ↔
      (MetricRecovery.accessibleSpine hU hacc').crossParam u <
        (MetricRecovery.accessibleSpine hU hacc').crossParam v := by
  let W := MetricRecovery.accessibleSpine hT hacc
  let W' := MetricRecovery.accessibleSpine hU hacc'
  have huW : u ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hu
  have hvW : v ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hv
  have hsu := W.crossParam_mem huW
  have hsv := W.crossParam_mem hvW
  constructor
  · intro hlt
    rw [← W.matchParam_crossParam hM huW, ← W.matchParam_crossParam hM hvW]
    exact (W.matchParam_lt_iff hM hsu hsv).mpr hlt
  · intro hlt
    rw [← W.matchParam_crossParam hM huW, ← W.matchParam_crossParam hM hvW] at hlt
    exact (W.matchParam_lt_iff hM hsu hsv).mp hlt

/-- A strict crossing-parameter inequality gives a strict ancestor relation between the crossing
points on the real spine. -/
theorem isStrictAncestor_firstCrossing_of_lt (hT : T.IsGood)
    (hacc : Accessible T k b L a d) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d)
    (hv : v ∈ Ioc (0 : ℝ) d)
    (hlt : (MetricRecovery.accessibleSpine hT hacc).crossParam u <
      (MetricRecovery.accessibleSpine hT hacc).crossParam v) :
    IsStrictAncestor T.root (T.firstCrossing b L u) (T.firstCrossing b L v) := by
  let W := MetricRecovery.accessibleSpine hT hacc
  have huW : u ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hu
  have hvW : v ∈ Ioc (0 : ℝ) W.d := by simpa [W] using hv
  have hsu := W.crossParam_mem huW
  have hsv := W.crossParam_mem hvW
  have hanc : IsAncestor T.root (param hT.tree b L (W.crossParam u))
      (param hT.tree b L (W.crossParam v)) :=
    param_isAncestor hT hacc ⟨hsu.1, hsu.2.le⟩ ⟨hsv.1, hsv.2.le⟩ hlt.le
  have hxu : param hT.tree b L (W.crossParam u) = T.firstCrossing b L u := by
    change W.pt (W.crossParam u) = T.firstCrossing b L u
    exact accessibleSpine_cross_eq_firstCrossing hT hacc hu
  have hxv : param hT.tree b L (W.crossParam v) = T.firstCrossing b L v := by
    change W.pt (W.crossParam v) = T.firstCrossing b L v
    exact accessibleSpine_cross_eq_firstCrossing hT hacc hv
  have hne : T.firstCrossing b L u ≠ T.firstCrossing b L v := by
    intro heq
    have hEq_param : param hT.tree b L (W.crossParam u) =
        param hT.tree b L (W.crossParam v) := by
      rw [hxu, hxv, heq]
    have hmemu : W.crossParam u ∈ Icc (0 : ℝ) 1 := ⟨hsu.1, hsu.2.le⟩
    have hmemv : W.crossParam v ∈ Icc (0 : ℝ) 1 := ⟨hsv.1, hsv.2.le⟩
    have hEq : W.crossParam u = W.crossParam v :=
      param_injOn hT.tree hacc.hbL.2 hmemu hmemv hEq_param
    exact hlt.ne hEq
  exact ⟨by rwa [hxu, hxv] at hanc, hne⟩

/-- Single-trajectory distance to the base: strong induction on the number of steps. -/
theorem base_dist_eq_aux {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U) :
    ∀ M : ℕ, ∀ (k : ℕ) (a d : ℝ) (b L : X) (b' L' : Y)
      (hacc : Accessible T k b L a d) (hacc' : Accessible U k b' L' a d),
      MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
        (MetricRecovery.accessibleSpine hU hacc') →
      ∀ (u : ℝ), u ∈ Ioc (0 : ℝ) d → ∀ m : ℕ, m ≤ M →
        dist b (B T k a m u) = dist b' (B U k a m u) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro k a d b L b' L' hacc hacc' hM u hu m hm
    cases m with
    | zero =>
        have hb : B T k a 0 u = b := by
          simpa [B] using (hacc.hstate u hu.1 hu.2).1
        have hb' : B U k a 0 u = b' := by
          simpa [B] using (hacc'.hstate u hu.1 hu.2).1
        rw [hb, hb', dist_self, dist_self]
    | succ m =>
        let x := T.firstCrossing b L u
        let x' := U.firstCrossing b' L' u
        let p := T.crossingLower L x
        let q := T.crossingUpper b L x
        have hp : p = U.crossingLower L' x' :=
          crossingLower_eq_of_matched hT hU hM hu
        have hxmem : x ∈ RealTree.segment b L :=
          (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
            (by rw [← hacc.hd]; exact hu.2)).1
        have hxmem' : x' ∈ RealTree.segment b' L' :=
          (firstCrossing_mem_segment_and_ne_target hU hacc'.hbL hacc'.hL hu.1
            (by rw [← hacc'.hd]; exact hu.2)).1
        have hbase : dist b x = dist b' x' := dist_base_firstCrossing hT hU hM hu
        by_cases hpu : p = u
        · have hTu : u = T.crossingLower L (T.firstCrossing b L u) := hpu.symm
          have hUu : u = U.crossingLower L' (U.firstCrossing b' L' u) := by
            rw [← hp]; exact hpu.symm
          have hBT : B T k a (m + 1) u = x :=
            B_eq_firstCrossing_of_eq_lower hT hacc hu hTu (by omega)
          have hBU : B U k a (m + 1) u = x' :=
            B_eq_firstCrossing_of_eq_lower hU hacc' hu hUu (by omega)
          rw [hBT, hBU, hbase]
        · have hp_le : p ≤ u := by
            have hle := (firstCrossing_eq_iff hT hacc.hbL.1 hxmem hu.1.le
              (by rw [← hacc.hd]; exact hu.2)).mp rfl
            exact hle.1
          have hlt : p < u := lt_of_le_of_ne hp_le hpu
          let ms := matchedStep hT hU hF hM hu hlt
          have hBT_child : B T k a (m + 1) u = B T (k + 1) (a + p) m (u - p) :=
            B_child T k a p u (m + 1) (by omega)
          have hBU_child : B U k a (m + 1) u = B U (k + 1) (a + p) m (u - p) :=
            B_child U k a p u (m + 1) (by omega)
          have hzT : B T k a (m + 1) u ∈ oppSide T.root x L := by
            simpa [x] using B_mem_oppSide_firstCrossing hT hacc hu (n := m + 1) (by omega)
          have hzU : B U k a (m + 1) u ∈ oppSide U.root x' L' := by
            simpa [x'] using B_mem_oppSide_firstCrossing hU hacc' hu (n := m + 1) (by omega)
          have hdecompT : dist b (B T k a (m + 1) u) =
              dist b x + dist x (B T k a (m + 1) u) :=
            dist_base_eq_add_of_mem_oppSide hacc hxmem hzT
          have hdecompU : dist b' (B U k a (m + 1) u) =
              dist b' x' + dist x' (B U k a (m + 1) u) :=
            dist_base_eq_add_of_mem_oppSide hacc' hxmem' hzU
          have hchilddist : dist x (B T k a (m + 1) u) =
              dist x' (B U k a (m + 1) u) := by
            rw [hBT_child, hBU_child]
            exact ih m (by omega) (k + 1) (a + p) (q - p) x
              (T.Λ (oppSide T.root x L)) x' (U.Λ (oppSide U.root x' L'))
              ms.hacc_child ms.hacc'_child ms.hM_child (u - p) ms.hu_child m (by omega)
          rw [hdecompT, hdecompU, hbase, hchilddist]


/-- Single-trajectory distance to the base for arbitrary step count. -/
theorem base_dist_eq {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (m : ℕ) :
    dist b (B T k a m u) = dist b' (B U k a m u) :=
  base_dist_eq_aux hT hU hF m k a d b L b' L' hacc hacc' hM u hu m le_rfl

/-- Single-trajectory distance to its first crossing. -/
theorem dist_to_crossing_eq {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) {n : ℕ} (hn : 1 ≤ n) :
    dist (B T k a n u) (T.firstCrossing b L u) =
      dist (B U k a n u) (U.firstCrossing b' L' u) := by
  let x := T.firstCrossing b L u
  let x' := U.firstCrossing b' L' u
  let p := T.crossingLower L x
  let q := T.crossingUpper b L x
  have hp : p = U.crossingLower L' x' :=
    crossingLower_eq_of_matched hT hU hM hu
  have hxmem : x ∈ RealTree.segment b L :=
    (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
      (by rw [← hacc.hd]; exact hu.2)).1
  have hle : p ≤ u ∧ u ≤ q :=
    (firstCrossing_eq_iff hT hacc.hbL.1 hxmem hu.1.le
      (by rw [← hacc.hd]; exact hu.2)).mp rfl
  by_cases hpu : p = u
  · have hTu : u = T.crossingLower L (T.firstCrossing b L u) := hpu.symm
    have hUu : u = U.crossingLower L' (U.firstCrossing b' L' u) := by
      rw [← hp]; exact hpu.symm
    have hBT : B T k a n u = x :=
      B_eq_firstCrossing_of_eq_lower hT hacc hu hTu hn
    have hBU : B U k a n u = x' :=
      B_eq_firstCrossing_of_eq_lower hU hacc' hu hUu hn
    rw [hBT, hBU, dist_self, dist_self]
  · have hlt : p < u := lt_of_le_of_ne hle.1 hpu
    let ms := matchedStep hT hU hF hM hu hlt
    have hBT_child : B T k a n u = B T (k + 1) (a + p) (n - 1) (u - p) :=
      B_child T k a p u n hn
    have hBU_child : B U k a n u = B U (k + 1) (a + p) (n - 1) (u - p) :=
      B_child U k a p u n hn
    have hbase := base_dist_eq hT hU hF ms.hM_child ms.hu_child (n - 1)
    rw [hBT_child, hBU_child]
    rw [dist_comm (B T (k + 1) (a + p) (n - 1) (u - p)) x,
      dist_comm (B U (k + 1) (a + p) (n - 1) (u - p)) x']
    exact hbase



omit [BorelSpace X] in
/-- The position at step `k` on an accessible spine is its base. -/
theorem B_zero (hacc : Accessible T k b L a d) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) :
    B T k a 0 u = b := by
  simpa [B] using (hacc.hstate u hu.1 hu.2).1

/-- The main finite-trajectory distance identity (3), by strong induction on `n + m`. -/
theorem dist_eq_aux {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U) :
    ∀ N : ℕ, ∀ (k : ℕ) (a d : ℝ) (b L : X) (b' L' : Y)
      (hacc : Accessible T k b L a d) (hacc' : Accessible U k b' L' a d),
      MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
        (MetricRecovery.accessibleSpine hU hacc') →
      ∀ (u v : ℝ), u ∈ Ioc (0 : ℝ) d → v ∈ Ioc (0 : ℝ) d →
        ∀ n m : ℕ, n + m ≤ N →
          dist (B T k a n u) (B T k a m v) =
            dist (B U k a n u) (B U k a m v) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro k a d b L b' L' hacc hacc' hM u v hu hv n m hnm
    cases n with
    | zero =>
        rw [B_zero hacc hu, B_zero hacc' hu]
        exact base_dist_eq hT hU hF hM hv m
    | succ n =>
        cases m with
        | zero =>
            rw [B_zero hacc hv, B_zero hacc' hv]
            rw [dist_comm (B T k a (n + 1) u) b, dist_comm (B U k a (n + 1) u) b']
            exact base_dist_eq hT hU hF hM hu (n + 1)
        | succ m =>
            let x := T.firstCrossing b L u
            let y := T.firstCrossing b L v
            let x' := U.firstCrossing b' L' u
            let y' := U.firstCrossing b' L' v
            have hxmem : x ∈ RealTree.segment b L :=
              (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hu.1
                (by rw [← hacc.hd]; exact hu.2)).1
            have hymem : y ∈ RealTree.segment b L :=
              (firstCrossing_mem_segment_and_ne_target hT hacc.hbL hacc.hL hv.1
                (by rw [← hacc.hd]; exact hv.2)).1
            have hxmem' : x' ∈ RealTree.segment b' L' :=
              (firstCrossing_mem_segment_and_ne_target hU hacc'.hbL hacc'.hL hu.1
                (by rw [← hacc'.hd]; exact hu.2)).1
            have hymem' : y' ∈ RealTree.segment b' L' :=
              (firstCrossing_mem_segment_and_ne_target hU hacc'.hbL hacc'.hL hv.1
                (by rw [← hacc'.hd]; exact hv.2)).1
            have hxL : IsAncestor T.root x L :=
              mem_segment_of_mem_segment_right hacc.hbL.1 hxmem
            have hyL : IsAncestor T.root y L :=
              mem_segment_of_mem_segment_right hacc.hbL.1 hymem
            have hx'L : IsAncestor U.root x' L' :=
              mem_segment_of_mem_segment_right hacc'.hbL.1 hxmem'
            have hy'L : IsAncestor U.root y' L' :=
              mem_segment_of_mem_segment_right hacc'.hbL.1 hymem'
            have hzT : B T k a (n + 1) u ∈ oppSide T.root x L := by
              simpa [x] using B_mem_oppSide_firstCrossing hT hacc hu (n := n + 1) (by omega)
            have hwT : B T k a (m + 1) v ∈ oppSide T.root y L := by
              simpa [y] using B_mem_oppSide_firstCrossing hT hacc hv (n := m + 1) (by omega)
            have hzU : B U k a (n + 1) u ∈ oppSide U.root x' L' := by
              simpa [x'] using B_mem_oppSide_firstCrossing hU hacc' hu (n := n + 1) (by omega)
            have hwU : B U k a (m + 1) v ∈ oppSide U.root y' L' := by
              simpa [y'] using B_mem_oppSide_firstCrossing hU hacc' hv (n := m + 1) (by omega)
            by_cases hxy : x = y
            · -- equal crossings
              have hxy' : x' = y' := by
                exact (firstCrossing_eq_iff_of_matched hT hU hM hu hv).mp hxy
              let p := T.crossingLower L x
              let q := T.crossingUpper b L x
              have hp_u : p = U.crossingLower L' x' :=
                crossingLower_eq_of_matched hT hU hM hu
              have hp_v : p = U.crossingLower L' y' := by
                have h := crossingLower_eq_of_matched hT hU hM hv
                simpa [p, hxy] using h
              have hp_T_v : p = T.crossingLower L (T.firstCrossing b L v) := by
                change p = T.crossingLower L y
                rw [← hxy]
              have hp_U_v : p = U.crossingLower L' (U.firstCrossing b' L' v) := hp_v
              have hle_u : p ≤ u ∧ u ≤ q :=
                (firstCrossing_eq_iff hT hacc.hbL.1 hxmem hu.1.le
                  (by rw [← hacc.hd]; exact hu.2)).mp rfl
              have hle_v : p ≤ v ∧ v ≤ q :=
                (firstCrossing_eq_iff hT hacc.hbL.1 hxmem hv.1.le
                  (by rw [← hacc.hd]; exact hv.2)).mp hxy.symm
              by_cases hup : u = p
              · by_cases hvp : v = p
                · -- both stopped at the crossing
                  have hBT_u : B T k a (n + 1) u = x :=
                    B_eq_firstCrossing_of_eq_lower hT hacc hu hup (by omega)
                  have hBT_v : B T k a (m + 1) v = y :=
                    B_eq_firstCrossing_of_eq_lower hT hacc hv (hvp.trans hp_T_v) (by omega)
                  have hBU_u : B U k a (n + 1) u = x' :=
                    B_eq_firstCrossing_of_eq_lower hU hacc' hu (hup.trans hp_u) (by omega)
                  have hBU_v : B U k a (m + 1) v = y' :=
                    B_eq_firstCrossing_of_eq_lower hU hacc' hv (hvp.trans hp_v) (by omega)
                  rw [hBT_u, hBT_v, hBU_u, hBU_v, hxy, hxy', dist_self, dist_self]
                · -- `u` stopped, `v` continues
                  have hpv_gt : p < v := lt_of_le_of_ne hle_v.1 (Ne.symm hvp)
                  have hlt_v : T.crossingLower L (T.firstCrossing b L v) < v := by
                    change T.crossingLower L y < v
                    rw [← hxy]
                    exact hpv_gt
                  let msv := matchedStep hT hU hF hM hv hlt_v
                  have hBT_u : B T k a (n + 1) u = x :=
                    B_eq_firstCrossing_of_eq_lower hT hacc hu hup (by omega)
                  have hBU_u : B U k a (n + 1) u = x' :=
                    B_eq_firstCrossing_of_eq_lower hU hacc' hu (hup.trans hp_u) (by omega)
                  have hBT_v : B T k a (m + 1) v = B T (k + 1) (a + p) m (v - p) := by
                    have hv' : v - p = v - T.crossingLower L (T.firstCrossing b L v) := by
                      change v - p = v - T.crossingLower L y
                      rw [← hxy]
                    have h := B_child T k a p v (m + 1) (by omega)
                    -- rewrite the child offset using hlt_v's p
                    simpa [hv'] using h
                  have hBU_v : B U k a (m + 1) v = B U (k + 1) (a + p) m (v - p) := by
                    have hv' : v - p = v - U.crossingLower L' (U.firstCrossing b' L' v) := by
                      rw [← hp_v]
                    have h := B_child U k a p v (m + 1) (by omega)
                    simpa [hv'] using h
                  rw [hBT_u, hBU_u, hBT_v, hBU_v]
                  have hbase := base_dist_eq hT hU hF msv.hM_child msv.hu_child m
                  simpa [msv, matchedStep, x, y, x', y', p, hxy, hxy'] using hbase
              · by_cases hvp : v = p
                · -- `u` continues, `v` stopped
                  have hpu_gt : p < u := lt_of_le_of_ne hle_u.1 (Ne.symm hup)
                  have hlt_u : T.crossingLower L (T.firstCrossing b L u) < u := by
                    change T.crossingLower L x < u
                    exact hpu_gt
                  let msu := matchedStep hT hU hF hM hu hlt_u
                  have hBT_v : B T k a (m + 1) v = y :=
                    B_eq_firstCrossing_of_eq_lower hT hacc hv (hvp.trans hp_T_v) (by omega)
                  have hBU_v : B U k a (m + 1) v = y' :=
                    B_eq_firstCrossing_of_eq_lower hU hacc' hv (hvp.trans hp_U_v) (by omega)
                  have hBT_u : B T k a (n + 1) u = B T (k + 1) (a + p) n (u - p) :=
                    B_child T k a p u (n + 1) (by omega)
                  have hBU_u : B U k a (n + 1) u = B U (k + 1) (a + p) n (u - p) :=
                    B_child U k a p u (n + 1) (by omega)
                  rw [hBT_v, hBU_v, hBT_u, hBU_u]
                  have hbase := base_dist_eq hT hU hF msu.hM_child msu.hu_child n
                  rw [dist_comm (B T (k + 1) (a + p) n (u - p)) y,
                    dist_comm (B U (k + 1) (a + p) n (u - p)) y']
                  simpa [msu, matchedStep, x, y, x', y', p, hxy, hxy'] using hbase
                · -- both continue into the common child spine
                  have hpu_gt : p < u := lt_of_le_of_ne hle_u.1 (Ne.symm hup)
                  have hpv_gt : p < v := lt_of_le_of_ne hle_v.1 (Ne.symm hvp)
                  have hlt_u : T.crossingLower L (T.firstCrossing b L u) < u := by
                    change T.crossingLower L x < u
                    exact hpu_gt
                  let msu := matchedStep hT hU hF hM hu hlt_u
                  have hu_param : u - p ∈ Ioc (0 : ℝ) (q - p) :=
                    ⟨by linarith, by linarith [hle_u.2]⟩
                  have hv_param : v - p ∈ Ioc (0 : ℝ) (q - p) :=
                    ⟨by linarith, by linarith [hle_v.2]⟩
                  have hchild := ih (n + m) (by omega) (k + 1) (a + p) (q - p)
                    x (T.Λ (oppSide T.root x L)) x' (U.Λ (oppSide U.root x' L'))
                    msu.hacc_child msu.hacc'_child msu.hM_child (u - p) (v - p)
                    hu_param hv_param n m (by omega)
                  rw [B_child T k a p u (n + 1) (by omega),
                    B_child T k a p v (m + 1) (by omega),
                    B_child U k a p u (n + 1) (by omega),
                    B_child U k a p v (m + 1) (by omega)]
                  exact hchild
            · -- distinct crossings
              have hxy' : x' ≠ y' := by
                intro heq'
                exact hxy ((firstCrossing_eq_iff_of_matched hT hU hM hu hv).mpr heq')
              have hordT : IsAncestor T.root x y ∨ IsAncestor T.root y x :=
                isAncestor_total_of_ancestor hT.tree hxL hyL
              have hordU : IsAncestor U.root x' y' ∨ IsAncestor U.root y' x' :=
                isAncestor_total_of_ancestor hU.tree hx'L hy'L
              have hsepT := dist_eq_of_mem_oppSide_of_ne hT.tree hxL hyL hordT hxy hzT hwT
              have hsepU := dist_eq_of_mem_oppSide_of_ne hU.tree hx'L hy'L hordU hxy' hzU hwU
              have hxy_dist : dist x y = dist x' y' := by
                have h := cross_dist_eq hM hu hv
                rwa [accessibleSpine_cross_eq_firstCrossing hT hacc hu,
                  accessibleSpine_cross_eq_firstCrossing hT hacc hv,
                  accessibleSpine_cross_eq_firstCrossing hU hacc' hu,
                  accessibleSpine_cross_eq_firstCrossing hU hacc' hv] at h
              have hzx : dist (B T k a (n + 1) u) x =
                  dist (B U k a (n + 1) u) x' :=
                dist_to_crossing_eq hT hU hF hM hu (by omega)
              have hyw : dist y (B T k a (m + 1) v) =
                  dist y' (B U k a (m + 1) v) := by
                simpa [dist_comm] using dist_to_crossing_eq hT hU hF hM hv (n := m + 1) (by omega)
              rw [hsepT, hsepU, hzx, hxy_dist, hyw]


/-- Packaged matched-spine statement of (3). -/
theorem dist_eq_of_matched {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.IsGood) (hU : U.IsGood)
    (hF : SlopeRecovery.pacF T = SlopeRecovery.pacF U)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    {hacc : Accessible T k b L a d} {hacc' : Accessible U k b' L' a d}
    (hM : MatchedSpines (MetricRecovery.accessibleSpine hT hacc)
      (MetricRecovery.accessibleSpine hU hacc'))
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hv : v ∈ Ioc (0 : ℝ) d) (n m : ℕ) :
    dist (B T k a n u) (B T k a m v) = dist (B U k a n u) (B U k a m v) :=
  dist_eq_aux hT hU hF (n + m) k a d b L b' L' hacc hacc' hM u v hu hv n m le_rfl

/-- Matched-spine statement of (3) on two good routed trees with equal Pac-Man paths. -/
theorem dist_eq_of_accessible {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath)
    {k : ℕ} {a d : ℝ} {b L : X} {b' L' : Y}
    (hacc : Accessible T k b L a d) (hacc' : Accessible U k b' L' a d)
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) d) (hv : v ∈ Ioc (0 : ℝ) d) (n m : ℕ) :
    dist (B T k a n u) (B T k a m v) = dist (B U k a n u) (B U k a m v) :=
  dist_eq_of_matched hT.isGood hU.isGood (pacF_eq_of_pacPath_eq hT hU heq)
    (matchedSpines_accessible hT.isGood hU.isGood (pacF_eq_of_pacPath_eq hT hU heq)
      (hacc := hacc) (hacc' := hacc'))
    hu hv n m

/-- The root spines of two good routed trees with equal Pac-Man paths are matched. -/
theorem matchedSpines_root {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) :
    MatchedSpines (MetricRecovery.accessibleSpine_root hT.isGood)
      (MetricRecovery.accessibleSpine_root hU.isGood) :=
  matchedSpines_accessible hT.isGood hU.isGood (pacF_eq_of_pacPath_eq hT hU heq)
    (hacc := PacManCrossing.accessible_root hT.isGood)
    (hacc' := PacManCrossing.accessible_root hU.isGood)

/-- Two matched root spines force equality of the clamped Pac-Man paths. -/
theorem pacF_eq_of_matched_root {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (hM : MatchedSpines (MetricRecovery.accessibleSpine_root hT.isGood)
      (MetricRecovery.accessibleSpine_root hU.isGood)) :
    SlopeRecovery.pacF T = SlopeRecovery.pacF U := by
  funext t
  set s : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t
  have hTs : SlopeRecovery.pacF T t = T.pacValue s := by
    simp [SlopeRecovery.pacF, s]
  have hUs : SlopeRecovery.pacF U t = U.pacValue s := by
    simp [SlopeRecovery.pacF, s]
  rw [hTs, hUs]
  by_cases hs0 : (s : ℝ) = 0
  · have hs_eq : s = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext hs0
    have hbase : T.pacValue ⟨0, ⟨le_rfl, zero_le_one⟩⟩ =
        U.pacValue ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      simpa [accessibleSpine_root_F, accessibleSpine_root_a, SlopeRecovery.pacF,
        Set.projIcc_of_mem zero_le_one
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)] using hM.base_eq
    simpa [hs_eq] using hbase
  · have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
    have hs_mem : (s : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨hs_pos, s.2.2⟩
    have h := hM.path_eq hs_mem
    simpa [accessibleSpine_root_F, accessibleSpine_root_a, SlopeRecovery.pacF,
      Set.projIcc_of_mem zero_le_one s.2] using h

/-- The root distance identity (3) in terms of the canonical root accessible spines. -/
theorem dist_eq_of_matched_root {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {U : RoutedTree Y} (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (hM : MatchedSpines (MetricRecovery.accessibleSpine_root hT.isGood)
      (MetricRecovery.accessibleSpine_root hU.isGood))
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) (n m : ℕ) :
    dist (B T 0 0 n u) (B T 0 0 m v) = dist (B U 0 0 n u) (B U 0 0 m v) :=
  dist_eq_of_matched hT.isGood hU.isGood (pacF_eq_of_matched_root hT hU hM)
    (hacc := PacManCrossing.accessible_root hT.isGood)
    (hacc' := PacManCrossing.accessible_root hU.isGood) hM hu hv n m

/-- The root distance identity (3) for the raw Pac-Man states. -/
theorem dist_eq_root_pacState {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath)
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) (n m : ℕ) :
    dist ((T.pacState u n).B) ((T.pacState v m).B) =
      dist ((U.pacState u n).B) (U.pacState v m).B := by
  have h := dist_eq_of_accessible hT hU heq (k := 0) (a := 0) (d := 1)
    (b := T.root) (L := T.initialTarget) (b' := U.root) (L' := U.initialTarget)
    (PacManCrossing.accessible_root hT.isGood) (PacManCrossing.accessible_root hU.isGood)
    (by simpa using hu) (by simpa using hv) n m
  simpa [B] using h

/-- The pointwise version of (3) for the paper's points `T.pacPoint`. -/
theorem dist_pacPoint_root {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : RoutedTree Y} (hT : T.RecoveryGood) (hU : U.RecoveryGood)
    (heq : T.pacPath = U.pacPath) {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    dist (T.pacPoint u) (T.pacPoint v) = dist (U.pacPoint u) (U.pacPoint v) := by
  have huI : (u : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨hu, u.2.2⟩
  have hvI : (v : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨hv, v.2.2⟩
  have hTendTu : Tendsto (fun n => (T.pacState (u : ℝ) n).B) atTop (𝓝 (T.pacPoint u)) :=
    pacState_tendsto_B hT.isGood u.2.1 u.2.2
  have hTendTv : Tendsto (fun n => (T.pacState (v : ℝ) n).B) atTop (𝓝 (T.pacPoint v)) :=
    pacState_tendsto_B hT.isGood v.2.1 v.2.2
  have hTendUu : Tendsto (fun n => (U.pacState (u : ℝ) n).B) atTop (𝓝 (U.pacPoint u)) :=
    pacState_tendsto_B hU.isGood u.2.1 u.2.2
  have hTendUv : Tendsto (fun n => (U.pacState (v : ℝ) n).B) atTop (𝓝 (U.pacPoint v)) :=
    pacState_tendsto_B hU.isGood v.2.1 v.2.2
  have hlimT : Tendsto (fun n => dist ((T.pacState (u : ℝ) n).B) ((T.pacState (v : ℝ) n).B))
      atTop (𝓝 (dist (T.pacPoint u) (T.pacPoint v))) := hTendTu.dist hTendTv
  have hlimU : Tendsto (fun n => dist ((U.pacState (u : ℝ) n).B) ((U.pacState (v : ℝ) n).B))
      atTop (𝓝 (dist (U.pacPoint u) (U.pacPoint v))) := hTendUu.dist hTendUv
  have hEq : (fun n => dist ((T.pacState (u : ℝ) n).B) ((T.pacState (v : ℝ) n).B)) =
      fun n => dist ((U.pacState (u : ℝ) n).B) ((U.pacState (v : ℝ) n).B) := by
    funext n
    exact dist_eq_root_pacState hT hU heq huI hvI n n
  rw [hEq] at hlimT
  exact tendsto_nhds_unique hlimT hlimU

end AdditiveCoalescentCoupling.TrajectoryMatching
