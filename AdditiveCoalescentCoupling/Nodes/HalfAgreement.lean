module

public import AdditiveCoalescentCoupling.Nodes.CutHalfRouting
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.PacManSkeleton
public import AdditiveCoalescentCoupling.Nodes.PacTarget

/-!
# Half-record and forward traversal agreement (Node B9)

Given a good routed tree `T`, the half-routed tree `half T` keeps the root, the mass and the
initial target of `T` and remembers only the outgoing target `T.outgoingTarget b` at branchpoints.
This file proves:

* the base point of an opposite side is its base;
* half-record agreement (B9a): at the first visit to a branchpoint `b`, the backward record of a
  point chooses `T.outgoingTarget b`, and the half-routed record sequence follows the full record
  sequence up to the first visit; the derived half-routed tree is consistent and belongs to the
  half-routed space;
* forward traversal agreement (B9b): at a Pac-Man crossing the full side image is the outgoing
  target, hence Pac-Man states and paths of `T` and `half T` agree;
* the almost-sure path identity for the routed cut-tree and its half-routed version.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace HalfAgreement

open RoutedTree PacManCrossing PacManRecord PacTarget

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ## The half-routed tree and the base point of an opposite side -/

/-- The half-routed tree associated with a routed tree `T`: same root, mass and initial target,
with half-routing `T.outgoingTarget` at every branchpoint. -/
noncomputable def half (T : RoutedTree X) : HalfRoutedTree X where
  root := T.root
  M := T.ν
  H₀ := T.initialTarget
  H := T.outgoingTarget

/-- The base point of an opposite side is its base (Section 2.2 and Section 4.1). -/
theorem basePoint_oppSide {Z : Type*} [MetricSpace Z] (ht : RealTree.IsRealTree Z)
    (ρ b L : Z) : basePoint ρ (oppSide ρ b L) = b :=
  AdditiveCoalescentCoupling.basePoint_oppSide ht ρ b L

omit [BorelSpace X] in
private theorem half_routing_eq {T : RoutedTree X} {b : X} (hb : IsBranchpoint b) :
    (half T).routing b = T.outgoingTarget b := by
  simp [HalfRoutedTree.routing, half, hb]

omit [BorelSpace X] in
private theorem half_toRoutedTree_apply_Λ {T : RoutedTree X} (ht : RealTree.IsRealTree X)
    {b L : X} (hb : IsBranchpoint b) :
    (half T).toRoutedTree.Λ (oppSide T.root b L) = T.outgoingTarget b := by
  change (half T).routing (basePoint T.root (oppSide T.root b L)) = T.outgoingTarget b
  rw [basePoint_oppSide ht T.root b L]
  exact half_routing_eq hb

omit [BorelSpace X] in
private theorem half_toRoutedTree_root (T : RoutedTree X) :
    (half T).toRoutedTree.root = T.root := rfl

omit [BorelSpace X] in
private theorem half_toRoutedTree_firstCrossing (T : RoutedTree X) (b L : X) (q : ℝ) :
    (half T).toRoutedTree.firstCrossing b L q = T.firstCrossing b L q := rfl

private theorem half_toRoutedTree_τ (T : RoutedTree X) (x : X) :
    (half T).toRoutedTree.τ x = T.τ x := rfl

omit [BorelSpace X] in
private theorem half_toRoutedTree_ν (T : RoutedTree X) :
    (half T).toRoutedTree.ν = T.ν := rfl

/-! ## Elementary Pac-Man helpers -/

omit [BorelSpace X] in
private theorem pacState_H_eq_zero_of_stopped {T : RoutedTree X} {h : ℝ} :
    ∀ n : ℕ, (T.pacState h n).stopped = true → (T.pacState h n).H = 0
  | 0, hs => by simp [RoutedTree.pacState_zero] at hs
  | n + 1, hs => by
      rw [RoutedTree.pacState_succ] at hs ⊢
      by_cases hsn : (T.pacState h n).stopped = true
      · rw [RoutedTree.pacStep_stopped _ _ hsn]
        simp [pacState_H_eq_zero_of_stopped n hsn]
      · have hsn' : (T.pacState h n).stopped = false := Bool.eq_false_of_not_eq_true hsn
        rw [RoutedTree.pacStep_of_not_stopped _ _ hsn'] at hs ⊢
        dsimp only at hs ⊢
        split_ifs with hH
        · rfl
        · simp [hH] at hs

omit [BorelSpace X] in
private theorem pacState_stopped_false_of_le {T : RoutedTree X} {h : ℝ} {j m : ℕ}
    (hm : (T.pacState h m).stopped = false) (hjm : j ≤ m) :
    (T.pacState h j).stopped = false := by
  by_contra hj
  have hj' : (T.pacState h j).stopped = true := Bool.eq_true_of_not_eq_false hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
  subst hk
  cases k with
  | zero =>
      simp only [Nat.add_zero] at hm
      rw [hj'] at hm
      exact Bool.noConfusion hm
  | succ k =>
      have hstep := T.pacState_stopped_add_one h j hj' k
      have hstop : (T.pacState h (j + (k + 1))).stopped = true := by
        have h' : j + (k + 1) = j + k + 1 := by omega
        rw [h', hstep]
        simp [hj']
      rw [hm] at hstop
      exact Bool.noConfusion hstop


/-! ## B9a: half-record agreement -/

omit [BorelSpace X] in
private theorem recordState_stopped_false_of_le {T : RoutedTree X} {x : X} {j m : ℕ}
    (hm : (T.recordState x m).stopped = false) (hjm : j ≤ m) :
    (T.recordState x j).stopped = false := by
  by_contra hj
  have hj' : (T.recordState x j).stopped = true := Bool.eq_true_of_not_eq_false hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
  subst hk
  cases k with
  | zero =>
      simp only [Nat.add_zero] at hm
      rw [hj'] at hm
      exact Bool.noConfusion hm
  | succ k =>
      have hstep := T.recordState_stopped_add_one x j hj' k
      have hstop : (T.recordState x (j + (k + 1))).stopped = true := by
        have h' : j + (k + 1) = j + k + 1 := by omega
        rw [h', hstep]
        simp [hj']
      rw [hm] at hstop
      exact Bool.noConfusion hstop

private theorem not_isLeaf_of_isBranchpoint {T : RoutedTree X} (hT : T.IsGood) {b : X}
    (hb : IsBranchpoint b) : ¬ RealTree.IsLeaf b := by
  intro hleaf
  have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
  have hdeg1 : RealTree.degree b = 1 :=
    (@isLeaf_iff_degree_eq_one X _ hT.tree hnt b).mp hleaf
  have hdeg3 : RealTree.degree b = 3 :=
    (isBranchpoint_iff_degree_eq_three hT.binary b).mp hb
  rw [hdeg1] at hdeg3
  norm_num at hdeg3

omit [BorelSpace X] in
/-- If `a ≺ b`, `b ⪯ x`, and `b ∈ ⟦a, L⟧`, then `b` is an ancestor (for the global root) of
`meet a x L`. -/
private theorem isAncestor_meet_of_mem_segment {T : RoutedTree X} (ht : RealTree.IsRealTree X)
    {a b x L : X} (hab : IsAncestor T.root a b) (hne : a ≠ b) (hbx : IsAncestor T.root b x)
    (hbL : b ∈ RealTree.segment a L) : IsAncestor T.root b (meet a x L) := by
  have hb_root_L : b ∈ RealTree.segment T.root L := by
    change a ∈ RealTree.segment T.root b at hab
    rw [RealTree.mem_segment_iff] at hab hbL ⊢
    have h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
    have h := h4 T.root b a L
    rw [← hab, ← hbL, dist_comm b a] at h
    have hpos : 0 < dist a b := dist_pos.mpr hne
    have htri : dist T.root L ≤ dist T.root b + dist b L := dist_triangle T.root b L
    have hle : dist T.root b + dist b L ≤ dist T.root L := by
      rcases le_max_iff.mp h with h1 | h2
      · nlinarith
      · linarith
    linarith
  have ha_b : IsAncestor T.root a b := hab
  have ha_L : IsAncestor T.root a L := segment_prefix ht hb_root_L ha_b
  have ha_x : IsAncestor T.root a x := isAncestor_trans ht ha_b hbx
  have hmeet_eq : meet a x L = meet T.root x L := meet_rebase ht ha_x ha_L
  have ha_meet : a ∈ RealTree.segment T.root (meet a x L) := by
    rw [hmeet_eq, ← meet_spec ht T.root x L]
    exact ⟨ha_x, ha_L⟩
  have hb_a_meet : b ∈ RealTree.segment a (meet a x L) := by
    have hb_x : b ∈ RealTree.segment a x := mem_segment_of_isAncestor_trans hab hbx
    have hb_inter : b ∈ RealTree.segment a x ∩ RealTree.segment a L := ⟨hb_x, hbL⟩
    rwa [meet_spec ht a x L] at hb_inter
  exact mem_segment_of_mem_segment_right ha_meet hb_a_meet

/-- At the first visit to a branchpoint `b`, the backward record of a point picks
`T.outgoingTarget b`. -/
theorem outgoingTarget_at_visit {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (_hx : ¬ RealTree.IsLeaf x) {n : ℕ}
    (hn : (T.recordState x n).stopped = false)
    (hb : IsBranchpoint (T.recordState x (n + 1)).B) :
    T.outgoingTarget (T.recordState x (n + 1)).B = (T.recordState x (n + 1)).L := by
  set b := (T.recordState x (n + 1)).B with hbdef
  have hb_branch : IsBranchpoint b := by simpa [hbdef] using hb
  by_cases hbx_eq : b = x
  · have hmeet : meet (T.recordState x n).B x (T.recordState x n).L = x := by
      calc meet (T.recordState x n).B x (T.recordState x n).L
          = (T.recordState x (n + 1)).B := (recordState_succ_B_of_not_stopped T x hn).symm
        _ = b := hbdef.symm
        _ = x := hbx_eq
    have hstop_succ : (T.recordState x (n + 1)).stopped = true :=
      (recordState_succ_stopped_iff T x hn).mpr hmeet
    have hmin : ∀ k < n + 1, (T.recordState x k).stopped = false :=
      fun k hk => recordState_stopped_false_of_le hn (by omega)
    have hstops : RecordStopsAt T x (n + 1) := ⟨hstop_succ, hmin⟩
    have hL := recordState_L_eq_outgoingTarget hstops
    rw [hbx_eq]
    exact hL.symm
  · have hact' : (T.recordState x (n + 1)).stopped = false := by
      by_contra hne
      have htrue : (T.recordState x (n + 1)).stopped = true :=
        Bool.eq_true_of_not_eq_false hne
      have hmeet := (recordState_succ_stopped_iff T x hn).mp htrue
      apply hbx_eq
      rw [hbdef, recordState_succ_B_of_not_stopped T x hn, hmeet]
    have hinv := recordState_inv_of_not_stopped hT x (n + 1) hact'
    have hbx : IsAncestor T.root b x := by simpa [hbdef] using hinv.hBx
    have hstep := hinv.hstep
    obtain ⟨N, hstops_b⟩ := exists_recordStopsAt_of_isBranchpoint hT hb_branch
    have hnN : n < N := by
      by_contra hnot
      have hNle_n : N ≤ n := by omega
      have hNlt_n1 : N < n + 1 := by omega
      have hNpos : 0 < N := by
        by_contra hN0
        have h1 := hstops_b.1
        have hN0' : N = 0 := by omega
        rw [hN0'] at h1
        simp at h1
      let a := (T.recordState x (N - 1)).B
      let Lold := (T.recordState x (N - 1)).L
      have hNm1_lt_N : N - 1 < N := by omega
      have hNm1_lt_n1 : N - 1 < n + 1 := by omega
      have hagree : T.recordState b (N - 1) = T.recordState x (N - 1) :=
        (recordState_eq_before_stop hT hb_branch hbx hstops_b.2 (N - 1) hNm1_lt_N).1
      have hB_bN : (T.recordState b N).B = b :=
        recordState_B_eq_of_stopped hstops_b.1 hstops_b.2
      have hact_bNm1 : (T.recordState b (N - 1)).stopped = false :=
        hstops_b.2 (N - 1) hNm1_lt_N
      have hmeet_b : meet (T.recordState b (N - 1)).B b (T.recordState b (N - 1)).L = b := by
        have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
        rw [← recordState_succ_B_of_not_stopped T b hact_bNm1, hpred, hB_bN]
      have hb_Lold : b ∈ RealTree.segment a Lold := by
        have h := meet_mem_right hT.tree (T.recordState b (N - 1)).B b
          (T.recordState b (N - 1)).L
        rw [hmeet_b] at h
        rw [hagree] at h
        simpa [a, Lold] using h
      have hb_eq_step : (T.recordStep x (T.recordState x n)).B = b := hbdef.symm
      have ha_b : IsAncestor T.root a b := by
        have h := (hstep (N - 1) hNm1_lt_n1).1
        simpa [a, hb_eq_step] using h
      have hBN_x : (T.recordState x N).B = meet a x Lold := by
        have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
        have hact_x : (T.recordState x (N - 1)).stopped = false :=
          recordState_stopped_false_of_le hn (by omega)
        rw [← hpred]
        exact recordState_succ_B_of_not_stopped T x hact_x
      have h_b_BNx : IsAncestor T.root b (T.recordState x N).B := by
        rw [hBN_x]
        exact isAncestor_meet_of_mem_segment hT.tree ha_b
          (hstep (N - 1) hNm1_lt_n1).2 hbx hb_Lold
      have hBN_b : IsStrictAncestor T.root (T.recordState x N).B b := by
        have h := hstep N (by omega : N < n + 1)
        simpa [hb_eq_step] using h
      have heq : b = (T.recordState x N).B :=
        isAncestor_antisymm hT.tree h_b_BNx hBN_b.1
      exact hBN_b.2 heq.symm
    have hagree_n : T.recordState b n = T.recordState x n :=
      (recordState_eq_before_stop hT hb_branch hbx hstops_b.2 n hnN).1
    have hact_bn : (T.recordState b n).stopped = false := hstops_b.2 n hnN
    have hmeet_x : meet (T.recordState x n).B x (T.recordState x n).L = b := by
      rw [hbdef]
      exact (recordState_succ_B_of_not_stopped T x hn).symm
    have hmeet_b : meet (T.recordState b n).B b (T.recordState b n).L = b := by
      rw [hagree_n]
      refine (meet_eq_left_iff hT.tree _ _ _).mpr ?_
      have h := meet_mem_right hT.tree (T.recordState x n).B x (T.recordState x n).L
      rwa [hmeet_x] at h
    have hstop_bn1 : (T.recordState b (n + 1)).stopped = true :=
      (recordState_succ_stopped_iff T b hact_bn).mpr hmeet_b
    have hNle : N ≤ n + 1 := by
      by_contra hnot
      have hlt : n + 1 < N := by omega
      have hfalse := hstops_b.2 (n + 1) hlt
      rw [hstop_bn1] at hfalse
      exact Bool.noConfusion hfalse
    have hN_eq : N = n + 1 := by omega
    have hout_b : T.outgoingTarget b = (T.recordState b N).L :=
      (recordState_L_eq_outgoingTarget hstops_b).symm
    rw [hN_eq] at hout_b
    have hL_eq : (T.recordState b (n + 1)).L = (T.recordState x (n + 1)).L := by
      have hLb := recordState_succ_L_eq_Λ_of_isBranchpoint T b hact_bn
        (by rw [hmeet_b]; exact hb_branch)
      have hLx := recordState_succ_L_eq_Λ_of_isBranchpoint T x hn
        (by rw [hmeet_x]; exact hb_branch)
      rw [hLb, hLx, hmeet_b, hmeet_x, hagree_n]
    rw [hout_b, hL_eq]

/-- The outgoing target of a branchpoint is a leaf in its descendant cone. -/
theorem outgoingTarget_leaf_mem {T : RoutedTree X} (hT : T.IsGood) {b : X}
    (hb : IsBranchpoint b) :
    RealTree.IsLeaf (T.outgoingTarget b) ∧ T.outgoingTarget b ∈ descendants T.root b := by
  obtain ⟨N, hstops⟩ := exists_recordStopsAt_of_isBranchpoint hT hb
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 := hstops.1
    rw [h0] at h1
    simp at h1
  have hkN : N - 1 < N := by omega
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hdec := recordState_decomp hT hstops.1 hstops.2 hb hkN
  have hB : (T.recordState b (N - 1 + 1)).B = b := by
    rw [hpred]
    exact recordState_B_eq_of_stopped hstops.1 hstops.2
  have hL : (T.recordState b (N - 1 + 1)).L = T.outgoingTarget b := by
    rw [hpred]
    exact recordState_L_eq_outgoingTarget hstops
  rw [← hL]
  have hL1 : (T.recordState b (N - 1 + 1)).L =
      T.Λ (oppSide T.root b (T.recordState b (N - 1)).L) := by
    simpa only [hB] using hdec.hLk1_eq
  rw [hL1]
  have hstrict : IsStrictAncestor T.root b (T.recordState b (N - 1)).L := by
    simpa only [hB] using hdec.hLk_strict
  have hside := hT.side_image b (T.recordState b (N - 1)).L hb hstrict
  exact ⟨hside.2.2.2,
    oppSide_subset_descendants T.root b (T.recordState b (N - 1)).L hside.2.2.1.1⟩

/-- Half-record agreement (B9a): through the first stopping time, the record sequence of the
half-routed tree equals the backward record sequence of the routed tree. -/
theorem half_recordPoint_eq {T : RoutedTree X} (hT : T.IsGood) {b : X}
    (hb : IsBranchpoint b) {n : ℕ}
    (hn : ∀ k < n, (T.recordState b k).stopped = false) :
    (half T).recordPoint b n = (T.recordState b n).B := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [HalfRoutedTree.recordPoint_succ]
      have hbn : (T.recordState b n).stopped = false := hn n (Nat.lt_succ_self n)
      have hih : (half T).recordPoint b n = (T.recordState b n).B :=
        ih (fun k hk => hn k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      rw [hih]
      have htarget : (half T).target (T.recordState b n).B = (T.recordState b n).L := by
        rcases n with _ | m
        · have h1 : (T.recordState b 0).B = (half T).root := rfl
          have h2 : (T.recordState b 0).L = (half T).H₀ := rfl
          rw [h1, h2, HalfRoutedTree.target_root]
        · have hm : (T.recordState b (m + 1)).stopped = false := hbn
          have hbranch : IsBranchpoint (T.recordState b (m + 1)).B :=
            (recordState_inv_of_not_stopped hT b (m + 1) hm).hBbranch (by omega)
          have hne_root : (T.recordState b (m + 1)).B ≠ (half T).root := by
            intro hEq
            have hroot_branch : IsBranchpoint T.root := by
              have := hEq ▸ hbranch
              simpa [half] using this
            have hdeg3 : RealTree.degree T.root = 3 :=
              (isBranchpoint_iff_degree_eq_three hT.binary T.root).mp hroot_branch
            norm_num [hT.root_degree] at hdeg3
          rw [HalfRoutedTree.target_of_isBranchpoint (half T) _ hbranch hne_root]
          change T.outgoingTarget (T.recordState b (m + 1)).B = (T.recordState b (m + 1)).L
          have hprev : (T.recordState b m).stopped = false := hn m (by omega)
          exact outgoingTarget_at_visit hT (not_isLeaf_of_isBranchpoint hT hb) (n := m)
            hprev hbranch
      rw [htarget]
      have hmeet : (T.recordState b (n + 1)).B =
          meet (T.recordState b n).B b (T.recordState b n).L :=
        recordState_succ_B_of_not_stopped T b hbn
      rw [hmeet]
      have hinv := recordState_inv_of_not_stopped hT b n hbn
      change meet T.root (T.recordState b n).L b =
        meet (T.recordState b n).B b (T.recordState b n).L
      rw [meet_comm hT.tree T.root (T.recordState b n).L b]
      exact (meet_rebase hT.tree hinv.hBx hinv.hBL).symm

/-- The half-routed tree derived from a good routed tree is consistent. -/
theorem half_isConsistent {T : RoutedTree X} (hT : T.IsGood) :
    (half T).IsConsistent := by
  intro b hb
  rcases hb with hbr | hroot
  · obtain ⟨N, hstops⟩ := exists_recordStopsAt_of_isBranchpoint hT hbr
    refine ⟨N, ?_⟩
    rw [half_recordPoint_eq hT hbr hstops.2]
    exact recordState_B_eq_of_stopped hstops.1 hstops.2
  · exact ⟨0, hroot.symm⟩

/-- The half-routed tree derived from a good routed tree belongs to the half-routed space. -/
theorem half_isHalfRoutedTree {T : RoutedTree X} (hT : T.IsGood) :
    (half T).IsHalfRoutedTree := by
  refine ⟨hT.tree, hT.compact, hT.binary, ?_, ?_, ?_, ?_, half_isConsistent hT⟩
  · simp [half, hT.root_degree]
  · simpa [half] using hT.leaf_mass
  · simpa [half] using hT.initialTarget_leaf.1
  · intro b hb
    simpa [half] using outgoingTarget_leaf_mem hT hb

/-! ## B9b: forward traversal agreement -/

/-- At a continuing Pac-Man crossing, the full side image is the outgoing target chosen by the
backward construction at the newly reached branchpoint. -/
theorem half_routing_at_pac_crossing {T : RoutedTree X} (hT : T.IsGood) (h : I) (n : ℕ)
    (hs : (T.pacState h n).stopped = false)
    (hr : 0 < (T.pacState h (n + 1)).H) :
    let s := T.pacState h n
    let b := (T.pacState h (n + 1)).B
    T.Λ (oppSide T.root b s.L) = T.outgoingTarget b := by
  change T.Λ (oppSide T.root ((T.pacState (h : ℝ) (n + 1)).B) (T.pacState (h : ℝ) n).L) =
    T.outgoingTarget ((T.pacState (h : ℝ) (n + 1)).B)
  set s : PacState X := T.pacState (h : ℝ) n with hsdef
  set b : X := (T.pacState (h : ℝ) (n + 1)).B with hbdef
  have hstop_false : (T.pacState (h : ℝ) (n + 1)).stopped = false := by
    by_contra hne
    have htrue : (T.pacState (h : ℝ) (n + 1)).stopped = true :=
      Bool.eq_true_of_not_eq_false hne
    have hzero := pacState_H_eq_zero_of_stopped (T := T) (h := (h : ℝ)) (n + 1) htrue
    linarith
  have hact : ∀ k ≤ n + 1, (T.pacState (h : ℝ) k).stopped = false :=
    fun k hk => pacState_stopped_false_of_le hstop_false hk
  have hpref := pacState_record_prefix hT h.2.1 h.2.2 (n := n + 1) (by omega) hact
  obtain ⟨hstops, hB_eq, hL_eq, -, -⟩ := hpref
  have hstops_b : RecordStopsAt T b (n + 1) := by
    simpa [hbdef] using hstops
  have hrec_n : (T.recordState b n).stopped = false := hstops_b.2 n (by omega)
  have hL_n : (T.recordState b n).L = s.L := by
    rw [hbdef, hsdef]
    exact hL_eq n (by omega)
  have hB_succ : (T.recordState b (n + 1)).B = b := by
    have h := hB_eq (n + 1) le_rfl
    rw [← hbdef] at h
    rw [h]
  have hmeet_b : meet (T.recordState b n).B b (T.recordState b n).L = b := by
    rw [← recordState_succ_B_of_not_stopped T b hrec_n, hB_succ]
  have hb_branch : IsBranchpoint b := by
    have := pacState_succ_B_isBranchpoint_of_not_stopped hT h.2.1 h.2.2 hs hstop_false
    simpa [hbdef] using this
  have hmeet_branch :
      IsBranchpoint (meet (T.recordState b n).B b (T.recordState b n).L) := by
    rw [hmeet_b]
    exact hb_branch
  have hL_succ : (T.recordState b (n + 1)).L = T.Λ (oppSide T.root b s.L) := by
    rw [recordState_succ_L_eq_Λ_of_isBranchpoint T b hrec_n hmeet_branch, hmeet_b, hL_n]
  have hout : T.outgoingTarget b = (T.recordState b (n + 1)).L :=
    (recordState_L_eq_outgoingTarget hstops_b).symm
  rw [hout, hL_succ]

/-- Forward traversal agreement (B9b): for a good routed tree, every Pac-Man state of the
half-routed tree agrees with the state of the full routed tree. -/
theorem half_pacState_eq {T : RoutedTree X} (hT : T.IsGood) (h : I) (n : ℕ) :
    (half T).toRoutedTree.pacState h n = T.pacState h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [RoutedTree.pacState_succ, RoutedTree.pacState_succ, ih]
      set s := T.pacState (h : ℝ) n with hsdef
      by_cases hs : s.stopped = true
      · rw [RoutedTree.pacStep_stopped (T := (half T).toRoutedTree) s hs,
          RoutedTree.pacStep_stopped (T := T) s hs]
      · have hs' : s.stopped = false := Bool.eq_false_of_not_eq_true hs
        have hsT : (T.pacState (h : ℝ) n).stopped = false := by
          simpa [hsdef] using hs'
        rw [RoutedTree.pacStep_of_not_stopped (T := (half T).toRoutedTree) s hs',
          RoutedTree.pacStep_of_not_stopped (T := T) s hs']
        dsimp only
        rw [half_toRoutedTree_firstCrossing, half_toRoutedTree_ν]
        split_ifs with hH
        · rfl
        · congr 1
          have hgood := pacState_good hT h.2.1 h.2.2 n
          have hstrict : IsStrictAncestor T.root s.B s.L := by
            simpa [hsdef] using hgood.hactive hs'
          have hleaf : RealTree.IsLeaf s.L := by
            simpa [hsdef] using hgood.hleaf hs'
          have hHle : s.H ≤ T.mass (side s.B s.L) := by
            simpa [hsdef] using hgood.hHle hs'
          have hH0 : 0 ≤ s.H := by
            simpa [hsdef] using hgood.hH0
          have hne : s.H - T.mass (side (T.firstCrossing s.B s.L s.H) s.L) ≠ 0 := by
            simpa only [mass_eq_toReal] using hH
          have hbranch : IsBranchpoint (T.firstCrossing s.B s.L s.H) :=
            firstCrossing_isBranchpoint_of_sub_ne_zero hT hstrict hleaf hH0 hHle hne
          have hHne : (T.pacState (h : ℝ) (n + 1)).H ≠ 0 := by
            rw [pacState_succ_H hsT]
            exact hH
          have hHnonneg : 0 ≤ (T.pacState (h : ℝ) (n + 1)).H :=
            (pacState_good hT h.2.1 h.2.2 (n + 1)).hH0
          have hHpos : 0 < (T.pacState (h : ℝ) (n + 1)).H :=
            lt_of_le_of_ne hHnonneg (Ne.symm hHne)
          have hrout := half_routing_at_pac_crossing hT h n hsT hHpos
          have hb_eq : (T.pacState (h : ℝ) (n + 1)).B =
              T.firstCrossing s.B s.L s.H := by
            rw [pacState_succ_B hsT]
          rw [half_toRoutedTree_root, half_toRoutedTree_apply_Λ hT.tree hbranch]
          have hrout' : T.Λ (oppSide T.root (T.firstCrossing s.B s.L s.H) s.L) =
              T.outgoingTarget (T.firstCrossing s.B s.L s.H) := by
            have htmp : T.Λ (oppSide T.root (T.pacState (h : ℝ) (n + 1)).B
                (T.pacState (h : ℝ) n).L) =
                T.outgoingTarget (T.pacState (h : ℝ) (n + 1)).B := by
              simpa only [← RoutedTree.pacState_succ] using hrout
            rwa [hb_eq, ← hsdef] at htmp
          exact hrout'.symm

/-- Forward traversal agreement for the Pac-Man paths (B9b). -/
theorem half_pacPath_eq {T : RoutedTree X} (hT : T.IsGood) :
    (half T).pacPath = T.pacPath := by
  have hval : (half T).toRoutedTree.pacValue = T.pacValue := by
    funext h
    simp only [RoutedTree.pacValue_def, RoutedTree.pacValueENN_def]
    congr 1
    refine tsum_congr (fun n => ?_)
    rw [half_toRoutedTree_τ, half_pacState_eq hT h (n + 1)]
  change (half T).toRoutedTree.pacPath = T.pacPath
  by_cases hc : Continuous T.pacValue
  · have hc' : Continuous (half T).toRoutedTree.pacValue := by rwa [hval]
    rw [RoutedTree.pacPath_of_continuous ((half T).toRoutedTree) hc',
      RoutedTree.pacPath_of_continuous T hc]
    ext h
    exact congrFun hval h
  · have hc' : ¬ Continuous (half T).toRoutedTree.pacValue := by rwa [hval]
    rw [RoutedTree.pacPath_of_not_continuous ((half T).toRoutedTree) hc',
      RoutedTree.pacPath_of_not_continuous T hc]

omit [BorelSpace X] in
theorem cutHalfRoutedTree_eq_half {e : C(I, ℝ)} {v : ℕ → I}
    {p : RainSlab → FiniteSlab} :
    cutHalfRoutedTree e v p = half (routedCutTree e v p) := rfl

/-! ## Almost-sure path agreement for the routed cut-tree -/

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Almost surely, the Pac-Man states of the half-routed cut-tree and of the routed cut-tree
agree. -/
theorem ae_half_pacState_eq (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (h : I) (n : ℕ),
        (cutHalfRoutedTree (e ω) (v ω) (points ω)).toRoutedTree.pacState h n =
          (routedCutTree (e ω) (v ω) (points ω)).pacState h n := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  intro h n
  rw [cutHalfRoutedTree_eq_half]
  exact half_pacState_eq hω h n

/-- Almost surely, the half-routed cut-tree and the routed cut-tree have the same Pac-Man
path. -/
theorem ae_half_pacPath_eq (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (cutHalfRoutedTree (e ω) (v ω) (points ω)).pacPath =
        (routedCutTree (e ω) (v ω) (points ω)).pacPath := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  rw [cutHalfRoutedTree_eq_half]
  exact half_pacPath_eq hω

end AlmostSurely


end HalfAgreement

end AdditiveCoalescentCoupling
