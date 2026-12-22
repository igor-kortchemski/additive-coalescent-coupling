module

public import AdditiveCoalescentCoupling.Nodes.PacManSkeleton
public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import AdditiveCoalescentCoupling.Nodes.RecordConvergence
public import AdditiveCoalescentCoupling.Nodes.RecordThresholdMono
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.MassClockProduct

/-!
# Deterministic core of Lemma 3.7 (`lem:target`) on `IsGood`

This file proves the deterministic statement of Lemma 3.7 (`lem:target`), with reading
decision R4: on a good routed tree, the Pac-Man final target point `π_h` visits the
incoming and outgoing sides of skeleton points and branchpoints exactly for the stated
ranges of `h`, excluding target leaves from the converses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace PacTarget

open RoutedTree PacManCrossing PacManRecord PacManExhaustion RecordConvergence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ## Target leaves -/

omit [BorelSpace X] in
theorem mem_targetLeaves_iff {T : RoutedTree X} {y : X} :
    y ∈ T.targetLeaves ↔ y = T.initialTarget ∨
      ∃ b : X, IsBranchpoint b ∧ T.outgoingTarget b = y := by
  simp [RoutedTree.targetLeaves]

theorem isLeaf_of_mem_targetLeaves {T : RoutedTree X} (hT : T.IsGood) {y : X}
    (hy : y ∈ T.targetLeaves) : RealTree.IsLeaf y := by
  rcases mem_targetLeaves_iff.mp hy with h | ⟨b, hb, hbo⟩
  · rw [h]
    exact hT.initialTarget_leaf.1
  · rw [← hbo]
    obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_isBranchpoint hT hb
    have hN0 : N ≠ 0 := by
      intro h0
      have h1 := hstop.1
      rw [h0] at h1
      simp at h1
    have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    have hkN : N - 1 < N := by omega
    have hNstop : (T.recordState b (N - 1 + 1)).stopped = true := by
      rw [hpred]; exact hstop.1
    have hB : (T.recordState b (N - 1 + 1)).B = b := by
      rw [hpred]; exact recordState_B_eq_of_stopped hstop.1 hstop.2
    have hdec := recordState_decomp hT hstop.1 hstop.2 hb hkN
    have hLstrict : IsStrictAncestor T.root b (T.recordState b (N - 1)).L := by
      simpa only [hB] using hdec.hLk_strict
    rw [← recordState_L_eq_outgoingTarget hstop, ← hpred]
    have hL1 : (T.recordState b (N - 1 + 1)).L =
        T.Λ (oppSide T.root b (T.recordState b (N - 1)).L) := by
      simpa only [hB] using hdec.hLk1_eq
    rw [hL1]
    exact (hT.side_image b (T.recordState b (N - 1)).L hb hLstrict).2.2.2

theorem not_mem_targetLeaves_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {y : X}
    (hy : ¬ RealTree.IsLeaf y) : y ∉ T.targetLeaves :=
  fun h => hy (isLeaf_of_mem_targetLeaves hT h)

/-! ## The root value -/

/-- `π_h` is the root exactly at appetite `1`. -/
theorem pacPoint_eq_root_iff {T : RoutedTree X} (hT : T.IsGood) (h : I) :
    T.pacPoint h = T.root ↔ h = 1 := by
  constructor
  · intro hroot
    by_contra hne
    have hne' : (h : ℝ) ≠ 1 := fun h' => hne (Subtype.ext h')
    have h0 : 0 ≤ (h : ℝ) := h.2.1
    have hle : (h : ℝ) ≤ 1 := h.2.2
    have hlt : (h : ℝ) < 1 := lt_of_le_of_ne hle hne'
    rcases eq_or_lt_of_le h0 with hh0 | hhpos
    · have hh0' : h = 0 := Subtype.ext hh0.symm
      subst hh0'
      rw [PacManExhaustion.pacPoint_zero hT] at hroot
      exact hT.initialTarget_leaf.2 hroot
    · have hact0 : (T.pacState (h : ℝ) 0).stopped = false := by simp
      have hB1_eq : (T.pacState (h : ℝ) 1).B =
          T.firstCrossing T.root T.initialTarget (h : ℝ) := by
        rw [pacState_succ_B hact0]
        simp [RoutedTree.pacState_zero]
      have hmass1 : T.mass (side T.root T.initialTarget) = 1 :=
        mass_side_root_initialTarget hT
      have hfirst_ne : T.firstCrossing T.root T.initialTarget (h : ℝ) ≠ T.root := by
        intro hfeq
        have hif := (firstCrossing_eq_iff hT (root_strictAncestor_initialTarget hT).1
          (RealTree.left_mem_segment T.root T.initialTarget) h0
          (by rw [hmass1]; exact hle)).mp hfeq
        simp only [crossingLower_def, crossingUpper_of_eq, hmass1] at hif
        linarith
      have hB1_ne_root : (T.pacState (h : ℝ) 1).B ≠ T.root := by
        rw [hB1_eq]; exact hfirst_ne
      have hB1_mem : (T.pacState (h : ℝ) 1).B ∈ RealTree.segment T.root T.initialTarget := by
        rw [hB1_eq]
        exact firstCrossing_mem_segment hT _ _ h0
      have hB1_ne_L0 : (T.pacState (h : ℝ) 1).B ≠ T.initialTarget := by
        rw [hB1_eq]
        exact (firstCrossing_mem_segment_and_ne_target hT
          (root_strictAncestor_initialTarget hT) hT.initialTarget_leaf.1 hhpos
          (by rw [hmass1]; exact hle)).2
      let B1 := (T.pacState (h : ℝ) 1).B
      let L1 := (T.pacState (h : ℝ) 1).L
      have hB1L1 : IsStrictAncestor T.root B1 L1 := by
        by_cases hstop1 : (T.pacState (h : ℝ) 1).stopped = true
        · have hstep := pacStep_of_not_stopped (T := T)
            (⟨T.root, T.initialTarget, (h : ℝ), 0, false⟩ : PacState X) hact0
          have hH' : (h : ℝ) - ((T.ν : Measure X)
              (side (T.firstCrossing T.root T.initialTarget (h : ℝ)) T.initialTarget)).toReal = 0 := by
            rw [pacState_succ_stopped_iff hact0] at hstop1
            simpa [RoutedTree.pacState_zero] using hstop1
          have hst : T.pacState (h : ℝ) 1 =
              ⟨T.firstCrossing T.root T.initialTarget (h : ℝ), T.initialTarget, 0,
                (T.ν : Measure X) (side (T.firstCrossing T.root T.initialTarget (h : ℝ))
                  T.initialTarget), true⟩ := by
            rw [RoutedTree.pacState_succ]
            exact pacStep_of_not_stopped_of_sub_eq_zero _ _ hact0 (by
              simpa [RoutedTree.pacState_zero] using hH')
          have hL1eq : L1 = T.initialTarget := by rw [show L1 = _ from congrArg (fun s => s.L) hst]
          have hB1eq : B1 = T.firstCrossing T.root T.initialTarget (h : ℝ) := by
            rw [show B1 = _ from congrArg (fun s => s.B) hst]
          rw [hL1eq]
          exact ⟨hB1_mem, hB1_ne_L0⟩
        · have hact1 : (T.pacState (h : ℝ) 1).stopped = false :=
            Bool.eq_false_of_not_eq_true hstop1
          exact (pacState_good hT h0 hle 1).hactive hact1
      have hside_closed : IsClosed (side B1 L1) := side_closed hT.tree hB1L1
      have hroot_not_side : T.root ∉ side B1 L1 := by
        intro hmem
        have hdesc : T.root ∈ descendants T.root B1 :=
          side_subset_descendants hT.tree hB1L1.1 hmem
        change IsAncestor T.root B1 T.root at hdesc
        have hB1_root : B1 = T.root :=
          isAncestor_antisymm hT.tree hdesc (RealTree.left_mem_segment T.root B1)
        exact hB1_ne_root hB1_root
      have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
        pacState_tendsto_B hT h0 hle
      have hmem_side : T.pacPoint h ∈ side B1 L1 := by
        refine hside_closed.mem_of_tendsto htend ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        by_cases hstop1 : (T.pacState (h : ℝ) 1).stopped = true
        · have hBn : (T.pacState (h : ℝ) n).B = B1 :=
            T.pacState_B_of_stopped_of_le (h : ℝ) hstop1 hn
          rw [hBn]
          exact mem_insert_iff.mpr (Or.inl rfl)
        · exact pacState_B_mem_remaining_side_of_le hT h0 hle hn
      rw [hroot] at hmem_side
      exact hroot_not_side hmem_side
  · intro h1
    subst h1
    exact pacPoint_one hT


/-! ## Agreement of records before a branchpoint stop -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- An ancestor of a point in a strict side lies in that side as well. -/
theorem mem_side_of_isAncestor_of_mem_side (ht : RealTree.IsRealTree X)
    {r B b x L : X} (hBb : IsStrictAncestor r B b) (hbx : IsAncestor r b x)
    (hx : x ∈ side B L) : b ∈ side B L := by
  rw [side] at hx ⊢
  rcases hx with rfl | hx
  · exact (hBb.2 (isAncestor_antisymm ht hBb.1 hbx)).elim
  · right
    have hbseg : b ∈ RealTree.segment B x := mem_segment_of_isAncestor_trans hBb.1 hbx
    have hBnot : B ∉ RealTree.segment x b := by
      intro h
      have h' : B ∈ RealTree.segment b x := by rwa [RealTree.segment_comm x b] at h
      exact hBb.2 (eq_of_mem_segment_swap hbseg h').symm
    have hbcomp : b ∈ connectedComponentIn ({B}ᶜ) x :=
      (mem_component_iff ht x b B).mpr hBnot
    have hLcomp : L ∈ connectedComponentIn ({B}ᶜ) x := by
      have heq := connectedComponentIn_eq hx
      rw [← heq]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩)
    rw [← connectedComponentIn_eq hLcomp]
    exact hbcomp

omit [MeasurableSpace X] [BorelSpace X] in
/-- If the meet of `b` and `L` is strictly below `b`, descendants of `b` have the same meet
with `L`. -/
theorem meet_eq_of_meet_strict_of_isAncestor (ht : RealTree.IsRealTree X)
    {B b x L : X} (hbx : IsAncestor B b x)
    (hm : IsStrictAncestor B (meet B b L) b) : meet B x L = meet B b L := by
  let m := meet B b L
  have hmb : IsStrictAncestor B m b := hm
  have hmx : IsStrictAncestor B m x := by
    refine ⟨isAncestor_trans ht hmb.1 hbx, ?_⟩
    intro hmeq
    exact hmb.2 (isAncestor_antisymm ht hmb.1 (hmeq ▸ hbx))
  have hmL : IsAncestor B m L := meet_le_right ht B b L
  have hm_bL : m ∈ RealTree.segment b L := meet_mem_segment_xy ht B b L
  have hbnot : b ∉ side m L := by
    rw [mem_side_iff ht]
    push Not
    exact ⟨hmb.2.symm, hm_bL⟩
  have hxnot : x ∉ side m L := by
    intro hx
    exact hbnot (mem_side_of_isAncestor_of_mem_side ht hmb hbx hx)
  have hm_xL : m ∈ RealTree.segment x L := by
    rcases (mem_side_iff ht m L x).not.mp hxnot with h
    push Not at h
    exact h.2
  exact PacManExhaustion.meet_eq_of_isAncestor_of_mem_segment ht hmx.1 hmL hm_xL

/-- The geometric invariant of a branchpoint record before its stopping time. -/
def RecordBranchInvariant (T : RoutedTree X) (b : X) (n : ℕ) : Prop :=
  (T.recordState b n).stopped = false →
    IsStrictAncestor T.root (T.recordState b n).B b ∧
    RealTree.IsLeaf (T.recordState b n).L ∧
    IsStrictAncestor T.root (T.recordState b n).B (T.recordState b n).L ∧
    b ∈ side (T.recordState b n).B (T.recordState b n).L

/-- One active branchpoint step, synchronized with every descendant in its current side. -/
theorem recordState_eq_succ_of_isAncestor {T : RoutedTree X} (hT : T.IsGood)
    {b x : X} (_hb : IsBranchpoint b) (hbx : IsAncestor T.root b x) {n : ℕ}
    (heq : T.recordState b n = T.recordState x n)
    (hinv : RecordBranchInvariant T b n)
    (hact : (T.recordState b n).stopped = false)
    (hact' : (T.recordState b (n + 1)).stopped = false) :
    RecordBranchInvariant T b (n + 1) ∧ T.recordState b (n + 1) = T.recordState x (n + 1) := by
  classical
  obtain ⟨hBb, hLleaf, hBL, hbside⟩ := hinv hact
  let B := (T.recordState b n).B
  let L := (T.recordState b n).L
  let m := meet B b L
  have hm_b : m ∈ RealTree.segment B b := meet_mem_left hT.tree B b L
  have hm_L : m ∈ RealTree.segment B L := meet_mem_right hT.tree B b L
  have hm_bL : m ∈ RealTree.segment b L := meet_mem_segment_xy hT.tree B b L
  have hBnot : B ∉ RealTree.segment b L := by
    rcases (mem_side_iff hT.tree B L b).mp hbside with h | h
    · exact (hBb.2 h.symm).elim
    · exact h
  have hmB : m ≠ B := by
    intro h
    exact hBnot (h ▸ hm_bL)
  have hBm : IsStrictAncestor T.root B m :=
    ⟨mem_segment_of_mem_segment_left_of_mid hBb.1 hm_b, hmB.symm⟩
  have hmbanc : IsAncestor T.root m b := mem_segment_of_mem_segment_right hBb.1 hm_b
  have hstepB : (T.recordState b (n + 1)).B = m := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped b (T.recordState b n) hact]
  have hstepL : (T.recordState b (n + 1)).L =
      if IsBranchpoint m then T.Λ (oppSide T.root m L) else m := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped b (T.recordState b n) hact]
  have hstepstop : (T.recordState b (n + 1)).stopped = decide (m = b) := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped b (T.recordState b n) hact]
  have hmb : m ≠ b := by
    intro h
    rw [hstepstop, h] at hact'
    simp at hact'
  have hnot1 : ¬ IsAncestor B b L := by
    intro h
    exact hmb ((meet_eq_left_iff hT.tree B b L).mpr h)
  have hnot2 : ¬ IsAncestor B L b := by
    intro h
    rcases hLleaf B b h with h' | h'
    · exact hBL.2 h'.symm
    · exact hmb (((meet_eq_right_iff hT.tree B b L).mpr h).trans h')
  have hmbranch : IsBranchpoint m := meet_branch_of_not_isAncestor hT.tree hnot1 hnot2 hmB
  have hmroot : m ≠ T.root := fun h => PacManExhaustion.root_not_isBranchpoint hT (h ▸ hmbranch)
  have hmL : IsStrictAncestor T.root m L := by
    refine ⟨mem_segment_of_mem_segment_right hBL.1 hm_L, ?_⟩
    intro h
    rcases hLleaf B b (by change L ∈ RealTree.segment B b; rw [← h]; exact hm_b) with h' | h'
    · exact hBL.2 h'.symm
    · exact hmb (h.trans h')
  have hmbstrict : IsStrictAncestor T.root m b := ⟨hmbanc, hmb⟩
  have hbnot : b ∉ side m L := by
    rw [mem_side_iff hT.tree]
    rintro (h | h)
    · exact hmb h.symm
    · exact h hm_bL
  have hbopp : b ∈ oppSide T.root m L := by
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff]
    exact Or.inr ⟨hmbanc, hbnot⟩
  have hLnext : (T.recordState b (n + 1)).L = T.Λ (oppSide T.root m L) := by
    rw [hstepL, ite_eq_left hmbranch]
  have hsideimg := hT.side_image m L hmbranch hmL
  have hLnextopp : (T.recordState b (n + 1)).L ∈ oppSide T.root m L \ {m} := by
    rw [hLnext]
    exact hsideimg.2.2.1
  have hLnextleaf : RealTree.IsLeaf (T.recordState b (n + 1)).L := by
    rw [hLnext]
    exact hsideimg.2.2.2
  have hmLnext : IsStrictAncestor T.root m (T.recordState b (n + 1)).L := by
    refine ⟨oppSide_subset_descendants T.root m L hLnextopp.1, ?_⟩
    exact fun h => hLnextopp.2 h.symm
  have hsep : (T.recordState b (n + 1)).L ∉ side m L := by
    have h := hLnextopp.1
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at h
    rcases h with h | ⟨_, h⟩
    · exact (hLnextopp.2 h).elim
    · exact h
  have hoppeq : oppSide T.root m L = side m (T.recordState b (n + 1)).L :=
    oppSide_eq_side hT.tree hT.binary hmroot hmbranch hmL hmLnext hsep
  have hbsideNext : b ∈ side m (T.recordState b (n + 1)).L := by
    rw [← hoppeq]
    exact hbopp
  have hmx : IsStrictAncestor T.root m x := by
    refine ⟨isAncestor_trans hT.tree hmbstrict.1 hbx, ?_⟩
    intro h
    exact hmb (isAncestor_antisymm hT.tree hmbstrict.1 (h ▸ hbx))
  have hbxB : IsAncestor B b x := mem_segment_of_isAncestor_trans hBb.1 hbx
  have hmbB : IsStrictAncestor B m b := ⟨hm_b, hmb⟩
  have hmeetx : meet B x L = m := meet_eq_of_meet_strict_of_isAncestor hT.tree hbxB hmbB
  have hstateeq : T.recordState b (n + 1) = T.recordState x (n + 1) := by
    rw [T.recordState_succ, T.recordState_succ, ← heq]
    rw [T.recordStep_of_not_stopped b (T.recordState b n) hact,
      T.recordStep_of_not_stopped x (T.recordState b n) hact]
    simp [B, L, m, hmeetx, hmb, hmx.2]
  refine ⟨?_, hstateeq⟩
  intro _
  refine ⟨?_, hLnextleaf, ?_, ?_⟩
  · rw [hstepB]
    exact hmbstrict
  · rw [hstepB]
    exact hmLnext
  · rw [hstepB]
    exact hbsideNext

/-- Before a branchpoint record stops, it agrees with the record of each of its descendants. -/
theorem recordState_eq_before_stop {T : RoutedTree X} (hT : T.IsGood)
    {b x : X} (hb : IsBranchpoint b) (hbx : IsAncestor T.root b x) {N : ℕ}
    (hmin : ∀ n < N, (T.recordState b n).stopped = false) :
    ∀ n < N, T.recordState b n = T.recordState x n ∧ RecordBranchInvariant T b n := by
  intro n hn
  induction n with
  | zero =>
      refine ⟨rfl, ?_⟩
      intro _
      simp only [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
      have hbroot : b ≠ T.root := fun h => PacManExhaustion.root_not_isBranchpoint hT (h ▸ hb)
      refine ⟨⟨RealTree.left_mem_segment T.root b, hbroot.symm⟩,
        hT.initialTarget_leaf.1, root_strictAncestor_initialTarget hT, ?_⟩
      rw [side_root_eq_univ hT T.initialTarget hT.initialTarget_leaf.2.symm]
      exact mem_univ b
  | succ n ih =>
      have hn' : n < N := Nat.lt_trans (Nat.lt_succ_self n) hn
      obtain ⟨heq, hinv⟩ := ih hn'
      have hstep := recordState_eq_succ_of_isAncestor hT hb hbx heq hinv
        (hmin n hn') (hmin (n + 1) hn)
      exact ⟨hstep.2, hstep.1⟩

omit [BorelSpace X] in
/-- A record reaching its point on the current segment stops there, with the corresponding side
as its last meal. -/
theorem recordState_succ_of_mem_segment {T : RoutedTree X} (ht : RealTree.IsRealTree X)
    {x : X} {n : ℕ}
    (hact : (T.recordState x n).stopped = false)
    (hx : x ∈ RealTree.segment (T.recordState x n).B (T.recordState x n).L) :
    (T.recordState x (n + 1)).B = x ∧
      (T.recordState x (n + 1)).stopped = true ∧
      (T.recordState x (n + 1)).meal =
        (T.ν : Measure X) (side x (T.recordState x n).L) := by
  classical
  have hmeet : meet (T.recordState x n).B x (T.recordState x n).L = x :=
    (meet_eq_left_iff ht _ _ _).mpr hx
  rw [T.recordState_succ, T.recordStep_of_not_stopped x (T.recordState x n) hact]
  simp [hmeet]

/-! ## Records with infinite length -/

/-- Every record meal of an infinite record is positive. -/
theorem recordState_meal_pos_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) (n : ℕ) :
    0 < (T.recordState y (n + 1)).meal.toReal := by
  have hact : (T.recordState y n).stopped = false :=
    recordState_stopped_eq_false_of_recordLength_eq_top htop n
  have invn := recordState_inv_of_recordLength_eq_top hT htop n
  have invs := recordState_inv_of_recordLength_eq_top hT htop (n + 1)
  have hbranch : IsBranchpoint (T.recordState y (n + 1)).B := invs.hBbranch (by omega)
  have hBmem : (T.recordState y (n + 1)).B ∈ RealTree.segment (T.recordState y n).B
      (T.recordState y n).L := by
    rw [recordState_succ_B_of_not_stopped T y hact]
    exact meet_mem_right hT.tree _ _ _
  have hanc : IsAncestor T.root (T.recordState y (n + 1)).B (T.recordState y n).L :=
    mem_segment_of_mem_segment_right invn.hBL hBmem
  have hne : (T.recordState y (n + 1)).B ≠ (T.recordState y n).L := fun h =>
    isLeaf_not_isBranchpoint hT (h ▸ invn.hLleaf) hbranch
  have hstrict : IsStrictAncestor T.root (T.recordState y (n + 1)).B (T.recordState y n).L :=
    ⟨hanc, hne⟩
  rw [recordState_succ_meal_toReal_eq (T := T) (x := y) (k := n) hact]
  exact mass_side_pos_of_isStrictAncestor hT hstrict

/-- For an infinite record, the partial sums of record meals are summable and tend to `h₁`. -/
theorem recordPrefixSum_tendsto_h₁ {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) :
    Tendsto (fun n : ℕ => recordPrefixSum T y n) atTop (𝓝 (T.h₁ y)) := by
  have hleaf : RealTree.IsLeaf y := isLeaf_of_recordLength_eq_top hT htop
  have hroot : y ≠ T.root := (recordState_zero_B_ne_of_recordLength_eq_top hT htop).symm
  have hsumm : Summable (fun i : ℕ => (T.recordState y (i + 1)).meal.toReal) := by
    refine summable_of_sum_range_le (fun i => ENNReal.toReal_nonneg) (c := 1) (fun n => ?_)
    exact recordState_meal_sum_toReal_le_one hT hleaf hroot n
  have hhas : HasSum (fun i : ℕ => (T.recordState y (i + 1)).meal.toReal) (T.h₁ y) := by
    have h := hsumm.hasSum
    rwa [← T.h₁_eq_tsum_toReal y] at h
  exact hhas.tendsto_sum_nat

/-- For an infinite record, every partial sum is strictly below `h₁`. -/
theorem recordPrefixSum_lt_h₁ {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) (n : ℕ) :
    recordPrefixSum T y n < T.h₁ y := by
  have hleaf : RealTree.IsLeaf y := isLeaf_of_recordLength_eq_top hT htop
  have hroot : y ≠ T.root := (recordState_zero_B_ne_of_recordLength_eq_top hT htop).symm
  have hsumm : Summable (fun i : ℕ => (T.recordState y (i + 1)).meal.toReal) := by
    refine summable_of_sum_range_le (fun i => ENNReal.toReal_nonneg) (c := 1) (fun m => ?_)
    exact recordState_meal_sum_toReal_le_one hT hleaf hroot m
  have hsplit := hsumm.sum_add_tsum_nat_add n
  have htsum : ∑' i : ℕ, (T.recordState y (i + 1)).meal.toReal = T.h₁ y :=
    (T.h₁_eq_tsum_toReal y).symm
  have hpos : 0 < (T.recordState y (n + 1)).meal.toReal :=
    recordState_meal_pos_of_recordLength_eq_top hT htop n
  have htailSumm : Summable (fun i : ℕ => (T.recordState y (i + n + 1)).meal.toReal) := by
    have hinj : Function.Injective (fun i : ℕ => i + n) := fun a b hab => by
      simpa using hab
    exact hsumm.comp_injective hinj
  have hle : (T.recordState y (n + 1)).meal.toReal ≤
      ∑' i : ℕ, (T.recordState y (i + n + 1)).meal.toReal := by
    have h := htailSumm.le_tsum 0 (fun j _ => ENNReal.toReal_nonneg)
    simpa using h
  have htailpos : 0 < ∑' i : ℕ, (T.recordState y (i + n + 1)).meal.toReal :=
    lt_of_lt_of_le hpos hle
  have hsum_split : ∑ i ∈ Finset.range n, (T.recordState y (i + 1)).meal.toReal +
      ∑' i : ℕ, (T.recordState y (i + n + 1)).meal.toReal = T.h₁ y := by
    rw [htsum] at hsplit
    exact hsplit
  change ∑ i ∈ Finset.range n, (T.recordState y (i + 1)).meal.toReal < T.h₁ y
  linarith

/-- For an infinite record and `N ≥ 1`, the branchpoint `B_N` has its record stopping at `N`,
agreeing with the record of the initial point in positions, targets and meals. -/
theorem recordStopsAt_recordState_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) {N : ℕ} (hN : 1 ≤ N) :
    let b := (T.recordState y N).B
    RecordStopsAt T b N ∧
      (∀ k ≤ N, (T.recordState b k).B = (T.recordState y k).B ∧
        (T.recordState b k).L = (T.recordState y k).L ∧
        (T.recordState b k).meal = (T.recordState y k).meal) ∧
      T.h₁ b = recordPrefixSum T y N := by
  intro b
  have invN := recordState_inv_of_recordLength_eq_top hT htop N
  have hb : IsBranchpoint b := invN.hBbranch (by omega)
  have hbx : IsAncestor T.root b y := invN.hBx
  obtain ⟨M, hM⟩ := exists_recordStopsAt_of_isBranchpoint hT hb
  have hMle : M ≤ N := by
    by_contra hlt
    have hNM : N < M := by omega
    have heq := (recordState_eq_before_stop hT hb hbx hM.2 N hNM).1
    have hB : (T.recordState b N).B = b := by rw [heq]
    have hne := (recordState_inv_of_not_stopped hT b N (hM.2 N hNM)).hBne (by omega)
    exact hne hB
  have hMge : N ≤ M := by
    by_contra hlt
    have hMN' : M < N := by omega
    have hMpos : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      have h1 := hM.1
      rw [hM0] at h1
      simp at h1
    have hMpred : M - 1 < M := by omega
    have hMpred_eq : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
    have hactb : (T.recordState b (M - 1)).stopped = false := hM.2 (M - 1) hMpred
    have hacty : (T.recordState y (M - 1)).stopped = false :=
      recordState_stopped_eq_false_of_recordLength_eq_top htop (M - 1)
    have heqprev : T.recordState b (M - 1) = T.recordState y (M - 1) :=
      (recordState_eq_before_stop hT hb hbx hM.2 (M - 1) hMpred).1
    have hBMb : (T.recordState b M).B = b := recordState_B_eq_of_stopped hM.1 hM.2
    have hmeetb : meet (T.recordState b (M - 1)).B b (T.recordState b (M - 1)).L = b := by
      have h := recordState_succ_B_of_not_stopped T b hactb
      rw [hMpred_eq] at h
      rw [← h, hBMb]
    have hmeety : meet (T.recordState b (M - 1)).B y (T.recordState b (M - 1)).L =
        (T.recordState y M).B := by
      have h := recordState_succ_B_of_not_stopped T y hacty
      rw [hMpred_eq] at h
      rw [← heqprev] at h
      exact h.symm
    have hb_seg : b ∈ RealTree.segment (T.recordState b (M - 1)).B
        (T.recordState b (M - 1)).L := by
      have h := meet_mem_right hT.tree (T.recordState b (M - 1)).B b (T.recordState b (M - 1)).L
      rwa [hmeetb] at h
    have hBM_seg : (T.recordState y M).B ∈ RealTree.segment
        (T.recordState b (M - 1)).B (T.recordState b (M - 1)).L := by
      have h := meet_mem_right hT.tree (T.recordState b (M - 1)).B y (T.recordState b (M - 1)).L
      rwa [hmeety] at h
    have hinvM := recordState_inv_of_recordLength_eq_top hT htop M
    have hBM_anc_b : IsAncestor T.root (T.recordState y M).B b := by
      have h := recordState_B_isAncestor_of_le hT htop (m := M) (n := N) (le_of_lt hMN')
      simpa using h
    have hBM_strict_b : IsStrictAncestor T.root (T.recordState y M).B b := by
      have hstrict := recordState_B_strictAncestor_of_lt hT htop hMN'
      refine ⟨by simpa [b] using hstrict.1, ?_⟩
      intro hEq
      exact hstrict.2 hEq
    have hbranchM : IsBranchpoint (T.recordState y M).B := hinvM.hBbranch (by omega)
    have hLprev_leaf : RealTree.IsLeaf (T.recordState b (M - 1)).L :=
      (recordState_inv_of_not_stopped hT b (M - 1) hactb).hLleaf
    -- `b` lies on the segment from `B_M` to `L_{M-1}`.
    have hBM_Bprev_anc : IsAncestor T.root (T.recordState b (M - 1)).B (T.recordState y M).B := by
      have h := recordState_B_isAncestor_of_le hT htop (m := M - 1) (n := M) (by omega)
      have hbprev : (T.recordState y (M - 1)).B = (T.recordState b (M - 1)).B := by
        rw [heqprev]
      rwa [hbprev] at h
    have hm_seg_r0b : (T.recordState y M).B ∈ RealTree.segment
        (T.recordState b (M - 1)).B b :=
      mem_segment_of_isAncestor_trans hBM_Bprev_anc hBM_anc_b
    have hb_seg_BM : b ∈ RealTree.segment (T.recordState y M).B
        (T.recordState b (M - 1)).L := by
      have h1 := RealTree.mem_segment_iff.mp hb_seg
      have h2 := RealTree.mem_segment_iff.mp hBM_seg
      have h3 := RealTree.mem_segment_iff.mp hm_seg_r0b
      rw [RealTree.mem_segment_iff]
      linarith [h1, h2, h3]
    have hb_side_prev : b ∈ side (T.recordState y M).B (T.recordState b (M - 1)).L := by
      rw [mem_side_iff hT.tree]
      right
      intro hmem
      exact hBM_strict_b.2 (eq_of_mem_segment_swap hmem hb_seg_BM)
    -- `b` lies in the opposite side `side B_M L_M`.
    have hb_side_cur : b ∈ side (T.recordState y M).B (T.recordState y M).L :=
      mem_side_of_isAncestor_of_mem_side hT.tree hBM_strict_b hbx hinvM.hxside
    have hBM_ne_root : (T.recordState y M).B ≠ T.root :=
      fun h => PacManExhaustion.root_not_isBranchpoint hT (h ▸ hbranchM)
    have invYm := recordState_inv_of_not_stopped hT y (M - 1) hacty
    have hmeety_root : meet T.root y (T.recordState y (M - 1)).L =
        (T.recordState y M).B := by
      rw [← meet_rebase hT.tree invYm.hBx invYm.hBL]
      have h := hmeety
      rw [heqprev] at h
      exact h
    have hBM_Lprev : IsStrictAncestor T.root (T.recordState y M).B
        (T.recordState b (M - 1)).L := by
      have hanc : IsAncestor T.root (T.recordState y M).B
          (T.recordState b (M - 1)).L := by
        have h := meet_le_right hT.tree T.root y (T.recordState y (M - 1)).L
        rw [hmeety_root, ← heqprev] at h
        exact h
      refine ⟨hanc, ?_⟩
      intro hEq
      have hbr : IsBranchpoint (T.recordState b (M - 1)).L := by
        rw [← hEq]; exact hbranchM
      exact isLeaf_not_isBranchpoint hT hLprev_leaf hbr
    have hBM_LM : IsStrictAncestor T.root (T.recordState y M).B (T.recordState y M).L :=
      hinvM.hBLstrict (by omega)
    have hmeet_y : meet (T.recordState y (M - 1)).B y (T.recordState y (M - 1)).L =
        (T.recordState y M).B := by
      have h := recordState_succ_B_of_not_stopped T y hacty
      rw [hMpred_eq] at h
      exact h.symm
    have hLM_eq : (T.recordState y M).L =
        T.Λ (oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L) := by
      have hstep := recordState_succ_L_eq_Λ_of_isBranchpoint T y hacty (by
        rw [hmeet_y]; exact hbranchM)
      rw [hMpred_eq] at hstep
      rw [hstep, hmeet_y, ← heqprev]
    have hLM_mem_opp : (T.recordState y M).L ∈
        oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L \
          {(T.recordState y M).B} := by
      rw [hLM_eq]
      exact (hT.side_image (T.recordState y M).B (T.recordState b (M - 1)).L
        hbranchM hBM_Lprev).2.2.1
    have hsep : (T.recordState y M).L ∉ side (T.recordState y M).B
        (T.recordState b (M - 1)).L := by
      intro hside
      have hmem := hLM_mem_opp
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
      rcases hmem with hEq | ⟨_, hnot⟩
      · exact hLM_mem_opp.2 hEq
      · exact hnot hside
    have hBM_LM : IsStrictAncestor T.root (T.recordState y M).B (T.recordState y M).L :=
      hinvM.hBLstrict (by omega)
    have hoppeq : oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L =
        side (T.recordState y M).B (T.recordState y M).L :=
      oppSide_eq_side hT.tree hT.binary hBM_ne_root hbranchM hBM_Lprev hBM_LM hsep
    have hb_opp : b ∈ oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L := by
      rw [hoppeq]
      exact hb_side_cur
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hb_opp
    rcases hb_opp with hEq | ⟨_, hnot⟩
    · exact hBM_strict_b.2 hEq.symm
    · exact hnot hb_side_prev
  have hMN : M = N := by omega
  rw [hMN] at hM
  have hstop : RecordStopsAt T b N := hM
  have hagree : ∀ k < N, T.recordState b k = T.recordState y k :=
    fun k hk => (recordState_eq_before_stop hT hb hbx hstop.2 k hk).1
  have hBLmeal : ∀ k ≤ N, (T.recordState b k).B = (T.recordState y k).B ∧
      (T.recordState b k).L = (T.recordState y k).L ∧
      (T.recordState b k).meal = (T.recordState y k).meal := by
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | heq
    · have heq' := hagree k hlt
      exact ⟨congrArg (fun s => s.B) heq', congrArg (fun s => s.L) heq',
        congrArg (fun s => s.meal) heq'⟩
    · rw [heq]
      have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
      have hkN : N - 1 < N := by omega
      have heqprev := hagree (N - 1) hkN
      have hactb : (T.recordState b (N - 1)).stopped = false := hstop.2 (N - 1) hkN
      have hacty : (T.recordState y (N - 1)).stopped = false :=
        recordState_stopped_eq_false_of_recordLength_eq_top htop (N - 1)
      have hBN : (T.recordState b N).B = b := recordState_B_eq_of_stopped hstop.1 hstop.2
      have hmeetb : meet (T.recordState b (N - 1)).B b (T.recordState b (N - 1)).L = b := by
        have h := recordState_succ_B_of_not_stopped T b hactb
        rw [hpred] at h
        rw [← h, hBN]
      have hmeety : meet (T.recordState b (N - 1)).B y (T.recordState b (N - 1)).L = b := by
        have h := recordState_succ_B_of_not_stopped T y hacty
        rw [hpred] at h
        rw [← heqprev] at h
        exact h.symm
      have hmeety_y : meet (T.recordState y (N - 1)).B y (T.recordState y (N - 1)).L = b := by
        rw [← heqprev]
        exact hmeety
      have hLb : (T.recordState b (N - 1 + 1)).L =
          T.Λ (oppSide T.root b (T.recordState b (N - 1)).L) := by
        rw [recordState_succ_L_eq_Λ_of_isBranchpoint T b hactb (by rw [hmeetb]; exact hb), hmeetb]
      have hLy : (T.recordState y (N - 1 + 1)).L =
          T.Λ (oppSide T.root b (T.recordState b (N - 1)).L) := by
        rw [recordState_succ_L_eq_Λ_of_isBranchpoint T y hacty (by rw [hmeety_y]; exact hb)]
        rw [hmeety_y, ← heqprev]
      have hmealb : (T.recordState b (N - 1 + 1)).meal =
          (T.ν : Measure X) (side b (T.recordState b (N - 1)).L) := by
        rw [recordState_succ_meal_of_not_stopped T b hactb, hmeetb]
      have hmealy : (T.recordState y (N - 1 + 1)).meal =
          (T.ν : Measure X) (side b (T.recordState b (N - 1)).L) := by
        rw [recordState_succ_meal_of_not_stopped T y hacty, hmeety_y, ← heqprev]
      rw [hpred] at hLb hLy hmealb hmealy
      refine ⟨?_, ?_, ?_⟩
      · exact hBN
      · rw [hLb, hLy]
      · rw [hmealb, hmealy]
  have hh₁ : T.h₁ b = recordPrefixSum T y N := by
    rw [T.h₁_eq_sum_range_of_stopped b hstop.1, recordPrefixSum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkN : k < N := Finset.mem_range.mp hk
    have hle : k + 1 ≤ N := by omega
    rw [(hBLmeal (k + 1) hle).2.2]
  exact ⟨hstop, hBLmeal, hh₁⟩

/-! ## Decomposition and accessible spines along a record -/

theorem pacTarget_recordState_decomp_active {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hmin : ∀ k < N, (T.recordState x k).stopped = false) {k : ℕ} (hk : k + 1 < N) :
    RecordDecomp T x k := by
  have hact : (T.recordState x k).stopped = false := hmin k (by omega)
  let Bk := (T.recordState x k).B
  let Lk := (T.recordState x k).L
  let Bk1 := (T.recordState x (k + 1)).B
  let Lk1 := (T.recordState x (k + 1)).L
  have hstepB : Bk1 = meet Bk x Lk := recordState_succ_B_of_not_stopped T x hact
  have hbranch : IsBranchpoint Bk1 :=
    (recordState_inv_of_not_stopped hT x (k + 1) (hmin (k + 1) hk)).hBbranch
      (Nat.succ_ne_zero k)
  have inv_k := recordState_inv_of_not_stopped hT x k hact
  have hLk1_eq : Lk1 = T.Λ (oppSide T.root Bk1 Lk) := by
    have hbk := recordState_succ_L_eq_Λ_of_isBranchpoint T x hact (by
      rw [← hstepB]
      exact hbranch)
    dsimp only [Lk1, Bk1, Lk]
    rw [hbk, recordState_succ_B_of_not_stopped T x hact]
  have hBk1Lk_seg : Bk1 ∈ RealTree.segment Bk Lk := by
    rw [hstepB]
    exact meet_mem_right hT.tree _ x _
  have hBk1_anc_Lk : IsAncestor T.root Bk1 Lk :=
    mem_segment_of_mem_segment_right inv_k.hBL hBk1Lk_seg
  have hLk_leaf : RealTree.IsLeaf Lk := inv_k.hLleaf
  have hBk1_ne_Lk : Bk1 ≠ Lk := fun hEq =>
    isLeaf_not_isBranchpoint hT (hEq ▸ hLk_leaf) hbranch
  have hLk_strict : IsStrictAncestor T.root Bk1 Lk := ⟨hBk1_anc_Lk, hBk1_ne_Lk⟩
  have hLk1_opp_mem := (hT.side_image Bk1 Lk hbranch hLk_strict).2.2.1
  have hLk1_leaf := (hT.side_image Bk1 Lk hbranch hLk_strict).2.2.2
  have hLk1_anc : IsAncestor T.root Bk1 Lk1 := by
    rw [hLk1_eq]
    exact oppSide_subset_descendants T.root Bk1 Lk hLk1_opp_mem.1
  have hLk1_ne_Bk1 : Lk1 ≠ Bk1 := by
    rw [hLk1_eq]
    intro h
    exact hLk1_opp_mem.2 h
  have hLk1_strict : IsStrictAncestor T.root Bk1 Lk1 :=
    ⟨hLk1_anc, fun h => hLk1_ne_Bk1 h.symm⟩
  have hsep : Lk1 ∉ side Bk1 Lk := by
    rw [hLk1_eq]
    have hmem := hLk1_opp_mem.1
    rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
    rcases hmem with h | ⟨_, hnot⟩
    · exact (hLk1_opp_mem.2 h).elim
    · exact hnot
  have hBk1_ne_root : Bk1 ≠ T.root := fun h =>
    PacManExhaustion.root_not_isBranchpoint hT (h ▸ hbranch)
  have hopp : oppSide T.root Bk1 Lk = side Bk1 Lk1 :=
    oppSide_eq_side hT.tree hT.binary hBk1_ne_root hbranch hLk_strict hLk1_strict hsep
  have hdesc := descendants_eq_side_union hT.tree hT.binary hBk1_ne_root hbranch
    hLk_strict hLk1_strict hsep
  have hinter := side_inter_side hT.tree hT.binary hBk1_ne_root hbranch
    hLk_strict hLk1_strict hsep
  have hmass_desc : T.mass (descendants T.root Bk1) =
      T.mass (side Bk1 Lk) + T.mass (side Bk1 Lk1) := by
    rw [hdesc]
    exact mass_union_of_inter_subset_singleton hT (measurableSet_side hT.tree Bk1 Lk1)
      (by rw [hinter])
  exact ⟨hbranch, hLk_strict, hLk1_strict, hLk1_eq, hsep, hopp, hdesc, hmass_desc⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem side_subset_side_of_isAncestor_of_mem_side (ht : RealTree.IsRealTree X)
    {r x z L u : X} (hxz : IsAncestor r x z) (hzu : IsAncestor r z u)
    (hu : u ∈ side x L) : side z u ⊆ side x L := by
  have hzmem : z ∈ RealTree.segment x u := mem_segment_of_isAncestor_trans hxz hzu
  refine (side_subset_side_of_mem_segment ht hzmem).trans ?_
  by_cases hux : u = x
  · subst hux
    rw [side_self]
    exact Set.singleton_subset_iff.mpr (mem_insert_iff.mpr (Or.inl rfl))
  · rw [side, side]
    have hu' : u ∈ connectedComponentIn ({x}ᶜ) L := by
      rcases (mem_side_iff ht x L u).mp hu with h | h
      · exact (hux h).elim
      · exact (mem_component_iff ht L u x).mpr (by simpa [RealTree.segment_comm] using h)
    have heq := connectedComponentIn_eq hu'
    rw [heq]

/-- The accessible spine along the record of a non-leaf point `x`. -/
theorem accessible_recordState_of_lt {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (_hx : ¬ RealTree.IsLeaf x) {k : ℕ} (hk : k < N) :
    Accessible T k (T.recordState x k).B (T.recordState x k).L
      (recordPrefixSum T x k) (T.mass (side (T.recordState x k).B (T.recordState x k).L)) := by
  induction k with
  | zero =>
      obtain ⟨hbL, hL, hd, hdpos, ha, had, hstate⟩ := accessible_root hT
      refine ⟨hbL, hL, rfl, ?_, ?_, ?_, ?_⟩
      · rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L, ← hd]
        exact hdpos
      · simp [recordPrefixSum]
      · simp [RoutedTree.recordState_zero, recordPrefixSum]
      · intro u hu0 hud
        simp [RoutedTree.recordState_zero, recordPrefixSum]
  | succ k ih =>
      have hklt : k < N := Nat.lt_of_succ_lt hk
      have hacc := ih hklt
      have hact : (T.recordState x k).stopped = false := hstop.2 k hklt
      have hdec := pacTarget_recordState_decomp_active hT hstop.2 hk
      have hB : (T.recordState x (k + 1)).B = meet (T.recordState x k).B x (T.recordState x k).L :=
        recordState_succ_B_of_not_stopped T x hact
      have hBmem : (T.recordState x (k + 1)).B ∈
          RealTree.segment (T.recordState x k).B (T.recordState x k).L := by
        rw [hB]
        exact meet_mem_right hT.tree _ _ _
      have hBne : (T.recordState x (k + 1)).B ≠ (T.recordState x k).B := by
        have hstep := (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hk)).hstep k
          (Nat.lt_succ_self k)
        exact hstep.2.symm
      have hchild := accessible_child hT hacc hBmem hBne hdec.hbranch
      -- Identify the child parameters with the record state at `k+1`.
      have hL : T.Λ (oppSide T.root (T.recordState x (k + 1)).B (T.recordState x k).L) =
          (T.recordState x (k + 1)).L := hdec.hLk1_eq.symm
      have hS : recordPrefixSum T x k +
          T.crossingLower (T.recordState x k).L (T.recordState x (k + 1)).B =
          recordPrefixSum T x (k + 1) := by
        rw [crossingLower_def, recordPrefixSum_succ,
          ← recordState_succ_meal_toReal_eq (T := T) (x := x) hact]
      have hD : T.crossingUpper (T.recordState x k).B (T.recordState x k).L
          (T.recordState x (k + 1)).B -
          T.crossingLower (T.recordState x k).L (T.recordState x (k + 1)).B =
          T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L) := by
        rw [crossingUpper_of_ne hBne, crossingLower_def]
        have hm := hdec.hmass_desc
        rw [hB] at hm ⊢
        linarith
      have hchild' := hchild
      rw [hL, hS, hD] at hchild'
      exact hchild' 

/-- Accessibility at the last step when `x` is a branchpoint. -/
theorem accessible_recordState_of_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    Accessible T N x (T.outgoingTarget x) (recordPrefixSum T x N)
      (T.mass (side x (T.outgoingTarget x))) := by
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 := hstop.1
    rw [h0] at h1
    simp at h1
  have hNpos : 1 ≤ N := by omega
  have hk : N - 1 < N := by omega
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  have hxne : ¬ RealTree.IsLeaf x := fun h => isLeaf_not_isBranchpoint hT h hxbranch
  have hacc := accessible_recordState_of_lt hT hstop hxne hk
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hBNmeet : x = meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L := by
    have h := recordState_succ_B_of_not_stopped T x hact
    rw [hk1, hBN] at h
    exact h
  have hxmem : x ∈ RealTree.segment (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L := by
    have h := meet_mem_right hT.tree (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L
    rwa [← hBNmeet] at h
  have hxne' : x ≠ (T.recordState x (N - 1)).B := by
    intro hEq
    by_cases hN1 : N = 1
    · have h0 : N - 1 = 0 := by omega
      rw [h0] at hEq
      simp only [RoutedTree.recordState_zero_B] at hEq
      exact PacManExhaustion.root_not_isBranchpoint hT (hEq ▸ hxbranch)
    · have hne := (recordState_inv_of_not_stopped hT x (N - 1) hact).hBne (by omega)
      exact hne hEq.symm
  have hchild := accessible_child hT hacc hxmem hxne' hxbranch
  have hdec := recordState_decomp hT hstop.1 hstop.2 hxbranch hk
  have hL : T.Λ (oppSide T.root x (T.recordState x (N - 1)).L) = T.outgoingTarget x := by
    have h := hdec.hLk1_eq
    rw [hk1, hBN] at h
    rw [← h, recordState_L_eq_outgoingTarget hstop]
  have hS : recordPrefixSum T x (N - 1) + T.crossingLower (T.recordState x (N - 1)).L x =
      recordPrefixSum T x N := by
    rw [crossingLower_def]
    have h1 := recordPrefixSum_succ T x (N - 1)
    rw [hk1] at h1
    rw [h1]
    congr 1
    rw [← hk1, recordState_succ_meal_toReal_eq (T := T) (x := x) hact, hk1, hBN]
  have hm' : T.mass (descendants T.root x) =
      T.mass (side x (T.recordState x (N - 1)).L) + T.mass (side x (T.outgoingTarget x)) := by
    have hm := hdec.hmass_desc
    rw [hk1, hBN, recordState_L_eq_outgoingTarget hstop] at hm
    exact hm
  have hD : T.crossingUpper (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L x -
      T.crossingLower (T.recordState x (N - 1)).L x =
      T.mass (side x (T.outgoingTarget x)) := by
    rw [crossingUpper_of_ne hxne', crossingLower_def, hm']
    ring
  simpa only [hk1, hL, hS, hD] using hchild

/-- Pac-Man at an appetite in an accessible interval lands in the corresponding side. -/
theorem accessible_pacPoint_mem_side {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d)
    {h : I} (hh : (h : ℝ) ∈ Ioc a (a + d)) : T.pacPoint h ∈ side b L := by
  have hu0 : 0 < (h : ℝ) - a := sub_pos.mpr hh.1
  have hud : (h : ℝ) - a ≤ d := by linarith [hh.2]
  have hstate := hacc.hstate ((h : ℝ) - a) hu0 hud
  have hh_eq : a + ((h : ℝ) - a) = (h : ℝ) := by ring
  rw [hh_eq] at hstate
  have h0 : 0 ≤ (h : ℝ) := by linarith [hacc.ha, hh.1.le]
  have h1 : (h : ℝ) ≤ 1 := by linarith [hacc.had, hh.2]
  have hclosed : IsClosed (side b L) := side_closed hT.tree hacc.hbL
  have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
    pacState_tendsto_B hT h0 h1
  refine hclosed.mem_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hsub := pacState_remaining_side_subset_of_le hT h0 h1 (i := k) (k := n) hn
  have hBk : (T.pacState (h : ℝ) k).B = b := hstate.1
  have hLk : (T.pacState (h : ℝ) k).L = L := hstate.2.1
  rw [hBk, hLk] at hsub
  exact hsub (mem_insert_iff.mpr (Or.inl rfl))

/-- At an active record step `k ≥ 1`, appetites in `(S_{k-1}, S_k]` land in
`side B_k L_{k-1}`. -/
theorem pacPoint_mem_side_of_record_step {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N k : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    (hkN : k < N) (hk : 1 ≤ k)
    {h : I} (hh : (h : ℝ) ∈ Ioc (recordPrefixSum T x (k - 1)) (recordPrefixSum T x k)) :
    T.pacPoint h ∈ side (T.recordState x k).B (T.recordState x (k - 1)).L := by
  have hkpred : k - 1 < N := by omega
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hact : (T.recordState x (k - 1)).stopped = false := hstop.2 (k - 1) hkpred
  have hactK : (T.recordState x k).stopped = false := hstop.2 k hkN
  have invk := recordState_inv_of_not_stopped hT x (k - 1) hact
  have invK := recordState_inv_of_not_stopped hT x k hactK
  set B0 := (T.recordState x (k - 1)).B
  set L0 := (T.recordState x (k - 1)).L
  set Bk := (T.recordState x k).B
  have hBk_eq : Bk = meet B0 x L0 := by
    have h := recordState_succ_B_of_not_stopped T x hact
    rw [hk1] at h
    exact h
  have hBk_mem : Bk ∈ RealTree.segment B0 L0 := by
    rw [hBk_eq]
    exact meet_mem_right hT.tree _ _ _
  have hB0_lt_Bk : IsStrictAncestor T.root B0 Bk := by
    simpa [B0, Bk] using invK.hstep (k - 1) (by omega)
  have hBk_branch : IsBranchpoint Bk := invK.hBbranch (by omega)
  have hBk_anc_L0 : IsAncestor T.root Bk L0 :=
    mem_segment_of_mem_segment_right invk.hBL hBk_mem
  have hBk_lt_L0 : IsStrictAncestor T.root Bk L0 := by
    refine ⟨hBk_anc_L0, ?_⟩
    intro hEq
    exact isLeaf_not_isBranchpoint hT (hEq ▸ invk.hLleaf) hBk_branch
  have hSk : recordPrefixSum T x k = recordPrefixSum T x (k - 1) + T.mass (side Bk L0) := by
    rw [← hk1, recordPrefixSum_succ]
    congr 1
    rw [recordState_succ_meal_toReal_eq (T := T) (x := x) hact, hk1]
  have hacc := accessible_recordState_of_lt hT hstop hx (k := k - 1) hkpred
  set S0 := recordPrefixSum T x (k - 1)
  set u := (h : ℝ) - S0
  set mk := T.mass (side Bk L0)
  have hu0 : 0 < u := sub_pos.mpr hh.1
  have hu_le_m : u ≤ mk := by
    have : (h : ℝ) ≤ recordPrefixSum T x k := hh.2
    linarith [hSk]
  have hmk_le_desc : mk ≤ T.mass (descendants T.root Bk) :=
    mass_mono T (side_subset_descendants hT.tree hBk_anc_L0)
  have hmk_le_d : mk ≤ T.mass (side B0 L0) :=
    le_trans hmk_le_desc (le_of_lt (mass_descendants_lt_mass_side hT hB0_lt_Bk hBk_anc_L0))
  have hu_le_d : u ≤ T.mass (side B0 L0) := le_trans hu_le_m hmk_le_d
  have hstate := hacc.hstate u hu0 hu_le_d
  have hh_eq : S0 + u = (h : ℝ) := by dsimp [u]; ring
  rw [hh_eq] at hstate
  have hBk' : (T.pacState (h : ℝ) (k - 1)).B = B0 := hstate.1
  have hLk' : (T.pacState (h : ℝ) (k - 1)).L = L0 := hstate.2.1
  have hHk' : (T.pacState (h : ℝ) (k - 1)).H = u := hstate.2.2.1
  have hact_pred : (T.pacState (h : ℝ) (k - 1)).stopped = false := hstate.2.2.2
  have h0 : 0 ≤ (h : ℝ) := by linarith [hacc.ha, hh.1.le]
  have h1 : (h : ℝ) ≤ 1 := by
    have hle1 : (h : ℝ) ≤ S0 + mk := by
      have : (h : ℝ) ≤ recordPrefixSum T x k := hh.2
      linarith [hSk]
    have hle2 : S0 + mk ≤ 1 := by
      have had := hacc.had
      linarith
    linarith
  set z := T.firstCrossing B0 L0 u
  have hz_seg : z ∈ RealTree.segment B0 L0 := firstCrossing_mem_segment hT B0 L0 hu0.le
  have hz_p : T.mass (side z L0) ≤ u := firstCrossing_mass_le hT B0 L0 hu0.le
  have hz_BkL : z ∈ RealTree.segment Bk L0 := by
    have hsplit := segment_split hT.tree hBk_mem
    have hz' : z ∈ RealTree.segment B0 Bk ∪ RealTree.segment Bk L0 := by
      have := hz_seg
      rwa [hsplit] at this
    rcases hz' with hzB | hzL
    · by_cases hzeq : z = Bk
      · rw [hzeq]
        exact RealTree.left_mem_segment Bk L0
      · exfalso
        have hstrict : IsStrictAncestor T.root z Bk :=
          ⟨mem_segment_of_mem_segment_right hB0_lt_Bk.1 hzB, hzeq⟩
        have hlt := crossingUpper_lt_crossingLower_of_isStrictAncestor hT invk.hBL hz_seg hBk_mem hstrict
        have hle := crossingLower_le_crossingUpper hT (b := B0) hBk_anc_L0
        have hpz : T.crossingLower L0 z = T.mass (side z L0) := rfl
        have hpx : T.crossingLower L0 Bk = mk := rfl
        rw [hpz] at hlt
        rw [hpx] at hle
        linarith
    · exact hzL
  have hz_side : z ∈ side Bk L0 := segment_subset_side hT.tree hz_BkL
  have hBk_pac : (T.pacState (h : ℝ) k).B = z := by
    have h := pacState_succ_B (T := T) (h := (h : ℝ)) (n := k - 1) hact_pred
    rw [hk1] at h
    rw [h, hBk', hLk', hHk']
  by_cases hstopk : (T.pacState (h : ℝ) k).stopped = true
  · rw [T.pacPoint_of_stopped h k hstopk, hBk_pac]
    exact hz_side
  · have hactk : (T.pacState (h : ℝ) k).stopped = false := Bool.eq_false_of_not_eq_true hstopk
    have hzBk : z ≠ Bk := by
      intro hEq
      have hfc : T.firstCrossing B0 L0 u = Bk := hEq
      have hmk_le : mk ≤ u := by
        change T.mass (side Bk L0) ≤ u
        rw [← hfc]
        exact hz_p
      have hsub : (T.pacState (h : ℝ) (k - 1)).H -
          ((T.ν : Measure X) (side (T.firstCrossing (T.pacState (h : ℝ) (k - 1)).B
            (T.pacState (h : ℝ) (k - 1)).L (T.pacState (h : ℝ) (k - 1)).H)
            (T.pacState (h : ℝ) (k - 1)).L)).toReal = 0 := by
        rw [hBk', hLk', hHk']
        rw [show T.firstCrossing B0 L0 u = Bk from hEq]
        have hmass : ((T.ν : Measure X) (side Bk L0)).toReal = mk :=
          (mass_eq_toReal (T := T) (side Bk L0)).symm
        rw [hmass]
        linarith [hu_le_m]
      have hst := (pacState_succ_stopped_iff hact_pred).mpr hsub
      rw [hk1] at hst
      rw [hactk] at hst
      exact Bool.noConfusion hst
    have hBkz : IsStrictAncestor T.root Bk z :=
      ⟨mem_segment_of_mem_segment_left_of_mid hBk_anc_L0 hz_BkL, hzBk.symm⟩
    have hzL0 : IsAncestor T.root z L0 :=
      mem_segment_of_mem_segment_right hBk_anc_L0 hz_BkL
    have hLN_side : (T.pacState (h : ℝ) k).L ∈ side Bk L0 := by
      have hactk' : (T.pacState (h : ℝ) (k - 1 + 1)).stopped = false := by
        rwa [hk1]
      have hmem_opp := pacState_succ_L_mem_oppSide hT h0 h1 (n := k - 1) hact_pred hactk'
      rw [hk1, hBk_pac, hLk'] at hmem_opp
      have hdesc : (T.pacState (h : ℝ) k).L ∈ descendants T.root z :=
        oppSide_subset_descendants T.root z L0 hmem_opp.1
      exact (descendants_subset_side_of_isStrictAncestor hT.tree hBkz hzL0) hdesc
    have hzLN : IsAncestor T.root z (T.pacState (h : ℝ) k).L := by
      have h := ((pacState_good hT h0 h1 k).hactive hactk).1
      rwa [hBk_pac] at h
    have hsub_side : side z (T.pacState (h : ℝ) k).L ⊆ side Bk L0 :=
      side_subset_side_of_isAncestor_of_mem_side hT.tree hBkz.1 hzLN hLN_side
    have hclosed := side_closed hT.tree hBk_lt_L0
    have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
      pacState_tendsto_B hT h0 h1
    refine hclosed.mem_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hsub := pacState_remaining_side_subset_of_le hT h0 h1 (i := k) (k := n) hn
    rw [hBk_pac] at hsub
    exact hsub_side (hsub (mem_insert_iff.mpr (Or.inl rfl)))

/-- At the last record step of a non-leaf `x`, appetites in `(S_{N-1}, S_N]` land in
`side x L_{N-1}`. -/
theorem pacPoint_mem_side_of_record_last {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {h : I} (hh : (h : ℝ) ∈ Ioc (recordPrefixSum T x (N - 1)) (recordPrefixSum T x N)) :
    T.pacPoint h ∈ side x (T.recordState x (N - 1)).L := by
  have hNpos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have h1 := hstop.1
    rw [hN0] at h1
    simp at h1
  have hk : N - 1 < N := by omega
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  have invk := recordState_inv_of_not_stopped hT x (N - 1) hact
  have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hBNmeet : x = meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L := by
    have h := recordState_succ_B_of_not_stopped T x hact
    rw [hk1, hBN] at h
    exact h
  have hxmem : x ∈ RealTree.segment (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L := by
    have h := meet_mem_right hT.tree (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L
    rwa [← hBNmeet] at h
  have hxL : IsAncestor T.root x (T.recordState x (N - 1)).L :=
    mem_segment_of_mem_segment_right invk.hBL hxmem
  have hLleaf : RealTree.IsLeaf (T.recordState x (N - 1)).L := invk.hLleaf
  have hB0x : IsStrictAncestor T.root (T.recordState x (N - 1)).B x := by
    refine ⟨invk.hBx, ?_⟩
    intro hEq
    by_cases hN1 : N = 1
    · have h0 : N - 1 = 0 := by omega
      rw [h0] at hEq
      simp only [RoutedTree.recordState_zero_B] at hEq
      exact hx (hEq ▸ isLeaf_root hT)
    · exact (invk.hBne (by omega)) hEq
  have hxL_strict : IsStrictAncestor T.root x (T.recordState x (N - 1)).L := by
    refine ⟨hxL, ?_⟩
    intro hEq
    exact hx (hEq ▸ hLleaf)
  have hacc := accessible_recordState_of_lt hT hstop hx hk
  set B0 := (T.recordState x (N - 1)).B
  set L0 := (T.recordState x (N - 1)).L
  set S0 := recordPrefixSum T x (N - 1)
  set u := (h : ℝ) - S0
  have hSN : recordPrefixSum T x N = S0 + T.mass (side x L0) := by
    rw [← hk1, recordPrefixSum_succ]
    congr 1
    rw [recordState_succ_meal_toReal_eq (T := T) (x := x) hact, hk1, hBN]
  have hu0 : 0 < u := sub_pos.mpr hh.1
  have hu_le_m : u ≤ T.mass (side x L0) := by
    have : (h : ℝ) ≤ recordPrefixSum T x N := hh.2
    linarith [hSN]
  have hu_le_d : u ≤ T.mass (side B0 L0) := by
    refine le_trans hu_le_m ?_
    refine le_trans (mass_mono T (side_subset_descendants hT.tree hxL)) ?_
    exact le_of_lt (mass_descendants_lt_mass_side hT hB0x hxL)
  have hstate := hacc.hstate u hu0 hu_le_d
  have hh_eq : S0 + u = (h : ℝ) := by dsimp [u]; ring
  rw [hh_eq] at hstate
  have hBk : (T.pacState (h : ℝ) (N - 1)).B = B0 := hstate.1
  have hLk : (T.pacState (h : ℝ) (N - 1)).L = L0 := hstate.2.1
  have hHk : (T.pacState (h : ℝ) (N - 1)).H = u := hstate.2.2.1
  have hactk : (T.pacState (h : ℝ) (N - 1)).stopped = false := hstate.2.2.2
  have h0 : 0 ≤ (h : ℝ) := by linarith [hacc.ha, hh.1.le]
  have h1 : (h : ℝ) ≤ 1 := by
    have hle1 : (h : ℝ) ≤ S0 + T.mass (side x L0) := by
      have : (h : ℝ) ≤ recordPrefixSum T x N := hh.2
      linarith [hSN]
    have hle2 : S0 + T.mass (side x L0) ≤ 1 := by
      have := hacc.had
      have hlt := mass_mono T (side_subset_descendants hT.tree hxL)
      have hlt2 := le_of_lt (mass_descendants_lt_mass_side hT hB0x hxL)
      linarith
    linarith
  set z := T.firstCrossing B0 L0 u
  have hz_seg : z ∈ RealTree.segment B0 L0 := firstCrossing_mem_segment hT B0 L0 hu0.le
  have hz_p : T.mass (side z L0) ≤ u := firstCrossing_mass_le hT B0 L0 hu0.le
  have hpx_le_qx : T.mass (side x L0) ≤ T.crossingUpper B0 L0 x := by
    rw [crossingUpper_of_ne hB0x.2.symm]
    exact mass_mono T (side_subset_descendants hT.tree hxL)
  have hz_xL : z ∈ RealTree.segment x L0 := by
    have hsplit := segment_split hT.tree hxmem
    have hz' : z ∈ RealTree.segment B0 x ∪ RealTree.segment x L0 := by
      have := hz_seg
      rwa [hsplit] at this
    rcases hz' with hzx | hzxL
    · by_cases hzeqx : z = x
      · rw [hzeqx]
        exact RealTree.left_mem_segment x L0
      · exfalso
        have hstrict : IsStrictAncestor T.root z x := by
          refine ⟨mem_segment_of_mem_segment_right invk.hBx hzx, hzeqx⟩
        have hlt := crossingUpper_lt_crossingLower_of_isStrictAncestor hT invk.hBL hz_seg hxmem hstrict
        have hle := crossingLower_le_crossingUpper hT (b := B0) hxL
        have hpz : T.crossingLower L0 z = T.mass (side z L0) := rfl
        have hpx : T.crossingLower L0 x = T.mass (side x L0) := rfl
        rw [hpz] at hlt
        rw [hpx] at hle
        linarith
    · exact hzxL
  have hz_side : z ∈ side x L0 := segment_subset_side hT.tree hz_xL
  have hBN_pac : (T.pacState (h : ℝ) N).B = z := by
    have h := pacState_succ_B (T := T) (h := (h : ℝ)) (n := N - 1) hactk
    rw [hk1] at h
    rw [h, hBk, hLk, hHk]
  by_cases hstopN : (T.pacState (h : ℝ) N).stopped = true
  · rw [T.pacPoint_of_stopped h N hstopN, hBN_pac]
    exact hz_side
  · have hactN : (T.pacState (h : ℝ) N).stopped = false := Bool.eq_false_of_not_eq_true hstopN
    have hzx : z ≠ x := by
      intro hEq
      have hfc : T.firstCrossing B0 L0 u = x := hEq
      have hpx_le : T.mass (side x L0) ≤ u := by
        rw [← hfc]; exact hz_p
      have hsub : (T.pacState (h : ℝ) (N - 1)).H -
          ((T.ν : Measure X) (side (T.firstCrossing (T.pacState (h : ℝ) (N - 1)).B
            (T.pacState (h : ℝ) (N - 1)).L (T.pacState (h : ℝ) (N - 1)).H)
            (T.pacState (h : ℝ) (N - 1)).L)).toReal = 0 := by
        rw [hBk, hLk, hHk]
        rw [show T.firstCrossing B0 L0 u = x from hEq]
        have hmass : ((T.ν : Measure X) (side x L0)).toReal = T.mass (side x L0) :=
          (mass_eq_toReal (T := T) (side x L0)).symm
        rw [hmass]
        linarith [hu_le_m]
      have hst := (pacState_succ_stopped_iff hactk).mpr hsub
      rw [hk1] at hst
      rw [hactN] at hst
      exact Bool.noConfusion hst
    have hxz : IsStrictAncestor T.root x z :=
      ⟨mem_segment_of_mem_segment_left_of_mid hxL hz_xL, hzx.symm⟩
    have hzL0 : IsAncestor T.root z L0 :=
      mem_segment_of_mem_segment_right hxL hz_xL
    have hLN_side : (T.pacState (h : ℝ) N).L ∈ side x L0 := by
      have hactN' : (T.pacState (h : ℝ) (N - 1 + 1)).stopped = false := by
        rwa [hk1]
      have hmem_opp := pacState_succ_L_mem_oppSide hT h0 h1 (n := N - 1) hactk hactN'
      rw [hk1] at hmem_opp
      rw [hBN_pac, hLk] at hmem_opp
      have hdesc : (T.pacState (h : ℝ) N).L ∈ descendants T.root z :=
        oppSide_subset_descendants T.root z L0 hmem_opp.1
      exact (descendants_subset_side_of_isStrictAncestor hT.tree hxz hzL0) hdesc
    have hzLN : IsAncestor T.root z (T.pacState (h : ℝ) N).L := by
      have h := ((pacState_good hT h0 h1 N).hactive hactN).1
      rwa [hBN_pac] at h
    have hsub_side : side z (T.pacState (h : ℝ) N).L ⊆ side x L0 :=
      side_subset_side_of_isAncestor_of_mem_side hT.tree hxz.1 hzLN hLN_side
    have hclosed := side_closed hT.tree hxL_strict
    have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
      pacState_tendsto_B hT h0 h1
    refine hclosed.mem_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsub := pacState_remaining_side_subset_of_le hT h0 h1 (i := N) (k := n) hn
    rw [hBN_pac] at hsub
    exact hsub_side (hsub (mem_insert_iff.mpr (Or.inl rfl)))

/-! ## Infinite-record replay and surjectivity -/

/-- If the record of `y` is active at `N` and `b = B_N(y)` is a branchpoint, then the record
of `b` cannot stop before `N`. -/
theorem le_of_recordStopsAt_branchpoint_of_active {T : RoutedTree X} (hT : T.IsGood)
    {y b : X} {N M : ℕ} (_hN : 1 ≤ N)
    (hb_eq : b = (T.recordState y N).B) (hbbranch : IsBranchpoint b)
    (hbx : IsAncestor T.root b y)
    (hactN : (T.recordState y N).stopped = false)
    (hM : RecordStopsAt T b M) :
    N ≤ M := by
  by_contra hlt
  have hMN' : M < N := by omega
  have hMpos : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    have h1 := hM.1
    rw [hM0] at h1
    simp at h1
  have hMpred : M - 1 < M := by omega
  have hMpred_eq : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
  have hact_le : ∀ k ≤ N, (T.recordState y k).stopped = false := by
    intro k hk
    by_contra hfalse
    have htrue : (T.recordState y k).stopped = true := Bool.eq_true_of_not_eq_false hfalse
    have hstopN : (T.recordState y N).stopped = true := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd]
      cases d with
      | zero => simpa using htrue
      | succ d =>
        have h := congrArg (fun s : RecordState X => s.stopped)
          (T.recordState_stopped_add_one y k htrue d)
        simpa [htrue, Nat.add_assoc] using h
    rw [hactN] at hstopN
    exact Bool.noConfusion hstopN
  have hactb : (T.recordState b (M - 1)).stopped = false := hM.2 (M - 1) hMpred
  have hacty : (T.recordState y (M - 1)).stopped = false := hact_le (M - 1) (by omega)
  have heqprev : T.recordState b (M - 1) = T.recordState y (M - 1) :=
    (recordState_eq_before_stop hT hbbranch hbx hM.2 (M - 1) hMpred).1
  have hBMb : (T.recordState b M).B = b := recordState_B_eq_of_stopped hM.1 hM.2
  have hmeetb : meet (T.recordState b (M - 1)).B b (T.recordState b (M - 1)).L = b := by
    have h := recordState_succ_B_of_not_stopped T b hactb
    rw [hMpred_eq] at h
    rw [← h, hBMb]
  have hmeety : meet (T.recordState b (M - 1)).B y (T.recordState b (M - 1)).L =
      (T.recordState y M).B := by
    have h := recordState_succ_B_of_not_stopped T y hacty
    rw [hMpred_eq] at h
    rw [← heqprev] at h
    exact h.symm
  have hb_seg : b ∈ RealTree.segment (T.recordState b (M - 1)).B
      (T.recordState b (M - 1)).L := by
    have h := meet_mem_right hT.tree (T.recordState b (M - 1)).B b (T.recordState b (M - 1)).L
    rwa [hmeetb] at h
  have hBM_seg : (T.recordState y M).B ∈ RealTree.segment
      (T.recordState b (M - 1)).B (T.recordState b (M - 1)).L := by
    have h := meet_mem_right hT.tree (T.recordState b (M - 1)).B y (T.recordState b (M - 1)).L
    rwa [hmeety] at h
  have hinvN := recordState_inv_of_not_stopped hT y N hactN
  have hinvM := recordState_inv_of_not_stopped hT y M (hact_le M (by omega))
  have hBM_anc_b : IsAncestor T.root (T.recordState y M).B b := by
    have h := (hinvN.hstep M hMN').1
    rwa [← hb_eq] at h
  have hBM_strict_b : IsStrictAncestor T.root (T.recordState y M).B b := by
    have h := hinvN.hstep M hMN'
    rwa [← hb_eq] at h
  have hbranchM : IsBranchpoint (T.recordState y M).B := hinvM.hBbranch (by omega)
  have hLprev_leaf : RealTree.IsLeaf (T.recordState b (M - 1)).L :=
    (recordState_inv_of_not_stopped hT b (M - 1) hactb).hLleaf
  have hBM_Bprev_anc : IsAncestor T.root (T.recordState b (M - 1)).B (T.recordState y M).B := by
    have h := (hinvM.hstep (M - 1) (by omega)).1
    rwa [← heqprev] at h
  have hm_seg_r0b : (T.recordState y M).B ∈ RealTree.segment
      (T.recordState b (M - 1)).B b :=
    mem_segment_of_isAncestor_trans hBM_Bprev_anc hBM_anc_b
  have hb_seg_BM : b ∈ RealTree.segment (T.recordState y M).B
      (T.recordState b (M - 1)).L := by
    have h1 := RealTree.mem_segment_iff.mp hb_seg
    have h2 := RealTree.mem_segment_iff.mp hBM_seg
    have h3 := RealTree.mem_segment_iff.mp hm_seg_r0b
    rw [RealTree.mem_segment_iff]
    linarith [h1, h2, h3]
  have hb_side_prev : b ∈ side (T.recordState y M).B (T.recordState b (M - 1)).L := by
    rw [mem_side_iff hT.tree]
    right
    intro hmem
    exact hBM_strict_b.2 (eq_of_mem_segment_swap hmem hb_seg_BM)
  have hb_side_cur : b ∈ side (T.recordState y M).B (T.recordState y M).L :=
    mem_side_of_isAncestor_of_mem_side hT.tree hBM_strict_b hbx hinvM.hxside
  have hBM_ne_root : (T.recordState y M).B ≠ T.root :=
    fun h => PacManExhaustion.root_not_isBranchpoint hT (h ▸ hbranchM)
  have invYm := recordState_inv_of_not_stopped hT y (M - 1) hacty
  have hmeety_root : meet T.root y (T.recordState y (M - 1)).L =
      (T.recordState y M).B := by
    rw [← meet_rebase hT.tree invYm.hBx invYm.hBL]
    have h := hmeety
    rw [heqprev] at h
    exact h
  have hBM_Lprev : IsStrictAncestor T.root (T.recordState y M).B
      (T.recordState b (M - 1)).L := by
    have hanc : IsAncestor T.root (T.recordState y M).B
        (T.recordState b (M - 1)).L := by
      have h := meet_le_right hT.tree T.root y (T.recordState y (M - 1)).L
      rw [hmeety_root, ← heqprev] at h
      exact h
    refine ⟨hanc, ?_⟩
    intro hEq
    have hbr : IsBranchpoint (T.recordState b (M - 1)).L := by
      rw [← hEq]; exact hbranchM
    exact isLeaf_not_isBranchpoint hT hLprev_leaf hbr
  have hmeet_y : meet (T.recordState y (M - 1)).B y (T.recordState y (M - 1)).L =
      (T.recordState y M).B := by
    have h := recordState_succ_B_of_not_stopped T y hacty
    rw [hMpred_eq] at h
    exact h.symm
  have hLM_eq : (T.recordState y M).L =
      T.Λ (oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L) := by
    have hstep := recordState_succ_L_eq_Λ_of_isBranchpoint T y hacty (by
      rw [hmeet_y]; exact hbranchM)
    rw [hMpred_eq] at hstep
    rw [hstep, hmeet_y, ← heqprev]
  have hLM_mem_opp : (T.recordState y M).L ∈
      oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L \
        {(T.recordState y M).B} := by
    rw [hLM_eq]
    exact (hT.side_image (T.recordState y M).B (T.recordState b (M - 1)).L
      hbranchM hBM_Lprev).2.2.1
  have hsep : (T.recordState y M).L ∉ side (T.recordState y M).B
      (T.recordState b (M - 1)).L := by
    intro hside
    have hmem := hLM_mem_opp
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
    rcases hmem with hEq | ⟨_, hnot⟩
    · exact hLM_mem_opp.2 hEq
    · exact hnot hside
  have hBM_LM : IsStrictAncestor T.root (T.recordState y M).B (T.recordState y M).L :=
    hinvM.hBLstrict (by omega)
  have hoppeq : oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L =
      side (T.recordState y M).B (T.recordState y M).L :=
    oppSide_eq_side hT.tree hT.binary hBM_ne_root hbranchM hBM_Lprev hBM_LM hsep
  have hb_opp : b ∈ oppSide T.root (T.recordState y M).B (T.recordState b (M - 1)).L := by
    rw [hoppeq]
    exact hb_side_cur
  simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hb_opp
  rcases hb_opp with hEq | ⟨_, hnot⟩
  · exact hBM_strict_b.2 hEq.symm
  · exact hnot hb_side_prev

/-- For an infinite record, the crossing fibre at the record position `B_{k+1}` contains the
remaining appetite `h₁(y) - S_k`. -/
theorem record_crossing_bounds_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) (k : ℕ) :
    T.crossingLower (T.recordState y k).L (T.recordState y (k + 1)).B ≤
        T.h₁ y - recordPrefixSum T y k ∧
      T.h₁ y - recordPrefixSum T y k ≤
        T.crossingUpper (T.recordState y k).B (T.recordState y k).L
          (T.recordState y (k + 1)).B := by
  set Bk := (T.recordState y k).B
  set Lk := (T.recordState y k).L
  set Bk1 := (T.recordState y (k + 1)).B
  have hmove : Tendsto (fun N : ℕ => recordPrefixSum T y N - recordPrefixSum T y k)
      atTop (𝓝 (T.h₁ y - recordPrefixSum T y k)) :=
    (recordPrefixSum_tendsto_h₁ hT htop).sub tendsto_const_nhds
  have hbound : ∀ N ≥ k + 2,
      T.crossingLower Lk Bk1 ≤ recordPrefixSum T y N - recordPrefixSum T y k ∧
        recordPrefixSum T y N - recordPrefixSum T y k ≤
          T.crossingUpper Bk Lk Bk1 := by
    intro N hNge
    set b := (T.recordState y N).B
    have hN1 : 1 ≤ N := by omega
    obtain ⟨hstop, hBLmeal, hh₁⟩ :=
      recordStopsAt_recordState_of_recordLength_eq_top hT htop hN1
    have hb : IsBranchpoint b :=
      (recordState_inv_of_recordLength_eq_top hT htop N).hBbranch (by omega)
    have hI := h₁_mem_I_of_not_isLeaf hT hstop (fun h => isLeaf_not_isBranchpoint hT h hb)
    have hklt : k < N := by omega
    have hk1lt : k + 1 < N := by omega
    obtain ⟨hBk, hLk, hmealk, hstopk, hHk⟩ :=
      pacState_h₁_eq_recordState_of_lt hT hstop hb hklt
    have hBk1 := pacState_h₁_eq_recordState_of_lt hT hstop hb hk1lt
    have hBk_y : (T.pacState (T.h₁ b) k).B = Bk :=
      hBk.trans (hBLmeal k (by omega)).1
    have hLk_y : (T.pacState (T.h₁ b) k).L = Lk :=
      hLk.trans (hBLmeal k (by omega)).2.1
    have hS_eq : recordPrefixSum T b k = recordPrefixSum T y k := by
      rw [recordPrefixSum, recordPrefixSum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i < k := Finset.mem_range.mp hi
      exact congrArg ENNReal.toReal (hBLmeal (i + 1) (by omega)).2.2
    have hact : (T.pacState (T.h₁ b) k).stopped = false := by
      rw [hstopk]
      exact hstop.2 k hklt
    have hfc_y : T.firstCrossing Bk Lk (T.h₁ b - recordPrefixSum T y k) = Bk1 := by
      have h := pacState_succ_B hact
      rw [hBk_y, hLk_y, hHk, recordRemainder, hS_eq] at h
      rw [← h]
      exact hBk1.1.trans (hBLmeal (k + 1) (by omega)).1
    have hbL : IsAncestor T.root Bk Lk :=
      (recordState_inv_of_recordLength_eq_top hT htop k).hBL
    have hxmem : Bk1 ∈ RealTree.segment Bk Lk := by
      have hactrec : (T.recordState y k).stopped = false :=
        recordState_stopped_eq_false_of_recordLength_eq_top htop k
      have h := meet_mem_right hT.tree (T.recordState y k).B y (T.recordState y k).L
      rw [← recordState_succ_B_of_not_stopped T y hactrec] at h
      exact h
    have hu0 : 0 ≤ T.h₁ b - recordPrefixSum T y k := by
      have h := (pacState_good hT hI.1 hI.2 k).hH0
      rwa [hHk, recordRemainder, hS_eq] at h
    have hu1 : T.h₁ b - recordPrefixSum T y k ≤ T.mass (side Bk Lk) := by
      have h := (pacState_good hT hI.1 hI.2 k).hHle hact
      rw [hBk_y, hLk_y, hHk, recordRemainder, hS_eq] at h
      exact h
    have hbnd := (firstCrossing_eq_iff hT hbL hxmem hu0 hu1).mp hfc_y
    rw [hh₁] at hbnd
    exact hbnd
  refine ⟨ge_of_tendsto hmove ?_, le_of_tendsto hmove ?_⟩
  · filter_upwards [eventually_ge_atTop (k + 2)] with N hNge
    exact (hbound N hNge).1
  · filter_upwards [eventually_ge_atTop (k + 2)] with N hNge
    exact (hbound N hNge).2

/-- For an infinite record, Pac-Man at appetite `h₁(y)` follows the record of `y` forever. -/
theorem pacState_at_h₁_eq_recordState_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) :
    ∀ n : ℕ,
      (T.pacState (T.h₁ y) n).B = (T.recordState y n).B ∧
      (T.pacState (T.h₁ y) n).L = (T.recordState y n).L ∧
      (T.pacState (T.h₁ y) n).stopped = false ∧
      (T.pacState (T.h₁ y) n).H = T.h₁ y - recordPrefixSum T y n := by
  intro n
  induction n with
  | zero =>
      simp [RoutedTree.pacState_zero, recordPrefixSum]
  | succ n ih =>
      rcases ih with ⟨hB, hL, hstop, hH⟩
      have hact : (T.pacState (T.h₁ y) n).stopped = false := hstop
      have hactrec : (T.recordState y n).stopped = false :=
        recordState_stopped_eq_false_of_recordLength_eq_top htop n
      have hinv := recordState_inv_of_recordLength_eq_top hT htop n
      set Bn := (T.recordState y n).B
      set Ln := (T.recordState y n).L
      set Bn1 := (T.recordState y (n + 1)).B
      have hmeet : Bn1 = meet Bn y Ln := by
        have h := recordState_succ_B_of_not_stopped T y hactrec
        simpa [Bn, Bn1, Ln] using h
      have hbranch1 : IsBranchpoint Bn1 :=
        (recordState_inv_of_recordLength_eq_top hT htop (n + 1)).hBbranch (by omega)
      have hbn1_ne : Bn1 ≠ Bn := by
        have hyne : Bn ≠ y := recordState_B_ne_of_recordLength_eq_top hT htop n
        have hnotseg : Bn ∉ RealTree.segment y Ln := by
          rcases (mem_side_iff hT.tree Bn Ln y).mp hinv.hxside with h | h
          · exact (hyne h.symm).elim
          · exact h
        intro hEq
        have hmem : meet Bn y Ln ∈ RealTree.segment y Ln :=
          meet_mem_segment_xy hT.tree Bn y Ln
        rw [← hmeet, hEq] at hmem
        exact hnotseg hmem
      have hB1_anc : IsAncestor T.root Bn Bn1 := by
        rw [hmeet]
        exact mem_segment_of_mem_segment_left_of_mid hinv.hBx
          (meet_mem_left hT.tree Bn y Ln)
      have hstrict : IsStrictAncestor T.root Bn Bn1 :=
        ⟨hB1_anc, fun h => hbn1_ne h.symm⟩
      have hxmem : Bn1 ∈ RealTree.segment Bn Ln := by
        rw [hmeet]
        exact meet_mem_right hT.tree Bn y Ln
      have hBn1_Ln : IsAncestor T.root Bn1 Ln :=
        mem_segment_of_mem_segment_right hinv.hBL hxmem
      have hbounds := record_crossing_bounds_of_recordLength_eq_top hT htop n
      have hbounds' : T.crossingLower Ln Bn1 ≤ T.h₁ y - recordPrefixSum T y n ∧
          T.h₁ y - recordPrefixSum T y n ≤ T.crossingUpper Bn Ln Bn1 := hbounds
      have hu0 : 0 ≤ T.h₁ y - recordPrefixSum T y n :=
        le_trans (mass_nonneg T _) hbounds'.1
      have hu1 : T.h₁ y - recordPrefixSum T y n ≤ T.mass (side Bn Ln) := by
        have hle : T.crossingUpper Bn Ln Bn1 ≤ T.mass (side Bn Ln) := by
          rw [crossingUpper_of_ne hbn1_ne]
          exact mass_mono T (descendants_subset_side_of_isStrictAncestor hT.tree hstrict hBn1_Ln)
        exact le_trans hbounds'.2 hle
      have hfc : T.firstCrossing Bn Ln (T.h₁ y - recordPrefixSum T y n) = Bn1 :=
        (firstCrossing_eq_iff hT hinv.hBL hxmem hu0 hu1).mpr hbounds'
      have hm : ((T.ν : Measure X) (side Bn1 Ln)).toReal =
          (T.recordState y (n + 1)).meal.toReal := by
        rw [recordState_succ_meal_toReal_eq (T := T) (x := y) (k := n) hactrec]
        exact (mass_eq_toReal (T := T) (side Bn1 Ln)).symm
      have hHsub : T.h₁ y - recordPrefixSum T y n -
          ((T.ν : Measure X) (side Bn1 Ln)).toReal =
          T.h₁ y - recordPrefixSum T y (n + 1) := by
        rw [hm, recordPrefixSum_succ]
        ring
      have hHne : T.h₁ y - recordPrefixSum T y (n + 1) ≠ 0 := by
        have hlt := recordPrefixSum_lt_h₁ hT htop (n + 1)
        linarith
      have hstep : T.pacState (T.h₁ y) (n + 1) =
          ⟨Bn1, T.Λ (oppSide T.root Bn1 Ln), T.h₁ y - recordPrefixSum T y (n + 1),
            (T.ν : Measure X) (side Bn1 Ln), false⟩ := by
        rw [RoutedTree.pacState_succ, RoutedTree.pacStep_of_not_stopped (T := T) _ hact]
        simp only [hB, hL, hH, hfc]
        rw [hHsub]
        simp [hHne]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep]
      · rw [hstep]
        symm
        rw [recordState_succ_L_eq_Λ_of_isBranchpoint T y hactrec (hmeet ▸ hbranch1)]
        rw [← hmeet]
      · rw [hstep]
      · rw [hstep]

/-- For an infinite record, Pac-Man at appetite `h₁(y)` lands at `y`. -/
theorem pacPoint_h₁_eq_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) (hI : T.h₁ y ∈ Icc (0 : ℝ) 1) :
    T.pacPoint ⟨T.h₁ y, hI⟩ = y := by
  have htraj := pacState_at_h₁_eq_recordState_of_recordLength_eq_top hT htop
  have hrec : Tendsto (fun n => (T.recordState y n).B) atTop (𝓝 y) :=
    (hT.isLeaf_and_tendsto_of_recordLength_eq_top y htop).2
  have htend : Tendsto (fun n => (T.pacState (T.h₁ y) n).B) atTop (𝓝 y) := by
    refine hrec.congr (fun n => ?_)
    exact (htraj n).1.symm
  exact T.pacPoint_of_tendsto ⟨T.h₁ y, hI⟩ y htend

/-- A non-root leaf with finite record sequence is a target leaf. -/
theorem mem_targetLeaves_of_isLeaf_of_ne_root_of_recordLength_ne_top {T : RoutedTree X}
    (hT : T.IsGood) {y : X} (hyleaf : RealTree.IsLeaf y) (hyroot : y ≠ T.root)
    (hne : T.recordLength y ≠ ⊤) : y ∈ T.targetLeaves := by
  have hex := exists_recordState_stopped_of_recordLength_ne_top hne
  let N := Nat.find hex
  have hstop : RecordStopsAt T y N := recordStopsAt_natFind hex
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 := hstop.1
    rw [h0] at h1
    simp at h1
  have hNpos : 1 ≤ N := by omega
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  have hactprev : (T.recordState y (N - 1)).stopped = false := hstop.2 (N - 1) (by omega)
  have hBN : (T.recordState y N).B = y := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hy_seg : y ∈ RealTree.segment (T.recordState y (N - 1)).B
      (T.recordState y (N - 1)).L := by
    have h := meet_mem_right hT.tree (T.recordState y (N - 1)).B y
      (T.recordState y (N - 1)).L
    have hB : (T.recordState y N).B = meet (T.recordState y (N - 1)).B y
        (T.recordState y (N - 1)).L := by
      have h' := recordState_succ_B_of_not_stopped T y hactprev
      rw [hpred] at h'
      exact h'
    rw [hBN] at hB
    rwa [← hB] at h
  have hLleaf : RealTree.IsLeaf (T.recordState y (N - 1)).L :=
    (recordState_inv_of_not_stopped hT y (N - 1) hactprev).hLleaf
  rcases eq_or_lt_of_le hNpos with hN1 | hN2
  · have hzero : N - 1 = 0 := by omega
    rw [hzero] at hy_seg
    simp only [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L] at hy_seg
    rcases hyleaf T.root T.initialTarget hy_seg with h | h
    · exact (hyroot h).elim
    · rw [h]
      exact mem_targetLeaves_iff.mpr (Or.inl rfl)
  · have hb : IsBranchpoint (T.recordState y (N - 1)).B :=
      (recordState_inv_of_not_stopped hT y (N - 1) hactprev).hBbranch (by omega)
    have hbx : IsAncestor T.root (T.recordState y (N - 1)).B y :=
      (recordState_inv_of_not_stopped hT y (N - 1) hactprev).hBx
    have hbne : (T.recordState y (N - 1)).B ≠ y := by
      intro h
      have hleafB : RealTree.IsLeaf (T.recordState y (N - 1)).B := by
        rwa [h]
      exact isLeaf_not_isBranchpoint hT hleafB hb
    have hy_eq_L : y = (T.recordState y (N - 1)).L := by
      rcases hyleaf (T.recordState y (N - 1)).B (T.recordState y (N - 1)).L hy_seg with h | h
      · exact (hbne h.symm).elim
      · exact h
    set b := (T.recordState y (N - 1)).B
    obtain ⟨M, hM⟩ := exists_recordStopsAt_of_isBranchpoint hT hb
    have hMge : N - 1 ≤ M :=
      le_of_recordStopsAt_branchpoint_of_active hT (by omega) rfl hb hbx hactprev hM
    have hMle : M ≤ N - 1 := by
      by_contra hlt
      have hlt' : N - 1 < M := by omega
      have heq := (recordState_eq_before_stop hT hb hbx hM.2 (N - 1) hlt').1
      have hB : (T.recordState b (N - 1)).B = b := by
        rw [heq]
      have hne' := (recordState_inv_of_not_stopped hT b (N - 1) (hM.2 (N - 1) hlt')).hBne
        (by omega)
      exact hne' hB
    have hMN : M = N - 1 := by omega
    rw [hMN] at hM
    have hp : N - 2 < N - 1 := by omega
    have hp_eq : N - 2 + 1 = N - 1 := by omega
    have heq_p : T.recordState b (N - 2) = T.recordState y (N - 2) :=
      (recordState_eq_before_stop hT hb hbx hM.2 (N - 2) hp).1
    have hactb_p : (T.recordState b (N - 2)).stopped = false := hM.2 (N - 2) hp
    have hacty_p : (T.recordState y (N - 2)).stopped = false := hstop.2 (N - 2) (by omega)
    have hmeet_b : meet (T.recordState b (N - 2)).B b (T.recordState b (N - 2)).L = b := by
      have h := recordState_succ_B_of_not_stopped T b hactb_p
      rw [hp_eq] at h
      have hB := recordState_B_eq_of_stopped hM.1 hM.2
      rw [← h, hB]
    have hBy : (T.recordState y (N - 1)).B = b := rfl
    have hmeet_y_y : meet (T.recordState y (N - 2)).B y (T.recordState y (N - 2)).L = b := by
      have h := recordState_succ_B_of_not_stopped T y hacty_p
      rw [hp_eq, hBy] at h
      exact h.symm
    have hmeet_y : meet (T.recordState b (N - 2)).B y (T.recordState b (N - 2)).L = b := by
      rw [heq_p]
      exact hmeet_y_y
    have hLb : (T.recordState b (N - 1)).L =
        T.Λ (oppSide T.root b (T.recordState b (N - 2)).L) := by
      have h := recordState_succ_L_eq_Λ_of_isBranchpoint T b hactb_p (by
        rw [hmeet_b]; exact hb)
      rw [hp_eq] at h
      rwa [hmeet_b] at h
    have hLy : (T.recordState y (N - 1)).L =
        T.Λ (oppSide T.root b (T.recordState b (N - 2)).L) := by
      have h := recordState_succ_L_eq_Λ_of_isBranchpoint T y hacty_p (by
        rw [hmeet_y_y]; exact hb)
      rw [hp_eq] at h
      rw [h, hmeet_y_y, ← heq_p]
    have hLy_eq : (T.recordState y (N - 1)).L = y := hy_eq_L.symm
    have hout : T.outgoingTarget b = y := by
      rw [← recordState_L_eq_outgoingTarget hM, hLb, ← hLy, hLy_eq]
    rw [← hout]
    exact mem_targetLeaves_iff.mpr (Or.inr ⟨b, hb, rfl⟩)

/-- A non-root leaf that is not a target leaf has an infinite record sequence. -/
theorem recordLength_eq_top_of_isLeaf_of_ne_root_of_not_mem_targetLeaves
    {T : RoutedTree X} (hT : T.IsGood) {y : X} (hyleaf : RealTree.IsLeaf y)
    (hyroot : y ≠ T.root) (hy : y ∉ T.targetLeaves) : T.recordLength y = ⊤ := by
  by_contra hne
  exact hy (mem_targetLeaves_of_isLeaf_of_ne_root_of_recordLength_ne_top hT hyleaf hyroot hne)

/-- Every non-target-leaf point `y` is the Pac-Man final target point at appetite `h₁(y)`. -/
theorem pacPoint_h₁_eq_of_not_mem_targetLeaves {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (hy : y ∉ T.targetLeaves) :
    ∃ hI : T.h₁ y ∈ Icc (0 : ℝ) 1, T.pacPoint ⟨T.h₁ y, hI⟩ = y := by
  by_cases hleaf : RealTree.IsLeaf y
  · by_cases hyroot : y = T.root
    · refine ⟨h₁_mem_Icc_of_isLeaf hT hleaf, ?_⟩
      have h1 : (⟨T.h₁ y, h₁_mem_Icc_of_isLeaf hT hleaf⟩ : I) = 1 := by
        refine Subtype.ext ?_
        change T.h₁ y = (1 : ℝ)
        rw [hyroot]
        exact h₁_root hT
      rw [h1, pacPoint_one hT]
      exact hyroot.symm
    · have htop : T.recordLength y = ⊤ :=
        recordLength_eq_top_of_isLeaf_of_ne_root_of_not_mem_targetLeaves hT hleaf hyroot hy
      refine ⟨h₁_mem_Icc_of_isLeaf hT hleaf, ?_⟩
      exact pacPoint_h₁_eq_of_recordLength_eq_top hT htop _
  · obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_not_isLeaf hT hleaf
    refine ⟨h₁_mem_I_of_not_isLeaf hT hstop hleaf, ?_⟩
    exact pacPoint_h₁_eq_of_not_isLeaf hT hstop hleaf _

omit [BorelSpace X] in
/-- The backward record stops at `N ≥ 1`; then `h₁` is the `N`-th prefix sum. -/
theorem h₁_eq_recordPrefixSum_of_recordStopsAt {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) : T.h₁ x = recordPrefixSum T x N :=
  (recordPrefixSum_eq_h₁ hstop).symm

/-- For a non-leaf point, `h₀` is the prefix sum at the previous record index. -/
theorem h₀_eq_recordPrefixSum_pred_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    T.h₀ x = recordPrefixSum T x (N - 1) := by
  have hNpos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have h1 := hstop.1
    rw [hN0] at h1
    simp at h1
  have hk : N - 1 < N := by omega
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
  have h2 : recordPrefixSum T x N = recordPrefixSum T x (N - 1) + (T.recordState x N).meal.toReal := by
    rw [← hk1]
    exact recordPrefixSum_succ T x (N - 1)
  have h1 : T.h₁ x = recordPrefixSum T x N := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
  by_cases hxb : IsBranchpoint x
  · have hfind : Nat.find (⟨N, hstop.1⟩ : ∃ n, (T.recordState x n).stopped = true) = N :=
      natFind_eq_of_recordStopsAt hstop
    have hin : T.incomingTarget x = (T.recordState x (N - 1)).L := by
      have hex : ∃ n, (T.recordState x n).stopped = true := ⟨N, hstop.1⟩
      simp [RoutedTree.incomingTarget, hex, hfind]
    have hm : T.mass (side x (T.recordState x (N - 1)).L) = (T.recordState x N).meal.toReal := by
      rw [← hk1, recordState_succ_meal_toReal_eq (T := T) (x := x) hact, hk1, hBN]
    rw [T.h₀_of_isBranchpoint x hxb, hin, h1, h2]
    linarith
  · have hxroot : x ≠ T.root := by
      intro h; rw [h] at hx; exact hx (isLeaf_root hT)
    have hBNmeet : x = meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L := by
      have h := recordState_succ_B_of_not_stopped T x hact
      rw [hk1, hBN] at h
      exact h
    have hxmem : x ∈ RealTree.segment (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L := by
      have h := meet_mem_right hT.tree (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L
      rwa [← hBNmeet] at h
    have invk := recordState_inv_of_not_stopped hT x (N - 1) hact
    have hxL : IsAncestor T.root x (T.recordState x (N - 1)).L :=
      mem_segment_of_mem_segment_right invk.hBL hxmem
    have hxLne : x ≠ (T.recordState x (N - 1)).L := by
      intro hEq
      exact hx (hEq ▸ invk.hLleaf)
    have hdesc : descendants T.root x = side x (T.recordState x (N - 1)).L :=
      descendants_eq_side_of_not_isBranchpoint hT hxroot ⟨hxL, hxLne⟩ hxb
    have hm : T.mass (side x (T.recordState x (N - 1)).L) = (T.recordState x N).meal.toReal := by
      rw [← hk1, recordState_succ_meal_toReal_eq (T := T) (x := x) hact, hk1, hBN]
    rw [T.h₀_of_not_isBranchpoint x hxb, hdesc, h1, h2]
    linarith

/-! ## Geometry of the last record step -/

omit [BorelSpace X] in
theorem record_stopsAt_pos {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) : 1 ≤ N := by
  by_contra h0
  have hN0 : N = 0 := by omega
  have h1 := hstop.1
  rw [hN0] at h1
  simp at h1

theorem record_last_B_lt {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    IsStrictAncestor T.root (T.recordState x (N - 1)).B x := by
  have hNpos := record_stopsAt_pos hstop
  have hk : N - 1 < N := by omega
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  have inv := recordState_inv_of_not_stopped hT x (N - 1) hact
  refine ⟨inv.hBx, ?_⟩
  intro hEq
  by_cases hN1 : N = 1
  · have h0 : N - 1 = 0 := by omega
    rw [h0] at hEq
    simp only [RoutedTree.recordState_zero_B] at hEq
    exact hx (hEq ▸ isLeaf_root hT)
  · exact (inv.hBne (by omega)) hEq

theorem record_last_x_le_L {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (_hx : ¬ RealTree.IsLeaf x) :
    IsAncestor T.root x (T.recordState x (N - 1)).L := by
  have hNpos := record_stopsAt_pos hstop
  have hk : N - 1 < N := by omega
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hxmem : x ∈ RealTree.segment (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L := by
    have h := meet_mem_right hT.tree (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L
    have hB : (T.recordState x N).B =
        meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L := by
      have hh := recordState_succ_B_of_not_stopped T x hact
      rw [hk1] at hh
      exact hh
    rw [hBN] at hB
    rwa [← hB] at h
  exact mem_segment_of_mem_segment_right
    (recordState_inv_of_not_stopped hT x (N - 1) hact).hBL hxmem

theorem record_last_x_lt_L {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    IsStrictAncestor T.root x (T.recordState x (N - 1)).L := by
  have hNpos := record_stopsAt_pos hstop
  have hk : N - 1 < N := by omega
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  refine ⟨record_last_x_le_L hT hstop hx, ?_⟩
  intro hEq
  exact hx (hEq ▸ (recordState_inv_of_not_stopped hT x (N - 1) hact).hLleaf)

theorem record_mass_descendants_eq {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    T.mass (descendants T.root x) =
      T.mass (side x (T.recordState x (N - 1)).L) +
        T.mass (side x (T.outgoingTarget x)) := by
  have hNpos := record_stopsAt_pos hstop
  have hk : N - 1 < N := by omega
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  by_cases hxb : IsBranchpoint x
  · have hdec := recordState_decomp hT hstop.1 hstop.2 hxb hk
    have hm := hdec.hmass_desc
    rw [hk1, recordState_B_eq_of_stopped hstop.1 hstop.2,
      recordState_L_eq_outgoingTarget hstop] at hm
    exact hm
  · have hxroot : x ≠ T.root := fun h => hx (h ▸ isLeaf_root hT)
    have hxL := record_last_x_lt_L hT hstop hx
    have hdesc : descendants T.root x = side x (T.recordState x (N - 1)).L :=
      descendants_eq_side_of_not_isBranchpoint hT hxroot hxL hxb
    have hout : T.outgoingTarget x = x :=
      outgoingTarget_eq_of_not_isBranchpoint hT hstop hxb
    rw [hdesc, hout, side_self, mass_singleton hT x, add_zero]

theorem record_prefixSum_succ_eq {T : RoutedTree X} (_hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (_hx : ¬ RealTree.IsLeaf x) :
    recordPrefixSum T x N =
      recordPrefixSum T x (N - 1) + T.mass (side x (T.recordState x (N - 1)).L) := by
  have hNpos := record_stopsAt_pos hstop
  have hk : N - 1 < N := by omega
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
  rw [← hk1, recordPrefixSum_succ]
  congr 1
  rw [recordState_succ_meal_toReal_eq (T := T) (x := x) hact, hk1, hBN]

/-- No appetite in `(0, S_{N-1}]` can land in `side x L_{N-1}`. -/
theorem pacPoint_not_mem_side_of_le_prefix {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {h : I} (hh0 : 0 < (h : ℝ)) (hhN : (h : ℝ) ≤ recordPrefixSum T x (N - 1)) :
    T.pacPoint h ∉ side x (T.recordState x (N - 1)).L := by
  let P : ℕ → Prop := fun k => (h : ℝ) ≤ recordPrefixSum T x k
  have hPex : ∃ k, P k := ⟨N - 1, hhN⟩
  let k := Nat.find hPex
  have hPk : P k := Nat.find_spec hPex
  have hkle : k ≤ N - 1 := Nat.find_min' hPex hhN
  have hk0 : k ≠ 0 := by
    intro hk0'
    have hle : (h : ℝ) ≤ recordPrefixSum T x 0 := by
      simpa [P, hk0'] using hPk
    simp [recordPrefixSum] at hle
    linarith
  have hkpos : 1 ≤ k := by omega
  have hklt : k < N := by omega
  have hkmin : ¬ P (k - 1) := by
    have h := Nat.find_min hPex (show k - 1 < k by omega)
    simpa [P] using h
  have hlt : recordPrefixSum T x (k - 1) < (h : ℝ) := lt_of_not_ge hkmin
  have hhIoc : (h : ℝ) ∈ Ioc (recordPrefixSum T x (k - 1)) (recordPrefixSum T x k) :=
    ⟨hlt, hPk⟩
  have hmem := pacPoint_mem_side_of_record_step hT hstop hx hklt hkpos hhIoc
  intro hside
  have hdec := pacTarget_recordState_decomp_active hT hstop.2 (k := k - 1) (by omega)
  have invk := recordState_inv_of_not_stopped hT x k (hstop.2 k hklt)
  have hxside : x ∈ side (T.recordState x k).B (T.recordState x k).L := invk.hxside
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
  have hx_opp : x ∈ oppSide T.root (T.recordState x k).B (T.recordState x (k - 1)).L := by
    have hopp := hdec.hopp
    rw [hk1] at hopp
    rw [hopp]
    exact hxside
  have hx_ne_Bk : x ≠ (T.recordState x k).B := fun hEq => invk.hBne (by omega) hEq.symm
  have hx_not_side : x ∉ side (T.recordState x k).B (T.recordState x (k - 1)).L := by
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hx_opp
    rcases hx_opp with h | ⟨_, hnot⟩
    · exact (hx_ne_Bk h).elim
    · exact hnot
  have hBk_lt_x : IsStrictAncestor T.root (T.recordState x k).B x :=
    ⟨invk.hBx, fun hEq => invk.hBne (by omega) hEq⟩
  have hxz : IsAncestor T.root x (T.pacPoint h) :=
    side_subset_descendants hT.tree (record_last_x_le_L hT hstop hx) hside
  exact hx_not_side (mem_side_of_isAncestor_of_mem_side hT.tree hBk_lt_x hxz hmem)

omit [MeasurableSpace X] [BorelSpace X] in
theorem isAncestor_of_mem_segment_right
    {root b z L : X} (hb : b ∈ RealTree.segment root L) (hz : z ∈ RealTree.segment b L) :
    b ∈ RealTree.segment root z := by
  rw [RealTree.mem_segment_iff] at hb hz ⊢
  have h1 := dist_triangle root b z
  have h2 := dist_triangle root z L
  have h3 : dist root L = dist root b + dist b z + dist z L := by linarith
  have h4 : dist root L ≤ dist root z + dist z L := h2
  have h5 : dist root z ≤ dist root b + dist b z := h1
  have h6 : dist root b + dist b z = dist root z := by linarith
  linarith

/-- The accessible upper endpoints along the record of a non-leaf point do not increase. -/
theorem record_Q_le_B1 {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    recordPrefixSum T x (N - 1) + T.mass (descendants T.root x) ≤
      T.mass (descendants T.root (T.recordState x 1).B) := by
  have hNpos := record_stopsAt_pos hstop
  have hQ : ∀ k ≤ N - 1,
      recordPrefixSum T x k + T.mass (descendants T.root (T.recordState x (k + 1)).B) ≤
        T.mass (descendants T.root (T.recordState x 1).B) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [recordPrefixSum]
    | succ k ih =>
        intro hk
        have hk' : k ≤ N - 1 := by omega
        have hle := ih hk'
        have hkN : k + 1 < N := by omega
        have hact : (T.recordState x k).stopped = false := hstop.2 k (by omega)
        have hk1 : k + 1 ≤ N := by omega
        have hdec := pacTarget_recordState_decomp_active hT hstop.2 (k := k) hkN
        have hm_k : recordPrefixSum T x (k + 1) =
            recordPrefixSum T x k + T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) := by
          rw [recordPrefixSum_succ]
          congr 1
          rw [recordState_succ_meal_toReal_eq (T := T) (x := x) hact]
        have hB_lt : IsStrictAncestor T.root (T.recordState x (k + 1)).B
            (T.recordState x (k + 2)).B := by
          by_cases hlt : k + 2 < N
          · exact (recordState_inv_of_not_stopped hT x (k + 2) (hstop.2 (k + 2) hlt)).hstep
              (k + 1) (by omega)
          · have heq : k + 2 = N := by omega
            rw [heq, recordState_B_eq_of_stopped hstop.1 hstop.2]
            by_cases hN1 : N = 1
            · omega
            · by_cases hN2 : N = 2
              · have hk0 : k + 1 = N - 1 := by omega
                exact record_last_B_lt hT hstop hx |> fun h => by simpa [hk0] using h
              · have inv := recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) (by omega))
                exact ⟨inv.hBx, fun hEq => inv.hBne (by omega) hEq⟩
        have hB_le_L : IsAncestor T.root (T.recordState x (k + 2)).B
            (T.recordState x (k + 1)).L := by
          by_cases hlt : k + 2 < N
          · have hstep := recordState_succ_B_of_not_stopped T x
              (hstop.2 (k + 1) (by omega))
            rw [show k + 1 + 1 = k + 2 by omega] at hstep
            have hmem : (T.recordState x (k + 2)).B ∈ RealTree.segment
                (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L := by
              rw [hstep]
              exact meet_mem_right hT.tree _ _ _
            exact mem_segment_of_mem_segment_right
              (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) (by omega))).hBL hmem
          · have heq : k + 2 = N := by omega
            rw [heq, recordState_B_eq_of_stopped hstop.1 hstop.2]
            rw [show k + 1 = N - 1 by omega]
            exact record_last_x_le_L hT hstop hx
        have hdesc_le : T.mass (descendants T.root (T.recordState x (k + 2)).B) ≤
            T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L) :=
          mass_mono T (descendants_subset_side_of_isStrictAncestor hT.tree hB_lt hB_le_L)
        have hmass := hdec.hmass_desc
        have hstep_eq : recordPrefixSum T x (k + 1) +
            T.mass (descendants T.root (T.recordState x (k + 2)).B) ≤
            recordPrefixSum T x k +
              T.mass (descendants T.root (T.recordState x (k + 1)).B) := by
          rw [hm_k, hdec.hmass_desc]
          linarith
        exact le_trans hstep_eq hle
  have h := hQ (N - 1) (le_refl _)
  rw [Nat.sub_add_cancel hNpos, recordState_B_eq_of_stopped hstop.1 hstop.2] at h
  exact h

theorem recordState_B_ne_root {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) {N j : ℕ} (hstop : RecordStopsAt T x N) (hj : 1 ≤ j)
    (hjN : j < N) :
    (T.recordState x j).B ≠ T.root := by
  by_cases hj1 : j = 1
  · subst hj1
    have h := recordState_succ_B_of_not_stopped T x (by simp : (T.recordState x 0).stopped = false)
    have hm : (T.recordState x 1).B = meet T.root x T.initialTarget := by
      simpa [RoutedTree.recordState_zero] using h
    rw [hm]
    exact meet_ne_root_of_degree_one hT (fun hEq => hx (hEq ▸ isLeaf_root hT))
      hT.initialTarget_leaf.2
  · have hact : (T.recordState x j).stopped = false := hstop.2 j hjN
    have hstep := (recordState_inv_of_not_stopped hT x j hact).hstep 0 (by omega)
    have h0 : (T.recordState x 0).B = T.root := rfl
    rw [h0] at hstep
    exact hstep.2.symm

/-- At an active record step `j < N`, an appetite above `S_j + ν(𝒞_{B_{j+1}})` leaves
`descendants x`. -/
theorem pacPoint_not_mem_descendants_of_gt_Q {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N j : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    (hjN : j < N)
    {h : I}
    (hQ : recordPrefixSum T x j + T.mass (descendants T.root (T.recordState x (j + 1)).B) < (h : ℝ))
    (hupper : (h : ℝ) ≤ recordPrefixSum T x j +
      T.mass (side (T.recordState x j).B (T.recordState x j).L))
    (hpos : 0 < (h : ℝ)) :
    T.pacPoint h ∉ descendants T.root x := by
  have h0 : 0 ≤ (h : ℝ) := le_of_lt hpos
  have h1 : (h : ℝ) ≤ 1 := h.2.2
  have hactrec : (T.recordState x j).stopped = false := hstop.2 j hjN
  have invj := recordState_inv_of_not_stopped hT x j hactrec
  set B := (T.recordState x j).B
  set L := (T.recordState x j).L
  set B' := (T.recordState x (j + 1)).B
  set S := recordPrefixSum T x j
  set u := (h : ℝ) - S
  have hu0 : 0 < u := by
    dsimp [u]
    have hQ' := hQ
    dsimp [S] at hQ'
    have hnonneg : 0 ≤ T.mass (descendants T.root B') := mass_nonneg T _
    linarith
  have hu_le_d : u ≤ T.mass (side B L) := by
    dsimp [u]
    have hu' := hupper
    dsimp [S] at hu'
    linarith
  have hacc := accessible_recordState_of_lt hT hstop hx hjN
  have hstate := hacc.hstate u hu0 hu_le_d
  have hh_eq : recordPrefixSum T x j + u = (h : ℝ) := by dsimp [u]; ring
  rw [hh_eq] at hstate
  have hpacB : (T.pacState (h : ℝ) j).B = B := by simpa [B] using hstate.1
  have hpacL : (T.pacState (h : ℝ) j).L = L := by simpa [L] using hstate.2.1
  have hpacH : (T.pacState (h : ℝ) j).H = u := hstate.2.2.1
  have hactj : (T.pacState (h : ℝ) j).stopped = false := hstate.2.2.2
  -- `B' = B ∧ x` and lies strictly below `B`.
  have hB'_eq : B' = meet B x L := by
    have h := recordState_succ_B_of_not_stopped T x hactrec
    simpa [B, B', L] using h
  have hB'_mem : B' ∈ RealTree.segment B L := by
    rw [hB'_eq]
    exact meet_mem_right hT.tree _ _ _
  have hB_lt_B' : IsStrictAncestor T.root B B' := by
    by_cases hlt : j + 1 < N
    · have h := (recordState_inv_of_not_stopped hT x (j + 1) (hstop.2 (j + 1) hlt)).hstep j
        (Nat.lt_succ_self j)
      simpa [B, B'] using h
    · have heq : j + 1 = N := by omega
      have hj_eq : j = N - 1 := by omega
      have h := record_last_B_lt hT hstop hx
      have hB : B = (T.recordState x (N - 1)).B := by simp [B, hj_eq]
      have hB'x : B' = x := by
        rw [show B' = (T.recordState x N).B from by simp [B', heq]]
        exact recordState_B_eq_of_stopped hstop.1 hstop.2
      rw [hB, hB'x]
      exact h
  have hB'_x : IsAncestor T.root B' x := by
    by_cases hlt : j + 1 < N
    · exact (recordState_inv_of_not_stopped hT x (j + 1) (hstop.2 (j + 1) hlt)).hBx
    · have heq : j + 1 = N := by omega
      change IsAncestor T.root (T.recordState x (j + 1)).B x
      rw [heq, recordState_B_eq_of_stopped hstop.1 hstop.2]
      exact isAncestor_refl T.root x
  have hB'_le_L : IsAncestor T.root B' L :=
    mem_segment_of_mem_segment_right invj.hBL hB'_mem
  have hqB' : T.crossingUpper B L B' = T.mass (descendants T.root B') :=
    crossingUpper_of_ne (fun hEq => hB_lt_B'.2 hEq.symm)
  have hu_gt_qB' : T.mass (descendants T.root B') < u := by
    dsimp [u]
    have hQ' := hQ
    dsimp [S] at hQ'
    linarith
  set z := T.firstCrossing B L u
  have hz_seg : z ∈ RealTree.segment B L := firstCrossing_mem_segment hT B L hu0.le
  have hB'_rootL : IsAncestor T.root B' L :=
    mem_segment_of_mem_segment_right invj.hBL hB'_mem
  have hz_seg_rootL : IsAncestor T.root z L :=
    mem_segment_of_mem_segment_right invj.hBL hz_seg
  have hz_le_B' : z ∈ RealTree.segment B B' := by
    by_contra hnot
    have hsplit := segment_split hT.tree hB'_mem
    have hz' : z ∈ RealTree.segment B B' ∪ RealTree.segment B' L := by
      have := hz_seg
      rwa [hsplit] at this
    have hz_B'L : z ∈ RealTree.segment B' L := by
      rcases hz' with h | h
      · exact (hnot h).elim
      · exact h
    have hB'_le_z : IsAncestor T.root B' z :=
      isAncestor_of_mem_segment_right hB'_rootL hz_B'L
    have hB'_ne_z : B' ≠ z := by
      intro hEq
      have hfc := (firstCrossing_eq_iff hT invj.hBL hz_seg hu0.le hu_le_d).mp rfl
      have hfc2 : u ≤ T.crossingUpper B L z := by simpa [B, L] using hfc.2
      rw [← hEq, hqB'] at hfc2
      linarith [hfc2, hu_gt_qB']
    have hB'_lt_z : IsStrictAncestor T.root B' z := ⟨hB'_le_z, hB'_ne_z⟩
    have hqz_le : T.crossingUpper B L z ≤ T.mass (descendants T.root B') := by
      by_cases hzB : z = B
      · rw [hzB, crossingUpper_of_eq]
        refine mass_mono T (fun y hy => ?_)
        exact isAncestor_trans hT.tree (by simpa [hzB] using hB'_le_z)
          (side_subset_descendants hT.tree invj.hBL hy)
      · rw [crossingUpper_of_ne hzB]
        exact mass_mono T (fun y hy => isAncestor_trans hT.tree hB'_lt_z.1 hy)
    have hfc := (firstCrossing_eq_iff hT invj.hBL hz_seg hu0.le hu_le_d).mp rfl
    linarith [hfc.2, hqz_le, hu_gt_qB']
  have hz_le_B'_anc : IsAncestor T.root z B' :=
    mem_segment_of_mem_segment_right hB_lt_B'.1 hz_le_B'
  have hz_ne_B' : z ≠ B' := by
    intro hEq
    have hfc := (firstCrossing_eq_iff hT invj.hBL hz_seg hu0.le hu_le_d).mp rfl
    have hfc2 : u ≤ T.crossingUpper B L z := by simpa [B, L] using hfc.2
    rw [hEq, hqB'] at hfc2
    linarith [hfc2, hu_gt_qB']
  have hz_lt_B' : IsStrictAncestor T.root z B' :=
    ⟨hz_le_B'_anc, fun hEq => hz_ne_B' hEq⟩
  have hzx : IsAncestor T.root z x := isAncestor_trans hT.tree hz_le_B'_anc hB'_x
  have hz_lt_x : IsStrictAncestor T.root z x := by
    refine ⟨hzx, ?_⟩
    intro hEq
    exact hz_lt_B'.2 (isAncestor_antisymm hT.tree hz_le_B'_anc (hEq ▸ hB'_x))
  have hBj1_pac : (T.pacState (h : ℝ) (j + 1)).B = z := by
    have h := pacState_succ_B (T := T) (h := (h : ℝ)) (n := j) hactj
    rw [hpacB, hpacL, hpacH] at h
    exact h
  by_cases hstopj1 : (T.pacState (h : ℝ) (j + 1)).stopped = true
  · rw [T.pacPoint_of_stopped h (j + 1) hstopj1, hBj1_pac]
    intro hmem
    exact hz_lt_x.2 (isAncestor_antisymm hT.tree hz_lt_x.1 hmem)
  · have hactj1 : (T.pacState (h : ℝ) (j + 1)).stopped = false :=
      Bool.eq_false_of_not_eq_true hstopj1
    have hzbranch : IsBranchpoint z := by
      have h := pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1 (n := j) hactj hactj1
      simpa only [hBj1_pac] using h
    set Lnext := (T.pacState (h : ℝ) (j + 1)).L
    have hz_Lnext : IsStrictAncestor T.root z Lnext := by
      have h := (pacState_good hT h0 h1 (j + 1)).hactive hactj1
      rwa [hBj1_pac] at h
    have hLnext_opp : Lnext ∈ oppSide T.root z L \ {z} := by
      have h := pacState_succ_L_mem_oppSide hT h0 h1 (n := j) hactj hactj1
      rw [hBj1_pac, hpacL] at h
      simpa [Lnext] using h
    have hLleaf : RealTree.IsLeaf L := invj.hLleaf
    have hzL : IsStrictAncestor T.root z L := by
      refine ⟨isAncestor_trans hT.tree hz_le_B'_anc hB'_le_L, ?_⟩
      intro hEq
      have hLne_root : L ≠ T.root := by
        intro hLroot
        by_cases hj0 : j = 0
        · subst hj0
          simp [L] at hLroot
          exact hT.initialTarget_leaf.2 hLroot
        · have hBne := recordState_B_ne_root hT hx hstop (by omega) hjN
          have hB_mem : B ∈ RealTree.segment T.root L := invj.hBL
          rw [hLroot] at hB_mem
          have hBeq : B = T.root := isAncestor_antisymm hT.tree hB_mem
            (RealTree.left_mem_segment T.root B)
          exact hBne hBeq
      have hL_ne_B : L ≠ B := by
        intro hEqB
        by_cases hj0 : j = 0
        · subst hj0
          simp [B, L] at hEqB
          exact hT.initialTarget_leaf.2 hEqB
        · have hleafB : RealTree.IsLeaf B := by
            rw [← hEqB]
            exact hLleaf
          exact isLeaf_not_isBranchpoint hT hleafB (invj.hBbranch hj0)
      have hfc := (firstCrossing_eq_iff hT invj.hBL hz_seg hu0.le hu_le_d).mp rfl
      have hfc' : u ≤ T.crossingUpper (T.recordState x j).B (T.recordState x j).L z := hfc.2
      rw [hEq] at hfc'
      have hL_ne_B' : (T.recordState x j).L ≠ (T.recordState x j).B := by
        simpa [B, L] using hL_ne_B
      have hq0 : T.crossingUpper (T.recordState x j).B (T.recordState x j).L
          (T.recordState x j).L = 0 := by
        rw [crossingUpper_of_ne (b := (T.recordState x j).B)
          (L := (T.recordState x j).L) (x := (T.recordState x j).L) hL_ne_B',
          descendants_eq_singleton_of_isLeaf hLleaf hLne_root, mass_singleton hT]
      rw [hq0] at hfc'
      linarith [hfc', hu0]
    have hzne_root : z ≠ T.root := by
      intro hzroot
      have hB_root : B = T.root := by
        have hB_mem_rootL : B ∈ RealTree.segment T.root L := invj.hBL
        have hroot_seg : T.root ∈ RealTree.segment B L := hzroot ▸ hz_seg
        exact (eq_of_mem_segment_swap hroot_seg hB_mem_rootL).symm
      by_cases hj0 : j = 0
      · subst hj0
        have hBL0 : IsAncestor T.root T.root T.initialTarget := by
          simpa [B, L, RoutedTree.recordState_zero] using invj.hBL
        have hu_eq : u = (h : ℝ) := by
          dsimp [u, S]
          simp [recordPrefixSum]
        have hu1' : (h : ℝ) ≤ T.mass (side T.root T.initialTarget) := by
          rw [mass_side_root_initialTarget hT]
          exact h1
        have hfc := (firstCrossing_eq_iff hT hBL0
          (RealTree.left_mem_segment T.root T.initialTarget) h0 hu1').mp (by
            simpa [B, L, z, hu_eq] using hzroot)
        rw [crossingLower_def, crossingUpper_of_eq, mass_side_root_initialTarget hT] at hfc
        have hueq : (h : ℝ) = 1 := by linarith [hfc.1, hfc.2]
        have hsub : (T.pacState (h : ℝ) 0).H -
            ((T.ν : Measure X) (side (T.firstCrossing (T.pacState (h : ℝ) 0).B
              (T.pacState (h : ℝ) 0).L (T.pacState (h : ℝ) 0).H)
              (T.pacState (h : ℝ) 0).L)).toReal = 0 := by
          have hms : ((T.ν : Measure X) (side T.root T.initialTarget)).toReal = 1 := by
            rw [← mass_eq_toReal, mass_side_root_initialTarget hT]
          have hfc1 : T.firstCrossing T.root T.initialTarget (1 : ℝ) = T.root :=
            firstCrossing_root_one hT
          simp [RoutedTree.pacState_zero, hueq, hfc1, hms]
        have hst := (pacState_succ_stopped_iff hactj).mpr hsub
        rw [hactj1] at hst
        exact Bool.noConfusion hst
      · have hBne := recordState_B_ne_root hT hx hstop (by omega) hjN
        exact hBne hB_root
    have hsep : Lnext ∉ side z L := by
      intro hside
      have hmem := hLnext_opp.1
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
      rcases hmem with hEq | ⟨_, hnot⟩
      · exact hLnext_opp.2 hEq
      · exact hnot hside
    have hoppeq : oppSide T.root z L = side z Lnext :=
      oppSide_eq_side hT.tree hT.binary hzne_root hzbranch hzL hz_Lnext hsep
    have hB'_side : B' ∈ side z L := by
      have hmem : B' ∈ RealTree.segment z L :=
        mem_segment_of_isAncestor_trans hz_le_B'_anc hB'_le_L
      exact segment_subset_side hT.tree hmem
    have hx_side : x ∈ side z L :=
      mem_side_of_mem_side_of_isAncestor hT.tree hz_le_B'_anc hB'_x hB'_side
        (fun hEq => hz_ne_B' hEq.symm)
    have hdesc_side : descendants T.root x ⊆ side z L := by
      intro y hy
      exact mem_side_of_mem_side_of_isAncestor hT.tree hzx hy hx_side hz_lt_x.2.symm
    have hfuture : ∀ n ≥ j + 1, (T.pacState (h : ℝ) n).B ∈ side z Lnext := by
      intro n hn
      have hsub := pacState_remaining_side_subset_of_le hT h0 h1 (i := j + 1) (k := n) hn
      rw [hBj1_pac] at hsub
      exact hsub (mem_insert_iff.mpr (Or.inl rfl))
    have hdisjoint : ∀ y ∈ side z Lnext, y ∉ descendants T.root x := by
      intro y hy hdy
      rw [← hoppeq] at hy
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hy
      rcases hy with hEq | ⟨_, hnot⟩
      · exact hz_lt_x.2 (isAncestor_antisymm hT.tree hz_lt_x.1 (hEq ▸ hdy))
      · exact hnot (hdesc_side hdy)
    have hclosed : IsClosed (side z Lnext) := side_closed hT.tree hz_Lnext
    have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
      pacState_tendsto_B hT h0 h1
    have hmem_side : T.pacPoint h ∈ side z Lnext := by
      refine hclosed.mem_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      exact hfuture n hn
    exact hdisjoint (T.pacPoint h) hmem_side

/-- No appetite in `(0, S_{N-1}]` can land in `descendants x`. -/
theorem pacPoint_not_mem_descendants_of_le_prefix {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {h : I} (hh0 : 0 < (h : ℝ)) (hhN : (h : ℝ) ≤ recordPrefixSum T x (N - 1)) :
    T.pacPoint h ∉ descendants T.root x := by
  let P : ℕ → Prop := fun k => (h : ℝ) ≤ recordPrefixSum T x k
  have hPex : ∃ k, P k := ⟨N - 1, hhN⟩
  let k := Nat.find hPex
  have hPk : P k := Nat.find_spec hPex
  have hkle : k ≤ N - 1 := Nat.find_min' hPex hhN
  have hk0 : k ≠ 0 := by
    intro hk0'
    have hle : (h : ℝ) ≤ recordPrefixSum T x 0 := by simpa [P, hk0'] using hPk
    simp [recordPrefixSum] at hle
    linarith
  have hkpos : 1 ≤ k := by omega
  have hklt : k < N := by omega
  have hkmin : ¬ P (k - 1) := by
    have h := Nat.find_min hPex (show k - 1 < k by omega)
    simpa [P] using h
  have hlt : recordPrefixSum T x (k - 1) < (h : ℝ) := lt_of_not_ge hkmin
  have hhIoc : (h : ℝ) ∈ Ioc (recordPrefixSum T x (k - 1)) (recordPrefixSum T x k) :=
    ⟨hlt, hPk⟩
  have hmem := pacPoint_mem_side_of_record_step hT hstop hx hklt hkpos hhIoc
  intro hdesc
  have hxz : IsAncestor T.root x (T.pacPoint h) := hdesc
  have hdec := pacTarget_recordState_decomp_active hT hstop.2 (k := k - 1) (by omega)
  have invk := recordState_inv_of_not_stopped hT x k (hstop.2 k hklt)
  have hxside : x ∈ side (T.recordState x k).B (T.recordState x k).L := invk.hxside
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
  have hx_opp : x ∈ oppSide T.root (T.recordState x k).B (T.recordState x (k - 1)).L := by
    have hopp := hdec.hopp
    rw [hk1] at hopp
    rw [hopp]
    exact hxside
  have hx_ne_Bk : x ≠ (T.recordState x k).B := fun hEq => invk.hBne (by omega) hEq.symm
  have hx_not_side : x ∉ side (T.recordState x k).B (T.recordState x (k - 1)).L := by
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hx_opp
    rcases hx_opp with h | ⟨_, hnot⟩
    · exact (hx_ne_Bk h).elim
    · exact hnot
  have hBk_lt_x : IsStrictAncestor T.root (T.recordState x k).B x :=
    ⟨invk.hBx, fun hEq => invk.hBne (by omega) hEq⟩
  exact hx_not_side (mem_side_of_isAncestor_of_mem_side hT.tree hBk_lt_x hxz hmem)

/-- No appetite above `S_{N-1} + ν(𝒞_x)` can land in `descendants x`. -/
theorem pacPoint_not_mem_descendants_of_gt_prefix_upper {T : RoutedTree X}
    (hT : T.IsGood) {x : X} {N : ℕ} (hstop : RecordStopsAt T x N)
    (hx : ¬ RealTree.IsLeaf x)
    {h : I} (hh : recordPrefixSum T x (N - 1) + T.mass (descendants T.root x) < (h : ℝ)) :
    T.pacPoint h ∉ descendants T.root x := by
  let Q : ℕ → ℝ := fun j =>
    recordPrefixSum T x j + T.mass (descendants T.root (T.recordState x (j + 1)).B)
  have hNpos := record_stopsAt_pos hstop
  have hQlast : Q (N - 1) < (h : ℝ) := by
    have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
    have h1 : (N - 1) + 1 = N := Nat.sub_add_cancel hNpos
    have hQeq : Q (N - 1) = recordPrefixSum T x (N - 1) + T.mass (descendants T.root x) := by
      dsimp only [Q]
      rw [show (T.recordState x (N - 1 + 1)).B = x from by rw [h1, hBN]]
    rw [hQeq]
    exact hh
  have hQex : ∃ j, Q j < (h : ℝ) := ⟨N - 1, hQlast⟩
  let j := Nat.find hQex
  have hQj : Q j < (h : ℝ) := Nat.find_spec hQex
  have hjle : j ≤ N - 1 := Nat.find_min' hQex hQlast
  have hjN : j < N := by omega
  have hQlast_ge : 0 ≤ Q (N - 1) := by
    dsimp [Q]
    refine add_nonneg ?_ (mass_nonneg T _)
    rw [recordPrefixSum]
    exact Finset.sum_nonneg (fun i _ => ENNReal.toReal_nonneg)
  have hpos : 0 < (h : ℝ) := by linarith
  have hupper : (h : ℝ) ≤ recordPrefixSum T x j +
      T.mass (side (T.recordState x j).B (T.recordState x j).L) := by
    by_cases hj0 : j = 0
    · rw [hj0]
      have hd : T.mass (side (T.recordState x 0).B (T.recordState x 0).L) = 1 := by
        rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
        exact mass_side_root_initialTarget hT
      have hle1 : (h : ℝ) ≤ 1 := h.2.2
      rw [show recordPrefixSum T x 0 = 0 from by simp [recordPrefixSum], zero_add, hd]
      exact hle1
    · have hposj : 1 ≤ j := by omega
      have hQprev_ge : (h : ℝ) ≤ Q (j - 1) := by
        by_contra hlt
        exact Nat.find_min hQex (show j - 1 < j by omega) (not_le.mp hlt)
      have hdec := pacTarget_recordState_decomp_active hT hstop.2 (k := j - 1) (by omega)
      have hk1 : j - 1 + 1 = j := Nat.sub_add_cancel hposj
      have hQeq : Q (j - 1) = recordPrefixSum T x j +
          T.mass (side (T.recordState x j).B (T.recordState x j).L) := by
        dsimp only [Q]
        rw [hk1]
        have hm := hdec.hmass_desc
        rw [show j - 1 + 1 = j from hk1] at hm
        have hmeal : recordPrefixSum T x j =
            recordPrefixSum T x (j - 1) +
              T.mass (side (T.recordState x j).B (T.recordState x (j - 1)).L) := by
          rw [← hk1, recordPrefixSum_succ]
          congr 1
          rw [recordState_succ_meal_toReal_eq (T := T) (x := x)
            (hstop.2 (j - 1) (by omega)), hk1]
        rw [hmeal, hm]
        ring
      linarith
  exact pacPoint_not_mem_descendants_of_gt_Q hT hstop hx hjN hQj hupper hpos

theorem side_last_inter_side {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    side x (T.recordState x (N - 1)).L ∩ side x (T.outgoingTarget x) = {x} := by
  have hNpos := record_stopsAt_pos hstop
  have hk : N - 1 < N := by omega
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
  have hdec := recordState_decomp hT hstop.1 hstop.2 hxbranch hk
  have hxroot : x ≠ T.root := fun hEq =>
    PacManExhaustion.root_not_isBranchpoint hT (hEq ▸ hxbranch)
  have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hLnext : (T.recordState x N).L = T.outgoingTarget x :=
    recordState_L_eq_outgoingTarget hstop
  have hL1 : IsStrictAncestor T.root x (T.recordState x (N - 1)).L := by
    have h := hdec.hLk_strict
    rw [hk1, hBN] at h
    exact h
  have hL2 : IsStrictAncestor T.root x (T.outgoingTarget x) := by
    have h := hdec.hLk1_strict
    rw [hk1, hBN, hLnext] at h
    exact h
  have hsep : T.outgoingTarget x ∉ side x (T.recordState x (N - 1)).L := by
    have h := hdec.hsep
    rw [hk1, hBN, hLnext] at h
    exact h
  exact side_inter_side hT.tree hT.binary hxroot hxbranch hL1 hL2 hsep

theorem h₁_mem_Ioc_prefix_of_mem_side_last {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {y : X} (hy : y ∈ side x (T.recordState x (N - 1)).L)
    (hyt : y ∉ T.targetLeaves) :
    T.h₁ y ∈ Ioc (recordPrefixSum T x (N - 1)) (recordPrefixSum T x N) := by
  obtain ⟨hI, hπ⟩ := pacPoint_h₁_eq_of_not_mem_targetLeaves hT hyt
  set h : I := ⟨T.h₁ y, hI⟩
  have hπ' : T.pacPoint h = y := hπ
  have hxL0 : IsAncestor T.root x (T.recordState x (N - 1)).L :=
    record_last_x_le_L hT hstop hx
  have hy_desc : y ∈ descendants T.root x := side_subset_descendants hT.tree hxL0 hy
  have hS1 : T.h₁ x = recordPrefixSum T x N := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
  have hpos : 0 < (h : ℝ) := by
    rcases lt_or_eq_of_le hI.1 with hlt | heq
    · exact hlt
    · exfalso
      have hh0 : h = 0 := Subtype.ext heq.symm
      have h0 : T.pacPoint (0 : I) = T.initialTarget := PacManExhaustion.pacPoint_zero hT
      rw [hh0, h0] at hπ'
      exact hyt (mem_targetLeaves_iff.mpr (Or.inl hπ'.symm))
  constructor
  · by_contra hle
    have hle' : (h : ℝ) ≤ recordPrefixSum T x (N - 1) := le_of_not_gt hle
    exact pacPoint_not_mem_descendants_of_le_prefix hT hstop hx hpos hle' (hπ' ▸ hy_desc)
  · by_contra hgt
    have hgt' : recordPrefixSum T x N < (h : ℝ) := lt_of_not_ge hgt
    have hsum : recordPrefixSum T x (N - 1) + T.mass (descendants T.root x) =
        recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x)) := by
      have h1 := record_prefixSum_succ_eq hT hstop hx
      have h2 := record_mass_descendants_eq hT hstop hx
      linarith
    by_cases hxb : IsBranchpoint x
    · by_cases hgt2 : recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x)) < (h : ℝ)
      · exact pacPoint_not_mem_descendants_of_gt_prefix_upper hT hstop hx
          (by linarith [hsum, hgt2]) (hπ' ▸ hy_desc)
      · have hle2 : (h : ℝ) ≤ recordPrefixSum T x N +
            T.mass (side x (T.outgoingTarget x)) := le_of_not_gt hgt2
        have hIoc : (h : ℝ) ∈ Ioc (recordPrefixSum T x N)
            (recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x))) := ⟨hgt', hle2⟩
        have hacc := accessible_recordState_of_isBranchpoint hT hstop hxb
        have hmem_out : T.pacPoint h ∈ side x (T.outgoingTarget x) :=
          accessible_pacPoint_mem_side hT hacc hIoc
        have hmem_in : T.pacPoint h ∈ side x (T.recordState x (N - 1)).L := hπ' ▸ hy
        have hx_eq : T.pacPoint h = x := by
          have : T.pacPoint h ∈
              side x (T.recordState x (N - 1)).L ∩ side x (T.outgoingTarget x) :=
            ⟨hmem_in, hmem_out⟩
          rw [side_last_inter_side hT hstop hxb] at this
          exact mem_singleton_iff.mp this
        have hyx : y = x := hπ'.symm.trans hx_eq
        have : (h : ℝ) = recordPrefixSum T x N := by
          have hval : T.h₁ y = recordPrefixSum T x N := by rw [hyx]; exact hS1
          simpa [h] using hval
        linarith
    · have hout : T.outgoingTarget x = x :=
        outgoingTarget_eq_of_not_isBranchpoint hT hstop hxb
      have hd0 : T.mass (side x (T.outgoingTarget x)) = 0 := by
        rw [hout, side_self, mass_singleton hT x]
      exact pacPoint_not_mem_descendants_of_gt_prefix_upper hT hstop hx
        (by linarith [hsum, hgt', hd0]) (hπ' ▸ hy_desc)

theorem h₁_mem_Icc_prefix_outgoing_of_mem_side_outgoing
    {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    {y : X} (hy : y ∈ side x (T.outgoingTarget x)) (hyt : y ∉ T.targetLeaves) :
    T.h₁ y ∈ Icc (recordPrefixSum T x N)
      (recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x))) := by
  have hx : ¬ RealTree.IsLeaf x := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hxbranch
  obtain ⟨hI, hπ⟩ := pacPoint_h₁_eq_of_not_mem_targetLeaves hT hyt
  set h : I := ⟨T.h₁ y, hI⟩
  have hπ' : T.pacPoint h = y := hπ
  have hxout : IsAncestor T.root x (T.outgoingTarget x) :=
    (outgoingTarget_strictAncestor hT hstop hxbranch).1
  have hy_desc : y ∈ descendants T.root x := side_subset_descendants hT.tree hxout hy
  have hS1 : T.h₁ x = recordPrefixSum T x N := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
  have hpos : 0 < (h : ℝ) := by
    rcases lt_or_eq_of_le hI.1 with hlt | heq
    · exact hlt
    · exfalso
      have hh0 : h = 0 := Subtype.ext heq.symm
      have h0 : T.pacPoint (0 : I) = T.initialTarget := PacManExhaustion.pacPoint_zero hT
      rw [hh0, h0] at hπ'
      exact hyt (mem_targetLeaves_iff.mpr (Or.inl hπ'.symm))
  constructor
  · by_contra hlt
    have hlt' : (h : ℝ) < recordPrefixSum T x N := lt_of_not_ge hlt
    by_cases hle_prev : (h : ℝ) ≤ recordPrefixSum T x (N - 1)
    · exact pacPoint_not_mem_descendants_of_le_prefix hT hstop hx hpos hle_prev
        (hπ' ▸ hy_desc)
    · have hprev_lt : recordPrefixSum T x (N - 1) < (h : ℝ) := lt_of_not_ge hle_prev
      have hIoc : (h : ℝ) ∈ Ioc (recordPrefixSum T x (N - 1)) (recordPrefixSum T x N) :=
        ⟨hprev_lt, le_of_lt hlt'⟩
      have hmem_in := pacPoint_mem_side_of_record_last hT hstop hx hIoc
      have hmem_out : T.pacPoint h ∈ side x (T.outgoingTarget x) := hπ' ▸ hy
      have hx_eq : T.pacPoint h = x := by
        have : T.pacPoint h ∈
            side x (T.recordState x (N - 1)).L ∩ side x (T.outgoingTarget x) :=
          ⟨hmem_in, hmem_out⟩
        rw [side_last_inter_side hT hstop hxbranch] at this
        exact mem_singleton_iff.mp this
      have hyx : y = x := hπ'.symm.trans hx_eq
      have : (h : ℝ) = recordPrefixSum T x N := by
        have hval : T.h₁ y = recordPrefixSum T x N := by rw [hyx]; exact hS1
        simpa [h] using hval
      linarith
  · by_contra hgt
    have hgt' : recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x)) < (h : ℝ) :=
      lt_of_not_ge hgt
    have hsum : recordPrefixSum T x (N - 1) + T.mass (descendants T.root x) =
        recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x)) := by
      have h1 := record_prefixSum_succ_eq hT hstop hx
      have h2 := record_mass_descendants_eq hT hstop hx
      linarith
    exact pacPoint_not_mem_descendants_of_gt_prefix_upper hT hstop hx
      (by linarith [hsum, hgt']) (hπ' ▸ hy_desc)

/-! ## Record endpoints and direct inclusions -/

/-- Direct inclusions of Lemma 3.7 (`lem:target`) on a good routed tree. -/
theorem RoutedTree.IsGood.pacPoint_target_direct {T : RoutedTree X} (hT : T.IsGood) :
    ∀ x, (x ∈ paperSkeleton X →
        ∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) →
          T.pacPoint h ∈ descendants T.root x) ∧
      (IsBranchpoint x →
        (∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) →
          T.pacPoint h ∈ side x (T.incomingTarget x)) ∧
        (∀ h : I, (h : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x) →
          T.pacPoint h ∈ side x (T.outgoingTarget x))) := by
  intro x
  constructor
  · intro hxs h hh
    have hx : ¬ RealTree.IsLeaf x := hxs.1
    have hxnb : ¬ IsBranchpoint x := hxs.2
    obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_not_isLeaf hT hx
    have h0eq := h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx
    have h1eq := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
    have hh' : (h : ℝ) ∈ Ioc (recordPrefixSum T x (N - 1)) (recordPrefixSum T x N) := by
      simpa only [h0eq, h1eq] using hh
    have hmem := pacPoint_mem_side_of_record_last hT hstop hx hh'
    have hNpos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      have h1 := hstop.1
      rw [hN0] at h1
      simp at h1
    have hk : N - 1 < N := by omega
    have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
    have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
    have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
    have hBNmeet : x = meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L := by
      have hh := recordState_succ_B_of_not_stopped T x hact
      rw [hk1, hBN] at hh
      exact hh
    have hxmem : x ∈ RealTree.segment (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L := by
      have hh := meet_mem_right hT.tree (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L
      rwa [← hBNmeet] at hh
    have invk := recordState_inv_of_not_stopped hT x (N - 1) hact
    have hxL : IsAncestor T.root x (T.recordState x (N - 1)).L :=
      mem_segment_of_mem_segment_right invk.hBL hxmem
    have hxLne : x ≠ (T.recordState x (N - 1)).L := fun hEq => hx (hEq ▸ invk.hLleaf)
    have hxroot : x ≠ T.root := fun hEq => hx (hEq ▸ isLeaf_root hT)
    have hdesc : descendants T.root x = side x (T.recordState x (N - 1)).L :=
      descendants_eq_side_of_not_isBranchpoint hT hxroot ⟨hxL, hxLne⟩ hxnb
    rw [hdesc]
    exact hmem
  · intro hxb
    constructor
    · intro h hh
      have hx : ¬ RealTree.IsLeaf x := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hxb
      obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_isBranchpoint hT hxb
      have h0eq := h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx
      have h1eq := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
      have hfind : Nat.find (⟨N, hstop.1⟩ : ∃ n, (T.recordState x n).stopped = true) = N :=
        natFind_eq_of_recordStopsAt hstop
      have hin : T.incomingTarget x = (T.recordState x (N - 1)).L := by
        have hex : ∃ n, (T.recordState x n).stopped = true := ⟨N, hstop.1⟩
        simp [RoutedTree.incomingTarget, hex, hfind]
      have hh' : (h : ℝ) ∈ Ioc (recordPrefixSum T x (N - 1)) (recordPrefixSum T x N) := by
        simpa only [h0eq, h1eq] using hh
      have hmem := pacPoint_mem_side_of_record_last hT hstop hx hh'
      simpa [hin] using hmem
    · intro h hh
      have hx : ¬ RealTree.IsLeaf x := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hxb
      obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_isBranchpoint hT hxb
      have h1eq := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
      have h2eq : T.h₂ x = recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x)) := by
        rw [T.h₂_def x, h1eq]
      rcases eq_or_lt_of_le hh.1 with hheq | hhlt
      · have hI := h₁_mem_I hT hstop hxb
        have hval : h = ⟨T.h₁ x, hI⟩ := Subtype.ext hheq.symm
        rw [hval, pacPoint_h₁_eq hT hstop hxb]
        exact mem_insert_iff.mpr (Or.inl rfl)
      · have hacc := accessible_recordState_of_isBranchpoint hT hstop hxb
        have hh' : (h : ℝ) ∈ Ioc (recordPrefixSum T x N)
            (recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x))) := by
          refine ⟨?_, ?_⟩
          · linarith [h1eq, hhlt]
          · linarith [h2eq, hh.2]
        exact accessible_pacPoint_mem_side hT hacc hh'

/-- **Lemma 3.7** (`lem:target`), reading decision R4: on a good routed tree, for every `x`,
Pac-Man's final target point visits the incoming/outgoing sides of branchpoints and the
descendant cones of skeleton points exactly for the stated ranges of the appetite, with target
leaves excluded from the converses. -/
theorem _root_.AdditiveCoalescentCoupling.RoutedTree.IsGood.pacPoint_target
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : RoutedTree X} (hT : T.IsGood) :
    ∀ x, (x ∈ paperSkeleton X →
        (∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) →
          T.pacPoint h ∈ descendants T.root x) ∧
        ∀ y ∈ descendants T.root x \ T.targetLeaves,
          ∃ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) ∧ T.pacPoint h = y) ∧
      (IsBranchpoint x →
        (∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) →
          T.pacPoint h ∈ side x (T.incomingTarget x)) ∧
        (∀ h : I, (h : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x) →
          T.pacPoint h ∈ side x (T.outgoingTarget x)) ∧
        (∀ y ∈ side x (T.incomingTarget x) \ T.targetLeaves,
          ∃ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) ∧ T.pacPoint h = y) ∧
        ∀ y ∈ side x (T.outgoingTarget x) \ T.targetLeaves,
          ∃ h : I, (h : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x) ∧ T.pacPoint h = y) := by
  intro x
  have hdir := RoutedTree.IsGood.pacPoint_target_direct hT x
  constructor
  · intro hxs
    constructor
    · exact hdir.1 hxs
    · intro y hy
      rcases hy with ⟨hy_desc, hyt⟩
      have hx : ¬ RealTree.IsLeaf x := hxs.1
      have hxnb : ¬ IsBranchpoint x := hxs.2
      obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_not_isLeaf hT hx
      have h0eq := h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx
      have h1eq := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
      have hxroot : x ≠ T.root := fun hEq => hx (hEq ▸ isLeaf_root hT)
      have hxL : IsAncestor T.root x (T.recordState x (N - 1)).L :=
        record_last_x_le_L hT hstop hx
      have hxLne : x ≠ (T.recordState x (N - 1)).L := by
        intro hEq
        have hNpos := record_stopsAt_pos hstop
        have hk : N - 1 < N := by omega
        exact hx (hEq ▸ (recordState_inv_of_not_stopped hT x (N - 1)
          (hstop.2 (N - 1) hk)).hLleaf)
      have hdesc : descendants T.root x = side x (T.recordState x (N - 1)).L :=
        descendants_eq_side_of_not_isBranchpoint hT hxroot ⟨hxL, hxLne⟩ hxnb
      have hy_side : y ∈ side x (T.recordState x (N - 1)).L := by
        rw [← hdesc]
        exact hy_desc
      obtain ⟨hIy, hπy⟩ := pacPoint_h₁_eq_of_not_mem_targetLeaves hT hyt
      have hI := h₁_mem_Ioc_prefix_of_mem_side_last hT hstop hx hy_side hyt
      refine ⟨⟨T.h₁ y, hIy⟩, ?_, hπy⟩
      change (T.h₁ y : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x)
      rw [h0eq, h1eq]
      exact hI
  · intro hxb
    have hx : ¬ RealTree.IsLeaf x := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hxb
    obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_isBranchpoint hT hxb
    have h0eq := h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hstop hx
    have h1eq := h₁_eq_recordPrefixSum_of_recordStopsAt hstop
    have hfind : Nat.find (⟨N, hstop.1⟩ : ∃ n, (T.recordState x n).stopped = true) = N :=
      natFind_eq_of_recordStopsAt hstop
    have hin : T.incomingTarget x = (T.recordState x (N - 1)).L := by
      have hex : ∃ n, (T.recordState x n).stopped = true := ⟨N, hstop.1⟩
      simp [RoutedTree.incomingTarget, hex, hfind]
    have h2eq : T.h₂ x = recordPrefixSum T x N + T.mass (side x (T.outgoingTarget x)) := by
      rw [T.h₂_def x, h1eq]
    rcases hdir.2 hxb with ⟨hdir_in, hdir_out⟩
    refine ⟨hdir_in, hdir_out, ?_, ?_⟩
    · intro y hy
      rcases hy with ⟨hy_side, hyt⟩
      have hy_side' : y ∈ side x (T.recordState x (N - 1)).L := by
        rwa [hin] at hy_side
      obtain ⟨hIy, hπy⟩ := pacPoint_h₁_eq_of_not_mem_targetLeaves hT hyt
      have hI := h₁_mem_Ioc_prefix_of_mem_side_last hT hstop hx hy_side' hyt
      refine ⟨⟨T.h₁ y, hIy⟩, ?_, hπy⟩
      change (T.h₁ y : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x)
      rw [h0eq, h1eq]
      exact hI
    · intro y hy
      rcases hy with ⟨hy_side, hyt⟩
      obtain ⟨hIy, hπy⟩ := pacPoint_h₁_eq_of_not_mem_targetLeaves hT hyt
      have hI := h₁_mem_Icc_prefix_outgoing_of_mem_side_outgoing hT hstop hxb hy_side hyt
      refine ⟨⟨T.h₁ y, hIy⟩, ?_, hπy⟩
      change (T.h₁ y : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x)
      rw [h1eq, h2eq]
      exact hI

end PacTarget


end AdditiveCoalescentCoupling
