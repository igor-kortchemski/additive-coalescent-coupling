module

public import AdditiveCoalescentCoupling.Nodes.CutRecords
public import AdditiveCoalescentCoupling.Nodes.CutSideImage
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.SingletonHalfRouted
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import Mathlib.Data.Nat.Find

/-!
# Prefix, outgoing targets and the half-routing recursion (Node B7b)

Deterministic comparison of the backward record sequences at an intermediate branchpoint
(R6--R9) on the cut-tree under `BridgeData` and `ArcGood`, together with the almost-sure
consistency and membership statements for the half-routed cut-tree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutHalfRouting

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "S" => RealTree.segment

/-! ## Elementary record-state and geometry helpers -/

private theorem recordState_stopped_false_of_le {x : Y} {j m : ℕ}
    (hm : ((T).recordState x m).stopped = false) (hjm : j ≤ m) :
    ((T).recordState x j).stopped = false := by
  by_contra hj
  have hj' : ((T).recordState x j).stopped = true := Bool.eq_true_of_not_eq_false hj
  have hiter : ∀ k : ℕ, ((T).recordState x (j + k)).stopped = true := by
    intro k
    induction k with
    | zero => simpa using hj'
    | succ k ih =>
        have h := PacManRecord.recordState_succ_stopped_of_stopped T x (n := j + k) ih
        simpa [Nat.add_assoc] using h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
  rw [hk] at hm
  have hk' := hiter k
  rw [hm] at hk'
  exact Bool.noConfusion hk'

private theorem record_B_ancestor_le (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {j m : ℕ} (hjm : j ≤ m)
    (hm : ((T).recordState x m).stopped = false) :
    IsAncestor r ((T).recordState x j).B ((T).recordState x m).B := by
  induction m with
  | zero =>
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjm
      subst hj0
      exact isAncestor_refl r _
  | succ m ih =>
      rcases Nat.lt_or_eq_of_le hjm with hlt | heq
      · have hprev : ((T).recordState x m).stopped = false :=
          recordState_stopped_false_of_le hm (Nat.le_succ m)
        have hstep := (CutRecords.record_progress h ha hx hm).1
        exact isAncestor_trans h.tree (ih (Nat.le_of_lt_succ hlt) hprev) hstep.1
      · subst heq
        exact isAncestor_refl r _

/-- If `b` is an ancestor of `x` and the meet of `x` with `y` is below `b`, then replacing `x`
by `b` leaves the meet unchanged. -/
private theorem meet_eq_meet_of_meet_anc_le (h : BridgeData f u p) {b x y : Y}
    (hbx : IsAncestor r b x) (hm : IsAncestor r (meet r x y) b) :
    meet r b y = meet r x y := by
  apply isAncestor_antisymm h.tree
  · have h1 : IsAncestor r (meet r b y) b := meet_le_left h.tree r b y
    have h2 : IsAncestor r (meet r b y) y := meet_le_right h.tree r b y
    exact (isAncestor_meet_iff h.tree r _ x y).mpr
      ⟨isAncestor_trans h.tree h1 hbx, h2⟩
  · exact (isAncestor_meet_iff h.tree r _ b y).mpr
      ⟨hm, meet_le_right h.tree r x y⟩

private theorem isLeaf_root (h : BridgeData f u p) : RealTree.IsLeaf r := by
  have : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  exact (isLeaf_iff_degree_eq_one h.tree r).mpr h.root_degree

private theorem branchpoint_not_isLeaf (h : BridgeData f u p) {b : Y}
    (hb : IsBranchpoint b) : ¬ RealTree.IsLeaf b := by
  have : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  intro hleaf
  have h1 : RealTree.degree b = 1 := (isLeaf_iff_degree_eq_one h.tree b).mp hleaf
  have h3 : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [h1] at h3
  norm_num at h3

private theorem root_not_isBranchpoint (h : BridgeData f u p) : ¬ IsBranchpoint r := by
  intro hb
  have h3 : (3 : ℕ∞) ≤ RealTree.degree r := hb
  rw [h.root_degree] at h3
  norm_num at h3

private theorem branchpoint_ne_root (h : BridgeData f u p) {b : Y}
    (hb : IsBranchpoint b) : b ≠ r := fun hbr => root_not_isBranchpoint h (hbr ▸ hb)

/-! ## R6: the prefix lemma at the first visit to an intermediate record -/

/-- R6: if the `(n+1)`-st record position of `x` is a branchpoint `b`, then the record
sequence of `b` agrees with that of `x` through step `n` (positions, targets and activity),
stops at step `n+1` at `b`, and its target at that step is the target of `x`. -/
theorem record_prefix_at_visit (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {n : ℕ}
    (hn : ((T).recordState x n).stopped = false)
    (hb : IsBranchpoint ((T).recordState x (n + 1)).B) :
    let b := ((T).recordState x (n + 1)).B
    (∀ k ≤ n, ((T).recordState b k).stopped = false ∧
      ((T).recordState b k).B = ((T).recordState x k).B ∧
      ((T).recordState b k).L = ((T).recordState x k).L) ∧
    ((T).recordState b (n + 1)).stopped = true ∧
    ((T).recordState b (n + 1)).B = b ∧
    ((T).recordState b (n + 1)).L = ((T).recordState x (n + 1)).L := by
  dsimp only
  set b : Y := ((T).recordState x (n + 1)).B with hbdef
  rcases eq_or_ne b x with hbx | hne
  · -- Case `b = x`
    have hbdef' : ((T).recordState x (n + 1)).B = x := by rw [← hbdef, hbx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hbx]
      exact ⟨recordState_stopped_false_of_le (x := x) hn hk, rfl, rfl⟩
    · rw [hbx]
      rw [PacManRecord.recordState_succ_stopped_iff T x hn]
      rw [← PacManRecord.recordState_succ_B_of_not_stopped T x hn]
      exact hbdef'
    · rw [hbx]
      exact hbdef'
    · rw [hbx]
  · -- Case `b ≠ x`
    have hst_x_n1 : ((T).recordState x (n + 1)).stopped = false := by
      apply Bool.eq_false_of_not_eq_true
      intro htrue
      have hmeet := (PacManRecord.recordState_succ_stopped_iff T x hn).mp htrue
      have hb_eq : b = x := by
        rw [hbdef, PacManRecord.recordState_succ_B_of_not_stopped T x hn]
        exact hmeet
      exact hne hb_eq
    have hR1n := CutRecords.record_invariant h ha hx hn
    have hR1n1 := CutRecords.record_invariant h ha hx hst_x_n1
    have hb_meet : b = meet r x ((T).recordState x n).L := by
      rw [hbdef]
      exact CutRecords.record_next_meet h ha hx hn
    set b' : Y := ((T).recordState x n).B with hb'def
    have hb'_strict_x : IsStrictAncestor r b' x := by
      rcases hR1n.2.2.2 with h0 | hD
      · have hb'0 : b' = r := by rw [hb'def, h0]; rfl
        rw [hb'0]
        exact ⟨RealTree.left_mem_segment r x, fun hxr => hx (by rw [← hxr]; exact isLeaf_root h)⟩
      · exact hD.2.1
    have hb'_strict_Q : IsStrictAncestor r b' ((T).recordState x n).L := hR1n.2.2.1
    have hx_side_b' : x ∈ side b' ((T).recordState x n).L := by
      rcases hR1n.2.2.2 with h0 | hD
      · have hb'0 : b' = r := by rw [hb'def, h0]; rfl
        rw [hb'0, h0]
        change x ∈ side r (L 0)
        rw [mem_side_iff h.tree]
        right
        intro hmem
        rcases isLeaf_root h x (L 0) hmem with hxr | hxL
        · exact hx (by rw [← hxr]; exact isLeaf_root h)
        · exact h.root_label.2 hxL.symm
      · exact hD.2.2
    have hb'_le_b : IsAncestor r b' b := by
      rw [hb_meet]
      exact (isAncestor_meet_iff h.tree r b' x _).mpr ⟨hb'_strict_x.1, hb'_strict_Q.1⟩
    have hb'_ne_b : b' ≠ b := by
      intro hEq
      have hb'mem : b' ∈ RealTree.segment x ((T).recordState x n).L := by
        have h1 : b' = meet r x ((T).recordState x n).L := hEq.trans hb_meet
        rw [h1]
        exact meet_mem_segment_xy h.tree r x _
      have hb'not : b' ∉ RealTree.segment x ((T).recordState x n).L := by
        rcases (mem_side_iff h.tree b' ((T).recordState x n).L x).mp hx_side_b' with
          hxb' | hnot
        · exact (hb'_strict_x.2 hxb'.symm).elim
        · exact hnot
      exact hb'not hb'mem
    have hb'_strict_b : IsStrictAncestor r b' b := ⟨hb'_le_b, hb'_ne_b⟩
    have hb_anc_x : IsAncestor r b x := hR1n1.1
    have hprefix : ∀ k ≤ n,
        ((T).recordState b k).stopped = false ∧
        ((T).recordState b k).B = ((T).recordState x k).B ∧
        ((T).recordState b k).L = ((T).recordState x k).L := by
      intro k hk
      induction k with
      | zero =>
          simp [RoutedTree.recordState_zero]
      | succ k ihk =>
          obtain ⟨hstk, hBk, hQk⟩ := ihk (Nat.le_of_succ_le hk)
          have hstx_k1 : ((T).recordState x (k + 1)).stopped = false :=
            recordState_stopped_false_of_le (x := x) hn hk
          have hstx_k : ((T).recordState x k).stopped = false :=
            recordState_stopped_false_of_le (x := x) hn (Nat.le_of_succ_le hk)
          have hBxk1 : ((T).recordState x (k + 1)).B =
              meet r x ((T).recordState x k).L :=
            CutRecords.record_next_meet h ha hx hstx_k
          have hBxk1_ne_x : meet r x ((T).recordState x k).L ≠ x := by
            intro hEq
            have hEq' : meet ((T).recordState x k).B x ((T).recordState x k).L = x := by
              rw [← PacManRecord.recordState_succ_B_of_not_stopped T x hstx_k, hBxk1]
              exact hEq
            have htrue := (PacManRecord.recordState_succ_stopped_iff T x hstx_k).mpr hEq'
            rw [hstx_k1] at htrue
            exact Bool.noConfusion htrue
          have hBxk_le_b' : IsAncestor r ((T).recordState x (k + 1)).B b' :=
            record_B_ancestor_le h ha hx hk hn
          have hBxk_le_b : IsAncestor r ((T).recordState x (k + 1)).B b :=
            isAncestor_trans h.tree hBxk_le_b' hb'_le_b
          have hBxk_le_b₀ : IsAncestor r ((T).recordState x k).B b :=
            isAncestor_trans h.tree (record_B_ancestor_le h ha hx (Nat.le_of_succ_le hk) hn)
              (by simpa only [← hb'def] using hb'_le_b)
          have hBxk_ne_b : ((T).recordState x (k + 1)).B ≠ b := by
            intro hEq
            have hanc : IsAncestor r b b' := by
              rw [← hEq]
              exact hBxk_le_b'
            exact hb'_ne_b (isAncestor_antisymm h.tree hb'_le_b hanc)
          have hBbk1 : ((T).recordState b (k + 1)).B =
              meet ((T).recordState x k).B b ((T).recordState x k).L := by
            rw [PacManRecord.recordState_succ_B_of_not_stopped T b hstk, hBk, hQk]
          have hBbeq : ((T).recordState b (k + 1)).B =
              ((T).recordState x (k + 1)).B := by
            rw [hBbk1, hBxk1]
            have hBxk_le_Q : IsAncestor r ((T).recordState x k).B
                ((T).recordState x k).L :=
              (CutRecords.record_invariant h ha hx hstx_k).2.2.1.1
            have hrebase : meet ((T).recordState x k).B b ((T).recordState x k).L =
                meet r b ((T).recordState x k).L :=
              meet_rebase h.tree (a := ((T).recordState x k).B) (x := b)
                (y := ((T).recordState x k).L) hBxk_le_b₀ hBxk_le_Q
            rw [hrebase]
            have hmeet_le : IsAncestor r (meet r x ((T).recordState x k).L) b := by
              rw [← hBxk1]
              exact hBxk_le_b
            exact meet_eq_meet_of_meet_anc_le h hb_anc_x hmeet_le
          have hxmeet : IsBranchpoint (meet ((T).recordState x k).B x
              ((T).recordState x k).L) := by
            rw [← PacManRecord.recordState_succ_B_of_not_stopped T x hstx_k]
            exact (CutRecords.record_invariant h ha hx hstx_k1).2.2.2.elim
              (fun h0 => by omega) (fun hD => hD.1)
          have hQbeq : ((T).recordState b (k + 1)).L =
              ((T).recordState x (k + 1)).L := by
            have hmeet_eq : meet ((T).recordState b k).B b ((T).recordState b k).L =
                meet ((T).recordState x k).B x ((T).recordState x k).L := by
              rw [← PacManRecord.recordState_succ_B_of_not_stopped T b hstk,
                ← PacManRecord.recordState_succ_B_of_not_stopped T x hstx_k]
              exact hBbeq
            have hLb := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T b hstk
              (hmeet_eq ▸ hxmeet)
            have hLx := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hstx_k
              hxmeet
            rw [hLb, hLx, hmeet_eq, hQk]
          have hst_beq : ((T).recordState b (k + 1)).stopped = false := by
            apply Bool.eq_false_of_not_eq_true
            intro htrue
            have hmeet := (PacManRecord.recordState_succ_stopped_iff T b hstk).mp htrue
            have hb_eq' : ((T).recordState b (k + 1)).B = b := by
              rw [PacManRecord.recordState_succ_B_of_not_stopped T b hstk]
              exact hmeet
            exact hBxk_ne_b (hBbeq.symm.trans hb_eq')
          exact ⟨hst_beq, hBbeq, hQbeq⟩
    obtain ⟨hst_b_n, hB_b_n, hQ_b_n⟩ := hprefix n le_rfl
    have hB_bn1 : ((T).recordState b (n + 1)).B = b := by
      rw [PacManRecord.recordState_succ_B_of_not_stopped T b hst_b_n, hB_b_n, hQ_b_n,
        ← hb'def]
      have hrebase : meet b' b ((T).recordState x n).L =
          meet r b ((T).recordState x n).L :=
        meet_rebase h.tree (a := b') (x := b) (y := ((T).recordState x n).L)
          hb'_le_b hb'_strict_Q.1
      rw [hrebase]
      exact (meet_eq_left_iff h.tree r b ((T).recordState x n).L).mpr
        (by rw [hb_meet]; exact meet_le_right h.tree r x _)
    have hst_bn1 : ((T).recordState b (n + 1)).stopped = true := by
      rw [PacManRecord.recordState_succ_stopped_iff T b hst_b_n]
      rw [← PacManRecord.recordState_succ_B_of_not_stopped T b hst_b_n]
      exact hB_bn1
    have hQ_bn1 : ((T).recordState b (n + 1)).L = ((T).recordState x (n + 1)).L := by
      have hmeet_b : meet ((T).recordState b n).B b ((T).recordState b n).L = b := by
        rw [← PacManRecord.recordState_succ_B_of_not_stopped T b hst_b_n]
        exact hB_bn1
      have hmeet_x : meet ((T).recordState x n).B x ((T).recordState x n).L = b := by
        rw [← PacManRecord.recordState_succ_B_of_not_stopped T x hn]
      have hLb := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T b hst_b_n
        (by rw [hmeet_b]; exact hb)
      have hLx := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hn
        (by rw [hmeet_x]; exact hb)
      rw [hLb, hLx, hmeet_b, hmeet_x, hQ_b_n]
    exact ⟨hprefix, hst_bn1, hB_bn1, hQ_bn1⟩

/-! ## R7: outgoing targets at a visit -/

/-- R7: the outgoing target of the first visited branchpoint is the target chosen at the visit. -/
theorem outgoingTarget_at_visit (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {n : ℕ}
    (hn : ((T).recordState x n).stopped = false)
    (hb : IsBranchpoint ((T).recordState x (n + 1)).B) :
    ((T).outgoingTarget ((T).recordState x (n + 1)).B) = ((T).recordState x (n + 1)).L := by
  set b : Y := ((T).recordState x (n + 1)).B with hbdef
  have hpre := record_prefix_at_visit h ha hx hn hb
  obtain ⟨hagree, hstop, -, hQ⟩ := hpre
  have hex : ∃ N, ((T).recordState b N).stopped = true := ⟨n + 1, hstop⟩
  have hfind : Nat.find hex = n + 1 := by
    apply le_antisymm
    · exact Nat.find_min' hex hstop
    · by_contra hlt
      have hle : Nat.find hex ≤ n := by omega
      have hspec := Nat.find_spec hex
      have hfalse := (hagree (Nat.find hex) hle).1
      rw [hspec] at hfalse
      exact Bool.noConfusion hfalse
  rw [((T).outgoingTarget_of_exists b hex), hfind]
  exact hQ

/-- R7: the outgoing target of a branchpoint is a leaf in its descendant cone. -/
theorem outgoingTarget_leaf_mem (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} (hb : IsBranchpoint b) :
    RealTree.IsLeaf ((T).outgoingTarget b) ∧ ((T).outgoingTarget b) ∈ descendants r b := by
  have hbnl : ¬ RealTree.IsLeaf b := branchpoint_not_isLeaf h hb
  have hfin := CutRecords.recordLength_lt_top_of_not_isLeaf h ha hbnl
  have hex : ∃ N, ((T).recordState b N).stopped = true := by
    by_contra hno
    rw [RoutedTree.recordLength_eq_top (routedCutTree f u p) b hno] at hfin
    exact lt_irrefl _ hfin
  set N := Nat.find hex with hNdef
  have hNspec : ((T).recordState b N).stopped = true := Nat.find_spec hex
  have hNmin : ∀ k < N, ((T).recordState b k).stopped = false :=
    fun k hk => Bool.eq_false_of_not_eq_true (Nat.find_min hex hk)
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0] at hNspec
    exact Bool.noConfusion hNspec
  set n := N - 1 with hndef
  have hN_eq : n + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0)
  have hn : ((T).recordState b n).stopped = false := by
    apply hNmin
    omega
  have hNstop : ((T).recordState b (n + 1)).stopped = true := by
    rw [hN_eq]
    exact hNspec
  have hmeet : meet ((T).recordState b n).B b ((T).recordState b n).L = b :=
    (PacManRecord.recordState_succ_stopped_iff T b hn).mp hNstop
  have hR1 := CutRecords.record_invariant h ha hbnl hn
  have hb_le_Q : IsAncestor r b ((T).recordState b n).L := by
    have hrebase : meet ((T).recordState b n).B b ((T).recordState b n).L =
        meet r b ((T).recordState b n).L :=
      meet_rebase h.tree (a := ((T).recordState b n).B) (x := b)
        (y := ((T).recordState b n).L) hR1.1 hR1.2.2.1.1
    rw [hrebase] at hmeet
    exact (meet_eq_left_iff h.tree r b ((T).recordState b n).L).mp hmeet
  have hb_ne_Q : b ≠ ((T).recordState b n).L := by
    intro hEq
    exact hbnl (hEq ▸ hR1.2.1)
  have hb_strict_Q : IsStrictAncestor r b ((T).recordState b n).L := ⟨hb_le_Q, hb_ne_Q⟩
  have hL : ((T).recordState b (n + 1)).L =
      cutSideImage f u p (oppSide r b ((T).recordState b n).L) := by
    rw [PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T b hn (by rw [hmeet]; exact hb),
      hmeet]
    rfl
  have hout : ((T).outgoingTarget b) =
      cutSideImage f u p (oppSide r b ((T).recordState b n).L) := by
    rw [((T).outgoingTarget_of_exists b hex), ← hNdef, ← hN_eq, hL]
  have hside := CutRecords.sideImage_leaf_mem h ha hb hb_strict_Q
    (oppSide r b ((T).recordState b n).L) (Or.inr rfl)
  refine ⟨?_, ?_⟩
  · rw [hout]
    exact hside.1
  · rw [hout]
    exact oppSide_subset_descendants r b ((T).recordState b n).L hside.2.1

/-! ## R8: equality with the half-routing recursion -/

/-- R8: through its first stopping time, the record sequence of the half-routed cut-tree equals
that of the routed cut-tree. -/
theorem half_recordPoint_eq (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} (hb : IsBranchpoint b) {n : ℕ}
    (hn : ∀ k < n, ((T).recordState b k).stopped = false) :
    (cutHalfRoutedTree f u p).recordPoint b n = ((T).recordState b n).B := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [HalfRoutedTree.recordPoint_succ]
      have hbn : ((T).recordState b n).stopped = false := hn n (Nat.lt_succ_self n)
      have hih : (cutHalfRoutedTree f u p).recordPoint b n = ((T).recordState b n).B :=
        ih (fun k hk => hn k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      rw [hih]
      have hbnl : ¬ RealTree.IsLeaf b := branchpoint_not_isLeaf h hb
      have htarget : (cutHalfRoutedTree f u p).target ((T).recordState b n).B =
          ((T).recordState b n).L := by
        rcases n with _ | m
        · have h1 : ((T).recordState b 0).B = (cutHalfRoutedTree f u p).root := rfl
          have h2 : ((T).recordState b 0).L = (cutHalfRoutedTree f u p).H₀ := rfl
          rw [h1, h2, HalfRoutedTree.target_root]
        · have hbranch : IsBranchpoint ((T).recordState b (m + 1)).B := by
            rcases (CutRecords.record_invariant h ha hbnl hbn).2.2.2 with h0 | hD
            · omega
            · exact hD.1
          have hne : ((T).recordState b (m + 1)).B ≠ (cutHalfRoutedTree f u p).root := by
            rw [HalfRoutedTree.cutHalfRoutedTree_root]
            exact branchpoint_ne_root h hbranch
          rw [HalfRoutedTree.target_of_isBranchpoint (cutHalfRoutedTree f u p)
            ((T).recordState b (m + 1)).B hbranch hne, HalfRoutedTree.cutHalfRoutedTree_H]
          exact outgoingTarget_at_visit h ha hbnl (n := m)
            (hn m (by omega)) hbranch
      rw [htarget, HalfRoutedTree.cutHalfRoutedTree_root,
        meet_comm h.tree r ((T).recordState b n).L b]
      exact (CutRecords.record_next_meet h ha hbnl hbn).symm

/-- R8: the half-routed cut-tree is consistent: every branchpoint and the root are reached by
their record sequences. -/
theorem cutHalfRoutedTree_isConsistent (h : BridgeData f u p) (ha : ArcGood f u p) :
    (cutHalfRoutedTree f u p).IsConsistent := by
  intro b hb
  rcases hb with hbr | hroot
  · have hbnl : ¬ RealTree.IsLeaf b := branchpoint_not_isLeaf h hbr
    have hfin := CutRecords.recordLength_lt_top_of_not_isLeaf h ha hbnl
    have hex : ∃ N, ((T).recordState b N).stopped = true := by
      by_contra hno
      rw [RoutedTree.recordLength_eq_top (routedCutTree f u p) b hno] at hfin
      exact lt_irrefl _ hfin
    refine ⟨Nat.find hex, ?_⟩
    have hmin : ∀ k < Nat.find hex, ((T).recordState b k).stopped = false :=
      fun k hk => Bool.eq_false_of_not_eq_true (Nat.find_min hex hk)
    rw [half_recordPoint_eq h ha hbr hmin]
    exact PacManRecord.recordState_B_eq_of_stopped (Nat.find_spec hex) hmin
  · exact ⟨0, hroot.symm⟩

/-! ## R9: membership in the half-routed space -/

/-- R9: the half-routed cut-tree belongs to the half-routed space. -/
theorem cutHalfRoutedTree_isHalfRoutedTree (h : BridgeData f u p) (ha : ArcGood f u p) :
    (cutHalfRoutedTree f u p).IsHalfRoutedTree := by
  refine ⟨h.tree, h.compact, h.binary, ?_, ?_, ?_, ?_, cutHalfRoutedTree_isConsistent h ha⟩
  · rw [HalfRoutedTree.cutHalfRoutedTree_root, h.root_degree]
    norm_num
  · rw [HalfRoutedTree.cutHalfRoutedTree_M]
    exact h.leaf_mass
  · rw [HalfRoutedTree.cutHalfRoutedTree_H₀]
    exact h.root_label.1
  · intro b hb
    rw [HalfRoutedTree.cutHalfRoutedTree_H, HalfRoutedTree.cutHalfRoutedTree_root]
    exact outgoingTarget_leaf_mem h ha hb

/-! ## Almost-sure exports -/

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Almost surely, every non-leaf of the routed cut-tree has finite record length (B7a export
re-exported for the B7 interface). -/
theorem ae_recordLength_lt_top_of_not_isLeaf
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let Tω := routedCutTree (e ω) (v ω) (points ω)
      ∀ x, ¬ RealTree.IsLeaf x → Tω.recordLength x < ⊤ :=
  CutRecords.ae_recordLength_lt_top_of_not_isLeaf hP

/-- Almost surely, the half-routed cut-tree is consistent. -/
theorem ae_cutHalfRoutedTree_isConsistent
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (cutHalfRoutedTree (e ω) (v ω) (points ω)).IsConsistent := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω ha
  exact cutHalfRoutedTree_isConsistent (f := e ω) (u := v ω) (p := points ω) hω ha

/-- Almost surely, the half-routed cut-tree belongs to the half-routed space. -/
theorem ae_cutHalfRoutedTree_isHalfRoutedTree
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (cutHalfRoutedTree (e ω) (v ω) (points ω)).IsHalfRoutedTree := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω ha
  exact cutHalfRoutedTree_isHalfRoutedTree (f := e ω) (u := v ω) (p := points ω) hω ha

end AlmostSurely

end CutHalfRouting

end AdditiveCoalescentCoupling
