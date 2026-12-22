module

public import AdditiveCoalescentCoupling.Nodes.CutRecords

/-!
# Record lemmas at positive leaf labels (Node B7L)

The active-state geometry and successive-cut theorem of B7a, specialized to the record
sequence of a positive label.  The proofs use `BridgeData` and `ArcGood` explicitly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutRecords

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "S" => RealTree.segment

private theorem nontrivial_cutTree_leaf (h : BridgeData f u p) : Nontrivial Y :=
  ⟨⟨L 0, r, h.root_label.2⟩⟩

private theorem isLeaf_root_leaf (h : BridgeData f u p) : RealTree.IsLeaf r := by
  have : Nontrivial Y := nontrivial_cutTree_leaf h
  exact (isLeaf_iff_degree_eq_one h.tree r).mpr h.root_degree

private theorem branchpoint_not_isLeaf_leaf (h : BridgeData f u p) {b : Y} (hb : IsBranchpoint b) :
    ¬ RealTree.IsLeaf b := by
  have : Nontrivial Y := nontrivial_cutTree_leaf h
  intro hleaf
  have h1 : RealTree.degree b = 1 := (isLeaf_iff_degree_eq_one h.tree b).mp hleaf
  have h3 : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [h1] at h3
  norm_num at h3

private theorem root_not_isBranchpoint_leaf (h : BridgeData f u p) : ¬ IsBranchpoint r := by
  intro hb
  have h3 : (3 : ℕ∞) ≤ RealTree.degree r := hb
  rw [h.root_degree] at h3
  norm_num at h3

private theorem branchpoint_ne_root_leaf (h : BridgeData f u p) {b : Y} (hb : IsBranchpoint b) :
    b ≠ r := fun hbr => root_not_isBranchpoint_leaf h (hbr ▸ hb)

private theorem isLeaf_not_isBranchpoint_leaf (h : BridgeData f u p) {b : Y}
    (hb : RealTree.IsLeaf b) : ¬ IsBranchpoint b := by
  intro hbr
  exact branchpoint_not_isLeaf_leaf h hbr hb

private theorem meet_ne_root_of_degree_one_leaf (h : BridgeData f u p) {x y : Y}
    (hx : x ≠ r) (hy : y ≠ r) : meet r x y ≠ r := by
  intro hmeet
  have hmem : r ∈ RealTree.segment x y := by
    rw [← hmeet]
    exact meet_mem_segment_xy h.tree r x y
  rcases isLeaf_root_leaf h x y hmem with h' | h'
  · exact hx h'.symm
  · exact hy h'.symm

private theorem u_ne_of_meet_branchpoint_leaf (h : BridgeData f u p) {b : Y}
    (hb : IsBranchpoint b) {i j : ℕ} (hne : L (i + 1) ≠ L (j + 1))
    (hm : meet r (L (i + 1)) (L (j + 1)) = b) : U (i + 1) ≠ U (j + 1) := by
  have hij : i ≠ j := by
    intro hEq
    exact hne (by simp [hEq])
  intro hU
  have hsep : separation f u p (i + 1) (j + 1) = ⊤ := by
    unfold separation firstSeparation separationTimes
    rw [hU]
    simp
  have hτ : (T).τ (meet r (L (i + 1)) (L (j + 1))) = ⊤ := by
    rw [h.pair_clock i j hij]
    exact hsep
  rw [hm] at hτ
  exact h.finite_clock b (branchpoint_not_isLeaf_leaf h hb) hτ

/-- Members of the same strict side lie in the same component of the complement of the base. -/

private theorem recordState_stopped_false_of_succ_leaf (x : Y) {n : ℕ}
    (hn : ((T).recordState x (n + 1)).stopped = false) :
    ((T).recordState x n).stopped = false := by
  cases h : ((T).recordState x n).stopped with
  | false => rfl
  | true =>
      exfalso
      have htrue := PacManRecord.recordState_succ_stopped_of_stopped T x h
      rw [hn] at htrue
      exact Bool.noConfusion htrue

/-- R1: geometry of an active record state before termination. -/

private theorem mem_segment_of_mem_segment_right_of_mem_segment (_h : BridgeData f u p)
    {q x l z : Y} (hxl : x ∈ RealTree.segment q l) (hzl : z ∈ RealTree.segment x l) :
    x ∈ RealTree.segment q z := by
  rw [RealTree.mem_segment_iff] at hxl hzl ⊢
  have h1 : dist q l ≤ dist q z + dist z l := dist_triangle q z l
  have h2 : dist q z ≤ dist q x + dist x z := dist_triangle q x z
  have h3 : dist x z = dist z x := dist_comm x z
  have h4 : dist z l = dist l z := dist_comm z l
  have h5 : dist x l = dist l x := dist_comm x l
  linarith

/-- The meet of an ancestor `x` of a descendant `l` with `y` equals the meet of `l` and `y`,
provided the first meet is not `x`. -/
private theorem meet_eq_meet_of_ancestor_of_meet_ne_leaf (h : BridgeData f u p) {x l y : Y}
    (hxl : IsAncestor r x l) (hne : meet r x y ≠ x) : meet r l y = meet r x y := by
  have hsplit : RealTree.segment r l = RealTree.segment r x ∪ RealTree.segment x l :=
    segment_split h.tree hxl
  have hmx : IsAncestor r (meet r x y) x := meet_le_left h.tree r x y
  have hmy : IsAncestor r (meet r x y) y := meet_le_right h.tree r x y
  have hsub : RealTree.segment r (meet r x y) ⊆
      RealTree.segment r l ∩ RealTree.segment r y := by
    intro z hz
    refine ⟨?_, segment_prefix h.tree hmy hz⟩
    rw [hsplit]
    exact Or.inl (segment_prefix h.tree hmx hz)
  have hsup : RealTree.segment r l ∩ RealTree.segment r y ⊆
      RealTree.segment r (meet r x y) := by
    intro z ⟨hzl, hzy⟩
    rw [hsplit] at hzl
    rcases hzl with hzx | hzx
    · rw [← meet_spec h.tree r x y]
      exact ⟨hzx, hzy⟩
    · exfalso
      have hxz : x ∈ RealTree.segment r z :=
        mem_segment_of_mem_segment_right_of_mem_segment h hxl hzx
      have hxy : x ∈ RealTree.segment r y := segment_prefix h.tree hzy hxz
      have hxmeet : x ∈ RealTree.segment r (meet r x y) := by
        rw [← meet_spec h.tree r x y]
        exact ⟨RealTree.right_mem_segment r x, hxy⟩
      exact hne (isAncestor_antisymm h.tree hmx hxmeet)
  exact (meet_unique h.tree (Subset.antisymm hsup hsub)).symm

/-! ## Side images of branchpoint sides -/


private theorem eq_of_clock_eq_of_ancestor_leaf (h : BridgeData f u p) (ha : ArcGood f u p)
    {x y : Y} {k : ℕ}
    (hx : IsAncestor r x (L (k + 1))) (hy : IsAncestor r y (L (k + 1)))
    (hτ : (T).τ x = (T).τ y) (hfin : (T).τ x ≠ ⊤) : x = y := by
  have mem_self : ∀ {q z : Y}, z ∈ RealTree.segment q q → z = q := by
    intro q z hz
    rw [RealTree.mem_segment_iff] at hz
    rw [dist_self] at hz
    have h1 : dist q z = 0 := by
      have h2 : dist q z = dist z q := dist_comm q z
      have h3 : 0 ≤ dist q z := dist_nonneg
      linarith
    exact (dist_eq_zero.mp h1).symm
  by_contra hne
  rcases isAncestor_total_of_ancestor h.tree hx hy with hxy | hyx
  · have hnotleaf : ¬ RealTree.IsLeaf y := by
      intro hleaf
      rcases hleaf r (L (k + 1)) hy with hry | hL
      · subst y
        have hxr : x = r := mem_self hxy
        exact hne hxr
      · subst y
        have htop : (T).τ (L (k + 1)) = ⊤ := clock_positive_label_eq_top h ha k
        rw [← hτ] at htop
        exact hfin htop
    have hlt : (T).τ x < (T).τ y := h.clock_strict x y ⟨hxy, hne⟩ hnotleaf
    rw [hτ] at hlt
    exact (lt_irrefl _ hlt).elim
  · have hnotleaf : ¬ RealTree.IsLeaf x := by
      intro hleaf
      rcases hleaf r (L (k + 1)) hx with hrx | hL
      · subst x
        have hyr : y = r := mem_self hyx
        exact hne hyr.symm
      · subst x
        have htop : (T).τ (L (k + 1)) = ⊤ := clock_positive_label_eq_top h ha k
        exact hfin htop
    have hlt : (T).τ y < (T).τ x := h.clock_strict y x ⟨hyx, Ne.symm hne⟩ hnotleaf
    rw [hτ] at hlt
    exact (lt_irrefl _ hlt).elim

/-- Positive samples of a crossing pair are distinct. -/
private theorem u_ne_of_crossing_leaf (h : BridgeData f u p)
    {b : Y} {A : Set Y} {i j : ℕ} (hA : GenuineSide f u p b A)
    (hij : Crosses f u p b A i j) : U (i + 1) ≠ U (j + 1) := by
  have hcm := crosses_meet h hA hij
  have hne : L (i + 1) ≠ L (j + 1) := by
    intro hEq
    exact hij.2.2 (hEq ▸ hij.1.1)
  exact u_ne_of_meet_branchpoint_leaf h hA.1 hne hcm.1

/-- R4: successive record positions and cut locations move strictly along the remaining original arc. -/

private theorem record_invariant_active (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} {n : ℕ}
    (hn : ((T).recordState x n).stopped = false) :
    IsAncestor r ((T).recordState x n).B x ∧
      RealTree.IsLeaf ((T).recordState x n).L ∧
      IsStrictAncestor r ((T).recordState x n).B ((T).recordState x n).L ∧
      (n = 0 ∨
        (IsBranchpoint ((T).recordState x n).B ∧
          IsStrictAncestor r ((T).recordState x n).B x ∧
          x ∈ side ((T).recordState x n).B ((T).recordState x n).L)) := by
  revert hn
  induction n with
  | zero =>
      intro _
      exact ⟨RealTree.left_mem_segment r x, h.root_label.1,
        ⟨RealTree.left_mem_segment r (L 0), h.root_label.2.symm⟩, Or.inl rfl⟩
  | succ n ih =>
      intro hn
      have hprev : ((T).recordState x n).stopped = false :=
        recordState_stopped_false_of_succ_leaf x hn
      rcases ih hprev with ⟨hBx, hQleaf, hBQ, hrest⟩
      set B := ((T).recordState x n).B
      set Q := ((T).recordState x n).L
      set B' := meet B x Q
      have hB'eq : ((T).recordState x (n + 1)).B = B' :=
        PacManRecord.recordState_succ_B_of_not_stopped T x hprev
      have hB'ne_x : B' ≠ x := by
        intro hEq
        have htrue : ((T).recordState x (n + 1)).stopped = true :=
          (PacManRecord.recordState_succ_stopped_iff T x hprev).mpr hEq
        rw [hn] at htrue
        exact Bool.noConfusion htrue
      have hB'x_seg : B' ∈ RealTree.segment B x := meet_mem_left h.tree B x Q
      have hB'Q_seg : B' ∈ RealTree.segment B Q := meet_mem_right h.tree B x Q
      have hB'xQ_seg : B' ∈ RealTree.segment x Q := meet_mem_segment_xy h.tree B x Q
      have hB'_anc_x : IsAncestor r B' x :=
        PacManCrossing.mem_segment_of_mem_segment_right hBx hB'x_seg
      have hB'_anc_Q : IsAncestor r B' Q :=
        PacManCrossing.mem_segment_of_mem_segment_right hBQ.1 hB'Q_seg
      have hB_anc_B' : IsAncestor r B B' :=
        PacManCrossing.mem_segment_of_mem_segment_left_of_mid hBx hB'x_seg
      have hQ_ne_root : Q ≠ r := by
        by_cases hn0 : n = 0
        · subst hn0
          exact h.root_label.2
        · intro hQr
          have hBbranch : IsBranchpoint B := by
            rcases hrest with h0 | ⟨hb, -, -⟩
            · exact (hn0 h0).elim
            · exact hb
          have hBanc : IsAncestor r B r := hQr ▸ hBQ.1
          have hBeq : B = r :=
            isAncestor_antisymm h.tree hBanc (RealTree.left_mem_segment r B)
          exact root_not_isBranchpoint_leaf h (hBeq ▸ hBbranch)
      have hB'ne_B : B' ≠ B := by
        by_cases hn0 : n = 0
        · subst hn0
          have hBroot : B = r := rfl
          have hxroot : x ≠ r := by
            intro hxroot
            apply hB'ne_x
            show meet B x Q = x
            rw [hBroot, hxroot]
            exact (meet_eq_left_iff h.tree r r Q).mpr (RealTree.left_mem_segment r Q)
          show meet B x Q ≠ B
          rw [hBroot]
          exact meet_ne_root_of_degree_one_leaf h hxroot hQ_ne_root
        · intro hEq
          have hBmem : B ∈ RealTree.segment x Q := hEq ▸ hB'xQ_seg
          have hxside : x ∈ side B Q := by
            rcases hrest with h0 | ⟨-, -, hxs⟩
            · exact (hn0 h0).elim
            · exact hxs
          rw [mem_side_iff h.tree B Q x] at hxside
          rcases hxside with hxB | hnot
          · have hBne_x : B ≠ x := by
              intro hBxeq
              rcases hrest with h0 | ⟨-, hbs, -⟩
              · exact (hn0 h0).elim
              · exact hbs.2 hBxeq
            exact hBne_x hxB.symm
          · exact hnot hBmem
      have hB'ne_Q : B' ≠ Q := by
        intro hEq
        have hQanc : IsAncestor r Q x := hEq ▸ hB'_anc_x
        have hxQ : x = Q :=
          PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hQleaf hQ_ne_root hQanc
        exact hB'ne_x (hEq.trans hxQ.symm)
      have hB'_branch : IsBranchpoint B' := by
        have hmb : IsBranchpoint (meet B x Q) :=
          meet_branch h.tree (x := x) (y := Q)
            ⟨hB'x_seg, hB'ne_x⟩ ⟨hB'Q_seg, hB'ne_Q⟩ hB'ne_B
        simpa [B'] using hmb
      have hB'ne_root : B' ≠ r := branchpoint_ne_root_leaf h hB'_branch
      have hQ_strict : IsStrictAncestor r B' Q := ⟨hB'_anc_Q, hB'ne_Q⟩
      have hL_succ : ((T).recordState x (n + 1)).L =
          cutSideImage f u p (oppSide r B' Q) := by
        have hb' : IsBranchpoint (meet ((T).recordState x n).B x ((T).recordState x n).L) := by
          simpa [B, Q, B'] using hB'_branch
        exact PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hprev hb'
      have hL_opp := sideImage_leaf_mem h ha hB'_branch hQ_strict
        (oppSide r B' Q) (Or.inr rfl)
      have hL_leaf : RealTree.IsLeaf ((T).recordState x (n + 1)).L := by
        rw [hL_succ]
        exact hL_opp.1
      have hL_anc : IsAncestor r B' ((T).recordState x (n + 1)).L := by
        rw [hL_succ]
        exact oppSide_subset_descendants r B' Q hL_opp.2.1
      have hL_ne_B' : ((T).recordState x (n + 1)).L ≠ B' := by
        rw [hL_succ]
        intro hEq
        exact hL_opp.2.2 hEq
      have hL_not_side : ((T).recordState x (n + 1)).L ∉ side B' Q := by
        rw [hL_succ]
        have hmem := hL_opp.2.1
        rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
        rcases hmem with hEq | ⟨-, hnot⟩
        · exact (hL_opp.2.2 hEq).elim
        · exact hnot
      have hL_succ_strict : IsStrictAncestor r B' ((T).recordState x (n + 1)).L :=
        ⟨hL_anc, fun hEq => hL_ne_B' hEq.symm⟩
      have hside_eq : oppSide r B' Q = side B' ((T).recordState x (n + 1)).L :=
        oppSide_eq_side h.tree h.binary hB'ne_root hB'_branch hQ_strict hL_succ_strict
          hL_not_side
      have hx_opp : x ∈ oppSide r B' Q := by
        rw [oppSide, mem_insert_iff, Set.mem_sdiff]
        right
        refine ⟨hB'_anc_x, ?_⟩
        intro hmem
        rcases (mem_side_iff h.tree B' Q x).mp hmem with hxB' | hnot
        · exact hB'ne_x hxB'.symm
        · exact hnot hB'xQ_seg
      have hxside_succ : x ∈ side ((T).recordState x (n + 1)).B
          ((T).recordState x (n + 1)).L := by
        rw [hB'eq, ← hside_eq]
        exact hx_opp
      refine ⟨?_, ?_, ?_, Or.inr ⟨?_, ?_, hxside_succ⟩⟩
      · rw [hB'eq]
        exact hB'_anc_x
      · exact hL_leaf
      · rw [hB'eq]
        exact hL_succ_strict
      · rw [hB'eq]
        exact hB'_branch
      · rw [hB'eq]
        exact ⟨hB'_anc_x, hB'ne_x⟩


/-! ## R2: comparison with a fixed descendant label -/

/-- R2: a nonterminal record step equals the meet with a fixed descendant label. -/

private theorem record_next_eq_label_meet_active (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} {i n : ℕ}
    (hi : IsAncestor r x (L (i + 1)))
    (hn : ((T).recordState x (n + 1)).stopped = false) :
    ((T).recordState x (n + 1)).B = meet r (L (i + 1)) ((T).recordState x n).L := by
  have hprev : ((T).recordState x n).stopped = false :=
    recordState_stopped_false_of_succ_leaf x hn
  have hR1 := record_invariant_active h ha hprev
  have hBx : IsAncestor r ((T).recordState x n).B x := hR1.1
  have hBQ : IsAncestor r ((T).recordState x n).B ((T).recordState x n).L := hR1.2.2.1.1
  have hstep : ((T).recordState x (n + 1)).B =
      meet ((T).recordState x n).B x ((T).recordState x n).L :=
    PacManRecord.recordState_succ_B_of_not_stopped T x hprev
  have hne_x : meet ((T).recordState x n).B x ((T).recordState x n).L ≠ x := by
    intro hEq
    have htrue := (PacManRecord.recordState_succ_stopped_iff T x hprev).mpr hEq
    rw [hn] at htrue
    exact Bool.noConfusion htrue
  have hrebase : meet ((T).recordState x n).B x ((T).recordState x n).L =
      meet r x ((T).recordState x n).L :=
    meet_rebase h.tree (x := x) (y := ((T).recordState x n).L) hBx hBQ
  have hne_global : meet r x ((T).recordState x n).L ≠ x := by
    rw [← hrebase]
    exact hne_x
  rw [hstep, hrebase]
  exact (meet_eq_meet_of_ancestor_of_meet_ne_leaf h hi hne_global).symm


/-! ## R3: the first record corresponds to the first cut on the root-to-label arc -/

private theorem record_successive_cut_active (h : BridgeData f u p) (ha : ArcGood f u p)
    {i n : ℕ} {x : Y} (hx : x = L (i + 1))
    (hn : ((T).recordState x (n + 2)).stopped = false) :
    branchCut f u p ((T).recordState x (n + 2)).B ∈
        S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
          {branchCut f u p ((T).recordState x (n + 1)).B} ∧
      FirstHit f u p
        (S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
          {branchCut f u p ((T).recordState x (n + 1)).B})
        ((T).τ ((T).recordState x (n + 2)).B).toReal ∧
      (T).τ ((T).recordState x (n + 1)).B < (T).τ ((T).recordState x (n + 2)).B := by
  have hn1 : ((T).recordState x (n + 1)).stopped = false :=
    recordState_stopped_false_of_succ_leaf x hn
  have hn0 : ((T).recordState x n).stopped = false :=
    recordState_stopped_false_of_succ_leaf x hn1
  rcases record_invariant_active h ha hn1 with ⟨hbx, -, -, hrest⟩
  have hb_branch : IsBranchpoint ((T).recordState x (n + 1)).B := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.1
  have hbx_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B x := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.2.1
  have hx_side_n1 : x ∈ side ((T).recordState x (n + 1)).B
      ((T).recordState x (n + 1)).L := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.2.2
  have hstep_n : ((T).recordState x (n + 1)).B =
      meet ((T).recordState x n).B x ((T).recordState x n).L :=
    PacManRecord.recordState_succ_B_of_not_stopped T x hn0
  have hR1n := record_invariant_active h ha hn0
  have hne_x : ((T).recordState x (n + 1)).B ≠ x := by
    intro hEq
    have hEq' : meet ((T).recordState x n).B x ((T).recordState x n).L = x := by
      rw [← hstep_n]
      exact hEq
    have htrue := (PacManRecord.recordState_succ_stopped_iff T x hn0).mpr hEq'
    rw [hn1] at htrue
    exact Bool.noConfusion htrue
  have hQ_ne_root : ((T).recordState x n).L ≠ r := by
    by_cases hn0' : n = 0
    · subst hn0'
      exact h.root_label.2
    · intro hQr
      have hBbranch : IsBranchpoint ((T).recordState x n).B := by
        rcases hR1n.2.2.2 with h0 | hD
        · exact (hn0' h0).elim
        · exact hD.1
      have hBanc : IsAncestor r ((T).recordState x n).B r := hQr ▸ hR1n.2.2.1.1
      have hBeq : ((T).recordState x n).B = r :=
        isAncestor_antisymm h.tree hBanc (RealTree.left_mem_segment r _)
      exact root_not_isBranchpoint_leaf h (hBeq ▸ hBbranch)
  have hbQn_anc : IsAncestor r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    rw [hstep_n]
    exact PacManCrossing.mem_segment_of_mem_segment_right hR1n.2.2.1.1
      (meet_mem_right h.tree _ _ _)
  have hbQn_ne : ((T).recordState x (n + 1)).B ≠ ((T).recordState x n).L := by
    intro hEq
    have hQanc : IsAncestor r ((T).recordState x n).L x := by
      rw [← hEq]
      exact hbx
    have hxQ : x = ((T).recordState x n).L :=
      PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hR1n.2.1 hQ_ne_root hQanc
    exact hne_x (hEq.trans hxQ.symm)
  have hbQn_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B
      ((T).recordState x n).L := ⟨hbQn_anc, hbQn_ne⟩
  have hb_ne_root : ((T).recordState x (n + 1)).B ≠ r := branchpoint_ne_root_leaf h hb_branch
  have hx_opp : x ∈ oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    rw [oppSide, mem_insert_iff, Set.mem_sdiff]
    right
    refine ⟨hbx, ?_⟩
    intro hmem
    rcases (mem_side_iff h.tree ((T).recordState x (n + 1)).B ((T).recordState x n).L x).mp
      hmem with hxb' | hnot
    · exact hne_x hxb'.symm
    · exact hnot (by
        rw [hstep_n]
        exact meet_mem_segment_xy h.tree _ _ _)
  have hQn1_eq : ((T).recordState x (n + 1)).L =
      cutSideImage f u p
        (oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L) := by
    have hb' : IsBranchpoint
        (meet ((T).recordState x n).B x ((T).recordState x n).L) :=
      hstep_n ▸ hb_branch
    have hL := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hn0 hb'
    rw [← hstep_n] at hL
    simpa [routedCutTree] using hL
  let A : Set Y := oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L
  have hA : GenuineSide f u p ((T).recordState x (n + 1)).B A :=
    ⟨hb_branch, ((T).recordState x n).L, hbQn_strict, Or.inr rfl⟩
  have hQn1_mem : ((T).recordState x (n + 1)).L ∈ A \
      {((T).recordState x (n + 1)).B} := by
    rw [hQn1_eq]
    exact (sideImage_leaf_mem h ha hb_branch hbQn_strict A (Or.inr rfl)).2
  have hQn1_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B
      ((T).recordState x (n + 1)).L := by
    refine ⟨?_, ?_⟩
    · exact oppSide_subset_descendants r _ _ hQn1_mem.1
    · intro hEq
      exact hQn1_mem.2 (by rw [Set.mem_singleton_iff]; exact hEq.symm)
  have hQn1_not_side : ((T).recordState x (n + 1)).L ∉
      side ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    have hmem : ((T).recordState x (n + 1)).L ∈
        oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
      simpa [A] using hQn1_mem.1
    rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
    rcases hmem with hEq | ⟨-, hnot⟩
    · exfalso
      exact hQn1_mem.2 (by rw [Set.mem_singleton_iff]; exact hEq)
    · exact hnot
  have hAeq : A = side ((T).recordState x (n + 1)).B ((T).recordState x (n + 1)).L :=
    oppSide_eq_side h.tree h.binary hb_ne_root hb_branch hbQn_strict hQn1_strict
      hQn1_not_side
  have hLi_side : L (i + 1) ∈ side ((T).recordState x (n + 1)).B
      ((T).recordState x (n + 1)).L :=
    by rw [← hx]; exact hx_side_n1
  have hLi_A : L (i + 1) ∈ A \ {((T).recordState x (n + 1)).B} := by
    refine ⟨?_, ?_⟩
    · rw [hAeq]; exact hLi_side
    · intro hEq
      exact isLeaf_not_isBranchpoint_leaf h (hEq ▸ isLeaf_positive_label h ha i) hb_branch
  have hR2 := record_next_eq_label_meet_active h ha (by rw [← hx]; exact isAncestor_refl r x) (n := n + 1) hn
  have hmeet_b' : meet r (L (i + 1)) (cutSideImage f u p A) =
      ((T).recordState x (n + 2)).B := by
    rw [← hQn1_eq]
    exact hR2.symm
  have hb'_branch : IsBranchpoint ((T).recordState x (n + 2)).B := by
    rcases record_invariant_active h ha hn with ⟨-, -, -, hrest'⟩
    rcases hrest' with h0 | hD
    · omega
    · exact hD.1
  obtain ⟨i0, j0, hij0⟩ := exists_crosses h ha hA
  have hUne0 := u_ne_of_crossing_leaf h hA hij0
  obtain ⟨c0, hc0, -⟩ := existsUnique_isFirstCut h ha hUne0
  have hImg : IsSideImage f u p A (cutSideImage f u p A) := by
    obtain ⟨z, hzImg, hzuniq⟩ := existsUnique_isSideImage h ha hA
    have hcut : cutSideImage f u p A = z := cutSideImage_eq_of_unique' hzImg hzuniq
    rw [hcut]
    exact hzImg
  have hSL : SurvivorLimit f u p ((T).recordState x (n + 1)).B A c0
      (cutSideImage f u p A) :=
    (isSideImage_iff_survivorLimit h ha hA hij0 hc0 (cutSideImage f u p A)).mp hImg
  obtain ⟨t, hb_lt_t, hτmeet, hfirst_half0⟩ :=
    survivorLimit_meet h ha hA hij0 hc0 hSL hLi_A
  have hcross_i : Crosses f u p ((T).recordState x (n + 1)).B A i j0 :=
    ⟨hLi_A, hij0.2⟩
  have hmeet_ij0 : meet r (L (i + 1)) (L (j0 + 1)) =
      ((T).recordState x (n + 1)).B := (crosses_meet h hA hcross_i).1
  have hne_ij0 : L (i + 1) ≠ L (j0 + 1) := by
    intro hEq
    exact hij0.2.2 (hEq ▸ hLi_A.1)
  have hc_i : IsFirstCut f u p (U (i + 1)) (U (j0 + 1))
      (branchCut f u p ((T).recordState x (n + 1)).B) :=
    branchCut_spec h ha hb_branch hne_ij0 hmeet_ij0
  have hc0_eq_c : c0 = branchCut f u p ((T).recordState x (n + 1)).B :=
    firstCut_independent h ha hA hij0 hc0 hcross_i hc_i
  have hfirst_half : FirstHit f u p
      (S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
        {branchCut f u p ((T).recordState x (n + 1)).B}) t := by
    rw [← hc0_eq_c]
    exact hfirst_half0
  have hτb' : (T).τ ((T).recordState x (n + 2)).B = ENNReal.ofReal t := by
    rw [← hmeet_b']
    exact hτmeet
  obtain ⟨N, hNt⟩ := exists_nat_gt t
  obtain ⟨k, hkSurv⟩ := exists_survivor h ha hA hij0 hc0 N
  have hkSurv_c : Survivor f u p ((T).recordState x (n + 1)).B A
      (branchCut f u p ((T).recordState x (n + 1)).B) N k := by
    rw [← hc0_eq_c]
    exact hkSurv
  have hMSC := meet_survivor_clock h ha hA hij0 hc0 (k := i) hLi_A (t := t) hfirst_half0
    (n := N) (l := k) (le_of_lt hNt) hkSurv
  have hfirst_pair : FirstHit f u p (S (U (i + 1)) (U (k + 1))) t := hMSC.1
  have hclock_pair : (T).τ (meet r (L (i + 1)) (L (k + 1))) = ENNReal.ofReal t := hMSC.2
  have hmeet_pair_b' : meet r (L (i + 1)) (L (k + 1)) = ((T).recordState x (n + 2)).B := by
    apply eq_of_clock_eq_of_ancestor_leaf h ha (k := i)
    · exact meet_le_left h.tree r _ _
    · rw [← hmeet_b']
      exact meet_le_left h.tree r _ _
    · rw [hclock_pair, hτb']
    · rw [hclock_pair]
      exact ENNReal.ofReal_ne_top
  have hb'_not_top : (T).τ ((T).recordState x (n + 2)).B ≠ ⊤ :=
    h.finite_clock _ (branchpoint_not_isLeaf_leaf h hb'_branch)
  have hne_ik : L (i + 1) ≠ L (k + 1) := by
    intro hEq
    have hb'_leaf : RealTree.IsLeaf ((T).recordState x (n + 2)).B := by
      rw [← hmeet_pair_b', hEq, meet_self h.tree]
      exact isLeaf_positive_label h ha k
    exact isLeaf_not_isBranchpoint_leaf h hb'_leaf hb'_branch
  have hc'_first : IsFirstCut f u p (U (i + 1)) (U (k + 1))
      (branchCut f u p ((T).recordState x (n + 2)).B) :=
    branchCut_spec h ha hb'_branch hne_ik hmeet_pair_b'
  have htoReal' : ((T).τ ((T).recordState x (n + 2)).B).toReal = t := by
    rw [hτb', ENNReal.toReal_ofReal hfirst_half.1]
  obtain ⟨z, hzE, hzKt⟩ := (hfirst_half.2 t).mpr le_rfl
  have hzS : z ∈ S (U (i + 1)) (U (k + 1)) := by
    rcases segment_subset_union (Coding.isRealTree (codedExcursion f))
      (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) (U (k + 1)) hzE.1 with h1 | h2
    · exact h1
    · exfalso
      have h2' : z ∈ S (U (k + 1))
          (branchCut f u p ((T).recordState x (n + 1)).B) \ 
            {branchCut f u p ((T).recordState x (n + 1)).B} :=
        ⟨h2, hzE.2⟩
      have hzKN : z ∈ K (N : ℝ) := cutSet_mono f u p (le_of_lt hNt) hzKt
      exact Set.disjoint_left.mp hkSurv_c.2 h2' hzKN
  have hc'_Kt : branchCut f u p ((T).recordState x (n + 2)).B ∈ K t :=
    hc'_first.2 t ((hfirst_pair.2 t).mpr le_rfl)
  have hsub_pair := first_locations_subsingleton h ha (i := i) (j := k) hfirst_pair
  have hc'_eq_z : branchCut f u p ((T).recordState x (n + 2)).B = z :=
    hsub_pair ⟨hc'_first.1, hc'_Kt⟩ ⟨hzS, hzKt⟩
  have hc'_E : branchCut f u p ((T).recordState x (n + 2)).B ∈
      S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
        {branchCut f u p ((T).recordState x (n + 1)).B} := by
    rw [hc'_eq_z]
    exact hzE
  refine ⟨hc'_E, ?_, ?_⟩
  · rw [htoReal']
    exact hfirst_half
  · rw [hτb']
    exact hb_lt_t


/-! ## R5: finite records at every non-leaf -/


private theorem record_target_sideImage_active (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} {n : ℕ}
    (hn1 : ((T).recordState x (n + 1)).stopped = false)
    (hn0 : ((T).recordState x n).stopped = false) :
    let A := oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L
    GenuineSide f u p ((T).recordState x (n + 1)).B A ∧
      ((T).recordState x (n + 1)).L = cutSideImage f u p A ∧
      x ∈ A \ {((T).recordState x (n + 1)).B} := by
  dsimp only
  rcases record_invariant_active h ha hn1 with ⟨hbx, -, -, hrest⟩
  have hb_branch : IsBranchpoint ((T).recordState x (n + 1)).B := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.1
  have hbx_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B x := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.2.1
  have hx_side_n1 : x ∈ side ((T).recordState x (n + 1)).B
      ((T).recordState x (n + 1)).L := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.2.2
  have hstep_n : ((T).recordState x (n + 1)).B =
      meet ((T).recordState x n).B x ((T).recordState x n).L :=
    PacManRecord.recordState_succ_B_of_not_stopped T x hn0
  have hR1n := record_invariant_active h ha hn0
  have hne_x : ((T).recordState x (n + 1)).B ≠ x := by
    intro hEq
    have hEq' : meet ((T).recordState x n).B x ((T).recordState x n).L = x := by
      rw [← hstep_n]
      exact hEq
    have htrue := (PacManRecord.recordState_succ_stopped_iff T x hn0).mpr hEq'
    rw [hn1] at htrue
    exact Bool.noConfusion htrue
  have hQ_ne_root : ((T).recordState x n).L ≠ r := by
    by_cases hn0' : n = 0
    · subst hn0'
      exact h.root_label.2
    · intro hQr
      have hBbranch : IsBranchpoint ((T).recordState x n).B := by
        rcases hR1n.2.2.2 with h0 | hD
        · exact (hn0' h0).elim
        · exact hD.1
      have hBanc : IsAncestor r ((T).recordState x n).B r := hQr ▸ hR1n.2.2.1.1
      have hBeq : ((T).recordState x n).B = r :=
        isAncestor_antisymm h.tree hBanc (RealTree.left_mem_segment r _)
      exact root_not_isBranchpoint_leaf h (hBeq ▸ hBbranch)
  have hbQn_anc : IsAncestor r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    rw [hstep_n]
    exact PacManCrossing.mem_segment_of_mem_segment_right hR1n.2.2.1.1
      (meet_mem_right h.tree _ _ _)
  have hbQn_ne : ((T).recordState x (n + 1)).B ≠ ((T).recordState x n).L := by
    intro hEq
    have hQanc : IsAncestor r ((T).recordState x n).L x := by
      rw [← hEq]
      exact hbx
    have hxQ : x = ((T).recordState x n).L :=
      PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hR1n.2.1 hQ_ne_root hQanc
    exact hne_x (hEq.trans hxQ.symm)
  have hbQn_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B
      ((T).recordState x n).L := ⟨hbQn_anc, hbQn_ne⟩
  have hb_ne_root : ((T).recordState x (n + 1)).B ≠ r := branchpoint_ne_root_leaf h hb_branch
  have hx_opp : x ∈ oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    rw [oppSide, mem_insert_iff, Set.mem_sdiff]
    right
    refine ⟨hbx, ?_⟩
    intro hmem
    rcases (mem_side_iff h.tree ((T).recordState x (n + 1)).B ((T).recordState x n).L x).mp
      hmem with hxb' | hnot
    · exact hne_x hxb'.symm
    · exact hnot (by
        rw [hstep_n]
        exact meet_mem_segment_xy h.tree _ _ _)
  have hQn1_eq : ((T).recordState x (n + 1)).L =
      cutSideImage f u p
        (oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L) := by
    have hb' : IsBranchpoint
        (meet ((T).recordState x n).B x ((T).recordState x n).L) :=
      hstep_n ▸ hb_branch
    have hL := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hn0 hb'
    rw [← hstep_n] at hL
    simpa [routedCutTree] using hL
  let A : Set Y := oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L
  have hA : GenuineSide f u p ((T).recordState x (n + 1)).B A :=
    ⟨hb_branch, ((T).recordState x n).L, hbQn_strict, Or.inr rfl⟩
  have hQn1_mem : ((T).recordState x (n + 1)).L ∈ A \
      {((T).recordState x (n + 1)).B} := by
    rw [hQn1_eq]
    exact (sideImage_leaf_mem h ha hb_branch hbQn_strict A (Or.inr rfl)).2
  exact ⟨hA, hQn1_eq, hx_opp, by simpa using hne_x.symm⟩

private theorem clock_root_eq_zero_leaf (h : BridgeData f u p) : (T).τ r = 0 := by
  change clock r ((T).ν : Measure Y) r = 0
  unfold clock
  have hzero := RealTree.lengthMeasure_segment
    (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree h.tree) (h.tree r r).1
  rw [dist_self, ENNReal.ofReal_zero] at hzero
  exact setLIntegral_measure_zero _ _ hzero

private theorem positive_label_ne_root_leaf (h : BridgeData f u p) (ha : ArcGood f u p)
    (i : ℕ) : L (i + 1) ≠ r := by
  intro hir
  have htop := clock_positive_label_eq_top h ha i
  rw [hir, clock_root_eq_zero_leaf h] at htop
  exact ENNReal.zero_ne_top htop

/-- A positive-label record run is active at every index, provided its initial target differs
from the destination label. -/
theorem recordState_stopped_false_leaf (h : BridgeData f u p) (ha : ArcGood f u p)
    (i : ℕ) (h0 : L 0 ≠ L (i + 1)) (n : ℕ) :
    ((T).recordState (L (i + 1)) n).stopped = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      by_contra hfalse
      have hstop : ((T).recordState (L (i + 1)) (n + 1)).stopped = true :=
        Bool.eq_true_of_not_eq_false hfalse
      have hmeet : meet ((T).recordState (L (i + 1)) n).B (L (i + 1))
          ((T).recordState (L (i + 1)) n).L = L (i + 1) :=
        (PacManRecord.recordState_succ_stopped_iff T (L (i + 1)) ih).mp hstop
      have hR := record_invariant_active h ha ih
      have hrebase := meet_rebase h.tree hR.1 hR.2.2.1.1
      have hglobal : meet r (L (i + 1)) ((T).recordState (L (i + 1)) n).L =
          L (i + 1) := by
        rw [← hrebase]
        exact hmeet
      have hxQ : IsAncestor r (L (i + 1)) ((T).recordState (L (i + 1)) n).L := by
        have hle := meet_le_right h.tree r (L (i + 1)) ((T).recordState (L (i + 1)) n).L
        rw [hglobal] at hle
        exact hle
      have hQx : ((T).recordState (L (i + 1)) n).L = L (i + 1) := by
        rcases isLeaf_positive_label h ha i r ((T).recordState (L (i + 1)) n).L hxQ with
          hir | hQx
        · exact (positive_label_ne_root_leaf h ha i hir).elim
        · exact hQx.symm
      cases n with
      | zero => exact h0 hQx
      | succ m =>
          have hprev : ((T).recordState (L (i + 1)) m).stopped = false :=
            recordState_stopped_false_of_succ_leaf (L (i + 1)) ih
          obtain ⟨hA, hQimage, hxmem⟩ := record_target_sideImage_active h ha ih hprev
          have hne := cutSideImage_ne_label h ha hA (k := i) (by simpa [hQx] using hxmem)
          exact hne (by rw [← hQimage, hQx])

/-- Positive labels have infinite record length when the initial target is distinct. -/
theorem recordLength_leaf_eq_top (h : BridgeData f u p) (ha : ArcGood f u p)
    (i : ℕ) (h0 : L 0 ≠ L (i + 1)) :
    (T).recordLength (L (i + 1)) = ⊤ := by
  apply RoutedTree.recordLength_eq_top
  rintro ⟨n, hn⟩
  rw [recordState_stopped_false_leaf h ha i h0 n] at hn
  exact Bool.noConfusion hn

/-- If the initial target equals a positive label, its record stops at the first step. -/
theorem recordState_one_stopped_of_initialTarget_eq (h : BridgeData f u p) (i : ℕ) (h0 : L 0 = L (i + 1)) :
    ((T).recordState (L (i + 1)) 1).stopped = true := by
  apply (PacManRecord.recordState_succ_stopped_iff T (L (i + 1)) (n := 0) rfl).mpr
  change meet r (L (i + 1)) (L 0) = L (i + 1)
  rw [← h0]
  exact meet_self h.tree _ _

/-- Equality with the initial target gives a finite, indeed stopped, record instead. -/
theorem recordLength_ne_top_of_initialTarget_eq (h : BridgeData f u p) (i : ℕ)
    (h0 : L 0 = L (i + 1)) : (T).recordLength (L (i + 1)) ≠ ⊤ := by
  have hs : ∃ n, ((T).recordState (L (i + 1)) n).stopped = true :=
    ⟨1, recordState_one_stopped_of_initialTarget_eq h i h0⟩
  rw [RoutedTree.recordLength_eq_natFind T (L (i + 1)) hs]
  exact ENat.natCast_ne_top _

/-- R1 for the active record sequence of a positive label. -/
theorem record_invariant_leaf (h : BridgeData f u p) (ha : ArcGood f u p)
    (i : ℕ) {n : ℕ}
    (hn : ((T).recordState (L (i + 1)) n).stopped = false) :
    IsAncestor r ((T).recordState (L (i + 1)) n).B (L (i + 1)) ∧
      RealTree.IsLeaf ((T).recordState (L (i + 1)) n).L ∧
      IsStrictAncestor r ((T).recordState (L (i + 1)) n).B
        ((T).recordState (L (i + 1)) n).L ∧
      (n = 0 ∨
        (IsBranchpoint ((T).recordState (L (i + 1)) n).B ∧
          IsStrictAncestor r ((T).recordState (L (i + 1)) n).B (L (i + 1)) ∧
          L (i + 1) ∈ side ((T).recordState (L (i + 1)) n).B
            ((T).recordState (L (i + 1)) n).L)) :=
  record_invariant_active h ha hn

/-- R4 for successive records of a positive label, while the run is active. -/
theorem record_successive_cut_leaf (h : BridgeData f u p) (ha : ArcGood f u p)
    {i n : ℕ}
    (hn : ((T).recordState (L (i + 1)) (n + 2)).stopped = false) :
    branchCut f u p ((T).recordState (L (i + 1)) (n + 2)).B ∈
        S (U (i + 1)) (branchCut f u p ((T).recordState (L (i + 1)) (n + 1)).B) \
          {branchCut f u p ((T).recordState (L (i + 1)) (n + 1)).B} ∧
      FirstHit f u p
        (S (U (i + 1)) (branchCut f u p ((T).recordState (L (i + 1)) (n + 1)).B) \
          {branchCut f u p ((T).recordState (L (i + 1)) (n + 1)).B})
        ((T).τ ((T).recordState (L (i + 1)) (n + 2)).B).toReal ∧
      (T).τ ((T).recordState (L (i + 1)) (n + 1)).B <
        (T).τ ((T).recordState (L (i + 1)) (n + 2)).B :=
  record_successive_cut_active h ha rfl hn

section AlmostSurely

open CutTreeGeometry

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Distinct positive indices give distinct coding marks almost surely. -/
private theorem ae_coding_distinct_zero_leaf (i : ℕ) :
    ∀ᵐ z ∂brownianMarkCoordinatesLaw.toMeasure,
      codingMark z (some 0) ≠ codingMark z (some (i + 1)) := by
  have hi : (0 : ℕ) ≠ i + 1 := by omega
  let μL : Measure C(I, ℝ) := VervaatBridge.law
  let μU : Measure I := volume
  have hf : Measurable (fun z : C(I, ℝ) × (ℕ → I) => (z.1, z.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hfibre : ∀ᵐ z ∂brownianMarkCoordinatesLaw.toMeasure,
      ∀ s : I, Coding.projection (codedExcursion z.1) s =
        Coding.projection (codedExcursion z.1) (z.2 0) → s = z.2 0 :=
    ae_of_ae_map hf.aemeasurable (by
      rw [map_brownianMarkCoordinatesLaw_eval]
      exact (ae_degree_one_and_singleton_fibre_smul_vervaatBridge 2 (by norm_num)).mono
        fun _ h => h.2)
  have htimes : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => μU), u 0 ≠ u (i + 1) := by
    refine ae_of_ae_map (f := fun u : ℕ → I => (u 0, u (i + 1)))
      (p := fun z : I × I => z.1 ≠ z.2)
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply (i + 1))).aemeasurable ?_
    rw [Measure.infinitePi_map_eval_prod hi]
    exact (Measure.ae_prod_iff_ae_ae (p := fun z : I × I => z.1 ≠ z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (ae_of_all _ fun x => (μU.ae_ne x).mono fun _ h => Ne.symm h)
  have htimes' : ∀ᵐ z ∂brownianMarkCoordinatesLaw.toMeasure, z.2 0 ≠ z.2 (i + 1) :=
    (measurePreserving_snd (μ := μL) (ν := Measure.infinitePi (fun _ : ℕ => μU))).quasiMeasurePreserving.ae htimes
  filter_upwards [hfibre, htimes'] with z hz ht heq
  exact ht (hz (z.2 (i + 1)) heq.symm).symm

/-- The initial target differs from every positive label almost surely. -/
private theorem ae_initialTarget_ne_positive_leaf
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      cutLabel (e ω) (v ω) (points ω) 0 ≠
        cutLabel (e ω) (v ω) (points ω) (i + 1) := by
  have h : ∀ i : ℕ, ∀ᵐ ω ∂(P : Measure Ω),
      0 < brownianCutDistanceArray (e ω) (v ω) (points ω) (some 0) (some (i + 1)) := by
    intro i
    apply ae_of_ae_coding
      (measurableSet_lt measurable_const
        ((measurable_pi_apply (some (i + 1))).comp (measurable_pi_apply (some 0)))) hP
    filter_upwards [ae_coding_distinct_zero_leaf i] with z hz
    change 0 < codingArray z (some 0) (some (i + 1))
    rw [codingArray_eq_dist_codingMark]
    exact dist_pos.mpr hz
  filter_upwards [ae_all_iff.mpr h, ae_brownianCutTree_reconstructionGood hP] with ω hω hgood i
  have hD : IsRootedFourPointArray (brownianCutDistanceArray (e ω) (v ω) (points ω)) :=
    hgood.1.choose
  apply dist_pos.mp
  rw [dist_cutLabel (e ω) (v ω) (points ω) hD 0 (i + 1)]
  exact hω i

/-- Almost surely, every positive label has infinite record length. -/
theorem ae_recordLength_leaf_eq_top
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      (routedCutTree (e ω) (v ω) (points ω)).recordLength
        (cutLabel (e ω) (v ω) (points ω) (i + 1)) = ⊤ := by
  filter_upwards [ae_initialTarget_ne_positive_leaf hP,
    CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω h0 h ha
  intro i
  exact recordLength_leaf_eq_top h ha i (h0 i)

end AlmostSurely

end CutRecords

end AdditiveCoalescentCoupling
