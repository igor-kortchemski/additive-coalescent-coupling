module

public import AdditiveCoalescentCoupling.Nodes.PacManCrossing

/-!
# Pac-Man prefix lemma, record sequence and finite replay (Node F4.3)

This file develops the deterministic comparison between Pac-Man states and the backward record
sequence on a good routed tree `T.IsGood`:

* the prefix lemma: two appetites whose Pac-Man runs agree up to step `k` have the same first
  `k` meals (and the remaining appetites differ by the difference of the appetites);
* the record state invariants: the record positions are increasing ancestors of the target `x`,
  the record meals are disjoint sides with total mass at most one;
* comparison of Pac-Man at `h₁(x)` with the record sequence of `x`, and at `h₂(x)` with the
  matched record prefix followed by the extra final full-side meal;
* finite replay at `h₁(b)` for a branchpoint `b`: the trajectory stops at the record position
  `b`, and the Pac-Man value is the finite weighted sum of the record meals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace PacManRecord

open RoutedTree PacManCrossing

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ## Prefix lemma -/

/-- The first `k` Pac-Man states of the appetites `h` and `h'` agree in position, target and
stopping flag. -/
def PacPrefixAgree (T : RoutedTree X) (h h' : ℝ) (k : ℕ) : Prop :=
  ∀ i ≤ k, (T.pacState h i).B = (T.pacState h' i).B ∧
    (T.pacState h i).L = (T.pacState h' i).L ∧
    (T.pacState h i).stopped = (T.pacState h' i).stopped

omit [BorelSpace X] in
/-- Prefix lemma: agreement of the first `k` states implies equality of the first `k` meals. -/
theorem pacPrefix_meal {T : RoutedTree X} {h h' : ℝ} {k : ℕ}
    (hagree : PacPrefixAgree T h h' k) :
    ∀ i ≤ k, (T.pacState h i).meal = (T.pacState h' i).meal := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
      have hi_le : i ≤ k := le_trans (Nat.le_succ i) hi
      have hstate := hagree i hi_le
      have hstate' := hagree (i + 1) hi
      by_cases hs : (T.pacState h i).stopped = true
      · have hs' : (T.pacState h' i).stopped = true := by
          rw [← hstate.2.2]; exact hs
        rw [T.pacState_succ_of_stopped h i hs, T.pacState_succ_of_stopped h' i hs']
      · have hact : (T.pacState h i).stopped = false := Bool.eq_false_of_not_eq_true hs
        have hact' : (T.pacState h' i).stopped = false := by
          rw [← hstate.2.2]; exact hact
        rw [pacState_succ_meal hact, pacState_succ_meal hact',
          ← pacState_succ_B hact, ← pacState_succ_B hact']
        rw [hstate'.1, hstate.2.1]

omit [BorelSpace X] in
/-- Prefix lemma: agreement of the first `k` states fixes the difference of the remaining
appetites. -/
theorem pacPrefix_H {T : RoutedTree X} {h h' : ℝ} {k : ℕ}
    (hagree : PacPrefixAgree T h h' k) :
    ∀ i ≤ k, (T.pacState h' i).H = (T.pacState h i).H + (h' - h) := by
  intro i hi
  induction i with
  | zero => simp [RoutedTree.pacState_zero]
  | succ i ih =>
      have hi_le : i ≤ k := le_trans (Nat.le_succ i) hi
      have hstate := hagree i hi_le
      have hmeal' : (T.pacState h (i + 1)).meal = (T.pacState h' (i + 1)).meal :=
        pacPrefix_meal hagree (i + 1) hi
      by_cases hs : (T.pacState h i).stopped = true
      · have hs' : (T.pacState h' i).stopped = true := by
          rw [← hstate.2.2]; exact hs
        rw [T.pacState_succ_of_stopped h i hs, T.pacState_succ_of_stopped h' i hs']
        simpa using ih hi_le
      · have hact : (T.pacState h i).stopped = false := Bool.eq_false_of_not_eq_true hs
        have hact' : (T.pacState h' i).stopped = false := by
          rw [← hstate.2.2]; exact hact
        rw [pacState_succ_H hact, pacState_succ_H hact']
        have htoReal : ((T.ν : Measure X)
            (side (T.firstCrossing (T.pacState h' i).B (T.pacState h' i).L
              (T.pacState h' i).H) (T.pacState h' i).L)).toReal =
            ((T.ν : Measure X)
            (side (T.firstCrossing (T.pacState h i).B (T.pacState h i).L
              (T.pacState h i).H) (T.pacState h i).L)).toReal := by
          rw [← pacState_succ_meal hact, ← pacState_succ_meal hact', hmeal']
        rw [htoReal]
        have := ih hi_le
        linarith

omit [BorelSpace X] in
/-- Prefix lemma with equality of meals, positions and targets. -/
theorem pacState_prefix_eq {T : RoutedTree X} {h h' : ℝ} {k : ℕ}
    (hagree : PacPrefixAgree T h h' k) :
    (∀ i ≤ k, (T.pacState h i).meal = (T.pacState h' i).meal) ∧
    (∀ i ≤ k, (T.pacState h i).B = (T.pacState h' i).B) ∧
    (∀ i ≤ k, (T.pacState h i).L = (T.pacState h' i).L) :=
  ⟨pacPrefix_meal hagree, fun i hi => (hagree i hi).1, fun i hi => (hagree i hi).2.1⟩


/-! ## Record state unfolding -/

section RecordUnfolding

variable (T : RoutedTree X)

omit [BorelSpace X] in
theorem recordState_succ_of_stopped (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = true) :
    T.recordState x (n + 1) = {T.recordState x n with meal := 0} := by
  rw [RoutedTree.recordState_succ, RoutedTree.recordStep_stopped T x _ hs]

omit [BorelSpace X] in
theorem recordState_succ_B_of_not_stopped (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = false) :
    (T.recordState x (n + 1)).B = meet (T.recordState x n).B x (T.recordState x n).L := by
  rw [RoutedTree.recordState_succ]
  simp [RoutedTree.recordStep, hs]

omit [BorelSpace X] in
theorem recordState_succ_L_eq_Λ_of_isBranchpoint (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = false)
    (hb : IsBranchpoint (meet (T.recordState x n).B x (T.recordState x n).L)) :
    (T.recordState x (n + 1)).L =
      T.Λ (oppSide T.root (meet (T.recordState x n).B x (T.recordState x n).L)
        (T.recordState x n).L) := by
  classical
  rw [RoutedTree.recordState_succ]
  simp [RoutedTree.recordStep, hs, hb]

omit [BorelSpace X] in
theorem recordState_succ_L_eq_meet_of_not_isBranchpoint (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = false)
    (hb : ¬ IsBranchpoint (meet (T.recordState x n).B x (T.recordState x n).L)) :
    (T.recordState x (n + 1)).L = meet (T.recordState x n).B x (T.recordState x n).L := by
  classical
  rw [RoutedTree.recordState_succ]
  simp [RoutedTree.recordStep, hs, hb]

omit [BorelSpace X] in
theorem recordState_succ_meal_of_not_stopped (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = false) :
    (T.recordState x (n + 1)).meal =
      (T.ν : Measure X) (side (meet (T.recordState x n).B x (T.recordState x n).L)
        (T.recordState x n).L) := by
  rw [RoutedTree.recordState_succ]
  simp [RoutedTree.recordStep, hs]

omit [BorelSpace X] in
theorem recordState_succ_stopped_iff (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = false) :
    (T.recordState x (n + 1)).stopped = true ↔
      meet (T.recordState x n).B x (T.recordState x n).L = x := by
  classical
  rw [RoutedTree.recordState_succ]
  simp [RoutedTree.recordStep, hs]

omit [BorelSpace X] in
theorem recordState_succ_B_of_stopped (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = true) :
    (T.recordState x (n + 1)).B = (T.recordState x n).B := by
  rw [recordState_succ_of_stopped T x hs]

omit [BorelSpace X] in
theorem recordState_succ_L_of_stopped (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = true) :
    (T.recordState x (n + 1)).L = (T.recordState x n).L := by
  rw [recordState_succ_of_stopped T x hs]

omit [BorelSpace X] in
theorem recordState_succ_meal_of_stopped (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = true) :
    (T.recordState x (n + 1)).meal = 0 := by
  rw [recordState_succ_of_stopped T x hs]

omit [BorelSpace X] in
theorem recordState_succ_stopped_of_stopped (x : X) {n : ℕ}
    (hs : (T.recordState x n).stopped = true) :
    (T.recordState x (n + 1)).stopped = true := by
  rw [recordState_succ_of_stopped T x hs]
  exact hs

end RecordUnfolding

/-! ## Elementary geometry helpers -/

section GeometryHelpers

private theorem mk_eq_mk_iff_mem_pacRecord {Y : Type*} [TopologicalSpace Y] {F : Set Y} {a b : Y}
    (ha : a ∈ F) (hb : b ∈ F) :
    ConnectedComponents.mk (⟨a, ha⟩ : F) = ConnectedComponents.mk (⟨b, hb⟩ : F) ↔
      b ∈ connectedComponentIn F a := by
  rw [ConnectedComponents.coe_eq_coe, connectedComponentIn_eq_image ha]
  constructor
  · intro hEq
    exact ⟨⟨b, hb⟩, by rw [hEq]; exact mem_connectedComponent, rfl⟩
  · rintro ⟨c, hc, hcb⟩
    have hceq : c = ⟨b, hb⟩ := Subtype.ext hcb
    rw [connectedComponent_eq hc, hceq]

/-- A degree-one root separates no two other points. -/
theorem root_not_mem_segment_of_degree_one {T : RoutedTree X} (hT : T.IsGood) {x y : X}
    (hx : x ≠ T.root) (hy : y ≠ T.root) : T.root ∉ RealTree.segment x y := by
  intro hmem
  have hcard : ENat.card (ConnectedComponents ↥(({T.root}ᶜ : Set X))) = 1 := hT.root_degree
  have hne : Nonempty (Unique (ConnectedComponents ↥(({T.root}ᶜ : Set X)))) :=
    ENat.card_eq_one_iff_unique.mp hcard
  have hxF : x ∈ ({T.root}ᶜ : Set X) := by simpa using hx
  have hyF : y ∈ ({T.root}ᶜ : Set X) := by simpa using hy
  have hsub : Subsingleton (ConnectedComponents ↥(({T.root}ᶜ : Set X))) :=
    ⟨fun a b => by
      let u := Classical.choice hne
      exact (u.uniq a).trans (u.uniq b).symm⟩
  have hmk : ConnectedComponents.mk (⟨x, hxF⟩ : ↥(({T.root}ᶜ : Set X))) =
      ConnectedComponents.mk (⟨y, hyF⟩ : ↥(({T.root}ᶜ : Set X))) := Subsingleton.elim _ _
  have hcomp : y ∈ connectedComponentIn ({T.root}ᶜ : Set X) x :=
    (mk_eq_mk_iff_mem_pacRecord hxF hyF).mp hmk
  exact (mem_component_iff hT.tree x y T.root).mp hcomp hmem

theorem meet_ne_root_of_degree_one {T : RoutedTree X} (hT : T.IsGood) {x y : X}
    (hx : x ≠ T.root) (hy : y ≠ T.root) : meet T.root x y ≠ T.root := by
  intro h
  have hmem : T.root ∈ RealTree.segment x y := by
    rw [← h]
    exact meet_mem_segment_xy hT.tree T.root x y
  exact root_not_mem_segment_of_degree_one hT hx hy hmem

omit [MeasurableSpace X] [BorelSpace X] in
theorem eq_of_isLeaf_of_isAncestor_of_ne_root {r L x : X} (hL : RealTree.IsLeaf L)
    (hLr : L ≠ r) (hLx : IsAncestor r L x) : x = L := by
  have hmem : L ∈ RealTree.segment r x := hLx
  rcases hL r x hmem with h | h
  · exact (hLr h).elim
  · exact h.symm

theorem root_not_isBranchpoint {T : RoutedTree X} (hT : T.IsGood) :
    ¬ IsBranchpoint T.root := by
  intro hbr
  have hdeg3 : RealTree.degree T.root = 3 :=
    (isBranchpoint_iff_degree_eq_three hT.binary T.root).mp hbr
  norm_num [hT.root_degree] at hdeg3

theorem isLeaf_not_isBranchpoint {T : RoutedTree X} (hT : T.IsGood) {L : X}
    (hL : RealTree.IsLeaf L) : ¬ IsBranchpoint L := by
  intro hbr
  have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
  have hdeg1 : RealTree.degree L = 1 :=
    (@isLeaf_iff_degree_eq_one X _ hT.tree hnt L).mp hL
  have hdeg3 : RealTree.degree L = 3 := (isBranchpoint_iff_degree_eq_three hT.binary L).mp hbr
  norm_num [hdeg1] at hdeg3

end GeometryHelpers

/-! ## Record state invariants -/

section RecordInvariants

/-- Invariant of an active backward record state at index `n`. -/
structure RecordInv (T : RoutedTree X) (x : X) (n : ℕ) : Prop where
  /-- The record position is an ancestor of `x`. -/
  hBx : IsAncestor T.root (T.recordState x n).B x
  /-- The record position is an ancestor of the current target. -/
  hBL : IsAncestor T.root (T.recordState x n).B (T.recordState x n).L
  /-- `x` lies on the side of the current target above the record position. -/
  hxside : x ∈ side (T.recordState x n).B (T.recordState x n).L
  /-- The current target is a leaf. -/
  hLleaf : RealTree.IsLeaf (T.recordState x n).L
  /-- For `n ≥ 1`, the record position is a branchpoint. -/
  hBbranch : n ≠ 0 → IsBranchpoint (T.recordState x n).B
  /-- For `n ≥ 1`, the record position is a strict ancestor of `x`. -/
  hBne : n ≠ 0 → (T.recordState x n).B ≠ x
  /-- For `n ≥ 1`, the record position is a strict ancestor of the target. -/
  hBLstrict : n ≠ 0 → IsStrictAncestor T.root (T.recordState x n).B (T.recordState x n).L
  /-- The record positions are strictly increasing in the genealogical order. -/
  hstep : ∀ m < n,
    IsStrictAncestor T.root (T.recordState x m).B (T.recordState x n).B

/-- The record state invariant holds as long as the backward record is active. -/
theorem recordState_inv_of_not_stopped {T : RoutedTree X} (hT : T.IsGood) (x : X) :
    ∀ n, (T.recordState x n).stopped = false → RecordInv T x n := by
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨RealTree.left_mem_segment T.root x, ?_, ?_,
        hT.initialTarget_leaf.1, ?_, ?_, ?_, ?_⟩
      · exact (root_strictAncestor_initialTarget hT).1
      · simp [RoutedTree.recordState_zero,
          side_root_eq_univ hT T.initialTarget hT.initialTarget_leaf.2.symm]
      · intro h; exact (h rfl).elim
      · intro h; exact (h rfl).elim
      · intro h; exact (h rfl).elim
      · intro m hm; exact (Nat.not_lt_zero m hm).elim
  | succ n ih =>
      intro hstop_succ
      have hstop_n : (T.recordState x n).stopped = false := by
        cases h : (T.recordState x n).stopped
        · rfl
        · exfalso
          have htrue : (T.recordState x (n + 1)).stopped = true :=
            recordState_succ_stopped_of_stopped T x h
          rw [hstop_succ] at htrue
          exact Bool.noConfusion htrue
      have inv := ih hstop_n
      set B := (T.recordState x n).B
      set L := (T.recordState x n).L
      set B' := meet B x L
      have hB'_eq : (T.recordState x (n + 1)).B = B' :=
        recordState_succ_B_of_not_stopped T x hstop_n
      have hB'ne_x : B' ≠ x := by
        intro h
        have htrue : (T.recordState x (n + 1)).stopped = true :=
          (recordState_succ_stopped_iff T x hstop_n).mpr h
        rw [hstop_succ] at htrue
        exact Bool.noConfusion htrue
      have hB'x_seg : B' ∈ RealTree.segment B x := meet_mem_left hT.tree B x L
      have hB'L_seg : B' ∈ RealTree.segment B L := meet_mem_right hT.tree B x L
      have hB'xL_seg : B' ∈ RealTree.segment x L := meet_mem_segment_xy hT.tree B x L
      have hB'_anc_x : IsAncestor T.root B' x :=
        mem_segment_of_mem_segment_right inv.hBx hB'x_seg
      have hB'_anc_L : IsAncestor T.root B' L :=
        mem_segment_of_mem_segment_right inv.hBL hB'L_seg
      have hB_anc_B' : IsAncestor T.root B B' :=
        mem_segment_of_mem_segment_left_of_mid inv.hBx hB'x_seg
      have hB'ne_B : B' ≠ B := by
        by_cases hn0 : n = 0
        · subst hn0
          have hBroot : B = T.root := rfl
          have hLroot : L ≠ T.root := by
            show T.initialTarget ≠ T.root
            exact hT.initialTarget_leaf.2
          have hxroot : x ≠ T.root := by
            intro hxroot
            apply hB'ne_x
            show meet B x L = x
            rw [hBroot, hxroot]
            exact (meet_eq_left_iff hT.tree T.root T.root L).mpr
              (RealTree.left_mem_segment T.root L)
          show meet B x L ≠ B
          rw [hBroot]
          exact meet_ne_root_of_degree_one hT hxroot hLroot
        · intro hEq
          have hBmem : B ∈ RealTree.segment x L := hEq ▸ hB'xL_seg
          have hnot : x ∉ side B L := by
            rw [mem_side_iff hT.tree B L x]
            rintro (hxB | hnot)
            · exact inv.hBne hn0 hxB.symm
            · exact hnot hBmem
          exact hnot inv.hxside
      have hB_step : IsStrictAncestor T.root B B' :=
        ⟨hB_anc_B', fun h => hB'ne_B h.symm⟩
      have hL_ne_root : L ≠ T.root := by
        by_cases hn0 : n = 0
        · subst hn0
          simpa [L] using hT.initialTarget_leaf.2
        · intro hLroot
          have hBanc : IsAncestor T.root B T.root := hLroot ▸ inv.hBL
          have hBeq : B = T.root :=
            isAncestor_antisymm hT.tree hBanc (RealTree.left_mem_segment T.root B)
          exact root_not_isBranchpoint hT (hBeq ▸ inv.hBbranch hn0)
      have hB'ne_L : B' ≠ L := by
        intro hEq
        have hLx : IsAncestor T.root L x := hEq ▸ hB'_anc_x
        have hx_eq_L : x = L :=
          eq_of_isLeaf_of_isAncestor_of_ne_root inv.hLleaf hL_ne_root hLx
        exact hB'ne_x (hEq.trans hx_eq_L.symm)
      have hB'_branch : IsBranchpoint B' :=
        meet_branch hT.tree (x := x) (y := L)
          ⟨hB'x_seg, hB'ne_x⟩ ⟨hB'L_seg, hB'ne_L⟩ hB'ne_B
      have hL_succ : (T.recordState x (n + 1)).L = T.Λ (oppSide T.root B' L) := by
        rw [recordState_succ_L_eq_Λ_of_isBranchpoint T x hstop_n (by simpa [B', B, L] using hB'_branch)]
      have hB'L_strict : IsStrictAncestor T.root B' L := ⟨hB'_anc_L, hB'ne_L⟩
      have hL_opp_mem := (hT.side_image B' L hB'_branch hB'L_strict).2.2.1
      have hLleaf_opp := (hT.side_image B' L hB'_branch hB'L_strict).2.2.2
      have hL_anc : IsAncestor T.root B' (T.recordState x (n + 1)).L := by
        rw [hL_succ]
        exact oppSide_subset_descendants T.root B' L hL_opp_mem.1
      have hB'_ne_root : B' ≠ T.root := fun h =>
        root_not_isBranchpoint hT (h ▸ hB'_branch)
      have hL_succ_ne_B' : (T.recordState x (n + 1)).L ≠ B' := by
        rw [hL_succ]
        intro h
        exact hL_opp_mem.2 h
      have hL_succ_not_side : (T.recordState x (n + 1)).L ∉ side B' L := by
        rw [hL_succ]
        have hmem := hL_opp_mem.1
        rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
        rcases hmem with h | ⟨_, hnot⟩
        · exact (hL_opp_mem.2 h).elim
        · exact hnot
      have hL_succ_strict : IsStrictAncestor T.root B' (T.recordState x (n + 1)).L :=
        ⟨hL_anc, fun h => hL_succ_ne_B' h.symm⟩
      have hside_eq : oppSide T.root B' L = side B' (T.recordState x (n + 1)).L :=
        oppSide_eq_side hT.tree hT.binary hB'_ne_root hB'_branch hB'L_strict
          hL_succ_strict hL_succ_not_side
      have hx_opp : x ∈ oppSide T.root B' L := by
        rw [oppSide, mem_insert_iff, Set.mem_sdiff]
        right
        refine ⟨hB'_anc_x, ?_⟩
        intro hmem
        rcases (mem_side_iff hT.tree B' L x).mp hmem with hxB' | hnot
        · exact hB'ne_x hxB'.symm
        · exact hnot hB'xL_seg
      have hxside_succ : x ∈ side (T.recordState x (n + 1)).B (T.recordState x (n + 1)).L := by
        rw [hB'_eq, ← hside_eq]
        exact hx_opp
      refine ⟨?_, ?_, hxside_succ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hB'_eq]; exact hB'_anc_x
      · rw [hB'_eq]; exact hL_anc
      · rw [hL_succ]; exact hLleaf_opp
      · intro _; rw [hB'_eq]; exact hB'_branch
      · intro _; rw [hB'_eq]; exact hB'ne_x
      · intro _; rw [hB'_eq]; exact hL_succ_strict
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · have h1 := inv.hstep m hlt
          rw [hB'_eq]
          exact isStrictAncestor_trans hT.tree h1 hB_step
        · rw [hB'_eq]
          exact hB_step

end RecordInvariants

/-! ## Stopping index and step decomposition of the record sequence -/

section RecordStop

omit [BorelSpace X] in
theorem exists_recordState_stopped_of_recordLength_ne_top {T : RoutedTree X} {x : X}
    (h : T.recordLength x ≠ ⊤) : ∃ n, (T.recordState x n).stopped = true := by
  by_contra hno
  exact h (RoutedTree.recordLength_eq_top T x hno)

omit [BorelSpace X] in
theorem recordState_B_eq_of_stopped {T : RoutedTree X} {x : X} {N : ℕ}
    (hN : (T.recordState x N).stopped = true)
    (hmin : ∀ k < N, (T.recordState x k).stopped = false) :
    (T.recordState x N).B = x := by
  cases N with
  | zero => simp at hN
  | succ m =>
      have hprev : (T.recordState x m).stopped = false := hmin m (Nat.lt_succ_self m)
      have hiff := (recordState_succ_stopped_iff T x hprev).mp hN
      rw [recordState_succ_B_of_not_stopped T x hprev]
      exact hiff

theorem recordState_L_isLeaf_of_lt {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hmin : ∀ k < N, (T.recordState x k).stopped = false) {k : ℕ} (hk : k < N) :
    RealTree.IsLeaf (T.recordState x k).L :=
  (recordState_inv_of_not_stopped hT x k (hmin k hk)).hLleaf

theorem recordState_B_isBranchpoint_of_lt {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hN : (T.recordState x N).stopped = true)
    (hmin : ∀ k < N, (T.recordState x k).stopped = false)
    (hxbranch : IsBranchpoint x) {k : ℕ} (hk : k < N) :
    IsBranchpoint (T.recordState x (k + 1)).B := by
  by_cases hlt : k + 1 < N
  · exact (recordState_inv_of_not_stopped hT x (k + 1) (hmin (k + 1) hlt)).hBbranch
      (Nat.succ_ne_zero k)
  · have hk1 : k + 1 = N := by omega
    rw [hk1]
    rw [recordState_B_eq_of_stopped hN hmin]
    exact hxbranch

/-- Step decomposition of the record sequence at an active step `k < N`: the new position
`B_{k+1}` is a branchpoint, the new target `L_{k+1}` is the side image on the opposite side, and
the descendant cone splits into the two sides `side B_{k+1} L_k` and `side B_{k+1} L_{k+1}`. -/
structure RecordDecomp (T : RoutedTree X) (x : X) (k : ℕ) : Prop where
  hbranch : IsBranchpoint (T.recordState x (k + 1)).B
  hLk_strict : IsStrictAncestor T.root (T.recordState x (k + 1)).B (T.recordState x k).L
  hLk1_strict : IsStrictAncestor T.root (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L
  hLk1_eq : (T.recordState x (k + 1)).L =
    T.Λ (oppSide T.root (T.recordState x (k + 1)).B (T.recordState x k).L)
  hsep : (T.recordState x (k + 1)).L ∉
    side (T.recordState x (k + 1)).B (T.recordState x k).L
  hopp : oppSide T.root (T.recordState x (k + 1)).B (T.recordState x k).L =
    side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L
  hdesc : descendants T.root (T.recordState x (k + 1)).B =
    side (T.recordState x (k + 1)).B (T.recordState x k).L ∪
      side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L
  hmass_desc : T.mass (descendants T.root (T.recordState x (k + 1)).B) =
    T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) +
      T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L)

theorem recordState_decomp {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hN : (T.recordState x N).stopped = true)
    (hmin : ∀ k < N, (T.recordState x k).stopped = false)
    (hxbranch : IsBranchpoint x) {k : ℕ} (hk : k < N) :
    RecordDecomp T x k := by
  have hact : (T.recordState x k).stopped = false := hmin k hk
  set Bk := (T.recordState x k).B
  set Lk := (T.recordState x k).L
  set Bk1 := (T.recordState x (k + 1)).B
  set Lk1 := (T.recordState x (k + 1)).L
  have hstepB : Bk1 = meet Bk x Lk := recordState_succ_B_of_not_stopped T x hact
  have hbranch : IsBranchpoint Bk1 :=
    recordState_B_isBranchpoint_of_lt hT hN hmin hxbranch hk
  have inv_k := recordState_inv_of_not_stopped hT x k hact
  have hLk1_eq : Lk1 = T.Λ (oppSide T.root Bk1 Lk) := by
    have hbk := recordState_succ_L_eq_Λ_of_isBranchpoint T x hact (by
      rw [← hstepB]; exact hbranch)
    have hL : Lk1 = (T.recordState x (k + 1)).L := rfl
    have hB : Bk1 = (T.recordState x (k + 1)).B := rfl
    have hLk : Lk = (T.recordState x k).L := rfl
    rw [hL, hB, hLk, hbk, recordState_succ_B_of_not_stopped T x hact]
  have hBk1Lk_seg : Bk1 ∈ RealTree.segment Bk Lk := by
    rw [hstepB]
    exact meet_mem_right hT.tree Bk x Lk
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
    root_not_isBranchpoint hT (h ▸ hbranch)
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

/-- The remaining sides `side B_k L_k` of the record sequence are nested. -/
theorem recordState_remaining_side_subset_of_le {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ}
    (hN : (T.recordState x N).stopped = true)
    (hmin : ∀ k < N, (T.recordState x k).stopped = false)
    (hxbranch : IsBranchpoint x) {i k : ℕ} (hik : i ≤ k) (hk : k < N) :
    side (T.recordState x k).B (T.recordState x k).L ⊆
      side (T.recordState x i).B (T.recordState x i).L := by
  induction k, hik using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih =>
      have hjN : j < N := by omega
      have hdec := recordState_decomp hT hN hmin hxbranch hjN
      have hsub := ih hjN
      have hBstep := (recordState_inv_of_not_stopped hT x (j + 1) (hmin (j + 1) (by omega))).hstep
        j (Nat.lt_succ_self j)
      have hBne : (T.recordState x j).B ≠ (T.recordState x (j + 1)).B := fun h => hBstep.2 h
      have hdesc_sub : descendants T.root (T.recordState x (j + 1)).B ⊆
          side (T.recordState x j).B (T.recordState x j).L :=
        descendants_subset_side_of_isStrictAncestor hT.tree hBstep hdec.hLk_strict.1
      intro z hz
      have hz' : z ∈ side (T.recordState x (j + 1)).B (T.recordState x (j + 1)).L := by
        simpa using hz
      have hz'' : z ∈ oppSide T.root (T.recordState x (j + 1)).B (T.recordState x j).L := by
        rw [hdec.hopp]; exact hz'
      exact hsub (hdesc_sub (oppSide_subset_descendants _ _ _ hz''))

/-- Record meal sides are nested: for `1 ≤ i < j ≤ N`, the `j`-th meal side is contained in
the remaining side above `B_i` after the `i`-th meal. -/
theorem recordState_meal_sides_subset {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ}
    (hN : (T.recordState x N).stopped = true)
    (hmin : ∀ k < N, (T.recordState x k).stopped = false)
    (hxbranch : IsBranchpoint x) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) :
    side (T.recordState x j).B (T.recordState x (j - 1)).L ⊆
      side (T.recordState x i).B (T.recordState x i).L := by
  have hjN : j - 1 < N := by omega
  have hsub := recordState_remaining_side_subset_of_le hT hN hmin hxbranch (i := i) (k := j - 1)
    (by omega) hjN
  have hstep : side (T.recordState x j).B (T.recordState x (j - 1)).L ⊆
      side (T.recordState x (j - 1)).B (T.recordState x (j - 1)).L := by
    have hpred : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
    have hact : (T.recordState x (j - 1)).stopped = false := hmin (j - 1) hjN
    have hB : (T.recordState x j).B =
        meet (T.recordState x (j - 1)).B x (T.recordState x (j - 1)).L := by
      rw [← hpred]
      exact recordState_succ_B_of_not_stopped T x hact
    apply side_subset_side_of_mem_segment hT.tree
    rw [hB]
    exact meet_mem_right hT.tree _ _ _
  exact hstep.trans hsub

/-- Distinct record meal sides meet only at the earlier position. -/
theorem recordState_meal_sides_inter_subset_singleton {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ}
    (hN : (T.recordState x N).stopped = true)
    (hmin : ∀ k < N, (T.recordState x k).stopped = false)
    (hxbranch : IsBranchpoint x) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) :
    side (T.recordState x i).B (T.recordState x (i - 1)).L ∩
      side (T.recordState x j).B (T.recordState x (j - 1)).L ⊆
      {(T.recordState x i).B} := by
  have hiN : i < N := by omega
  have hsub := recordState_meal_sides_subset hT hN hmin hxbranch hi hij hj
  have hdec := recordState_decomp hT hN hmin hxbranch (k := i - 1) (by omega)
  have hipred : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
  have hopp : oppSide T.root (T.recordState x i).B (T.recordState x (i - 1)).L =
      side (T.recordState x i).B (T.recordState x i).L := by
    simpa [hipred] using hdec.hopp
  intro z hz
  have hzside : z ∈ side (T.recordState x i).B (T.recordState x i).L :=
    hsub hz.2
  have hzopp : z ∈ oppSide T.root (T.recordState x i).B (T.recordState x (i - 1)).L := by
    rw [hopp]; exact hzside
  rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hzopp
  rcases hzopp with hEq | ⟨_, hnot⟩
  · exact mem_singleton_iff.mpr hEq
  · exact (hnot hz.1).elim

/-- Distinct record meal sides have additive real mass. -/
theorem recordState_meal_sides_mass_add {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ}
    (hN : (T.recordState x N).stopped = true)
    (hmin : ∀ k < N, (T.recordState x k).stopped = false)
    (hxbranch : IsBranchpoint x) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) :
    T.mass (side (T.recordState x i).B (T.recordState x (i - 1)).L ∪
      side (T.recordState x j).B (T.recordState x (j - 1)).L) =
    T.mass (side (T.recordState x i).B (T.recordState x (i - 1)).L) +
      T.mass (side (T.recordState x j).B (T.recordState x (j - 1)).L) :=
  mass_union_of_inter_subset_singleton hT (measurableSet_side hT.tree _ _)
    (recordState_meal_sides_inter_subset_singleton hT hN hmin hxbranch hi hij hj)

end RecordStop

/-! ## Prefix sums and remainder bounds -/

section Remainders

/-- The backward record stops at index `N`: `N` is a stopping index and no earlier index
stops. -/
def RecordStopsAt (T : RoutedTree X) (x : X) (N : ℕ) : Prop :=
  (T.recordState x N).stopped = true ∧
    ∀ k < N, (T.recordState x k).stopped = false

omit [BorelSpace X] in
theorem recordStopsAt_natFind {T : RoutedTree X} {x : X}
    (hx : ∃ n, (T.recordState x n).stopped = true) :
    RecordStopsAt T x (Nat.find hx) :=
  ⟨Nat.find_spec hx, fun _ hk => Bool.eq_false_of_not_eq_true (Nat.find_min hx hk)⟩

/-- The sum of the first `k` backward record meals. -/
noncomputable def recordPrefixSum (T : RoutedTree X) (x : X) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (T.recordState x (j + 1)).meal.toReal

omit [BorelSpace X] in
theorem recordPrefixSum_succ (T : RoutedTree X) (x : X) (k : ℕ) :
    recordPrefixSum T x (k + 1) =
      recordPrefixSum T x k + (T.recordState x (k + 1)).meal.toReal := by
  simp [recordPrefixSum, Finset.sum_range_succ]

omit [BorelSpace X] in
theorem recordPrefixSum_eq_h₁ {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) :
    recordPrefixSum T x N = T.h₁ x :=
  (T.h₁_eq_sum_range_of_stopped x hstop.1).symm

omit [BorelSpace X] in
theorem recordState_succ_meal_toReal_eq {T : RoutedTree X} {x : X} {k : ℕ}
    (hact : (T.recordState x k).stopped = false) :
    (T.recordState x (k + 1)).meal.toReal =
      T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) := by
  rw [recordState_succ_meal_of_not_stopped T x hact, recordState_succ_B_of_not_stopped T x hact]
  rfl

omit [BorelSpace X] in
theorem natFind_eq_of_recordStopsAt {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) :
    Nat.find (⟨N, hstop.1⟩ : ∃ n, (T.recordState x n).stopped = true) = N := by
  rw [Nat.find_eq_iff]
  refine ⟨hstop.1, fun n hn => ?_⟩
  rw [hstop.2 n hn]
  exact Bool.noConfusion

omit [BorelSpace X] in
theorem recordState_L_eq_outgoingTarget {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) :
    (T.recordState x N).L = T.outgoingTarget x := by
  have hx : ∃ n, (T.recordState x n).stopped = true := ⟨N, hstop.1⟩
  rw [T.outgoingTarget_of_exists x hx, natFind_eq_of_recordStopsAt hstop]

theorem recordState_B_step_strict {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) {k : ℕ} (hk : k < N) :
    IsStrictAncestor T.root (T.recordState x k).B (T.recordState x (k + 1)).B := by
  by_cases hlt : k + 1 < N
  · exact (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hlt)).hstep k
      (Nat.lt_succ_self k)
  · have hk1 : k + 1 = N := by omega
    rw [hk1, recordState_B_eq_of_stopped hstop.1 hstop.2]
    by_cases hk0 : k = 0
    · subst hk0
      have hxroot : x ≠ T.root := fun h => root_not_isBranchpoint hT (h ▸ hxbranch)
      exact ⟨RealTree.left_mem_segment T.root x, fun h => hxroot h.symm⟩
    · have inv := recordState_inv_of_not_stopped hT x k (hstop.2 k hk)
      exact ⟨inv.hBx, inv.hBne hk0⟩

/-- The remaining appetite `h₁ x - S_k`. -/
noncomputable def recordRemainder (T : RoutedTree X) (x : X) (k : ℕ) : ℝ :=
  T.h₁ x - recordPrefixSum T x k

/-- The remaining appetite at the upper endpoint `h₂ x`. -/
noncomputable def recordRemainder₂ (T : RoutedTree X) (x : X) (k : ℕ) : ℝ :=
  T.h₂ x - recordPrefixSum T x k

omit [BorelSpace X] in
theorem recordRemainder_succ (T : RoutedTree X) (x : X) (k : ℕ) :
    recordRemainder T x k =
      (T.recordState x (k + 1)).meal.toReal + recordRemainder T x (k + 1) := by
  rw [recordRemainder, recordRemainder, recordPrefixSum_succ]
  ring

omit [BorelSpace X] in
theorem recordRemainder₂_succ (T : RoutedTree X) (x : X) (k : ℕ) :
    recordRemainder₂ T x k =
      (T.recordState x (k + 1)).meal.toReal + recordRemainder₂ T x (k + 1) := by
  rw [recordRemainder₂, recordRemainder₂, recordPrefixSum_succ]
  ring

omit [BorelSpace X] in
theorem recordRemainder_eq_zero {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) :
    recordRemainder T x N = 0 := by
  rw [recordRemainder, recordPrefixSum_eq_h₁ hstop, sub_self]

omit [BorelSpace X] in
theorem recordRemainder₂_eq {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) :
    recordRemainder₂ T x N = T.mass (side x (T.outgoingTarget x)) := by
  rw [recordRemainder₂, recordPrefixSum_eq_h₁ hstop, T.h₂_def x]
  ring

omit [BorelSpace X] in
theorem recordRemainder_nonneg {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) {k : ℕ} (hk : k ≤ N) :
    0 ≤ recordRemainder T x k := by
  have hsum := Finset.sum_Ico_eq_sub
    (f := fun j => (T.recordState x (j + 1)).meal.toReal) (m := k) (n := N) hk
  have heq : recordRemainder T x k =
      ∑ j ∈ Finset.Ico k N, (T.recordState x (j + 1)).meal.toReal := by
    rw [recordRemainder, ← recordPrefixSum_eq_h₁ hstop]
    exact hsum.symm
  rw [heq]
  exact Finset.sum_nonneg (fun j _ => ENNReal.toReal_nonneg)

/-- General remainder bound: a nonnegative sequence with the record-meal recurrence and a base
bound at `N` is bounded by the side mass at every step. -/
theorem record_remainder_le {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) (H : ℕ → ℝ)
    (hrec : ∀ k < N, H k = (T.recordState x (k + 1)).meal.toReal + H (k + 1))
    (hbase : H N ≤ T.mass (side (T.recordState x N).B (T.recordState x N).L)) :
    (∀ k ≤ N, H k ≤ T.mass (side (T.recordState x k).B (T.recordState x k).L)) ∧
    (∀ k < N, H k ≤ T.mass (descendants T.root (T.recordState x (k + 1)).B)) := by
  have hP : ∀ k (hk : k ≤ N), H k ≤
      T.mass (side (T.recordState x k).B (T.recordState x k).L) ∧
      (k < N → H k ≤ T.mass (descendants T.root (T.recordState x (k + 1)).B)) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
        exact ⟨hbase, fun h => (Nat.lt_irrefl N h).elim⟩
    | of_succ k hkN ih =>
        have hdec := recordState_decomp hT hstop.1 hstop.2 hxbranch hkN
        have hmeal : (T.recordState x (k + 1)).meal.toReal =
            T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) :=
          recordState_succ_meal_toReal_eq (hstop.2 k hkN)
        have hstep := recordState_B_step_strict hT hstop hxbranch hkN
        have hsub : descendants T.root (T.recordState x (k + 1)).B ⊆
            side (T.recordState x k).B (T.recordState x k).L :=
          descendants_subset_side_of_isStrictAncestor hT.tree hstep hdec.hLk_strict.1
        have hle_desc : H k ≤
            T.mass (descendants T.root (T.recordState x (k + 1)).B) := by
          rw [hrec k hkN, hmeal]
          calc T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) + H (k + 1)
              ≤ T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) +
                  T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L) := by
                gcongr
                exact ih.1
            _ = T.mass (descendants T.root (T.recordState x (k + 1)).B) := hdec.hmass_desc.symm
        exact ⟨le_trans hle_desc (mass_mono T hsub), fun _ => hle_desc⟩
  exact ⟨fun k hk => (hP k hk).1, fun k hk => (hP k (le_of_lt hk)).2 hk⟩

theorem recordRemainder_le {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    (∀ k ≤ N, recordRemainder T x k ≤
      T.mass (side (T.recordState x k).B (T.recordState x k).L)) ∧
    (∀ k < N, recordRemainder T x k ≤
      T.mass (descendants T.root (T.recordState x (k + 1)).B)) := by
  refine record_remainder_le hT hstop hxbranch (recordRemainder T x)
    (fun k _ => recordRemainder_succ T x k) ?_
  rw [recordRemainder_eq_zero hstop]
  exact mass_nonneg T _

theorem recordRemainder₂_le {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    (∀ k ≤ N, recordRemainder₂ T x k ≤
      T.mass (side (T.recordState x k).B (T.recordState x k).L)) ∧
    (∀ k < N, recordRemainder₂ T x k ≤
      T.mass (descendants T.root (T.recordState x (k + 1)).B)) := by
  refine record_remainder_le hT hstop hxbranch (recordRemainder₂ T x)
    (fun k _ => recordRemainder₂_succ T x k) ?_
  rw [recordRemainder₂_eq hstop, recordState_B_eq_of_stopped hstop.1 hstop.2,
    recordState_L_eq_outgoingTarget hstop]

omit [BorelSpace X] in
theorem recordRemainder₂_nonneg {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) {k : ℕ} (hk : k ≤ N) :
    0 ≤ recordRemainder₂ T x k := by
  rw [recordRemainder₂, T.h₂_def x]
  have h₁ := recordRemainder_nonneg hstop hk
  have hmass : 0 ≤ T.mass (side x (T.outgoingTarget x)) := mass_nonneg T _
  simp only [recordRemainder] at h₁
  linarith

end Remainders

/-! ## Matching Pac-Man at `h₁(x)` with the record sequence -/

section H1Matching

omit [BorelSpace X] in
theorem recordRemainder_zero (T : RoutedTree X) (x : X) :
    recordRemainder T x 0 = T.h₁ x := by
  simp [recordRemainder, recordPrefixSum]

theorem recordRemainder_pos_of_lt {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) {k : ℕ} (hk : k < N) :
    0 < recordRemainder T x k := by
  have hdec := recordState_decomp hT hstop.1 hstop.2 hxbranch hk
  have hm : (T.recordState x (k + 1)).meal.toReal =
      T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) :=
    recordState_succ_meal_toReal_eq (hstop.2 k hk)
  have hpos : 0 < T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) :=
    mass_side_pos_of_isStrictAncestor hT hdec.hLk_strict
  have hnonneg : 0 ≤ recordRemainder T x (k + 1) :=
    recordRemainder_nonneg hstop (by omega)
  rw [recordRemainder_succ T x k, hm]
  linarith

theorem firstCrossing_recordState_eq {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (_hxbranch : IsBranchpoint x) {k : ℕ} (hk : k < N)
    {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ T.mass (side (T.recordState x k).B (T.recordState x k).L))
    (hlo : T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) ≤ u)
    (hhi : u ≤ T.mass (descendants T.root (T.recordState x (k + 1)).B)) :
    T.firstCrossing (T.recordState x k).B (T.recordState x k).L u =
      (T.recordState x (k + 1)).B := by
  have hact : (T.recordState x k).stopped = false := hstop.2 k hk
  have hBL : IsAncestor T.root (T.recordState x k).B (T.recordState x k).L := by
    by_cases hk0 : k = 0
    · subst hk0
      simpa [RoutedTree.recordState_zero] using (root_strictAncestor_initialTarget hT).1
    · exact (recordState_inv_of_not_stopped hT x k hact).hBL
  have hmem : (T.recordState x (k + 1)).B ∈
      RealTree.segment (T.recordState x k).B (T.recordState x k).L := by
    rw [recordState_succ_B_of_not_stopped T x hact]
    exact meet_mem_right hT.tree _ x _
  refine (firstCrossing_eq_iff hT hBL hmem hu0 hu1).mpr ⟨?_, ?_⟩
  · show T.crossingLower (T.recordState x k).L (T.recordState x (k + 1)).B ≤ u
    rw [RoutedTree.crossingLower_def]
    exact hlo
  · by_cases heq : (T.recordState x (k + 1)).B = (T.recordState x k).B
    · rw [heq, RoutedTree.crossingUpper_of_eq]
      exact hu1
    · rw [RoutedTree.crossingUpper_of_ne heq]
      exact hhi

/-- At `h₁(x)` and every index `k < N`, the Pac-Man state is the backward record state, with
remaining appetite equal to the sum of the remaining record meals. -/
theorem pacState_h₁_eq_recordState_of_lt {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    {k : ℕ} (hk : k < N) :
    (T.pacState (T.h₁ x) k).B = (T.recordState x k).B ∧
    (T.pacState (T.h₁ x) k).L = (T.recordState x k).L ∧
    (T.pacState (T.h₁ x) k).meal = (T.recordState x k).meal ∧
    (T.pacState (T.h₁ x) k).stopped = (T.recordState x k).stopped ∧
    (T.pacState (T.h₁ x) k).H = recordRemainder T x k := by
  induction k with
  | zero =>
      refine ⟨by simp, by simp, by simp, by simp, ?_⟩
      rw [recordRemainder_zero]
      simp
  | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_lt hk
      rcases ih hkN with ⟨hB, hL, hmeal, hstop_eq, hH⟩
      have hact_pac : (T.pacState (T.h₁ x) k).stopped = false := by
        rw [hstop_eq]
        exact hstop.2 k hkN
      have hu0 : 0 ≤ (T.pacState (T.h₁ x) k).H := by
        rw [hH]
        exact recordRemainder_nonneg hstop (le_of_lt hkN)
      have hu1 : (T.pacState (T.h₁ x) k).H ≤
          T.mass (side (T.recordState x k).B (T.recordState x k).L) := by
        rw [hH]
        exact (recordRemainder_le hT hstop hxbranch).1 k (le_of_lt hkN)
      have hlo : T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) ≤
          (T.pacState (T.h₁ x) k).H := by
        have hmt := recordState_succ_meal_toReal_eq (T := T) (x := x) (k := k) (hstop.2 k hkN)
        rw [hH, recordRemainder_succ T x k, ← hmt]
        have hnonneg := recordRemainder_nonneg hstop (show k + 1 ≤ N by omega)
        linarith
      have hhi : (T.pacState (T.h₁ x) k).H ≤
          T.mass (descendants T.root (T.recordState x (k + 1)).B) := by
        rw [hH]
        exact (recordRemainder_le hT hstop hxbranch).2 k hkN
      have hfc := firstCrossing_recordState_eq hT hstop hxbranch hkN hu0 hu1 hlo hhi
      have hB_succ : (T.pacState (T.h₁ x) (k + 1)).B =
          (T.recordState x (k + 1)).B := by
        rw [pacState_succ_B hact_pac, hB, hL]
        exact hfc
      have hmeal_succ : (T.pacState (T.h₁ x) (k + 1)).meal =
          (T.recordState x (k + 1)).meal := by
        rw [pacState_succ_meal hact_pac, hB, hL, hfc,
          recordState_succ_meal_of_not_stopped T x (hstop.2 k hkN),
          ← recordState_succ_B_of_not_stopped T x (hstop.2 k hkN)]
      have hH_succ : (T.pacState (T.h₁ x) (k + 1)).H = recordRemainder T x (k + 1) := by
        have hmt : ((T.ν : Measure X)
            (side (T.recordState x (k + 1)).B (T.recordState x k).L)).toReal =
            (T.recordState x (k + 1)).meal.toReal := by
          rw [recordState_succ_meal_toReal_eq (T := T) (x := x) (k := k) (hstop.2 k hkN)]
          rfl
        rw [pacState_succ_H hact_pac, hB, hL, hfc, hH, hmt, recordRemainder_succ T x k]
        ring
      have hHpos : 0 < recordRemainder T x (k + 1) :=
        recordRemainder_pos_of_lt hT hstop hxbranch hk
      have hact_pac' : (T.pacState (T.h₁ x) (k + 1)).stopped = false := by
        by_contra hne
        have htrue : (T.pacState (T.h₁ x) (k + 1)).stopped = true :=
          Bool.eq_true_of_not_eq_false hne
        have hzero : (T.pacState (T.h₁ x) (k + 1)).H = 0 := by
          rw [pacState_succ_H hact_pac]
          exact (pacState_succ_stopped_iff hact_pac).mp htrue
        rw [hH_succ] at hzero
        linarith
      have hbranch_succ : IsBranchpoint (T.recordState x (k + 1)).B :=
        recordState_B_isBranchpoint_of_lt hT hstop.1 hstop.2 hxbranch hkN
      have hL_succ : (T.pacState (T.h₁ x) (k + 1)).L =
          (T.recordState x (k + 1)).L := by
        rw [pacState_succ_L_eq_Λ_oppSide hact_pac hact_pac', hL, hB_succ,
          recordState_succ_L_eq_Λ_of_isBranchpoint T x (hstop.2 k hkN)
            (recordState_succ_B_of_not_stopped T x (hstop.2 k hkN) ▸ hbranch_succ)]
        rw [← recordState_succ_B_of_not_stopped T x (hstop.2 k hkN)]
      refine ⟨hB_succ, hL_succ, hmeal_succ, ?_, hH_succ⟩
      rw [hact_pac', hstop.2 (k + 1) hk]

/-- At `h₁(x)` the Pac-Man trajectory stops at step `N` at position `x`, keeping the previous
record target as its stopped target. -/
theorem pacState_h₁_at_stop {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    N ≠ 0 ∧
    (T.pacState (T.h₁ x) N).B = x ∧
    (T.pacState (T.h₁ x) N).L = (T.recordState x (N - 1)).L ∧
    (T.pacState (T.h₁ x) N).meal = (T.recordState x N).meal ∧
    (T.pacState (T.h₁ x) N).stopped = true ∧
    (T.pacState (T.h₁ x) N).H = 0 := by
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 := hstop.1
    rw [h0] at h1
    simp at h1
  have hk : N - 1 < N := by omega
  have hmatch := pacState_h₁_eq_recordState_of_lt hT hstop hxbranch hk
  rcases hmatch with ⟨hB, hL, hmeal, hstop_eq, hH⟩
  have hact_pac : (T.pacState (T.h₁ x) (N - 1)).stopped = false := by
    rw [hstop_eq]
    exact hstop.2 (N - 1) hk
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hH_rem : recordRemainder T x (N - 1) =
      (T.recordState x N).meal.toReal := by
    have h := recordRemainder_succ T x (N - 1)
    rw [hpred, recordRemainder_eq_zero hstop] at h
    linarith
  have hu0 : 0 ≤ (T.pacState (T.h₁ x) (N - 1)).H := by
    rw [hH, hH_rem]
    exact ENNReal.toReal_nonneg
  have hu1 : (T.pacState (T.h₁ x) (N - 1)).H ≤
      T.mass (side (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L) := by
    rw [hH]
    exact (recordRemainder_le hT hstop hxbranch).1 (N - 1) (le_of_lt hk)
  have hlo : T.mass (side (T.recordState x (N - 1 + 1)).B (T.recordState x (N - 1)).L) ≤
      (T.pacState (T.h₁ x) (N - 1)).H := by
    have hmt := recordState_succ_meal_toReal_eq (T := T) (x := x) (k := N - 1)
      (hstop.2 (N - 1) hk)
    rw [hpred] at hmt
    rw [hpred, hH, hH_rem, hmt]
  have hhi : (T.pacState (T.h₁ x) (N - 1)).H ≤
      T.mass (descendants T.root (T.recordState x (N - 1 + 1)).B) := by
    rw [hH]
    exact (recordRemainder_le hT hstop hxbranch).2 (N - 1) hk
  have hfc := firstCrossing_recordState_eq hT hstop hxbranch hk hu0 hu1 hlo hhi
  have hfc' : T.firstCrossing (T.pacState (T.h₁ x) (N - 1)).B
      (T.pacState (T.h₁ x) (N - 1)).L (T.pacState (T.h₁ x) (N - 1)).H =
      x := by
    rw [hB, hL, hfc, hpred, recordState_B_eq_of_stopped hstop.1 hstop.2]
  have hmealN : (T.recordState x N).meal =
      (T.ν : Measure X) (side x (T.recordState x (N - 1)).L) := by
    have h := recordState_succ_meal_of_not_stopped T x (hstop.2 (N - 1) hk)
    rw [hpred] at h
    have hBmeet := recordState_succ_B_of_not_stopped T x (hstop.2 (N - 1) hk)
    rw [hpred] at hBmeet
    rw [← hBmeet, recordState_B_eq_of_stopped hstop.1 hstop.2] at h
    exact h
  have hsub : (T.pacState (T.h₁ x) (N - 1)).H -
      ((T.ν : Measure X) (side (T.firstCrossing (T.pacState (T.h₁ x) (N - 1)).B
        (T.pacState (T.h₁ x) (N - 1)).L (T.pacState (T.h₁ x) (N - 1)).H)
        (T.pacState (T.h₁ x) (N - 1)).L)).toReal = 0 := by
    rw [hfc', hL, hH, hH_rem, hmealN]
    ring
  have hstep : T.pacState (T.h₁ x) N =
      ⟨x, (T.pacState (T.h₁ x) (N - 1)).L, 0,
        (T.ν : Measure X) (side x (T.pacState (T.h₁ x) (N - 1)).L), true⟩ := by
    rw [← hpred, RoutedTree.pacState_succ]
    rw [RoutedTree.pacStep_of_not_stopped_of_sub_eq_zero _ _ hact_pac]
    · have hpred' : N - 1 + 1 - 1 = N - 1 := by omega
      rw [hfc', hpred']
    · exact hsub
  refine ⟨hN0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]
  · rw [hstep, hL]
  · rw [hstep, hL, ← hmealN]
  · rw [hstep]
  · rw [hstep]

end H1Matching

/-! ## Matching Pac-Man at `h₂(x)` and the extra final meal -/

section H2Matching

theorem outgoingTarget_eq_Λ {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) (_hT : T.IsGood) :
    T.outgoingTarget x = T.Λ (oppSide T.root x (T.recordState x (N - 1)).L) := by
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 := hstop.1
    rw [h0] at h1
    simp at h1
  have hk : N - 1 < N := by omega
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hBmeet := recordState_succ_B_of_not_stopped T x (hstop.2 (N - 1) hk)
  rw [hpred] at hBmeet
  have hBN := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hmeet_eq : meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L = x := by
    rw [← hBmeet, hBN]
  have hbranch_meet : IsBranchpoint
      (meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L) := by
    rw [hmeet_eq]; exact hxbranch
  have h := recordState_succ_L_eq_Λ_of_isBranchpoint T x (hstop.2 (N - 1) hk) hbranch_meet
  rw [hpred] at h
  rw [← recordState_L_eq_outgoingTarget hstop, h, hmeet_eq]

theorem outgoingTarget_strictAncestor {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    IsStrictAncestor T.root x (T.outgoingTarget x) := by
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 := hstop.1
    rw [h0] at h1
    simp at h1
  have hk : N - 1 < N := by omega
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hdec := recordState_decomp hT hstop.1 hstop.2 hxbranch hk
  have h := hdec.hLk1_strict
  rw [hpred] at h
  have hBN := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hLN := recordState_L_eq_outgoingTarget hstop
  rw [hBN, hLN] at h
  exact h

theorem outgoingTarget_mass_pos {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    0 < T.mass (side x (T.outgoingTarget x)) :=
  mass_side_pos_of_isStrictAncestor hT (outgoingTarget_strictAncestor hT hstop hxbranch)

omit [BorelSpace X] in
theorem recordRemainder₂_eq_add (T : RoutedTree X) (x : X) (k : ℕ) :
    recordRemainder₂ T x k = recordRemainder T x k + T.mass (side x (T.outgoingTarget x)) := by
  rw [recordRemainder₂, recordRemainder, T.h₂_def x]
  ring

theorem recordRemainder₂_pos {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) {k : ℕ} (hk : k ≤ N) :
    0 < recordRemainder₂ T x k := by
  rw [recordRemainder₂_eq_add T x k]
  have h1 := recordRemainder_nonneg hstop hk
  have h2 := outgoingTarget_mass_pos hT hstop hxbranch
  linarith

/-- At `h₂(x)` and every index `k < N`, the Pac-Man state is the backward record state. -/
theorem pacState_h₂_eq_recordState_of_lt {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    {k : ℕ} (hk : k < N) :
    (T.pacState (T.h₂ x) k).B = (T.recordState x k).B ∧
    (T.pacState (T.h₂ x) k).L = (T.recordState x k).L ∧
    (T.pacState (T.h₂ x) k).meal = (T.recordState x k).meal ∧
    (T.pacState (T.h₂ x) k).stopped = (T.recordState x k).stopped ∧
    (T.pacState (T.h₂ x) k).H = recordRemainder₂ T x k := by
  induction k with
  | zero =>
      refine ⟨by simp, by simp, by simp, by simp, ?_⟩
      simp [recordRemainder₂, recordPrefixSum]
  | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_lt hk
      rcases ih hkN with ⟨hB, hL, hmeal, hstop_eq, hH⟩
      have hact_pac : (T.pacState (T.h₂ x) k).stopped = false := by
        rw [hstop_eq]
        exact hstop.2 k hkN
      have hu0 : 0 ≤ (T.pacState (T.h₂ x) k).H := by
        rw [hH]
        exact recordRemainder₂_nonneg hstop (le_of_lt hkN)
      have hu1 : (T.pacState (T.h₂ x) k).H ≤
          T.mass (side (T.recordState x k).B (T.recordState x k).L) := by
        rw [hH]
        exact (recordRemainder₂_le hT hstop hxbranch).1 k (le_of_lt hkN)
      have hlo : T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) ≤
          (T.pacState (T.h₂ x) k).H := by
        have hmt := recordState_succ_meal_toReal_eq (T := T) (x := x) (k := k) (hstop.2 k hkN)
        rw [hH, recordRemainder₂_succ T x k, ← hmt]
        have hnonneg := recordRemainder₂_nonneg hstop (show k + 1 ≤ N by omega)
        linarith
      have hhi : (T.pacState (T.h₂ x) k).H ≤
          T.mass (descendants T.root (T.recordState x (k + 1)).B) := by
        rw [hH]
        exact (recordRemainder₂_le hT hstop hxbranch).2 k hkN
      have hfc := firstCrossing_recordState_eq hT hstop hxbranch hkN hu0 hu1 hlo hhi
      have hB_succ : (T.pacState (T.h₂ x) (k + 1)).B =
          (T.recordState x (k + 1)).B := by
        rw [pacState_succ_B hact_pac, hB, hL]
        exact hfc
      have hmeal_succ : (T.pacState (T.h₂ x) (k + 1)).meal =
          (T.recordState x (k + 1)).meal := by
        rw [pacState_succ_meal hact_pac, hB, hL, hfc,
          recordState_succ_meal_of_not_stopped T x (hstop.2 k hkN),
          ← recordState_succ_B_of_not_stopped T x (hstop.2 k hkN)]
      have hH_succ : (T.pacState (T.h₂ x) (k + 1)).H = recordRemainder₂ T x (k + 1) := by
        have hmt : ((T.ν : Measure X)
            (side (T.recordState x (k + 1)).B (T.recordState x k).L)).toReal =
            (T.recordState x (k + 1)).meal.toReal := by
          rw [recordState_succ_meal_toReal_eq (T := T) (x := x) (k := k) (hstop.2 k hkN)]
          rfl
        rw [pacState_succ_H hact_pac, hB, hL, hfc, hH, hmt, recordRemainder₂_succ T x k]
        ring
      have hHpos : 0 < recordRemainder₂ T x (k + 1) :=
        recordRemainder₂_pos hT hstop hxbranch (show k + 1 ≤ N by omega)
      have hact_pac' : (T.pacState (T.h₂ x) (k + 1)).stopped = false := by
        by_contra hne
        have htrue : (T.pacState (T.h₂ x) (k + 1)).stopped = true :=
          Bool.eq_true_of_not_eq_false hne
        have hzero : (T.pacState (T.h₂ x) (k + 1)).H = 0 := by
          rw [pacState_succ_H hact_pac]
          exact (pacState_succ_stopped_iff hact_pac).mp htrue
        rw [hH_succ] at hzero
        linarith
      have hbranch_succ : IsBranchpoint (T.recordState x (k + 1)).B :=
        recordState_B_isBranchpoint_of_lt hT hstop.1 hstop.2 hxbranch hkN
      have hL_succ : (T.pacState (T.h₂ x) (k + 1)).L =
          (T.recordState x (k + 1)).L := by
        rw [pacState_succ_L_eq_Λ_oppSide hact_pac hact_pac', hL, hB_succ,
          recordState_succ_L_eq_Λ_of_isBranchpoint T x (hstop.2 k hkN)
            (recordState_succ_B_of_not_stopped T x (hstop.2 k hkN) ▸ hbranch_succ)]
        rw [← recordState_succ_B_of_not_stopped T x (hstop.2 k hkN)]
      refine ⟨hB_succ, hL_succ, hmeal_succ, ?_, hH_succ⟩
      rw [hact_pac', hstop.2 (k + 1) hk]

/-- At `h₂(x)` the state at step `N` is the record state with the extra full-side appetite
`ν(side x (outgoingTarget x))` and is still active. -/
theorem pacState_h₂_at_stop {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    (T.pacState (T.h₂ x) N).B = x ∧
    (T.pacState (T.h₂ x) N).L = T.outgoingTarget x ∧
    (T.pacState (T.h₂ x) N).meal = (T.recordState x N).meal ∧
    (T.pacState (T.h₂ x) N).stopped = false ∧
    (T.pacState (T.h₂ x) N).H = T.mass (side x (T.outgoingTarget x)) := by
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 := hstop.1
    rw [h0] at h1
    simp at h1
  have hk : N - 1 < N := by omega
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hmatch := pacState_h₂_eq_recordState_of_lt hT hstop hxbranch hk
  rcases hmatch with ⟨hB, hL, hmeal, hstop_eq, hH⟩
  have hact_pac : (T.pacState (T.h₂ x) (N - 1)).stopped = false := by
    rw [hstop_eq]
    exact hstop.2 (N - 1) hk
  have hH_rem : recordRemainder₂ T x (N - 1) =
      (T.recordState x N).meal.toReal + T.mass (side x (T.outgoingTarget x)) := by
    have h := recordRemainder₂_succ T x (N - 1)
    rw [hpred, recordRemainder₂_eq hstop] at h
    linarith
  have hu0 : 0 ≤ (T.pacState (T.h₂ x) (N - 1)).H := by
    rw [hH]
    exact recordRemainder₂_nonneg hstop (le_of_lt hk)
  have hu1 : (T.pacState (T.h₂ x) (N - 1)).H ≤
      T.mass (side (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L) := by
    rw [hH]
    exact (recordRemainder₂_le hT hstop hxbranch).1 (N - 1) (le_of_lt hk)
  have hlo : T.mass (side (T.recordState x (N - 1 + 1)).B (T.recordState x (N - 1)).L) ≤
      (T.pacState (T.h₂ x) (N - 1)).H := by
    have hmt := recordState_succ_meal_toReal_eq (T := T) (x := x) (k := N - 1)
      (hstop.2 (N - 1) hk)
    rw [hpred] at hmt
    rw [hpred, hH, hH_rem, hmt]
    have he := mass_nonneg T (side x (T.outgoingTarget x))
    linarith
  have hhi : (T.pacState (T.h₂ x) (N - 1)).H ≤
      T.mass (descendants T.root (T.recordState x (N - 1 + 1)).B) := by
    rw [hH]
    exact (recordRemainder₂_le hT hstop hxbranch).2 (N - 1) hk
  have hfc := firstCrossing_recordState_eq hT hstop hxbranch hk hu0 hu1 hlo hhi
  have hBN := recordState_B_eq_of_stopped hstop.1 hstop.2
  have hfc' : T.firstCrossing (T.pacState (T.h₂ x) (N - 1)).B
      (T.pacState (T.h₂ x) (N - 1)).L (T.pacState (T.h₂ x) (N - 1)).H = x := by
    rw [hB, hL, hfc, hpred, hBN]
  have hmealN : (T.recordState x N).meal =
      (T.ν : Measure X) (side x (T.recordState x (N - 1)).L) := by
    have h := recordState_succ_meal_of_not_stopped T x (hstop.2 (N - 1) hk)
    rw [hpred] at h
    have hBmeet := recordState_succ_B_of_not_stopped T x (hstop.2 (N - 1) hk)
    rw [hpred] at hBmeet
    rw [← hBmeet, hBN] at h
    exact h
  have hsub : (T.pacState (T.h₂ x) (N - 1)).H -
      ((T.ν : Measure X) (side x (T.recordState x (N - 1)).L)).toReal =
      T.mass (side x (T.outgoingTarget x)) := by
    rw [hH, hH_rem, hmealN]
    ring
  have houtΛ := outgoingTarget_eq_Λ hstop hxbranch hT
  have hpred' : N - 1 + 1 - 1 = N - 1 := by omega
  have hstep : T.pacState (T.h₂ x) N =
      ⟨x, T.outgoingTarget x, T.mass (side x (T.outgoingTarget x)),
        (T.ν : Measure X) (side x (T.recordState x (N - 1)).L), false⟩ := by
    rw [← hpred, RoutedTree.pacState_succ]
    rw [RoutedTree.pacStep_of_not_stopped_of_sub_ne_zero _ _ hact_pac]
    · rw [hpred', hfc', hL, hsub, houtΛ]
    · intro hzero
      rw [hfc', hL, hsub] at hzero
      exact (ne_of_gt (outgoingTarget_mass_pos hT hstop hxbranch)) hzero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]
  · rw [hstep]
  · rw [hstep]; exact hmealN.symm
  · rw [hstep]
  · rw [hstep]

/-- The extra final full-side meal at `h₂(x)`: at step `N+1` Pac-Man eats the whole side
`side x (outgoingTarget x)` at `x` and stops. -/
theorem pacState_h₂_extra_meal {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    (T.pacState (T.h₂ x) (N + 1)).B = x ∧
    (T.pacState (T.h₂ x) (N + 1)).L = T.outgoingTarget x ∧
    (T.pacState (T.h₂ x) (N + 1)).meal =
      (T.ν : Measure X) (side x (T.outgoingTarget x)) ∧
    (T.pacState (T.h₂ x) (N + 1)).stopped = true ∧
    (T.pacState (T.h₂ x) (N + 1)).H = 0 := by
  rcases pacState_h₂_at_stop hT hstop hxbranch with ⟨hB, hL, hmeal, hstop', hH⟩
  have hstrict := outgoingTarget_strictAncestor hT hstop hxbranch
  have hbL : IsAncestor T.root x (T.outgoingTarget x) := hstrict.1
  have hxmem : x ∈ RealTree.segment x (T.outgoingTarget x) :=
    RealTree.left_mem_segment x (T.outgoingTarget x)
  have he0 : 0 ≤ T.mass (side x (T.outgoingTarget x)) := mass_nonneg T _
  have he1 : T.mass (side x (T.outgoingTarget x)) ≤
      T.mass (side x (T.outgoingTarget x)) := le_rfl
  have hfc : T.firstCrossing x (T.outgoingTarget x)
      (T.mass (side x (T.outgoingTarget x))) = x := by
    refine (firstCrossing_eq_iff hT hbL hxmem he0 he1).mpr ⟨?_, ?_⟩
    · rw [RoutedTree.crossingLower_def]
    · rw [RoutedTree.crossingUpper_of_eq]
  have hact : (T.pacState (T.h₂ x) N).stopped = false := hstop'
  have hsub : (T.pacState (T.h₂ x) N).H -
      ((T.ν : Measure X) (side (T.firstCrossing (T.pacState (T.h₂ x) N).B
        (T.pacState (T.h₂ x) N).L (T.pacState (T.h₂ x) N).H)
        (T.pacState (T.h₂ x) N).L)).toReal = 0 := by
    rw [hB, hL, hH, hfc]
    exact sub_self (T.mass (side x (T.outgoingTarget x)))
  have hstep : T.pacState (T.h₂ x) (N + 1) =
      ⟨x, T.outgoingTarget x, 0,
        (T.ν : Measure X) (side x (T.outgoingTarget x)), true⟩ := by
    rw [RoutedTree.pacState_succ]
    rw [RoutedTree.pacStep_of_not_stopped_of_sub_eq_zero _ _ hact hsub, hB, hL, hH, hfc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hstep]

end H2Matching

/-! ## Finite replay at `h₁(x)`: `pacPoint` and finite weighted sum -/

section FiniteReplay

omit [BorelSpace X] in
theorem h₁_nonneg {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) : 0 ≤ T.h₁ x := by
  rw [← recordRemainder_zero T x]
  exact recordRemainder_nonneg hstop (Nat.zero_le N)

theorem h₁_le_one {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) : T.h₁ x ≤ 1 := by
  rw [← recordRemainder_zero T x]
  have h := (recordRemainder_le hT hstop hxbranch).1 0 (Nat.zero_le N)
  rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L,
    mass_side_root_initialTarget hT] at h
  exact h

theorem h₁_mem_I {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    T.h₁ x ∈ Icc (0 : ℝ) 1 :=
  ⟨h₁_nonneg hstop, h₁_le_one hT hstop hxbranch⟩

theorem pacState_h₁_B_eq_recordState_of_le {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    {j : ℕ} (hj : j ≤ N) :
    (T.pacState (T.h₁ x) j).B = (T.recordState x j).B := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · exact (pacState_h₁_eq_recordState_of_lt hT hstop hxbranch hlt).1
  · rw [(pacState_h₁_at_stop hT hstop hxbranch).2.1,
      recordState_B_eq_of_stopped hstop.1 hstop.2]

theorem pacState_h₁_meal_eq_recordState_of_le {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    {j : ℕ} (hj : j ≤ N) :
    (T.pacState (T.h₁ x) j).meal = (T.recordState x j).meal := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · exact (pacState_h₁_eq_recordState_of_lt hT hstop hxbranch hlt).2.2.1
  · exact (pacState_h₁_at_stop hT hstop hxbranch).2.2.2.1

theorem pacPoint_h₁_eq {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    T.pacPoint ⟨T.h₁ x, h₁_mem_I hT hstop hxbranch⟩ = x := by
  have hst := pacState_h₁_at_stop hT hstop hxbranch
  rw [T.pacPoint_of_stopped _ N hst.2.2.2.2.1]
  exact hst.2.1

theorem pacValueENN_h₁_eq_sum {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    (hI : T.h₁ x ∈ Icc (0 : ℝ) 1) :
    T.pacValueENN ⟨T.h₁ x, hI⟩ =
      ∑ n ∈ Finset.range N,
        T.τ (T.recordState x (n + 1)).B * (T.recordState x (n + 1)).meal := by
  rw [RoutedTree.pacValueENN_def, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnN : n < N := Finset.mem_range.mp hn
    have hj : n + 1 ≤ N := by omega
    rw [pacState_h₁_B_eq_recordState_of_le hT hstop hxbranch hj,
      pacState_h₁_meal_eq_recordState_of_le hT hstop hxbranch hj]
  · intro n hn
    have hNn : N ≤ n := by simpa [Finset.mem_range] using hn
    have hstop_state := (pacState_h₁_at_stop hT hstop hxbranch).2.2.2.2.1
    have hmeal0 : (T.pacState (T.h₁ x) (n + 1)).meal = 0 :=
      T.pacState_meal_eq_zero_of_stopped_of_lt (T.h₁ x) hstop_state (by omega)
    rw [hmeal0, mul_zero]

theorem pacValue_h₁_eq_sum {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    (hI : T.h₁ x ∈ Icc (0 : ℝ) 1) :
    T.pacValue ⟨T.h₁ x, hI⟩ =
      ∑ n ∈ Finset.range N,
        (T.τ (T.recordState x (n + 1)).B).toReal *
          (T.recordState x (n + 1)).meal.toReal := by
  rw [RoutedTree.pacValue_def, pacValueENN_h₁_eq_sum hT hstop hxbranch hI,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [ENNReal.toReal_mul]
  · intro n hn
    have hnN : n < N := Finset.mem_range.mp hn
    have hbranch : IsBranchpoint (T.recordState x (n + 1)).B :=
      recordState_B_isBranchpoint_of_lt hT hstop.1 hstop.2 hxbranch hnN
    have hnotleaf : ¬ RealTree.IsLeaf (T.recordState x (n + 1)).B :=
      fun h => isLeaf_not_isBranchpoint hT h hbranch
    exact ENNReal.mul_ne_top (hT.finite_clock _ hnotleaf) (T.recordState_meal_ne_top x (n + 1))

end FiniteReplay

/-! ## Pac-Man prefix versus the backward record of its endpoint -/

section PacPrefixRecord

/-- If `x` lies on `⟦b, L⟧` and is an ancestor of both `b` and `L`, then `x` is the meet
`b ∧ L`. -/
theorem meet_eq_of_mem_segment_and_isAncestor {T : RoutedTree X} (hT : T.IsGood) {b L x : X}
    (hxseg : x ∈ RealTree.segment b L) (hxb : IsAncestor T.root x b)
    (hxL : IsAncestor T.root x L) :
    meet T.root b L = x := by
  set m := meet T.root b L with hm
  have hmseg : m ∈ RealTree.segment b L := meet_mem_segment_xy hT.tree T.root b L
  have hxm : x ∈ RealTree.segment T.root m := by
    have hinter : x ∈ RealTree.segment T.root b ∩ RealTree.segment T.root L := ⟨hxb, hxL⟩
    rwa [meet_spec hT.tree T.root b L] at hinter
  have hmb : m ∈ RealTree.segment T.root b := meet_mem_left hT.tree T.root b L
  have hmL : m ∈ RealTree.segment T.root L := meet_mem_right hT.tree T.root b L
  have hxb_seg : x ∈ RealTree.segment T.root b := hxb
  have hxL_seg : x ∈ RealTree.segment T.root L := hxL
  rw [RealTree.mem_segment_iff] at hxseg hmseg hxm hmb hmL hxb_seg hxL_seg
  rw [dist_comm b x] at hxseg
  rw [dist_comm b m] at hmseg
  have h1 : dist x b = dist x m + dist m b := by linarith
  have h2 : dist x L = dist x m + dist m L := by linarith
  have hpos : dist x m = 0 := by linarith
  exact (dist_eq_zero.mp hpos).symm

theorem pacState_B_isAncestor_of_le {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) {i j : ℕ} (hij : i ≤ j)
    (hact : ∀ k < j, (T.pacState h k).stopped = false) :
    IsAncestor T.root (T.pacState h i).B (T.pacState h j).B := by
  induction j with
  | zero =>
      have hiz : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hiz
      exact isAncestor_refl T.root _
  | succ j ih =>
      by_cases hle : i ≤ j
      · have ih' := ih hle (fun k hk => hact k (Nat.lt_succ_of_lt hk))
        have hactj : (T.pacState h j).stopped = false := hact j (Nat.lt_succ_self j)
        have hgood := pacState_good hT h0 h1 j
        have hmem : (T.pacState h (j + 1)).B ∈
            RealTree.segment (T.pacState h j).B (T.pacState h j).L := by
          rw [pacState_succ_B hactj]
          exact firstCrossing_mem_segment hT _ _ hgood.hH0
        have hBjB : IsAncestor T.root (T.pacState h j).B (T.pacState h (j + 1)).B :=
          mem_segment_of_mem_segment_left_of_mid (hgood.hactive hactj).1 hmem
        exact isAncestor_trans hT.tree ih' hBjB
      · have hij' : i = j + 1 := by omega
        subst hij'
        exact isAncestor_refl T.root _

theorem pacState_B_ne_of_lt {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) {i j : ℕ} (hij : i < j)
    (hact : ∀ k ≤ j, (T.pacState h k).stopped = false) :
    (T.pacState h i).B ≠ (T.pacState h j).B := by
  intro hEq
  have hacti : (T.pacState h i).stopped = false := hact i (le_of_lt hij)
  have hacti1 : (T.pacState h (i + 1)).stopped = false := hact (i + 1) hij
  have hne := pacState_succ_B_ne_of_not_stopped hT h0 h1 hacti hacti1
  have hgood := pacState_good hT h0 h1 i
  have hmem : (T.pacState h (i + 1)).B ∈
      RealTree.segment (T.pacState h i).B (T.pacState h i).L := by
    rw [pacState_succ_B hacti]
    exact firstCrossing_mem_segment hT _ _ hgood.hH0
  have hstep : IsAncestor T.root (T.pacState h i).B (T.pacState h (i + 1)).B :=
    mem_segment_of_mem_segment_left_of_mid (hgood.hactive hacti).1 hmem
  have hmono1 : IsAncestor T.root (T.pacState h (i + 1)).B (T.pacState h j).B :=
    pacState_B_isAncestor_of_le hT h0 h1 (by omega)
      (fun k hk => hact k (le_of_lt hk))
  have hback : IsAncestor T.root (T.pacState h (i + 1)).B (T.pacState h i).B := by
    rw [← hEq] at hmono1
    exact hmono1
  exact hne (isAncestor_antisymm hT.tree hstep hback).symm

end PacPrefixRecord

/-- The Pac-Man prefix at an active trajectory up to step `n` is the backward record sequence of
`b = B_n`, and `h₁(b)` is the sum of the first `n` meals. -/
theorem pacState_record_prefix {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hact : ∀ k ≤ n, (T.pacState h k).stopped = false) :
    RecordStopsAt T (T.pacState h n).B n ∧
    (∀ k ≤ n, (T.recordState (T.pacState h n).B k).B = (T.pacState h k).B) ∧
    (∀ k < n, (T.recordState (T.pacState h n).B k).L = (T.pacState h k).L) ∧
    (∀ k ≤ n, (T.recordState (T.pacState h n).B k).meal = (T.pacState h k).meal) ∧
    T.h₁ (T.pacState h n).B =
      ∑ k ∈ Finset.range n, (T.pacState h (k + 1)).meal.toReal := by
  set b := (T.pacState h n).B
  have hmain : ∀ k ≤ n,
      (T.recordState b k).B = (T.pacState h k).B ∧
      (T.recordState b k).meal = (T.pacState h k).meal ∧
      ((k < n → (T.recordState b k).L = (T.pacState h k).L ∧
        (T.recordState b k).stopped = false) ∧
       (k = n → (T.recordState b k).stopped = true)) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨by simp, by simp, ?_⟩
        constructor
        · intro _
          exact ⟨by simp, by simp⟩
        · intro hEq
          have hn0 : n = 0 := hEq.symm
          omega
    | succ k ih =>
        have hkN : k < n := by omega
        rcases ih (by omega) with ⟨hBk, hmealk, hltk, _⟩
        obtain ⟨hLk, hstopk⟩ := hltk hkN
        have hactk : (T.pacState h k).stopped = false := hact k (by omega)
        have hactk1 : (T.pacState h (k + 1)).stopped = false := hact (k + 1) hk
        have hgood := pacState_good hT h0 h1 k
        set Bk := (T.pacState h k).B
        set Lk := (T.pacState h k).L
        set Bk1 := (T.pacState h (k + 1)).B
        have hfc : T.firstCrossing Bk Lk (T.pacState h k).H = Bk1 := by
          rw [show Bk1 = (T.pacState h (k + 1)).B from rfl, pacState_succ_B hactk]
        have hmem : Bk1 ∈ RealTree.segment Bk Lk := by
          rw [← hfc]
          exact firstCrossing_mem_segment hT _ _ hgood.hH0
        have hBk1_anc_b : IsAncestor T.root Bk1 b :=
          pacState_B_isAncestor_of_le hT h0 h1 (by omega) (fun j hj => hact j (le_of_lt hj))
        have hBk1_anc_Lk : IsAncestor T.root Bk1 Lk :=
          mem_segment_of_mem_segment_right (hgood.hactive hactk).1 hmem
        -- `b` lies in the opposite side at `Bk1` from `Lk`
        have hb_opp : b ∈ oppSide T.root Bk1 Lk := by
          by_cases hkn : k + 1 = n
          · have hbeq : b = Bk1 := by
              simp [b, Bk1, hkn]
            rw [hbeq]
            simp [oppSide]
          · have hlt : k + 1 < n := by omega
            have hnest := pacState_remaining_side_subset_of_le hT h0 h1
              (i := k + 1) (k := n) (by omega)
            have hb_side : b ∈ side (T.pacState h (k + 1)).B (T.pacState h (k + 1)).L := by
              have : b ∈ side (T.pacState h n).B (T.pacState h n).L := by simp [side, b]
              exact hnest this
            have hside_opp := side_eq_oppSide_of_pacState hT h0 h1 hactk hactk1
            rwa [hside_opp] at hb_side
        have hBk1_seg_bL : Bk1 ∈ RealTree.segment b Lk := by
          rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hb_opp
          rcases hb_opp with hEq | ⟨_, hnotmem⟩
          · rw [← hEq]
            exact RealTree.left_mem_segment _ _
          · by_contra hnot
            exact hnotmem ((mem_side_iff hT.tree Bk1 Lk b).mpr (Or.inr hnot))
        have hmeet_root : meet T.root b Lk = Bk1 :=
          meet_eq_of_mem_segment_and_isAncestor hT hBk1_seg_bL hBk1_anc_b hBk1_anc_Lk
        have hBk_anc_b : IsAncestor T.root Bk b :=
          pacState_B_isAncestor_of_le hT h0 h1 (i := k) (j := n) (by omega)
            (fun j hj => hact j (le_of_lt hj))
        have hBk_anc_Lk : IsAncestor T.root Bk Lk := (hgood.hactive hactk).1
        have hmeet : meet Bk b Lk = Bk1 := by
          rw [meet_rebase hT.tree hBk_anc_b hBk_anc_Lk, hmeet_root]
        have hB_rec : (T.recordState b (k + 1)).B = Bk1 := by
          rw [recordState_succ_B_of_not_stopped T b hstopk]
          have hBk' : (T.recordState b k).B = Bk := hBk
          have hLk' : (T.recordState b k).L = Lk := hLk
          rw [hBk', hLk', hmeet]
        have hmeal_rec : (T.recordState b (k + 1)).meal = (T.pacState h (k + 1)).meal := by
          rw [recordState_succ_meal_of_not_stopped T b hstopk]
          have hBk' : (T.recordState b k).B = Bk := hBk
          have hLk' : (T.recordState b k).L = Lk := hLk
          rw [hBk', hLk', hmeet, pacState_succ_meal hactk]
          rw [← hfc]
        refine ⟨hB_rec, hmeal_rec, ?_, ?_⟩
        · intro hk1lt
          have hL_rec : (T.recordState b (k + 1)).L = (T.pacState h (k + 1)).L := by
            have hBk' : (T.recordState b k).B = Bk := hBk
            have hLk' : (T.recordState b k).L = Lk := hLk
            have hmeet' : meet (T.recordState b k).B b (T.recordState b k).L = Bk1 := by
              rw [hBk', hLk', hmeet]
            have hbr : IsBranchpoint (meet (T.recordState b k).B b (T.recordState b k).L) := by
              rw [hmeet']
              exact pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1 hactk hactk1
            rw [recordState_succ_L_eq_Λ_of_isBranchpoint T b hstopk hbr, hmeet', hLk',
              pacState_succ_L_eq_Λ_oppSide hactk hactk1]
          have hstop_rec : (T.recordState b (k + 1)).stopped = false := by
            have hBk' : (T.recordState b k).B = Bk := hBk
            have hLk' : (T.recordState b k).L = Lk := hLk
            have hiff := recordState_succ_stopped_iff T b hstopk
            have hmeet' : meet (T.recordState b k).B b (T.recordState b k).L = Bk1 := by
              rw [hBk', hLk', hmeet]
            have hne : Bk1 ≠ b :=
              pacState_B_ne_of_lt hT h0 h1 (i := k + 1) (j := n) (by omega)
                (fun j hj => hact j hj)
            have hnot : (T.recordState b (k + 1)).stopped ≠ true := by
              intro htrue
              exact hne (hmeet'.symm.trans (hiff.mp htrue))
            exact Bool.eq_false_of_not_eq_true hnot
          exact ⟨hL_rec, hstop_rec⟩
        · intro hk1eq
          have hBk' : (T.recordState b k).B = Bk := hBk
          have hLk' : (T.recordState b k).L = Lk := hLk
          have hmeet' : meet (T.recordState b k).B b (T.recordState b k).L = Bk1 := by
            rw [hBk', hLk', hmeet]
          have hstop_rec : (T.recordState b (k + 1)).stopped = true := by
            rw [recordState_succ_stopped_iff T b hstopk, hmeet']
            have hbeq : b = Bk1 := by simp [b, Bk1, hk1eq]
            exact hbeq.symm
          simpa [hk1eq] using hstop_rec
  rcases hmain n (le_refl n) with ⟨hBn, hmealn, _, hstopn⟩
  have hBn' : (T.recordState b n).B = b := by simpa [b] using hBn
  have hstopn' : (T.recordState b n).stopped = true := hstopn rfl
  have hstops : RecordStopsAt T b n := by
    refine ⟨hstopn', fun k hk => ?_⟩
    have hklt := (hmain k (le_of_lt hk)).2.2.1 hk
    exact hklt.2
  refine ⟨hstops, fun k hk => (hmain k hk).1, fun k hk => (hmain k (le_of_lt hk)).2.2.1 hk |>.1,
    fun k hk => (hmain k hk).2.1, ?_⟩
  rw [T.h₁_eq_sum_range_of_stopped b hstopn']
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hklt : k < n := Finset.mem_range.mp hk
  have hmeal_eq := (hmain (k + 1) (by omega)).2.1
  rw [hmeal_eq]

/-! ## Endpoint values and the accessible-spine meal clause -/

section AccessibleMeals

omit [BorelSpace X] in
theorem pacState_H_eq_sub_sum (T : RoutedTree X) (h : ℝ) :
    ∀ k, (∀ i < k, (T.pacState h i).stopped = false) →
      (T.pacState h k).H =
        h - ∑ i ∈ Finset.range k, (T.pacState h (i + 1)).meal.toReal := by
  intro k
  induction k with
  | zero => intro _; simp [RoutedTree.pacState_zero]
  | succ k ih =>
      intro hact
      have hk := ih (fun i hi => hact i (Nat.lt_succ_of_lt hi))
      have hactk := hact k (Nat.lt_succ_self k)
      have hstep := pacState_succ_H hactk
      have hmeal : (T.pacState h (k + 1)).meal.toReal =
          ((T.ν : Measure X) (side (T.firstCrossing (T.pacState h k).B (T.pacState h k).L
            (T.pacState h k).H) (T.pacState h k).L)).toReal := by
        rw [pacState_succ_meal hactk]
      rw [hstep, Finset.sum_range_succ, ← hmeal, sub_add_eq_sub_sub, ← hk]

theorem firstCrossing_root_initialTarget_zero {T : RoutedTree X} (hT : T.IsGood) :
    T.firstCrossing T.root T.initialTarget 0 = T.initialTarget := by
  have hL := hT.initialTarget_leaf.1
  have hLr := hT.initialTarget_leaf.2
  refine (firstCrossing_eq_iff hT (root_strictAncestor_initialTarget hT).1
    (RealTree.right_mem_segment T.root T.initialTarget) (le_rfl) ?_).mpr ⟨?_, ?_⟩
  · rw [mass_side_root_initialTarget hT]; norm_num
  · show T.crossingLower T.initialTarget T.initialTarget ≤ 0
    rw [RoutedTree.crossingLower_def, mass_side_self hT]
  · show 0 ≤ T.crossingUpper T.root T.initialTarget T.initialTarget
    rw [RoutedTree.crossingUpper_of_ne hLr,
      descendants_eq_singleton_of_isLeaf hL hLr, mass_singleton hT]

theorem pacState_zero_one {T : RoutedTree X} (hT : T.IsGood) :
    (T.pacState 0 1).B = T.initialTarget ∧
    (T.pacState 0 1).meal = 0 ∧
    (T.pacState 0 1).stopped = true := by
  have hact0 : (T.pacState (0:ℝ) 0).stopped = false := by simp
  have hmeas0 : ((T.ν : Measure X) (side T.initialTarget T.initialTarget)) = 0 := by
    have hreal : ((T.ν : Measure X) (side T.initialTarget T.initialTarget)).toReal = 0 := by
      rw [← mass_eq_toReal]
      exact mass_side_self hT T.initialTarget
    rcases (ENNReal.toReal_eq_zero_iff _).mp hreal with h | h
    · exact h
    · exact (measure_ne_top _ _ h).elim
  have hB : (T.pacState 0 1).B = T.initialTarget := by
    rw [pacState_succ_B hact0]
    exact firstCrossing_root_initialTarget_zero hT
  have hmeal : (T.pacState 0 1).meal = 0 := by
    rw [pacState_succ_meal hact0]
    change (T.ν : Measure X) (side (T.firstCrossing T.root T.initialTarget 0) T.initialTarget) = 0
    rw [firstCrossing_root_initialTarget_zero hT]
    exact hmeas0
  have hstopped : (T.pacState 0 1).stopped = true := by
    refine (pacState_succ_stopped_iff hact0).mpr ?_
    change (0 : ℝ) - ((T.ν : Measure X)
      (side (T.firstCrossing T.root T.initialTarget 0) T.initialTarget)).toReal = 0
    rw [firstCrossing_root_initialTarget_zero hT]
    have hreal : ((T.ν : Measure X) (side T.initialTarget T.initialTarget)).toReal = 0 := by
      rw [hmeas0]
      simp
    rw [hreal]
    norm_num
  exact ⟨hB, hmeal, hstopped⟩

theorem pacValueENN_zero {T : RoutedTree X} (hT : T.IsGood)
    (hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    T.pacValueENN ⟨0, hI⟩ = 0 := by
  rw [RoutedTree.pacValueENN_def, ENNReal.tsum_eq_zero]
  intro n
  have hcoe : (((⟨0, hI⟩ : I) : ℝ)) = 0 := rfl
  rw [hcoe]
  have hst : (T.pacState (0:ℝ) 1).stopped = true := (pacState_zero_one hT).2.2
  cases n with
  | zero =>
      have hmeal : (T.pacState (0:ℝ) 1).meal = 0 := (pacState_zero_one hT).2.1
      change T.τ (T.pacState (0:ℝ) 1).B * (T.pacState (0:ℝ) 1).meal = 0
      rw [hmeal, mul_zero]
  | succ n =>
      have hmeal : (T.pacState (0:ℝ) (n + 1 + 1)).meal = 0 :=
        T.pacState_meal_eq_zero_of_stopped_of_lt (0:ℝ) (n := 1) (m := n + 1 + 1) hst (by omega)
      change T.τ (T.pacState (0:ℝ) (n + 1 + 1)).B *
        (T.pacState (0:ℝ) (n + 1 + 1)).meal = 0
      rw [hmeal, mul_zero]

end AccessibleMeals

theorem pacValueENN_of_stopped {T : RoutedTree X} {h : ℝ} (hI : h ∈ Icc (0 : ℝ) 1)
    {N : ℕ} (hN : (T.pacState h N).stopped = true) :
    T.pacValueENN ⟨h, hI⟩ =
      ∑ n ∈ Finset.range N,
        T.τ (T.pacState h (n + 1)).B * (T.pacState h (n + 1)).meal := by
  let hI' : I := ⟨h, hI⟩
  have hcoe : (hI' : ℝ) = h := rfl
  have hdef : T.pacValueENN hI' =
      ∑' n : ℕ, T.τ (T.pacState h (n + 1)).B * (T.pacState h (n + 1)).meal := by
    rw [RoutedTree.pacValueENN_def, hcoe]
  rw [show (⟨h, hI⟩ : I) = hI' from rfl, hdef, tsum_eq_sum (s := Finset.range N)]
  · intro n hn
    have hNn : N ≤ n := by simpa [Finset.mem_range] using hn
    have hmeal0 : (T.pacState h (n + 1)).meal = 0 :=
      T.pacState_meal_eq_zero_of_stopped_of_lt h hN (by omega)
    rw [hmeal0, mul_zero]

/-- The strengthened accessible-spine clause: the first `k` meals of any state `a + u` on an
accessible spine sum to `a`, and their `τ`-weighted contribution is `F(a) = pacValueENN a`. -/
theorem accessible_meal_sum {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d)
    (haI : a ∈ Icc (0 : ℝ) 1) :
    (∀ u : ℝ, 0 < u → u ≤ d →
      a = ∑ i ∈ Finset.range k, (T.pacState (a + u) (i + 1)).meal.toReal) ∧
    (∀ u : ℝ, 0 < u → u ≤ d →
      T.pacValueENN ⟨a, haI⟩ =
        ∑ i ∈ Finset.range k, T.τ (T.pacState (a + u) (i + 1)).B *
          (T.pacState (a + u) (i + 1)).meal) := by
  constructor
  · intro u hu hud
    let h := a + u
    have hstate := hacc.hstate u hu hud
    have hBk : (T.pacState h k).B = b := hstate.1
    have hHk : (T.pacState h k).H = u := hstate.2.2.1
    have hstopk : (T.pacState h k).stopped = false := hstate.2.2.2
    have hact_lt : ∀ j < k, (T.pacState h j).stopped = false := by
      intro j hj
      cases hval : (T.pacState h j).stopped
      · rfl
      · exfalso
        obtain ⟨c, hkc⟩ := Nat.exists_eq_add_of_lt hj
        have hkfalse : (T.pacState h k).stopped = false := hstopk
        rw [hkc] at hkfalse
        rw [T.pacState_stopped_add_one h j hval c] at hkfalse
        simp [hval] at hkfalse
    cases k with
    | zero =>
        have hH0 : (T.pacState h 0).H = u := by simpa using hHk
        have : a + u = u := by simpa [h, RoutedTree.pacState_zero] using hH0
        have ha0 : a = 0 := by linarith
        simp [ha0]
    | succ k =>
        have hk : 1 ≤ k + 1 := by omega
        have h0 : 0 ≤ h := by dsimp [h]; linarith [hacc.ha, hu]
        have h1 : h ≤ 1 := by dsimp [h]; linarith [hacc.had, hud]
        have hact_le : ∀ j ≤ k + 1, (T.pacState h j).stopped = false := by
          intro j hj
          rcases lt_or_eq_of_le hj with hlt | rfl
          · exact hact_lt j hlt
          · exact hstopk
        have hrec := pacState_record_prefix hT h0 h1 hk hact_le
        rcases hrec with ⟨hstops, hBrec, hLrec, hmealrec, h₁sum⟩
        have hBk_eq : (T.pacState h (k + 1)).B = b := hBk
        rw [hBk_eq] at hstops h₁sum
        have hHsum : (T.pacState h (k + 1)).H =
            h - ∑ i ∈ Finset.range (k + 1), (T.pacState h (i + 1)).meal.toReal :=
          pacState_H_eq_sub_sum T h (k + 1) (fun j hj => hact_lt j hj)
        have hsum_eq : a = ∑ i ∈ Finset.range (k + 1),
            (T.pacState h (i + 1)).meal.toReal := by
          have hHsum' := hHsum
          rw [hHk] at hHsum'
          have h' : u = a + u -
              ∑ i ∈ Finset.range (k + 1), (T.pacState h (i + 1)).meal.toReal := by
            simpa [h] using hHsum'
          linarith
        simpa [h] using hsum_eq

  · intro u hu hud
    let h := a + u
    have hstate := hacc.hstate u hu hud
    have hBk : (T.pacState h k).B = b := hstate.1
    have hHk : (T.pacState h k).H = u := hstate.2.2.1
    have hstopk : (T.pacState h k).stopped = false := hstate.2.2.2
    have hact_lt : ∀ j < k, (T.pacState h j).stopped = false := by
      intro j hj
      cases hval : (T.pacState h j).stopped
      · rfl
      · exfalso
        obtain ⟨c, hkc⟩ := Nat.exists_eq_add_of_lt hj
        have hkfalse : (T.pacState h k).stopped = false := hstopk
        rw [hkc] at hkfalse
        rw [T.pacState_stopped_add_one h j hval c] at hkfalse
        simp [hval] at hkfalse
    cases k with
    | zero =>
        have hH0 : (T.pacState h 0).H = u := by simpa using hHk
        have : a + u = u := by simpa [h, RoutedTree.pacState_zero] using hH0
        have ha0 : a = 0 := by linarith
        have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
        have hval : T.pacValueENN ⟨a, haI⟩ = T.pacValueENN ⟨0, hI0⟩ := by
          congr 1
          exact Subtype.ext ha0
        rw [hval, pacValueENN_zero hT hI0]
        simp
    | succ k =>
        have hk : 1 ≤ k + 1 := by omega
        have h0 : 0 ≤ h := by dsimp [h]; linarith [hacc.ha, hu]
        have h1 : h ≤ 1 := by dsimp [h]; linarith [hacc.had, hud]
        have hact_le : ∀ j ≤ k + 1, (T.pacState h j).stopped = false := by
          intro j hj
          rcases lt_or_eq_of_le hj with hlt | rfl
          · exact hact_lt j hlt
          · exact hstopk
        rcases pacState_record_prefix hT h0 h1 hk hact_le with
          ⟨hstops0, hBrec0, hLrec0, hmealrec0, h₁sum0⟩
        have hBk_eq : (T.pacState h (k + 1)).B = b := hBk
        have hstops : RecordStopsAt T b (k + 1) := hBk_eq ▸ hstops0
        have hBrec : ∀ j ≤ k + 1, (T.recordState b j).B = (T.pacState h j).B :=
          fun j hj => hBk_eq ▸ hBrec0 j hj
        have hLrec : ∀ j < k + 1, (T.recordState b j).L = (T.pacState h j).L :=
          fun j hj => hBk_eq ▸ hLrec0 j hj
        have h₁sum : T.h₁ b =
            ∑ i ∈ Finset.range (k + 1), (T.pacState h (i + 1)).meal.toReal :=
          hBk_eq ▸ h₁sum0
        have hsum_eq : a = ∑ i ∈ Finset.range (k + 1),
            (T.pacState h (i + 1)).meal.toReal := by
          have hHsum := pacState_H_eq_sub_sum T h (k + 1) (fun j hj => hact_lt j hj)
          have hHsum' := hHsum
          rw [hHk] at hHsum'
          have h' : u = a + u -
              ∑ i ∈ Finset.range (k + 1), (T.pacState h (i + 1)).meal.toReal := by
            simpa [h] using hHsum'
          linarith
        have h₁b : T.h₁ b = a := h₁sum.trans hsum_eq.symm
        have hxbranch : IsBranchpoint b := by
          have hbr := pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1
            (hact_lt k (Nat.lt_succ_self k)) (hact_le (k + 1) le_rfl)
          have hbr' : IsBranchpoint (T.pacState h (k + 1)).B := by
            simpa [RoutedTree.pacState_succ] using hbr
          exact hBk_eq ▸ hbr' 
        have hmatch_a0 := pacState_h₁_eq_recordState_of_lt hT hstops hxbranch
          (k := k) (by omega)
        have hmatch_a : (T.pacState a k).B = (T.recordState b k).B ∧
            (T.pacState a k).L = (T.recordState b k).L ∧
            (T.pacState a k).meal = (T.recordState b k).meal ∧
            (T.pacState a k).stopped = false ∧
            (T.pacState a k).H = recordRemainder T b k := by
          have h0 := hmatch_a0
          rw [h₁b] at h0
          refine ⟨h0.1, h0.2.1, h0.2.2.1, ?_, h0.2.2.2.2⟩
          rw [h0.2.2.2.1, hstops.2 k (Nat.lt_succ_self k)]
        have hat_stop0 := pacState_h₁_at_stop hT hstops hxbranch
        have hat_stop : (T.pacState a (k + 1)).B = b ∧
            (T.pacState a (k + 1)).meal = (T.recordState b (k + 1)).meal ∧
            (T.pacState a (k + 1)).stopped = true := by
          rcases hat_stop0 with ⟨_, hB, _, hmeal, hstop, _⟩
          refine ⟨?_, ?_, ?_⟩
          · simpa [h₁b] using hB
          · simpa [h₁b] using hmeal
          · simpa [h₁b] using hstop
        have hagree : PacPrefixAgree T a h k := by
          intro i hi
          have hik : i < k + 1 := by omega
          have hm := pacState_h₁_eq_recordState_of_lt hT hstops hxbranch (k := i) (by omega)
          rw [h₁b] at hm
          refine ⟨?_, ?_, ?_⟩
          · exact hm.1.trans (hBrec i (le_of_lt hik))
          · exact hm.2.1.trans (hLrec i hik)
          · exact hm.2.2.2.1.trans ((hstops.2 i hik).trans (hact_lt i hik).symm)
        have hmeal_pre := pacPrefix_meal hagree
        have hmeal_k : (T.pacState a (k + 1)).meal = (T.pacState h (k + 1)).meal := by
          have hact_a : (T.pacState a k).stopped = false := hmatch_a.2.2.2.1
          have hact_h : (T.pacState h k).stopped = false := hact_lt k (Nat.lt_succ_self k)
          rw [pacState_succ_meal hact_a, pacState_succ_meal hact_h,
            ← pacState_succ_B hact_a, ← pacState_succ_B hact_h,
            hat_stop.1, hBk_eq, hmatch_a.2.1, hLrec k (Nat.lt_succ_self k)]
        have hstop_a : (T.pacState a (k + 1)).stopped = true := hat_stop.2.2
        rw [pacValueENN_of_stopped haI hstop_a]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hilt : i < k + 1 := Finset.mem_range.mp hi
        have hB_eq : (T.pacState a (i + 1)).B = (T.pacState h (i + 1)).B := by
          by_cases hlt : i + 1 < k + 1
          · exact (hagree (i + 1) (by omega)).1
          · have hik : i = k := by omega
            subst hik
            exact hat_stop.1.trans hBk_eq.symm
        have hmeal_eq : (T.pacState a (i + 1)).meal = (T.pacState h (i + 1)).meal := by
          by_cases hlt : i + 1 < k + 1
          · exact hmeal_pre (i + 1) (by omega)
          · have hik : i = k := by omega
            subst hik
            exact hmeal_k
        rw [hB_eq, hmeal_eq]
/-- Strengthened accessible-spine predicate: `Accessible` together with the clauses that the
first `k` meals sum to `a` and that their `τ`-weighted contribution is `F(a) = pacValueENN a`. -/
structure AccessibleMeals (T : RoutedTree X) (k : ℕ) (b L : X) (a d : ℝ) : Prop where
  /-- The underlying accessible-spine invariant. -/
  accessible : Accessible T k b L a d
  /-- The already-eaten mass lies in the unit interval. -/
  haI : a ∈ Icc (0 : ℝ) 1
  /-- The first `k` meals of every active state `a + u` on the spine sum to `a`. -/
  hsum : ∀ u : ℝ, 0 < u → u ≤ d →
    a = ∑ i ∈ Finset.range k, (T.pacState (a + u) (i + 1)).meal.toReal
  /-- The `τ`-weighted contribution of the first `k` meals is `F(a)`. -/
  hvalue : ∀ u : ℝ, 0 < u → u ≤ d →
    T.pacValueENN ⟨a, haI⟩ =
      ∑ i ∈ Finset.range k, T.τ (T.pacState (a + u) (i + 1)).B *
        (T.pacState (a + u) (i + 1)).meal

/-- Every accessible spine satisfies the strengthened meal clauses. -/
theorem accessible_toAccessibleMeals {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L : X} {a d : ℝ} (hacc : Accessible T k b L a d) :
    AccessibleMeals T k b L a d := by
  have ha1 : a ≤ 1 := by linarith [hacc.ha, hacc.had, hacc.hdpos]
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨hacc.ha, ha1⟩
  obtain ⟨hsum, hvalue⟩ := accessible_meal_sum hT hacc haI
  exact ⟨hacc, haI, hsum, hvalue⟩

theorem accessibleMeals_root {T : RoutedTree X} (hT : T.IsGood) :
    AccessibleMeals T 0 T.root T.initialTarget 0 1 :=
  accessible_toAccessibleMeals hT (accessible_root hT)

theorem accessibleMeals_child {T : RoutedTree X} (hT : T.IsGood)
    {k : ℕ} {b L x : X} {a d : ℝ} (hacc : AccessibleMeals T k b L a d)
    (hx : x ∈ RealTree.segment b L) (hxb : x ≠ b) (hbranch : IsBranchpoint x) :
    AccessibleMeals T (k + 1) x (T.Λ (oppSide T.root x L))
      (a + T.crossingLower L x) (T.crossingUpper b L x - T.crossingLower L x) :=
  accessible_toAccessibleMeals hT (accessible_child hT hacc.accessible hx hxb hbranch)

/-- Every branchpoint of a good routed tree has a finite stopping record. -/
theorem exists_recordStopsAt_of_isBranchpoint {T : RoutedTree X} (hT : T.IsGood) {b : X}
    (hb : IsBranchpoint b) : ∃ N, RecordStopsAt T b N := by
  have hx := exists_recordState_stopped_of_recordLength_ne_top (hT.record_finite b hb)
  exact ⟨Nat.find hx, recordStopsAt_natFind hx⟩

/-- Finite replay at `h₁(b)` for a branchpoint `b`: the record sequence is replayed, the
trajectory stops at `b` after `N` steps, and the finite prefix meals are the record meals. -/
theorem finite_replay_of_isBranchpoint {T : RoutedTree X} (hT : T.IsGood) {b : X}
    (hb : IsBranchpoint b) :
    ∃ N, RecordStopsAt T b N ∧
      (∀ k < N, (T.pacState (T.h₁ b) k).B = (T.recordState b k).B ∧
        (T.pacState (T.h₁ b) k).L = (T.recordState b k).L ∧
        (T.pacState (T.h₁ b) k).meal = (T.recordState b k).meal ∧
        (T.pacState (T.h₁ b) k).stopped = false ∧
        (T.pacState (T.h₁ b) k).H = recordRemainder T b k) ∧
      (T.pacState (T.h₁ b) N).B = b ∧
      (T.pacState (T.h₁ b) N).stopped = true ∧
      (T.pacState (T.h₁ b) N).H = 0 := by
  obtain ⟨N, hstops⟩ := exists_recordStopsAt_of_isBranchpoint hT hb
  refine ⟨N, hstops, fun k hk => ?_, ?_, ?_, ?_⟩
  · have h := pacState_h₁_eq_recordState_of_lt hT hstops hb hk
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (hstops.2 k hk), h.2.2.2.2⟩
  · exact (pacState_h₁_at_stop hT hstops hb).2.1
  · exact (pacState_h₁_at_stop hT hstops hb).2.2.2.2.1
  · exact (pacState_h₁_at_stop hT hstops hb).2.2.2.2.2

/-- The `h₁` value of an active Pac-Man position is the sum of the first `n` meals. -/
theorem h₁_pacState_B_eq_sum {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hact : ∀ k ≤ n, (T.pacState h k).stopped = false) :
    T.h₁ (T.pacState h n).B =
      ∑ k ∈ Finset.range n, (T.pacState h (k + 1)).meal.toReal :=
  (pacState_record_prefix hT h0 h1 hn hact).2.2.2.2

omit [BorelSpace X] in
theorem h₂_nonneg {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) : 0 ≤ T.h₂ x := by
  have h := recordRemainder₂_nonneg hstop (Nat.zero_le N)
  simpa [recordRemainder₂, recordPrefixSum] using h

theorem h₂_le_one {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) : T.h₂ x ≤ 1 := by
  have h := (recordRemainder₂_le hT hstop hxbranch).1 0 (Nat.zero_le N)
  rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L,
    mass_side_root_initialTarget hT] at h
  simpa [recordRemainder₂, recordPrefixSum] using h

theorem h₂_mem_I {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x) :
    T.h₂ x ∈ Icc (0 : ℝ) 1 :=
  ⟨h₂_nonneg hstop, h₂_le_one hT hstop hxbranch⟩

/-- The value at `h₂(x)` is the finite record weighted sum plus the extra final full-side meal
`τ_x · ν(side x (outgoingTarget x))`. -/
theorem pacValueENN_h₂_eq_sum {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    (hI : T.h₂ x ∈ Icc (0 : ℝ) 1) :
    T.pacValueENN ⟨T.h₂ x, hI⟩ =
      (∑ n ∈ Finset.range N,
        T.τ (T.recordState x (n + 1)).B * (T.recordState x (n + 1)).meal) +
      T.τ x * (T.ν : Measure X) (side x (T.outgoingTarget x)) := by
  have hextra := pacState_h₂_extra_meal hT hstop hxbranch
  have hstopN1 : (T.pacState (T.h₂ x) (N + 1)).stopped = true := hextra.2.2.2.1
  rw [pacValueENN_of_stopped hI hstopN1, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnN : n < N := Finset.mem_range.mp hn
    have hB : (T.pacState (T.h₂ x) (n + 1)).B = (T.recordState x (n + 1)).B := by
      rcases lt_or_eq_of_le (show n + 1 ≤ N by omega) with hlt | heq
      · exact (pacState_h₂_eq_recordState_of_lt hT hstop hxbranch hlt).1
      · rw [heq, (pacState_h₂_at_stop hT hstop hxbranch).1,
          recordState_B_eq_of_stopped hstop.1 hstop.2]
    have hmeal : (T.pacState (T.h₂ x) (n + 1)).meal = (T.recordState x (n + 1)).meal := by
      rcases lt_or_eq_of_le (show n + 1 ≤ N by omega) with hlt | heq
      · exact (pacState_h₂_eq_recordState_of_lt hT hstop hxbranch hlt).2.2.1
      · rw [heq]
        exact (pacState_h₂_at_stop hT hstop hxbranch).2.2.1
    rw [hB, hmeal]
  · rw [hextra.1, hextra.2.2.1]

theorem pacPoint_zero {T : RoutedTree X} (hT : T.IsGood)
    (hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    T.pacPoint ⟨0, hI⟩ = T.initialTarget := by
  have hst : (T.pacState ((⟨0, hI⟩ : I) : ℝ) 1).stopped = true := by
    simpa using (pacState_zero_one hT).2.2
  rw [T.pacPoint_of_stopped ⟨0, hI⟩ 1 hst]
  simpa using (pacState_zero_one hT).1

theorem pacValue_zero {T : RoutedTree X} (hT : T.IsGood)
    (hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    T.pacValue ⟨0, hI⟩ = 0 := by
  rw [RoutedTree.pacValue_def, pacValueENN_zero hT hI, ENNReal.toReal_zero]

end PacManRecord

end AdditiveCoalescentCoupling
