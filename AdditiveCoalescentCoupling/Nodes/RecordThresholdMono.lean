module

public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.MassClockProduct
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# Strict decrease of the record threshold on an incoming segment

Deterministic core of Lemma 3.6 (`lem:decreasing`).  The record sequences of points on an
incoming segment agree until the branchpoint is reached.  At the next step their last meals are
nested sides, and full support makes their masses strictly different.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace RecordThresholdMono

open RoutedTree PacManCrossing PacManExhaustion

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- An ancestor of a point in a strict side lies in that side as well. -/
private theorem mem_side_of_isAncestor_of_mem_side (ht : RealTree.IsRealTree X)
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
private theorem meet_eq_of_meet_strict_of_isAncestor (ht : RealTree.IsRealTree X)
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
private def RecordBranchInvariant (T : RoutedTree X) (b : X) (n : ℕ) : Prop :=
  (T.recordState b n).stopped = false →
    IsStrictAncestor T.root (T.recordState b n).B b ∧
    RealTree.IsLeaf (T.recordState b n).L ∧
    IsStrictAncestor T.root (T.recordState b n).B (T.recordState b n).L ∧
    b ∈ side (T.recordState b n).B (T.recordState b n).L

/-- One active branchpoint step, synchronized with every descendant in its current side. -/
private theorem recordState_eq_succ_of_isAncestor {T : RoutedTree X} (hT : T.IsGood)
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
  have hmroot : m ≠ T.root := fun h => root_not_isBranchpoint hT (h ▸ hmbranch)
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
private theorem recordState_eq_before_stop {T : RoutedTree X} (hT : T.IsGood)
    {b x : X} (hb : IsBranchpoint b) (hbx : IsAncestor T.root b x) {N : ℕ}
    (hmin : ∀ n < N, (T.recordState b n).stopped = false) :
    ∀ n < N, T.recordState b n = T.recordState x n ∧ RecordBranchInvariant T b n := by
  intro n hn
  induction n with
  | zero =>
      refine ⟨rfl, ?_⟩
      intro _
      simp only [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
      have hbroot : b ≠ T.root := fun h => root_not_isBranchpoint hT (h ▸ hb)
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
private theorem recordState_succ_of_mem_segment {T : RoutedTree X} (ht : RealTree.IsRealTree X)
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

end RecordThresholdMono

open RoutedTree PacManCrossing PacManExhaustion RecordThresholdMono

/-- Deterministic form of Lemma 3.6 (`lem:decreasing`): on a good routed tree, the record
threshold strictly decreases along every incoming branchpoint segment. -/
theorem RoutedTree.IsGood.h₁_strictAnti_on_segment
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : RoutedTree X} (hT : T.IsGood) :
    ∀ b, IsBranchpoint b →
      ∀ x ∈ RealTree.segment b (T.incomingTarget b),
        ∀ y ∈ RealTree.segment b (T.incomingTarget b),
          IsStrictAncestor T.root x y → T.h₁ y < T.h₁ x := by
  classical
  intro b hb x hx y hy hxy
  have hbstop : ∃ n, (T.recordState b n).stopped = true := by
    by_contra h
    exact hT.record_finite b hb (T.recordLength_eq_top b h)
  let N := Nat.find hbstop
  have hNstop : (T.recordState b N).stopped = true := T.recordLength_spec b hbstop
  have hmin : ∀ n < N, (T.recordState b n).stopped = false := by
    intro n hn
    exact T.recordLength_min b hbstop hn
  have hNpos : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at hNstop
    simp at hNstop
  let k := N - 1
  have hkN : k < N := by dsimp [k]; omega
  have hkSucc : k + 1 = N := by dsimp [k]; omega
  have hinv := (recordState_eq_before_stop hT hb (isAncestor_refl T.root b) hmin k hkN).2
  have hBb := (hinv (hmin k hkN)).1
  have hBL := (hinv (hmin k hkN)).2.2.1
  have hL : T.incomingTarget b = (T.recordState b k).L := by
    rw [T.incomingTarget_of_exists b hbstop]
  have hmeetb : meet (T.recordState b k).B b (T.recordState b k).L = b := by
    have hstep : (T.recordState b (k + 1)).stopped =
        decide (meet (T.recordState b k).B b (T.recordState b k).L = b) := by
      rw [T.recordState_succ, T.recordStep_of_not_stopped b (T.recordState b k) (hmin k hkN)]
    have hdecide : decide (meet (T.recordState b k).B b (T.recordState b k).L = b) = true := by
      rw [← hstep, hkSucc]
      exact hNstop
    exact of_decide_eq_true hdecide
  have hbmem : b ∈ RealTree.segment (T.recordState b k).B (T.recordState b k).L := by
    simpa only [hmeetb] using
      (meet_mem_right hT.tree (T.recordState b k).B b (T.recordState b k).L)
  have hbLrec : IsAncestor T.root b (T.recordState b k).L :=
    mem_segment_of_mem_segment_right hBL.1 hbmem
  have hbL : IsAncestor T.root b (T.incomingTarget b) := by
    simpa only [← hL] using hbLrec
  have hbx : IsAncestor T.root b x := mem_segment_of_mem_segment_left_of_mid hbL hx
  have hby : IsAncestor T.root b y := mem_segment_of_mem_segment_left_of_mid hbL hy
  have heqx := (recordState_eq_before_stop hT hb hbx hmin k hkN).1
  have heqy := (recordState_eq_before_stop hT hb hby hmin k hkN).1
  have hxmem : x ∈ RealTree.segment (T.recordState b k).B (T.recordState b k).L := by
    apply mem_segment_of_mem_segment_right hbmem
    simpa only [← hL] using hx
  have hymem : y ∈ RealTree.segment (T.recordState b k).B (T.recordState b k).L := by
    apply mem_segment_of_mem_segment_right hbmem
    simpa only [← hL] using hy
  have hactx : (T.recordState x k).stopped = false := by
    rw [← heqx]
    exact hmin k hkN
  have hacty : (T.recordState y k).stopped = false := by
    rw [← heqy]
    exact hmin k hkN
  have hxfinal := recordState_succ_of_mem_segment hT.tree hactx (by rwa [← heqx])
  have hyfinal := recordState_succ_of_mem_segment hT.tree hacty (by rwa [← heqy])
  have hyL : IsAncestor T.root y (T.recordState b k).L :=
    mem_segment_of_mem_segment_right hbLrec (by simpa only [← hL] using hy)
  have hmass : T.mass (side y (T.recordState b k).L) <
      T.mass (side x (T.recordState b k).L) :=
    lt_of_le_of_lt (mass_mono T (side_subset_descendants hT.tree hyL))
      (mass_descendants_lt_mass_side hT hxy hyL)
  have hpref :
      (∑ i ∈ Finset.range k, ((T.recordState x (i + 1)).meal).toReal) =
        ∑ i ∈ Finset.range k, ((T.recordState y (i + 1)).meal).toReal := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i + 1 < N := by
      simp only [Finset.mem_range] at hi
      omega
    have hix := (recordState_eq_before_stop hT hb hbx hmin (i + 1) hiN).1
    have hiy := (recordState_eq_before_stop hT hb hby hmin (i + 1) hiN).1
    rw [← hix, ← hiy]
  rw [T.h₁_eq_sum_range_of_stopped x hxfinal.2.1,
    T.h₁_eq_sum_range_of_stopped y hyfinal.2.1]
  simp only [Finset.sum_range_succ]
  rw [hpref, hxfinal.2.2, hyfinal.2.2]
  have hLx : (T.recordState x k).L = (T.recordState b k).L :=
    congrArg (fun s => s.L) heqx.symm
  have hLy : (T.recordState y k).L = (T.recordState b k).L :=
    congrArg (fun s => s.L) heqy.symm
  rw [hLx, hLy]
  have hmass' : ((T.ν : Measure X) (side y (T.recordState b k).L)).toReal <
      ((T.ν : Measure X) (side x (T.recordState b k).L)).toReal := by
    simpa only [mass_eq_toReal] using hmass
  linarith

end AdditiveCoalescentCoupling
