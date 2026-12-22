module

public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import AdditiveCoalescentCoupling.Nodes.BridgeData

/-!
# Pac-Man at skeleton points (Node F4.4)

This file extends the finite record replay from branchpoints to non-leaf skeleton points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace PacManRecord

open RoutedTree PacManCrossing PacManExhaustion

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A good routed tree's root is a leaf, so a non-leaf is not the root. -/
theorem ne_root_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) : x ≠ T.root := by
  intro hxr
  subst x
  apply hx
  have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
  exact (@isLeaf_iff_degree_eq_one X _ hT.tree hnt T.root).mpr hT.root_degree

private theorem meet_eq_of_isAncestor_meet {T : RoutedTree X} (hT : T.IsGood)
    {r x y z : X} (hxy : IsAncestor r x y)
    (hm : IsAncestor r (meet r y z) x) : meet r x z = meet r y z := by
  apply (meet_unique hT.tree ?_).symm
  apply Subset.antisymm
  · intro c hc
    have hcy : c ∈ RealTree.segment r y := segment_prefix hT.tree hxy hc.1
    have hc' : c ∈ RealTree.segment r y ∩ RealTree.segment r z := ⟨hcy, hc.2⟩
    rwa [meet_spec hT.tree r y z] at hc'
  · intro c hc
    have hcx : c ∈ RealTree.segment r x := segment_prefix hT.tree hm hc
    have hcz : c ∈ RealTree.segment r z :=
      segment_prefix hT.tree (meet_mem_right hT.tree r y z) hc
    exact ⟨hcx, hcz⟩

private theorem record_prefix_eq_of_skeleton {T : RoutedTree X} (hT : T.IsGood)
    {x b : X} (hxb : IsStrictAncestor T.root x b) (hb : IsBranchpoint b)
    (hxnb : ¬ IsBranchpoint x) {N : ℕ} (hstop : RecordStopsAt T b N)
    (hno : ∀ n, (T.recordState x n).stopped = false) :
    ∀ k ≤ N, (T.recordState x k).B = (T.recordState b k).B ∧
      (T.recordState x k).L = (T.recordState b k).L := by
  classical
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have hprev := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hactx : (T.recordState x k).stopped = false := hno k
      have hactb : (T.recordState b k).stopped = false := hstop.2 k hkN
      let B := (T.recordState b k).B
      let L := (T.recordState b k).L
      let m := meet B b L
      have hBm : (T.recordState b (k + 1)).B = m :=
        recordState_succ_B_of_not_stopped T b hactb
      have hbr : IsBranchpoint m := by
        by_cases hlt : k + 1 < N
        · rw [← hBm]
          exact (recordState_inv_of_not_stopped hT b (k + 1) (hstop.2 (k + 1) hlt)).hBbranch
            (Nat.succ_ne_zero k)
        · have heq : k + 1 = N := by omega
          rw [← hBm, heq, recordState_B_eq_of_stopped hstop.1 hstop.2]
          exact hb
      have hmx : m ≠ x := by
        intro h
        exact hxnb (h ▸ hbr)
      have invx := recordState_inv_of_not_stopped hT x k hactx
      have invb := recordState_inv_of_not_stopped hT b k hactb
      have hBx : IsAncestor T.root B x := by
        simpa [B] using hprev.1 ▸ invx.hBx
      have hBb : IsAncestor T.root B b := by simpa [B] using invb.hBx
      have hmseg : m ∈ RealTree.segment B b := by
        exact meet_mem_left hT.tree B b L
      have hBanc : IsAncestor T.root B m :=
        mem_segment_of_mem_segment_left_of_mid hBb hmseg
      have hmanc : IsAncestor T.root m b := mem_segment_of_mem_segment_right hBb hmseg
      have hmeet : meet B x L = m := by
        rcases isAncestor_total_of_ancestor hT.tree hxb.1 hmanc with hxm | hmxanc
        · exfalso
          have hxBm : x ∈ RealTree.segment B m :=
            mem_segment_of_isAncestor_trans hBx hxm
          have hxBL : x ∈ RealTree.segment B L :=
            segment_prefix hT.tree (meet_mem_right hT.tree B b L) hxBm
          have heq : meet B x L = x :=
            meet_eq_of_isAncestor_of_mem_segment hT.tree (isAncestor_refl B x) hxBL
              (RealTree.left_mem_segment x L)
          have hstopx : (T.recordState x (k + 1)).stopped = true := by
            apply (recordState_succ_stopped_iff T x hactx).mpr
            rw [hprev.1, hprev.2]
            simpa [B, L] using heq
          rw [hno (k + 1)] at hstopx
          exact Bool.noConfusion hstopx
        · have hxBb : IsAncestor B x b := mem_segment_of_isAncestor_trans hBx hxb.1
          have hmBx : IsAncestor B m x := mem_segment_of_isAncestor_trans hBanc hmxanc
          exact meet_eq_of_isAncestor_meet hT hxBb hmBx
      rw [RoutedTree.recordState_succ, RoutedTree.recordState_succ]
      simp only [RoutedTree.recordStep, hactx, hactb, Bool.false_eq_true, ↓reduceIte]
      rw [hprev.1, hprev.2]
      change meet B x L = m ∧ _
      rw [hmeet]
      refine ⟨rfl, ?_⟩
      change (if IsBranchpoint m then T.Λ (oppSide T.root m L) else m) =
        if IsBranchpoint m then T.Λ (oppSide T.root m L) else m
      simp [hbr]

/-- Every non-leaf skeleton point has a finite backward record. -/
theorem exists_recordStopsAt_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) : ∃ N, RecordStopsAt T x N := by
  by_cases hxbr : IsBranchpoint x
  · exact exists_recordStopsAt_of_isBranchpoint hT hxbr
  · obtain ⟨b, hxb, hb⟩ := (exists_isBranchpoint_of_not_isLeaf hT hx).resolve_left hxbr
    obtain ⟨N, hstop⟩ := exists_recordStopsAt_of_isBranchpoint hT hb
    have hex : ∃ n, (T.recordState x n).stopped = true := by
      by_contra hno
      have hno' : ∀ n, (T.recordState x n).stopped = false := by
        intro n
        exact Bool.eq_false_of_not_eq_true (by simpa using not_exists.mp hno n)
      have heq := record_prefix_eq_of_skeleton hT hxb hb hxbr hstop hno' N le_rfl
      have invx := recordState_inv_of_not_stopped hT x N (hno' N)
      have hbx : IsAncestor T.root b x := by
        rw [← recordState_B_eq_of_stopped hstop.1 hstop.2, ← heq.1]
        exact invx.hBx
      exact hxb.2 (isAncestor_antisymm hT.tree hxb.1 hbx)
    exact ⟨Nat.find hex, recordStopsAt_natFind hex⟩

/-- Decomposition at an active record step whose successor is still active. -/
private theorem recordState_decomp_active {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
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

/-- Strict growth of record positions only requires that the endpoint is not a leaf. -/
private theorem recordState_B_step_strict_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {k : ℕ} (hk : k < N) :
    IsStrictAncestor T.root (T.recordState x k).B (T.recordState x (k + 1)).B := by
  by_cases hlt : k + 1 < N
  · exact (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hlt)).hstep k
      (Nat.lt_succ_self k)
  · have hk1 : k + 1 = N := by omega
    rw [hk1, recordState_B_eq_of_stopped hstop.1 hstop.2]
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨RealTree.left_mem_segment T.root x, fun h => (ne_root_of_not_isLeaf hT hx) h.symm⟩
    · have inv := recordState_inv_of_not_stopped hT x k (hstop.2 k hk)
      exact ⟨inv.hBx, inv.hBne hk0⟩

private structure StepMassData (T : RoutedTree X) (x : X) (k : ℕ) : Prop where
  hLk_strict : IsStrictAncestor T.root (T.recordState x (k + 1)).B (T.recordState x k).L
  hmass_desc : T.mass (descendants T.root (T.recordState x (k + 1)).B) =
    T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) +
      T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L)

private theorem recordStepMassData {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) {k : ℕ} (hk : k < N) :
    StepMassData T x k := by
  by_cases hlt : k + 1 < N
  · have hdec := recordState_decomp_active hT hstop.2 hlt
    exact ⟨hdec.hLk_strict, hdec.hmass_desc⟩
  · by_cases hxbr : IsBranchpoint x
    · have hdec := recordState_decomp hT hstop.1 hstop.2 hxbr hk
      exact ⟨hdec.hLk_strict, hdec.hmass_desc⟩
    · have hk1 : k + 1 = N := by omega
      have hact : (T.recordState x k).stopped = false := hstop.2 k hk
      have hBN : (T.recordState x (k + 1)).B = x := by
        rw [hk1, recordState_B_eq_of_stopped hstop.1 hstop.2]
      have hmeet : meet (T.recordState x k).B x (T.recordState x k).L = x := by
        rw [← recordState_succ_B_of_not_stopped T x hact, hBN]
      have hxseg : x ∈ RealTree.segment (T.recordState x k).B (T.recordState x k).L := by
        have hm := meet_mem_right hT.tree (T.recordState x k).B x (T.recordState x k).L
        rwa [hmeet] at hm
      have inv := recordState_inv_of_not_stopped hT x k hact
      have hxL : IsAncestor T.root x (T.recordState x k).L :=
        mem_segment_of_mem_segment_right inv.hBL hxseg
      have hxne : x ≠ (T.recordState x k).L := by
        intro h
        exact hx (h ▸ inv.hLleaf)
      have hstrict : IsStrictAncestor T.root x (T.recordState x k).L := ⟨hxL, hxne⟩
      have hLN : (T.recordState x (k + 1)).L = x := by
        rw [recordState_succ_L_eq_meet_of_not_isBranchpoint T x hact (by rw [hmeet]; exact hxbr),
          hmeet]
      have hstrict' : IsStrictAncestor T.root (T.recordState x (k + 1)).B
          (T.recordState x k).L := by rw [hBN]; exact hstrict
      refine ⟨hstrict', ?_⟩
      rw [hBN, hLN, mass_side_self hT, add_zero]
      rw [descendants_eq_side_of_not_isBranchpoint hT (ne_root_of_not_isLeaf hT hx) hstrict hxbr]

/-- Remainder bounds for every non-leaf endpoint, including skeleton points. -/
theorem recordRemainder_le_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    (∀ k ≤ N, recordRemainder T x k ≤
      T.mass (side (T.recordState x k).B (T.recordState x k).L)) ∧
    (∀ k < N, recordRemainder T x k ≤
      T.mass (descendants T.root (T.recordState x (k + 1)).B)) := by
  have hP : ∀ k (hk : k ≤ N), recordRemainder T x k ≤
      T.mass (side (T.recordState x k).B (T.recordState x k).L) ∧
      (k < N → recordRemainder T x k ≤
        T.mass (descendants T.root (T.recordState x (k + 1)).B)) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
        rw [recordRemainder_eq_zero hstop]
        exact ⟨mass_nonneg T _, fun h => (Nat.lt_irrefl N h).elim⟩
    | of_succ k hkN ih =>
        have hdec := recordStepMassData hT hstop hx hkN
        have hmeal : (T.recordState x (k + 1)).meal.toReal =
            T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) :=
          recordState_succ_meal_toReal_eq (hstop.2 k hkN)
        have hstep := recordState_B_step_strict_of_not_isLeaf hT hstop hx hkN
        have hsub : descendants T.root (T.recordState x (k + 1)).B ⊆
            side (T.recordState x k).B (T.recordState x k).L :=
          descendants_subset_side_of_isStrictAncestor hT.tree hstep hdec.hLk_strict.1
        have hle_desc : recordRemainder T x k ≤
            T.mass (descendants T.root (T.recordState x (k + 1)).B) := by
          rw [recordRemainder_succ T x k, hmeal]
          calc T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) +
                  recordRemainder T x (k + 1)
              ≤ T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) +
                  T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L) := by
                gcongr
                exact ih.1
            _ = T.mass (descendants T.root (T.recordState x (k + 1)).B) := hdec.hmass_desc.symm
        exact ⟨le_trans hle_desc (mass_mono T hsub), fun _ => hle_desc⟩
  exact ⟨fun k hk => (hP k hk).1, fun k hk => (hP k (le_of_lt hk)).2 hk⟩

private theorem recordRemainder_pos_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {k : ℕ} (hk : k < N) : 0 < recordRemainder T x k := by
  have hdec := recordStepMassData hT hstop hx hk
  have hm : (T.recordState x (k + 1)).meal.toReal =
      T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) :=
    recordState_succ_meal_toReal_eq (hstop.2 k hk)
  have hpos : 0 < T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) :=
    mass_side_pos_of_isStrictAncestor hT hdec.hLk_strict
  have hnonneg : 0 ≤ recordRemainder T x (k + 1) :=
    recordRemainder_nonneg hstop (by omega)
  rw [recordRemainder_succ T x k, hm]
  linarith

private theorem firstCrossing_recordState_eq_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) {k : ℕ} (hk : k < N)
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


/-- At `h₁(x)` the Pac-Man prefix agrees with the record for every non-leaf `x`. -/
theorem pacState_h₁_eq_recordState_of_lt_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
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
        exact (recordRemainder_le_of_not_isLeaf hT hstop hx).1 k (le_of_lt hkN)
      have hlo : T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) ≤
          (T.pacState (T.h₁ x) k).H := by
        have hmt := recordState_succ_meal_toReal_eq (T := T) (x := x) (k := k) (hstop.2 k hkN)
        rw [hH, recordRemainder_succ T x k, ← hmt]
        have hnonneg := recordRemainder_nonneg hstop (show k + 1 ≤ N by omega)
        linarith
      have hhi : (T.pacState (T.h₁ x) k).H ≤
          T.mass (descendants T.root (T.recordState x (k + 1)).B) := by
        rw [hH]
        exact (recordRemainder_le_of_not_isLeaf hT hstop hx).2 k hkN
      have hfc := firstCrossing_recordState_eq_of_not_isLeaf hT hstop hkN hu0 hu1 hlo hhi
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
        recordRemainder_pos_of_not_isLeaf hT hstop hx hk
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
        (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hk)).hBbranch
          (Nat.succ_ne_zero k)
      have hL_succ : (T.pacState (T.h₁ x) (k + 1)).L =
          (T.recordState x (k + 1)).L := by
        rw [pacState_succ_L_eq_Λ_oppSide hact_pac hact_pac', hL, hB_succ,
          recordState_succ_L_eq_Λ_of_isBranchpoint T x (hstop.2 k hkN)
            (recordState_succ_B_of_not_stopped T x (hstop.2 k hkN) ▸ hbranch_succ)]
        rw [← recordState_succ_B_of_not_stopped T x (hstop.2 k hkN)]
      refine ⟨hB_succ, hL_succ, hmeal_succ, ?_, hH_succ⟩
      rw [hact_pac', hstop.2 (k + 1) hk]

/-- At `h₁(x)`, Pac-Man stops at every non-leaf `x` at the end of its record. -/
theorem pacState_h₁_at_stop_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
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
  have hmatch := pacState_h₁_eq_recordState_of_lt_of_not_isLeaf hT hstop hx hk
  rcases hmatch with ⟨hB, hL, hmeal, hstop_eq, hH⟩
  have hact_pac : (T.pacState (T.h₁ x) (N - 1)).stopped = false := by
    rw [hstop_eq]
    exact hstop.2 (N - 1) hk
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hH_rem : recordRemainder T x (N - 1) = (T.recordState x N).meal.toReal := by
    have h := recordRemainder_succ T x (N - 1)
    rw [hpred, recordRemainder_eq_zero hstop] at h
    linarith
  have hu0 : 0 ≤ (T.pacState (T.h₁ x) (N - 1)).H := by
    rw [hH, hH_rem]
    exact ENNReal.toReal_nonneg
  have hu1 : (T.pacState (T.h₁ x) (N - 1)).H ≤
      T.mass (side (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L) := by
    rw [hH]
    exact (recordRemainder_le_of_not_isLeaf hT hstop hx).1 (N - 1) (le_of_lt hk)
  have hlo : T.mass (side (T.recordState x (N - 1 + 1)).B (T.recordState x (N - 1)).L) ≤
      (T.pacState (T.h₁ x) (N - 1)).H := by
    have hmt := recordState_succ_meal_toReal_eq (T := T) (x := x) (k := N - 1)
      (hstop.2 (N - 1) hk)
    rw [hpred] at hmt
    rw [hpred, hH, hH_rem, hmt]
  have hhi : (T.pacState (T.h₁ x) (N - 1)).H ≤
      T.mass (descendants T.root (T.recordState x (N - 1 + 1)).B) := by
    rw [hH]
    exact (recordRemainder_le_of_not_isLeaf hT hstop hx).2 (N - 1) hk
  have hfc := firstCrossing_recordState_eq_of_not_isLeaf hT hstop hk hu0 hu1 hlo hhi
  have hfc' : T.firstCrossing (T.pacState (T.h₁ x) (N - 1)).B
      (T.pacState (T.h₁ x) (N - 1)).L (T.pacState (T.h₁ x) (N - 1)).H = x := by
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

/-- The appetite `h₁(x)` belongs to the unit interval for every non-leaf `x`. -/
theorem h₁_mem_I_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) : T.h₁ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨h₁_nonneg hstop, ?_⟩
  rw [← recordRemainder_zero T x]
  have h := (recordRemainder_le_of_not_isLeaf hT hstop hx).1 0 (Nat.zero_le N)
  rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L,
    mass_side_root_initialTarget hT] at h
  exact h

theorem pacState_h₁_B_eq_recordState_of_le_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {j : ℕ} (hj : j ≤ N) :
    (T.pacState (T.h₁ x) j).B = (T.recordState x j).B := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · exact (pacState_h₁_eq_recordState_of_lt_of_not_isLeaf hT hstop hx hlt).1
  · rw [(pacState_h₁_at_stop_of_not_isLeaf hT hstop hx).2.1,
      recordState_B_eq_of_stopped hstop.1 hstop.2]

theorem pacState_h₁_meal_eq_recordState_of_le_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    {j : ℕ} (hj : j ≤ N) :
    (T.pacState (T.h₁ x) j).meal = (T.recordState x j).meal := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · exact (pacState_h₁_eq_recordState_of_lt_of_not_isLeaf hT hstop hx hlt).2.2.1
  · exact (pacState_h₁_at_stop_of_not_isLeaf hT hstop hx).2.2.2.1

/-- Pac-Man at `h₁(x)` lands at `x`, for every non-leaf `x`. -/
theorem pacPoint_h₁_eq_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    (hI : T.h₁ x ∈ Icc (0 : ℝ) 1) : T.pacPoint ⟨T.h₁ x, hI⟩ = x := by
  have hst := pacState_h₁_at_stop_of_not_isLeaf hT hstop hx
  rw [T.pacPoint_of_stopped _ N hst.2.2.2.2.1]
  exact hst.2.1

/-- Finite weighted record sum at `h₁(x)`, for every non-leaf `x`. -/
theorem pacValueENN_h₁_eq_sum_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    (hI : T.h₁ x ∈ Icc (0 : ℝ) 1) :
    T.pacValueENN ⟨T.h₁ x, hI⟩ =
      ∑ n ∈ Finset.range N,
        T.τ (T.recordState x (n + 1)).B * (T.recordState x (n + 1)).meal := by
  rw [RoutedTree.pacValueENN_def, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnN : n < N := Finset.mem_range.mp hn
    have hj : n + 1 ≤ N := by omega
    rw [pacState_h₁_B_eq_recordState_of_le_of_not_isLeaf hT hstop hx hj,
      pacState_h₁_meal_eq_recordState_of_le_of_not_isLeaf hT hstop hx hj]
  · intro n hn
    have hNn : N ≤ n := by simpa [Finset.mem_range] using hn
    have hstop_state := (pacState_h₁_at_stop_of_not_isLeaf hT hstop hx).2.2.2.2.1
    have hmeal0 : (T.pacState (T.h₁ x) (n + 1)).meal = 0 :=
      T.pacState_meal_eq_zero_of_stopped_of_lt (T.h₁ x) hstop_state (by omega)
    rw [hmeal0, mul_zero]

/-- Real finite weighted record sum at `h₁(x)`, for every non-leaf `x`. -/
theorem pacValue_h₁_eq_sum_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    (hI : T.h₁ x ∈ Icc (0 : ℝ) 1) :
    T.pacValue ⟨T.h₁ x, hI⟩ =
      ∑ n ∈ Finset.range N,
        (T.τ (T.recordState x (n + 1)).B).toReal *
          (T.recordState x (n + 1)).meal.toReal := by
  rw [RoutedTree.pacValue_def, pacValueENN_h₁_eq_sum_of_not_isLeaf hT hstop hx hI,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [ENNReal.toReal_mul]
  · intro n hn
    have hnN : n < N := Finset.mem_range.mp hn
    have hnotleaf : ¬ RealTree.IsLeaf (T.recordState x (n + 1)).B := by
      by_cases hlt : n + 1 < N
      · have hbranch : IsBranchpoint (T.recordState x (n + 1)).B :=
          (recordState_inv_of_not_stopped hT x (n + 1) (hstop.2 (n + 1) hlt)).hBbranch
            (Nat.succ_ne_zero n)
        exact fun hleaf => isLeaf_not_isBranchpoint hT hleaf hbranch
      · have heq : n + 1 = N := by omega
        rw [heq, recordState_B_eq_of_stopped hstop.1 hstop.2]
        exact hx
    exact ENNReal.mul_ne_top (hT.finite_clock _ hnotleaf) (T.recordState_meal_ne_top x (n + 1))

/-- Every non-leaf has a finite Pac-Man replay at `h₁`. -/
theorem finite_replay_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) :
    ∃ N, RecordStopsAt T x N ∧
      (∀ k < N, (T.pacState (T.h₁ x) k).B = (T.recordState x k).B ∧
        (T.pacState (T.h₁ x) k).L = (T.recordState x k).L ∧
        (T.pacState (T.h₁ x) k).meal = (T.recordState x k).meal ∧
        (T.pacState (T.h₁ x) k).stopped = false ∧
        (T.pacState (T.h₁ x) k).H = recordRemainder T x k) ∧
      (T.pacState (T.h₁ x) N).B = x ∧
      (T.pacState (T.h₁ x) N).stopped = true ∧
      (T.pacState (T.h₁ x) N).H = 0 := by
  obtain ⟨N, hstops⟩ := exists_recordStopsAt_of_not_isLeaf hT hx
  refine ⟨N, hstops, fun k hk => ?_, ?_, ?_, ?_⟩
  · have h := pacState_h₁_eq_recordState_of_lt_of_not_isLeaf hT hstops hx hk
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (hstops.2 k hk), h.2.2.2.2⟩
  · exact (pacState_h₁_at_stop_of_not_isLeaf hT hstops hx).2.1
  · exact (pacState_h₁_at_stop_of_not_isLeaf hT hstops hx).2.2.2.2.1
  · exact (pacState_h₁_at_stop_of_not_isLeaf hT hstops hx).2.2.2.2.2

/-- At a non-branchpoint the outgoing target is the point itself. -/
theorem outgoingTarget_eq_of_not_isBranchpoint {T : RoutedTree X} (_hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxnb : ¬ IsBranchpoint x) :
    T.outgoingTarget x = x := by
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
  have hmeet : meet (T.recordState x (N - 1)).B x (T.recordState x (N - 1)).L = x := by
    rw [← hBmeet, hBN]
  rw [← recordState_L_eq_outgoingTarget hstop]
  have h := recordState_succ_L_eq_meet_of_not_isBranchpoint T x (hstop.2 (N - 1) hk)
    (by rw [hmeet]; exact hxnb)
  rw [hpred, hmeet] at h
  exact h

/-- For a skeleton point, the frozen definition `h₂` degenerates to `h₁`. -/
theorem h₂_eq_h₁_of_not_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxnb : ¬ IsBranchpoint x) :
    T.h₂ x = T.h₁ x := by
  rw [T.h₂_def, outgoingTarget_eq_of_not_isBranchpoint hT hstop hxnb, mass_side_self hT, add_zero]

/-- The appetite `h₂(x)` is at most one for every non-leaf `x`. -/
theorem h₂_le_one_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) : T.h₂ x ≤ 1 := by
  by_cases hxbr : IsBranchpoint x
  · exact h₂_le_one hT hstop hxbr
  · rw [h₂_eq_h₁_of_not_isBranchpoint hT hstop hxbr]
    exact (h₁_mem_I_of_not_isLeaf hT hstop hx).2

/-- The appetite `h₂(x)` belongs to the unit interval for every non-leaf `x`. -/
theorem h₂_mem_I_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) : T.h₂ x ∈ Icc (0 : ℝ) 1 :=
  ⟨h₂_nonneg hstop, h₂_le_one_of_not_isLeaf hT hstop hx⟩

/-- Pac-Man at `h₂(x)` lands at every non-leaf `x`. -/
theorem pacPoint_h₂_eq {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    (hI : T.h₂ x ∈ Icc (0 : ℝ) 1) : T.pacPoint ⟨T.h₂ x, hI⟩ = x := by
  by_cases hxbr : IsBranchpoint x
  · have h := pacState_h₂_extra_meal hT hstop hxbr
    rw [T.pacPoint_of_stopped ⟨T.h₂ x, hI⟩ (N + 1) h.2.2.2.1]
    exact h.1
  · have heq := h₂_eq_h₁_of_not_isBranchpoint hT hstop hxbr
    simp only [heq] at hI ⊢
    exact pacPoint_h₁_eq_of_not_isLeaf hT hstop hx hI

/-- The `h₂` value formula also holds for skeleton points, with zero extra term. -/
theorem pacValueENN_h₂_eq_sum_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x)
    (hI : T.h₂ x ∈ Icc (0 : ℝ) 1) :
    T.pacValueENN ⟨T.h₂ x, hI⟩ =
      (∑ n ∈ Finset.range N,
        T.τ (T.recordState x (n + 1)).B * (T.recordState x (n + 1)).meal) +
      T.τ x * (T.ν : Measure X) (side x (T.outgoingTarget x)) := by
  by_cases hxbr : IsBranchpoint x
  · exact pacValueENN_h₂_eq_sum hT hstop hxbr hI
  · have heq := h₂_eq_h₁_of_not_isBranchpoint hT hstop hxbr
    have hout := outgoingTarget_eq_of_not_isBranchpoint hT hstop hxbr
    simp only [heq] at hI ⊢
    rw [pacValueENN_h₁_eq_sum_of_not_isLeaf hT hstop hx hI, hout, side_self,
      hT.no_atoms, mul_zero, add_zero]


/-- At `h₂(x)`, Pac-Man stops at a branchpoint `x` after the extra full-side meal. -/
theorem pacPoint_h₂_eq_of_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxbranch : IsBranchpoint x)
    (hI : T.h₂ x ∈ Icc (0 : ℝ) 1) : T.pacPoint ⟨T.h₂ x, hI⟩ = x := by
  have h := pacState_h₂_extra_meal hT hstop hxbranch
  rw [T.pacPoint_of_stopped ⟨T.h₂ x, hI⟩ (N + 1) h.2.2.2.1]
  exact h.1

end PacManRecord

end AdditiveCoalescentCoupling
