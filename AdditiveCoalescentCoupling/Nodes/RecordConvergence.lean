module

public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.MassClockProduct
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# Deterministic core of Lemma 3.5 on `IsGood`

On a good routed tree `T.IsGood`, a point `x` whose backward record sequence is infinite
(`T.recordLength x = ⊤`) is a leaf and its record positions converge to `x`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace RecordConvergence

open RoutedTree PacManCrossing PacManRecord PacManExhaustion

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ## Basic consequences of `recordLength x = ⊤` -/

omit [BorelSpace X] in
theorem not_exists_recordState_stopped_of_recordLength_eq_top {T : RoutedTree X} {x : X}
    (htop : T.recordLength x = ⊤) :
    ¬ ∃ n, (T.recordState x n).stopped = true := by
  intro h
  have hlen : T.recordLength x = (Nat.find h : ℕ∞) := by
    simp [RoutedTree.recordLength, h]
  rw [hlen] at htop
  exact (ENat.natCast_ne_top (Nat.find h)) htop

omit [BorelSpace X] in
theorem recordState_stopped_eq_false_of_recordLength_eq_top {T : RoutedTree X} {x : X}
    (htop : T.recordLength x = ⊤) (n : ℕ) :
    (T.recordState x n).stopped = false := by
  cases h : (T.recordState x n).stopped with
  | false => rfl
  | true => exact absurd ⟨n, h⟩ (not_exists_recordState_stopped_of_recordLength_eq_top htop)

theorem recordState_inv_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) (n : ℕ) :
    RecordInv T x n :=
  recordState_inv_of_not_stopped hT x n
    (recordState_stopped_eq_false_of_recordLength_eq_top htop n)

theorem recordState_zero_B_ne_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) :
    (T.recordState x 0).B ≠ x := by
  intro hxroot
  have hact : (T.recordState x 0).stopped = false := rfl
  have hstop : (T.recordState x 1).stopped = true := by
    rw [recordState_succ_stopped_iff T x hact]
    rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
    rw [← hxroot]
    exact (meet_eq_left_iff hT.tree T.root T.root T.initialTarget).mpr
      (RealTree.left_mem_segment T.root T.initialTarget)
  exact not_exists_recordState_stopped_of_recordLength_eq_top htop ⟨1, hstop⟩

theorem recordState_B_ne_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) (n : ℕ) :
    (T.recordState x n).B ≠ x := by
  cases n with
  | zero => exact recordState_zero_B_ne_of_recordLength_eq_top hT htop
  | succ n =>
      exact (recordState_inv_of_recordLength_eq_top hT htop (n + 1)).hBne (Nat.succ_ne_zero n)

theorem recordState_B_strictAncestor_of_lt {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) {m n : ℕ} (hmn : m < n) :
    IsStrictAncestor T.root (T.recordState x m).B (T.recordState x n).B := by
  have hn : n ≠ 0 := by omega
  exact (recordState_inv_of_recordLength_eq_top hT htop n).hstep m hmn

theorem recordState_B_isAncestor_of_le {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) {m n : ℕ} (hmn : m ≤ n) :
    IsAncestor T.root (T.recordState x m).B (T.recordState x n).B := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact isAncestor_refl T.root _
  · exact (recordState_B_strictAncestor_of_lt hT htop hlt).1

theorem dist_recordState_B {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) {m n : ℕ} (hmn : m ≤ n) :
    dist (T.recordState x m).B (T.recordState x n).B =
      dist T.root (T.recordState x n).B - dist T.root (T.recordState x m).B := by
  have hmem := recordState_B_isAncestor_of_le hT htop hmn
  change (T.recordState x m).B ∈ RealTree.segment T.root (T.recordState x n).B at hmem
  rw [RealTree.mem_segment_iff] at hmem
  linarith

theorem recordState_B_cauchySeq {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) :
    CauchySeq (fun n => (T.recordState x n).B) := by
  let d : ℕ → ℝ := fun n => dist T.root (T.recordState x n).B
  have hmono : Monotone d := by
    intro n m hnm
    have hdist := dist_recordState_B hT htop hnm
    have hnonneg : 0 ≤ dist (T.recordState x n).B (T.recordState x m).B := dist_nonneg
    dsimp [d]
    linarith
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hT.compact.isBounded
  have hbdd : BddAbove (Set.range d) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [d] using hC (mem_univ T.root) (mem_univ (T.recordState x n).B)
  have hd_tendsto : Tendsto d atTop (𝓝 (⨆ n, d n)) := tendsto_atTop_ciSup hmono hbdd
  rw [Metric.cauchySeq_iff']
  intro ε hε
  rw [Metric.tendsto_atTop] at hd_tendsto
  obtain ⟨N, hN⟩ := hd_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hdN : d N ≤ d n := hmono hn
  have h1d : dist (d n) (⨆ m, d m) < ε / 2 := hN n hn
  have h2d : dist (d N) (⨆ m, d m) < ε / 2 := hN N le_rfl
  have h3 : dist (d n) (d N) < ε := by
    calc dist (d n) (d N) ≤ dist (d n) (⨆ m, d m) + dist (⨆ m, d m) (d N) :=
          dist_triangle _ _ _
      _ = dist (d n) (⨆ m, d m) + dist (d N) (⨆ m, d m) := by
            rw [dist_comm (⨆ m, d m) (d N)]
      _ < ε := by linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hdN)] at h3
  have hdist := dist_recordState_B hT htop hn
  rw [dist_comm, hdist]
  exact h3

theorem exists_limit_recordState_B {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) :
    ∃ u, Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 u) := by
  obtain ⟨u, -, hu⟩ := cauchySeq_tendsto_of_isComplete hT.compact.isComplete
    (fun n => mem_univ (T.recordState x n).B) (recordState_B_cauchySeq hT htop)
  exact ⟨u, hu⟩

theorem isAncestor_limit_of_recordState_tendsto {T : RoutedTree X} (hT : T.IsGood) {x u : X}
    (htop : T.recordLength x = ⊤)
    (hu : Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 u)) :
    IsAncestor T.root u x := by
  have hclosed := RealTree.isClosed_segment T.root x
  have hmem : u ∈ RealTree.segment T.root x := by
    refine hclosed.mem_of_tendsto hu ?_
    exact Eventually.of_forall fun n =>
      (recordState_inv_of_recordLength_eq_top hT htop n).hBx
  exact hmem

theorem isAncestor_of_tendsto_recordState_B {T : RoutedTree X} (hT : T.IsGood) {x u : X}
    (htop : T.recordLength x = ⊤)
    (hu : Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 u)) (n : ℕ) :
    IsAncestor T.root (T.recordState x n).B u := by
  have hn_x : IsAncestor T.root (T.recordState x n).B x :=
    (recordState_inv_of_recordLength_eq_top hT htop n).hBx
  have hux : IsAncestor T.root u x := isAncestor_limit_of_recordState_tendsto hT htop hu
  have hclosed : IsClosed (RealTree.segment (T.recordState x n).B x) :=
    RealTree.isClosed_segment _ _
  have hu_seg : u ∈ RealTree.segment (T.recordState x n).B x := by
    refine hclosed.mem_of_tendsto hu ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have h1 : (T.recordState x n).B ∈ RealTree.segment T.root (T.recordState x m).B :=
      recordState_B_isAncestor_of_le hT htop hm
    have h2 : (T.recordState x m).B ∈ RealTree.segment T.root x :=
      (recordState_inv_of_recordLength_eq_top hT htop m).hBx
    have hn_x' : (T.recordState x n).B ∈ RealTree.segment T.root x := hn_x
    have hux' : u ∈ RealTree.segment T.root x := hux
    rw [RealTree.mem_segment_iff] at h1 h2 hn_x' hux' ⊢
    linarith
  have hn_x' : (T.recordState x n).B ∈ RealTree.segment T.root x := hn_x
  have hux' : u ∈ RealTree.segment T.root x := hux
  rw [RealTree.mem_segment_iff] at hn_x' hux' hu_seg
  change (T.recordState x n).B ∈ RealTree.segment T.root u
  rw [RealTree.mem_segment_iff]
  linarith

theorem isStrictAncestor_succ_of_tendsto_recordState_B {T : RoutedTree X} (hT : T.IsGood)
    {x u : X} (htop : T.recordLength x = ⊤)
    (hu : Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 u)) (n : ℕ) :
    IsStrictAncestor T.root (T.recordState x (n + 1)).B u := by
  refine ⟨isAncestor_of_tendsto_recordState_B hT htop hu (n + 1), ?_⟩
  intro hEq
  have hstep := recordState_B_strictAncestor_of_lt hT htop (Nat.lt_succ_self (n + 1))
  have h2 := isAncestor_of_tendsto_recordState_B hT htop hu (n + 2)
  rw [← hEq] at h2
  exact hstep.2 (isAncestor_antisymm hT.tree hstep.1 h2)

/-! ## Comparison of the backward record at comparable points -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- If `x` is an ancestor of `b` and `x` is not the meet `x ∧ L`, then `b ∧ L = x ∧ L`. -/
private theorem meet_root_eq_of_isAncestor_of_meet_ne
    (ht : RealTree.IsRealTree X) {r x L b : X}
    (hxb : IsAncestor r x b) (hm_ne : meet r x L ≠ x) :
    meet r b L = meet r x L := by
  let m := meet r x L
  let n := meet r b L
  have hmb : IsAncestor r m b := isAncestor_trans ht (meet_le_left ht r x L) hxb
  have hmL : IsAncestor r m L := meet_le_right ht r x L
  have hmn : IsAncestor r m n := (isAncestor_meet_iff ht r m b L).mpr ⟨hmb, hmL⟩
  have hnb : IsAncestor r n b := meet_le_left ht r b L
  have hnL : IsAncestor r n L := meet_le_right ht r b L
  rcases isAncestor_total_of_ancestor ht hnb hxb with hnx | hxn
  · exact (isAncestor_antisymm ht hmn ((isAncestor_meet_iff ht r n x L).mpr ⟨hnx, hnL⟩)).symm
  · have hxL : IsAncestor r x L := isAncestor_trans ht hxn hnL
    exact (hm_ne ((meet_eq_left_iff ht r x L).mpr hxL)).elim

omit [MeasurableSpace X] [BorelSpace X] in
/-- If `b` is an ancestor of `x` below `x ∧ L`, then `b ∧ L = x ∧ L`. -/
private theorem meet_root_eq_of_isAncestor_of_meet_le
    (ht : RealTree.IsRealTree X) {r x L b : X}
    (hbx : IsAncestor r b x) (hmb : IsAncestor r (meet r x L) b) :
    meet r b L = meet r x L := by
  let m := meet r x L
  let n := meet r b L
  have hmL : IsAncestor r m L := meet_le_right ht r x L
  have hmn : IsAncestor r m n := (isAncestor_meet_iff ht r m b L).mpr ⟨hmb, hmL⟩
  have hnb : IsAncestor r n b := meet_le_left ht r b L
  have hnL : IsAncestor r n L := meet_le_right ht r b L
  have hnx : IsAncestor r n x := isAncestor_trans ht hnb hbx
  have hnm : IsAncestor r n m := (isAncestor_meet_iff ht r n x L).mpr ⟨hnx, hnL⟩
  exact (isAncestor_antisymm ht hmn hnm).symm

private theorem meet_eq_root_meet {T : RoutedTree X} (hT : T.IsGood) {B x L : X}
    (hBx : IsAncestor T.root B x) (hBL : IsAncestor T.root B L) :
    meet B x L = meet T.root x L :=
  meet_rebase hT.tree hBx hBL

/-- If `x` has an infinite record sequence and `x` is an ancestor of `b`, then the record
sequences of `b` and `x` coincide, so `b` also has an infinite record sequence. -/
theorem recordState_eq_of_recordLength_eq_top_of_isAncestor {T : RoutedTree X} (hT : T.IsGood)
    {x b : X} (htop : T.recordLength x = ⊤) (hxb : IsAncestor T.root x b) :
    ∀ n, T.recordState b n = T.recordState x n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hact : (T.recordState x n).stopped = false :=
        recordState_stopped_eq_false_of_recordLength_eq_top htop n
      have inv := recordState_inv_of_recordLength_eq_top hT htop n
      have hBnext := recordState_succ_B_of_not_stopped T x hact
      have hBnext_ne_x : (T.recordState x (n + 1)).B ≠ x :=
        recordState_B_ne_of_recordLength_eq_top hT htop (n + 1)
      have hBnext_anc_x : IsAncestor T.root (T.recordState x (n + 1)).B x := by
        rw [hBnext]
        exact segment_suffix hT.tree inv.hBx (meet_mem_left hT.tree _ _ _)
      have hBnext_ne_b : (T.recordState x (n + 1)).B ≠ b := by
        intro h
        have hbx : IsAncestor T.root b x := by
          rw [← h]
          exact hBnext_anc_x
        have hb_eq_x : b = x := (isAncestor_antisymm hT.tree hxb hbx).symm
        exact hBnext_ne_x (h.trans hb_eq_x)
      have hmeet_root_ne : meet T.root x (T.recordState x n).L ≠ x := by
        rw [← meet_eq_root_meet hT inv.hBx inv.hBL, ← hBnext]
        exact hBnext_ne_x
      have hBb : IsAncestor T.root (T.recordState x n).B b :=
        isAncestor_trans hT.tree inv.hBx hxb
      have hmeet : meet (T.recordState x n).B b (T.recordState x n).L =
          meet (T.recordState x n).B x (T.recordState x n).L := by
        rw [meet_eq_root_meet hT hBb inv.hBL, meet_eq_root_meet hT inv.hBx inv.hBL]
        exact meet_root_eq_of_isAncestor_of_meet_ne hT.tree hxb hmeet_root_ne
      have hBnext_ne_b' : meet (T.recordState x n).B x (T.recordState x n).L ≠ b := by
        intro h
        exact hBnext_ne_b (hBnext.trans h)
      have hBnext_ne_x' : meet (T.recordState x n).B x (T.recordState x n).L ≠ x := by
        rw [← hBnext]
        exact hBnext_ne_x
      rw [RoutedTree.recordState_succ, RoutedTree.recordState_succ, ih]
      rw [show T.recordStep b (T.recordState x n) = _ from
        recordStep_of_not_stopped T b (T.recordState x n) hact]
      rw [show T.recordStep x (T.recordState x n) = _ from
        recordStep_of_not_stopped T x (T.recordState x n) hact]
      rw [hmeet]
      simp [hBnext_ne_b', hBnext_ne_x']

/-- If `x` has an infinite record sequence and `b` is an ancestor of `x` which lies strictly
above all record positions `B_{n+1}`, then the record sequences of `b` and `x` coincide, so `b`
also has an infinite record sequence. -/
theorem recordState_eq_of_recordLength_eq_top_of_meet_le {T : RoutedTree X} (hT : T.IsGood)
    {x b : X} (htop : T.recordLength x = ⊤) (hbx : IsAncestor T.root b x)
    (hlt : ∀ n, IsStrictAncestor T.root (T.recordState x (n + 1)).B b) :
    ∀ n, T.recordState b n = T.recordState x n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hact : (T.recordState x n).stopped = false :=
        recordState_stopped_eq_false_of_recordLength_eq_top htop n
      have inv := recordState_inv_of_recordLength_eq_top hT htop n
      have hBnext := recordState_succ_B_of_not_stopped T x hact
      have hBnx : IsAncestor T.root (T.recordState x n).B (T.recordState x (n + 1)).B :=
        recordState_B_isAncestor_of_le hT htop (Nat.le_succ n)
      have hBn_b : IsAncestor T.root (T.recordState x n).B b :=
        isAncestor_trans hT.tree hBnx (hlt n).1
      have hmeet_root_b : IsAncestor T.root (meet T.root x (T.recordState x n).L) b := by
        rw [← meet_eq_root_meet hT inv.hBx inv.hBL, ← hBnext]
        exact (hlt n).1
      have hmeet : meet (T.recordState x n).B b (T.recordState x n).L =
          meet (T.recordState x n).B x (T.recordState x n).L := by
        rw [meet_eq_root_meet hT hBn_b inv.hBL, meet_eq_root_meet hT inv.hBx inv.hBL]
        exact meet_root_eq_of_isAncestor_of_meet_le hT.tree hbx hmeet_root_b
      have hBnext_ne_b' : meet (T.recordState x n).B x (T.recordState x n).L ≠ b := by
        rw [← hBnext]
        exact (hlt n).2
      have hBnext_ne_x' : meet (T.recordState x n).B x (T.recordState x n).L ≠ x := by
        rw [← hBnext]
        exact recordState_B_ne_of_recordLength_eq_top hT htop (n + 1)
      rw [RoutedTree.recordState_succ, RoutedTree.recordState_succ, ih]
      rw [show T.recordStep b (T.recordState x n) = _ from
        recordStep_of_not_stopped T b (T.recordState x n) hact]
      rw [show T.recordStep x (T.recordState x n) = _ from
        recordStep_of_not_stopped T x (T.recordState x n) hact]
      rw [hmeet]
      simp [hBnext_ne_b', hBnext_ne_x']

omit [BorelSpace X] in
theorem recordLength_eq_top_of_recordState_eq {T : RoutedTree X} {x b : X}
    (hseq : ∀ n, T.recordState b n = T.recordState x n)
    (htop : T.recordLength x = ⊤) :
    T.recordLength b = ⊤ := by
  apply RoutedTree.recordLength_eq_top
  intro hex
  obtain ⟨n, hn⟩ := hex
  have hx : (T.recordState x n).stopped = true := by
    rw [← hseq n]
    exact hn
  exact not_exists_recordState_stopped_of_recordLength_eq_top htop ⟨n, hx⟩

/-! ## `x` is a leaf -/

theorem isLeaf_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (htop : T.recordLength x = ⊤) :
    RealTree.IsLeaf x := by
  by_contra hxleaf
  rcases exists_isBranchpoint_of_not_isLeaf hT hxleaf with hxbr | ⟨b, hxb, hbbr⟩
  · exact hT.record_finite x hxbr htop
  · have hseq := recordState_eq_of_recordLength_eq_top_of_isAncestor hT htop hxb.1
    exact hT.record_finite b hbbr (recordLength_eq_top_of_recordState_eq hseq htop)

/-! ## The limit of the record positions -/

theorem tendsto_recordState_B_ne_root {T : RoutedTree X} (hT : T.IsGood) {x u : X}
    (htop : T.recordLength x = ⊤)
    (hu : Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 u)) :
    u ≠ T.root := by
  intro hroot
  have hB1 : IsAncestor T.root (T.recordState x 1).B u :=
    isAncestor_of_tendsto_recordState_B hT htop hu 1
  rw [hroot] at hB1
  have hstep := recordState_B_strictAncestor_of_lt hT htop (Nat.zero_lt_one : 0 < 1)
  exact hstep.2 (isAncestor_antisymm hT.tree hB1 hstep.1).symm

/-- If `u ≺ x` with `x` a leaf, `u` not a leaf and `u ≠ root`, then either `u` is a
branchpoint or there is a branchpoint strictly between `u` and `x`. -/
theorem branchpoint_between_or_self {T : RoutedTree X} (hT : T.IsGood) {u x : X}
    (hxleaf : RealTree.IsLeaf x) (hux : IsStrictAncestor T.root u x)
    (hunotleaf : ¬ RealTree.IsLeaf u) (hune_root : u ≠ T.root) :
    IsBranchpoint u ∨
      ∃ c, IsBranchpoint c ∧ IsStrictAncestor T.root u c ∧ IsAncestor T.root c x := by
  by_cases hubr : IsBranchpoint u
  · exact Or.inl hubr
  · right
    obtain ⟨b, hub, hbbr⟩ := (exists_isBranchpoint_of_not_isLeaf hT hunotleaf).resolve_left hubr
    let c := meet T.root b x
    have hu_c : IsAncestor T.root u c :=
      (isAncestor_meet_iff hT.tree T.root u b x).mpr ⟨hub.1, hux.1⟩
    have hc_x : IsAncestor T.root c x := meet_le_right hT.tree T.root b x
    have hc_b : IsAncestor T.root c b := meet_le_left hT.tree T.root b x
    have hx_ne_root : x ≠ T.root := by
      intro hxr
      have hux' : IsAncestor T.root u x := isAncestor_trans hT.tree hu_c hc_x
      rw [hxr] at hux'
      exact hune_root (isAncestor_antisymm hT.tree hux' (RealTree.left_mem_segment T.root u))
    have hc_ne_x : c ≠ x := by
      intro hcx
      have hxb : IsAncestor T.root x b := by
        rw [← hcx]
        exact hc_b
      rcases hxleaf T.root b hxb with hxr | hxb_eq
      · exact hx_ne_root hxr
      · exact isLeaf_not_isBranchpoint hT hxleaf (hxb_eq ▸ hbbr)
    have hc_ne_u : c ≠ u := by
      intro hcu
      have h_bx_not : ¬ IsAncestor T.root b x := by
        intro hbx
        have hcb_eq : c = b := by
          change meet T.root b x = b
          exact (meet_eq_left_iff hT.tree T.root b x).mpr hbx
        exact hub.2 (hcu.symm.trans hcb_eq)
      have h_xb_not : ¬ IsAncestor T.root x b := by
        intro hxb
        have hcx_eq : c = x := by
          change meet T.root b x = x
          exact (meet_eq_right_iff hT.tree T.root b x).mpr hxb
        exact hc_ne_x hcx_eq
      have hc_ne_root : c ≠ T.root := by
        intro hcr
        apply hune_root
        exact isAncestor_antisymm hT.tree (hcr ▸ hu_c)
          (RealTree.left_mem_segment T.root u)
      exact hubr (hcu ▸ meet_branch_of_not_isAncestor hT.tree h_bx_not h_xb_not hc_ne_root)
    have hcbr : IsBranchpoint c := by
      by_cases hcb : c = b
      · rw [hcb]
        exact hbbr
      · have h_bx_not : ¬ IsAncestor T.root b x := by
          intro hbx
          exact hcb (by
            change meet T.root b x = b
            exact (meet_eq_left_iff hT.tree T.root b x).mpr hbx)
        have h_xb_not : ¬ IsAncestor T.root x b := by
          intro hxb
          exact hc_ne_x (by
            change meet T.root b x = x
            exact (meet_eq_right_iff hT.tree T.root b x).mpr hxb)
        have hc_ne_root : c ≠ T.root := by
          intro hcr
          apply hune_root
          exact isAncestor_antisymm hT.tree (hcr ▸ hu_c)
            (RealTree.left_mem_segment T.root u)
        exact meet_branch_of_not_isAncestor hT.tree h_bx_not h_xb_not hc_ne_root
    exact ⟨c, hcbr, ⟨hu_c, fun h => hc_ne_u h.symm⟩, hc_x⟩

theorem tendsto_recordState_B_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (htop : T.recordLength x = ⊤) :
    Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 x) := by
  have hleaf : RealTree.IsLeaf x := isLeaf_of_recordLength_eq_top hT htop
  obtain ⟨u, hu⟩ := exists_limit_recordState_B hT htop
  have hux : IsAncestor T.root u x := isAncestor_limit_of_recordState_tendsto hT htop hu
  by_cases huxeq : u = x
  · simpa [huxeq] using hu
  · exfalso
    have hux_strict : IsStrictAncestor T.root u x := ⟨hux, huxeq⟩
    have hune_root : u ≠ T.root := tendsto_recordState_B_ne_root hT htop hu
    have hunotleaf : ¬ RealTree.IsLeaf u := by
      intro huleaf
      rcases huleaf T.root x hux with h | h
      · exact hune_root h
      · exact huxeq h
    rcases branchpoint_between_or_self hT hleaf hux_strict hunotleaf hune_root with
      hubr | ⟨c, hcbr, huc, hcx⟩
    · have hseq := recordState_eq_of_recordLength_eq_top_of_meet_le hT htop hux
        (fun n => isStrictAncestor_succ_of_tendsto_recordState_B hT htop hu n)
      exact hT.record_finite u hubr (recordLength_eq_top_of_recordState_eq hseq htop)
    · have hlt : ∀ n, IsStrictAncestor T.root (T.recordState x (n + 1)).B c :=
        fun n => isStrictAncestor_trans hT.tree
          (isStrictAncestor_succ_of_tendsto_recordState_B hT htop hu n) huc
      have hseq := recordState_eq_of_recordLength_eq_top_of_meet_le hT htop hcx hlt
      exact hT.record_finite c hcbr (recordLength_eq_top_of_recordState_eq hseq htop)

end RecordConvergence

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Lemma 3.5** (`lem:cvx`), deterministic core: on a good routed tree, if the record length
of `x` is infinite, then `x` is a leaf and `(T.recordState x n).B` converges to `x`. -/
theorem IsGood.isLeaf_and_tendsto_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood) :
    ∀ x, T.recordLength x = ⊤ →
      RealTree.IsLeaf x ∧ Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 x) := by
  intro x htop
  exact ⟨RecordConvergence.isLeaf_of_recordLength_eq_top hT htop,
    RecordConvergence.tendsto_recordState_B_of_recordLength_eq_top hT htop⟩

end RoutedTree

end AdditiveCoalescentCoupling
