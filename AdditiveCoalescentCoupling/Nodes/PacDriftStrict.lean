module

public import AdditiveCoalescentCoupling.Nodes.PacTarget
public import AdditiveCoalescentCoupling.Nodes.PacManSkeleton
public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import AdditiveCoalescentCoupling.Nodes.RecordConvergence
public import AdditiveCoalescentCoupling.Nodes.RecordThresholdMono
public import AdditiveCoalescentCoupling.Nodes.PacValueBound
public import AdditiveCoalescentCoupling.Nodes.MassClockProduct
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# The deterministic core of Lemma 3.12 (`lem:Ft`) on `IsGood`

This file proves strict growth of the drifted Pac-Man value along the ancestral order on a good
routed tree. The finite-record signed sum is sharpened using strict clock growth and positive
record meals; infinite-record leaves are handled by finite record approximation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace PacDriftStrict

open RoutedTree PacManCrossing PacManRecord PacManExhaustion

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem mem_side_of_isAncestor_of_mem_side {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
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

private theorem meet_eq_of_meet_strict_of_isAncestor {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) {B b x L : X} (hbx : IsAncestor B b x)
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

/-! ## Auxiliary record facts -/


omit [BorelSpace X] in
private theorem record_stopsAt_pos {T : RoutedTree X} {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) : 1 ≤ N := by
  by_contra h0
  have hN0 : N = 0 := by omega
  have h1 := hstop.1
  rw [hN0] at h1
  simp at h1


private theorem record_last_x_le_L {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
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


private theorem record_last_x_lt_L {T : RoutedTree X} (hT : T.IsGood) {x : X} {N : ℕ}
    (hstop : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    IsStrictAncestor T.root x (T.recordState x (N - 1)).L := by
  have hNpos := record_stopsAt_pos hstop
  have hk : N - 1 < N := by omega
  have hact : (T.recordState x (N - 1)).stopped = false := hstop.2 (N - 1) hk
  refine ⟨record_last_x_le_L hT hstop hx, ?_⟩
  intro hEq
  exact hx (hEq ▸ (recordState_inv_of_not_stopped hT x (N - 1) hact).hLleaf)


private theorem record_mass_descendants_eq {T : RoutedTree X} (hT : T.IsGood)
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


private theorem record_prefixSum_succ_eq {T : RoutedTree X} (_hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) :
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



private theorem record_mass_desc_of_lt {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N k : ℕ} (hstop : RecordStopsAt T x N) (hk : k + 1 < N) :
    T.mass (descendants T.root (T.recordState x (k + 1)).B) =
      T.mass (side (T.recordState x (k + 1)).B (T.recordState x k).L) +
        T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L) := by
  let Bk := (T.recordState x k).B
  let Lk := (T.recordState x k).L
  let Bk1 := (T.recordState x (k + 1)).B
  let Lk1 := (T.recordState x (k + 1)).L
  have hact : (T.recordState x k).stopped = false := hstop.2 k (by omega)
  have hbranch : IsBranchpoint Bk1 :=
    (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hk)).hBbranch (by omega)
  have hstepB : Bk1 = meet Bk x Lk := recordState_succ_B_of_not_stopped T x hact
  have invk := recordState_inv_of_not_stopped hT x k hact
  have hLk1_eq : Lk1 = T.Λ (oppSide T.root Bk1 Lk) := by
    have hbk := recordState_succ_L_eq_Λ_of_isBranchpoint T x hact (by
      rw [← hstepB]; exact hbranch)
    dsimp only [Lk1, Bk1, Lk]
    rwa [← hstepB] at hbk
  have hBk1Lk_seg : Bk1 ∈ RealTree.segment Bk Lk := by
    rw [hstepB]; exact meet_mem_right hT.tree Bk x Lk
  have hBk1_anc_Lk : IsAncestor T.root Bk1 Lk :=
    mem_segment_of_mem_segment_right invk.hBL hBk1Lk_seg
  have hBk1_ne_Lk : Bk1 ≠ Lk := fun hEq =>
    isLeaf_not_isBranchpoint hT (hEq ▸ invk.hLleaf) hbranch
  have hLk_strict : IsStrictAncestor T.root Bk1 Lk := ⟨hBk1_anc_Lk, hBk1_ne_Lk⟩
  have hLk1_opp_mem := (hT.side_image Bk1 Lk hbranch hLk_strict).2.2.1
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
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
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
  rw [hdesc]
  exact mass_union_of_inter_subset_singleton hT (measurableSet_side hT.tree Bk1 Lk1)
    (by rw [hinter])

/-- The backward record positions up to index `k < N` form accessible spines. -/

private theorem accessible_recordState {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) :
    ∀ k < N, Accessible T k (T.recordState x k).B (T.recordState x k).L
      (recordPrefixSum T x k)
      (T.mass (side (T.recordState x k).B (T.recordState x k).L)) := by
  intro k
  induction k with
  | zero =>
      intro _
      have h := accessible_root hT
      have hd : T.mass (side T.root T.initialTarget) = 1 :=
        mass_side_root_initialTarget hT
      change Accessible T 0 T.root T.initialTarget 0 (T.mass (side T.root T.initialTarget))
      rw [hd]
      exact h
  | succ k ih =>
      intro hkN
      have hkprev : k < N := by omega
      have hacc := ih hkprev
      let Bk := (T.recordState x k).B
      let Lk := (T.recordState x k).L
      let Bk1 := (T.recordState x (k + 1)).B
      let Lk1 := (T.recordState x (k + 1)).L
      have hact : (T.recordState x k).stopped = false := hstop.2 k hkprev
      have hstepB : Bk1 = meet Bk x Lk := recordState_succ_B_of_not_stopped T x hact
      have hmem : Bk1 ∈ RealTree.segment Bk Lk := by
        rw [hstepB]; exact meet_mem_right hT.tree Bk x Lk
      have hne : Bk1 ≠ Bk := by
        have hstep := (recordState_inv_of_not_stopped hT x (k + 1)
          (hstop.2 (k + 1) hkN)).hstep k (Nat.lt_succ_self k)
        intro hEq
        exact hstep.2 (by simpa [Bk, Bk1] using hEq.symm)
      have hbranch : IsBranchpoint Bk1 :=
        (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hkN)).hBbranch
          (by omega)
      have hchild := accessible_child hT hacc hmem hne hbranch
      have hL : T.Λ (oppSide T.root Bk1 Lk) = Lk1 := by
        have h := recordState_succ_L_eq_Λ_of_isBranchpoint T x hact (by
          rw [← hstepB]; exact hbranch)
        rw [← hstepB] at h
        exact h.symm
      have hp : T.crossingLower Lk Bk1 = T.mass (side Bk1 Lk) := rfl
      have hq : T.crossingUpper Bk Lk Bk1 = T.mass (descendants T.root Bk1) :=
        crossingUpper_of_ne hne
      have hsum : recordPrefixSum T x k + T.crossingLower Lk Bk1 =
          recordPrefixSum T x (k + 1) := by
        rw [hp, recordPrefixSum_succ]
        congr 1
        rw [recordState_succ_meal_toReal_eq (T := T) (x := x) hact]
      have hdiff : T.crossingUpper Bk Lk Bk1 - T.crossingLower Lk Bk1 =
          T.mass (side Bk1 Lk1) := by
        rw [hq, hp]
        have hm := record_mass_desc_of_lt hT hstop hkN
        dsimp only [Bk1, Lk1] at hm ⊢
        linarith
      change Accessible T (k + 1) Bk1 Lk1 (recordPrefixSum T x (k + 1))
        (T.mass (side Bk1 Lk1))
      rw [← hsum, ← hdiff, ← hL]
      exact hchild


private theorem isAncestor_of_isAncestor_of_mem_segment {X : Type*} [MetricSpace X] {r B x L : X}
    (ht : RealTree.IsRealTree X) (hBx : IsAncestor r B x) (hBne : B ≠ x)
    (hxL : x ∈ RealTree.segment B L) :
    IsAncestor r x L := by
  have h4 : RealTree.FourPoint X :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  have hm : dist r B + dist B x = dist r x := hBx
  have hx : dist B x + dist x L = dist B L := hxL
  change dist r x + dist x L = dist r L
  have hfp := h4 r x B L
  have hpos : 0 < dist B x := dist_pos.mpr hBne
  have hLHS : dist r x + dist B L = dist r B + dist x L + 2 * dist B x := by
    rw [← hm, ← hx]; ring
  have hgt : dist r B + dist x L < dist r x + dist B L := by linarith
  have hle2 : dist r x + dist B L ≤ dist r L + dist x B := by
    by_contra h
    push Not at h
    have hmaxlt : max (dist r B + dist x L) (dist r L + dist x B) < dist r x + dist B L :=
      max_lt hgt h
    linarith
  have hsym : dist x B = dist B x := dist_comm x B
  linarith [dist_triangle r x L]


private theorem pacPoint_ne_of_pacState_B_strict_desc {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ} {x w : X}
    (hxw : IsStrictAncestor T.root x w) (hB : (T.pacState h n).B = w) :
    T.pacPoint ⟨h, h0, h1⟩ ≠ x := by
  intro hπ
  have hw_anc_π : IsAncestor T.root w (T.pacPoint ⟨h, h0, h1⟩) := by
    simpa [hB] using isAncestor_pacState_B_pacPoint hT h0 h1 n
  have hw_anc_x : IsAncestor T.root w x := by simpa [hπ] using hw_anc_π
  exact hxw.2 (isAncestor_antisymm hT.tree hxw.1 hw_anc_x)

/-- At the last record step, an appetite whose final point is `x` must lie at the lower fibre
endpoint (giving `h₁ x`) or, when `x` is a branchpoint, at the upper endpoint (giving `h₂ x`). -/

private theorem last_step_geometry {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxroot : x ≠ T.root)
    (h : I)
    (hu0 : 0 < (h : ℝ) - recordPrefixSum T x (N - 1))
    (hud : (h : ℝ) - recordPrefixSum T x (N - 1) ≤
      T.mass (side (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L)) :
    T.pacPoint h = x →
      (h : ℝ) - recordPrefixSum T x (N - 1) =
          T.mass (side x (T.recordState x (N - 1)).L) ∨
        (IsBranchpoint x ∧
          (h : ℝ) - recordPrefixSum T x (N - 1) = T.mass (descendants T.root x)) := by
  intro hπ
  set k := N - 1 with hkdef
  have hNpos : 1 ≤ N := record_stopsAt_pos hstop
  have hkN : k < N := by omega
  set B := (T.recordState x k).B
  set L := (T.recordState x k).L
  set S := recordPrefixSum T x k
  set u : ℝ := (h : ℝ) - S
  have hacc := accessible_recordState hT hstop k hkN
  have hh : (h : ℝ) = recordPrefixSum T x k + u := by dsimp [u]; ring
  have hstate := hacc.hstate u hu0 (by simpa [hacc.hd] using hud)
  rw [← hh] at hstate
  have hact : (T.pacState (h : ℝ) k).stopped = false := hstate.2.2.2
  have hBk : (T.pacState (h : ℝ) k).B = B := hstate.1
  have hLk : (T.pacState (h : ℝ) k).L = L := hstate.2.1
  have hHk : (T.pacState (h : ℝ) k).H = u := hstate.2.2.1
  have hx_seg : x ∈ RealTree.segment B L := by
    have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
    have hstep : (T.recordState x (k + 1)).B = meet B x L := by
      dsimp only [B, L]
      exact recordState_succ_B_of_not_stopped T x (hstop.2 k hkN)
    have hkx : k + 1 = N := by omega
    rw [hkx, hBN] at hstep
    have hmem := meet_mem_right hT.tree B x L
    rwa [← hstep] at hmem
  have hB_anc_x : IsAncestor T.root B x :=
    (recordState_inv_of_not_stopped hT x k (hstop.2 k hkN)).hBx
  have hB_ne_x : B ≠ x := by
    by_cases hk0 : k = 0
    · have hBroot : B = T.root := by dsimp [B]; rw [hk0]; rfl
      rw [hBroot]; exact hxroot.symm
    · exact (recordState_inv_of_not_stopped hT x k (hstop.2 k hkN)).hBne hk0
  have hx_anc_L : IsAncestor T.root x L :=
    isAncestor_of_isAncestor_of_mem_segment hT.tree hB_anc_x hB_ne_x hx_seg
  set z := T.firstCrossing B L u with hzdef
  have hz_mem : z ∈ RealTree.segment B L := firstCrossing_mem_segment hT B L hu0.le
  have hz_mass : T.mass (side z L) ≤ u := firstCrossing_mass_le hT B L hu0.le
  have hu1 : u ≤ T.mass (side B L) := by simpa [hacc.hd] using hud
  have hfc := firstCrossing_eq_iff hT hacc.hbL.1 hx_seg hu0.le hu1
  have hBnext : (T.pacState (h : ℝ) (k + 1)).B = z := by
    rw [pacState_succ_B hact, hBk, hLk, hHk]
  have h0 : 0 ≤ (h : ℝ) := h.2.1
  have h1 : (h : ℝ) ≤ 1 := h.2.2
  -- If the crossing is not `x`, then `x` is not the final point.
  have hzx : z = x := by
    by_contra hne
    have hz_split : z ∈ RealTree.segment B x ∪ RealTree.segment x L := by
      rw [← segment_split hT.tree hx_seg]; exact hz_mem
    rcases hz_split with hzBx | hzxL
    · -- `z` is a strict ancestor of `x`.
      have hz_anc_x : IsAncestor T.root z x :=
        mem_segment_of_mem_segment_right hB_anc_x hzBx
      have hz_strict : IsStrictAncestor T.root z x := ⟨hz_anc_x, hne⟩
      by_cases hstopN : (T.pacState (h : ℝ) (k + 1)).stopped = true
      · have hπz : T.pacPoint h = z := by
          rw [T.pacPoint_of_stopped h (k + 1) hstopN, hBnext]
        exact hne (hπz.symm.trans hπ)
      · have hNact : (T.pacState (h : ℝ) (k + 1)).stopped = false :=
          Bool.eq_false_of_not_eq_true hstopN
        let L' := (T.pacState (h : ℝ) (k + 1)).L
        have hside : side z L' = oppSide T.root z L := by
          have h := side_eq_oppSide_of_pacState hT h0 h1 hact hNact
          rw [hBnext, hLk] at h
          exact h
        have hx_side : x ∈ side z L := by
          have hseg : x ∈ RealTree.segment z L :=
            mem_segment_of_isAncestor_trans hzBx hx_seg
          exact segment_subset_side hT.tree hseg
        have hx_not_opp : x ∉ oppSide T.root z L := by
          simp only [oppSide, mem_insert_iff, Set.mem_sdiff]
          rintro (hxz | ⟨_, hnot⟩)
          · exact hz_strict.2 hxz.symm
          · exact hnot hx_side
        have hfuture : ∀ n ≥ k + 1,
            (T.pacState (h : ℝ) n).B ∈ side z L' := by
          intro n hn
          have hsub := pacState_remaining_side_subset_of_le hT h0 h1 (i := k + 1) (k := n) hn
          rw [hBnext, show (T.pacState (h : ℝ) (k + 1)).L = L' from rfl] at hsub
          exact hsub (mem_insert_iff.mpr (Or.inl rfl))
        have hz_L' : IsStrictAncestor T.root z L' := by
          have h := (pacState_good hT h0 h1 (k + 1)).hactive hNact
          rw [hBnext] at h
          exact h
        have hclosed : IsClosed (side z L') := side_closed hT.tree hz_L'
        have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
          pacState_tendsto_B hT h0 h1
        have hmem_side : T.pacPoint h ∈ side z L' := by
          refine hclosed.mem_of_tendsto htend ?_
          filter_upwards [eventually_ge_atTop (k + 1)] with n hn
          exact hfuture n hn
        exact hx_not_opp (hside ▸ hπ ▸ hmem_side)
    · -- `z` is a strict descendant of `x`.
      have hx_anc_z : IsAncestor T.root x z :=
        mem_segment_of_mem_segment_left_of_mid hx_anc_L hzxL
      have hx_strict : IsStrictAncestor T.root x z := ⟨hx_anc_z, fun h => hne h.symm⟩
      exact pacPoint_ne_of_pacState_B_strict_desc hT h0 h1 hx_strict hBnext hπ
  have hfcx := hfc.mp hzx
  have hp_le : T.mass (side x L) ≤ u := hfcx.1
  have hu_le_q : u ≤ T.mass (descendants T.root x) := by
    have h := hfcx.2
    rwa [crossingUpper_of_ne (fun hEq : x = B => hB_ne_x hEq.symm)] at h
  by_cases hup : u = T.mass (side x L)
  · exact Or.inl hup
  · by_cases hxbr : IsBranchpoint x
    · by_cases huq : u = T.mass (descendants T.root x)
      · exact Or.inr ⟨hxbr, huq⟩
      · exfalso
        have hu_lt_q : u < T.mass (descendants T.root x) :=
          lt_of_le_of_ne hu_le_q huq
        have hu_gt_p : T.mass (side x L) < u := lt_of_le_of_ne hp_le (Ne.symm hup)
        have hHN : (T.pacState (h : ℝ) (k + 1)).H = u - T.mass (side x L) := by
          rw [pacState_succ_H hact, hBk, hLk, hHk, ← hzdef, hzx]
          rw [show ((T.ν : Measure X) (side x L)).toReal = T.mass (side x L) from
            (mass_eq_toReal (T := T) (side x L)).symm]
        have hNact : (T.pacState (h : ℝ) (k + 1)).stopped = false := by
          by_contra hnot
          have htrue : (T.pacState (h : ℝ) (k + 1)).stopped = true :=
            Bool.eq_true_of_not_eq_false hnot
          have hzero := (pacState_succ_stopped_iff hact).mp htrue
          rw [hBk, hLk, hHk, ← hzdef, hzx] at hzero
          rw [show ((T.ν : Measure X) (side x L)).toReal = T.mass (side x L) from
            (mass_eq_toReal (T := T) (side x L)).symm] at hzero
          linarith
        have hmeetN : meet B x L = x := by
          have hBN : (T.recordState x N).B = x := recordState_B_eq_of_stopped hstop.1 hstop.2
          have hstep := recordState_succ_B_of_not_stopped T x (hstop.2 k hkN)
          have hkx : k + 1 = N := by omega
          rw [hkx, hBN] at hstep
          exact hstep.symm
        have hLN : (T.pacState (h : ℝ) (k + 1)).L = T.outgoingTarget x := by
          have h1 := pacState_succ_L_eq_Λ_oppSide (T := T) (h := (h : ℝ)) (n := k) hact hNact
          have hrecL : (T.recordState x (k + 1)).L = T.outgoingTarget x := by
            rw [show k + 1 = N by omega, recordState_L_eq_outgoingTarget hstop]
          have hstepL : (T.recordState x (k + 1)).L = T.Λ (oppSide T.root x L) := by
            have h := recordState_succ_L_eq_Λ_of_isBranchpoint T x (hstop.2 k hkN)
              (by rw [hmeetN]; exact hxbr)
            rwa [hmeetN] at h
          calc
            (T.pacState (h : ℝ) (k + 1)).L = T.Λ (oppSide T.root x L) := by
              rw [h1, hBnext, hzx, hLk]
            _ = T.outgoingTarget x := hstepL.symm.trans hrecL
        have hdesc := record_mass_descendants_eq hT hstop
          (fun hleaf => isLeaf_not_isBranchpoint hT hleaf hxbr)
        have hside_out : T.mass (side x (T.outgoingTarget x)) =
            T.mass (descendants T.root x) - T.mass (side x L) := by
          have hdesc' : T.mass (descendants T.root x) =
              T.mass (side x L) + T.mass (side x (T.outgoingTarget x)) := by
            simpa [L] using hdesc
          linarith
        have hxout : IsStrictAncestor T.root x (T.outgoingTarget x) :=
          outgoingTarget_strictAncestor hT hstop hxbr
        have hv0 : 0 < u - T.mass (side x L) := by linarith
        have hvlt : u - T.mass (side x L) < T.mass (side x (T.outgoingTarget x)) := by
          linarith
        set w := T.firstCrossing x (T.outgoingTarget x) (u - T.mass (side x L))
        have hw_mem : w ∈ RealTree.segment x (T.outgoingTarget x) :=
          firstCrossing_mem_segment hT x (T.outgoingTarget x) hv0.le
        have hw_mass : T.mass (side w (T.outgoingTarget x)) ≤ u - T.mass (side x L) :=
          firstCrossing_mass_le hT x (T.outgoingTarget x) hv0.le
        have hw_ne : w ≠ x := by
          intro hwx
          rw [hwx] at hw_mass
          linarith
        have hxw : IsStrictAncestor T.root x w := by
          refine ⟨mem_segment_of_mem_segment_left_of_mid hxout.1 hw_mem, fun h => hw_ne h.symm⟩
        have hBnext2 : (T.pacState (h : ℝ) (k + 2)).B = w := by
          rw [pacState_succ_B hNact]
          have hB1 : (T.pacState (h : ℝ) (k + 1)).B = x := hBnext.trans hzx
          rw [hB1, hLN, hHN]
        exact pacPoint_ne_of_pacState_B_strict_desc hT h0 h1 hxw hBnext2 hπ
    · exfalso
      have hpq := crossingUpper_eq_crossingLower_of_not_isBranchpoint hT hacc.hbL hacc.hL
        hx_seg hxbr
      have hqp : T.mass (descendants T.root x) = T.mass (side x L) := by
        have h := hfcx.2
        rw [crossingUpper_of_ne (fun hEq : x = B => hB_ne_x hEq.symm)] at h
        -- h : u ≤ mass(descendants x); hpq relates crossingUpper = crossingLower = p
        have hpq' : T.mass (descendants T.root x) = T.mass (side x L) := by
          have h1 := hpq
          rw [crossingUpper_of_ne (fun hEq : x = (T.recordState x k).B =>
            hB_ne_x hEq.symm)] at h1
          simpa [crossingLower_def, L] using h1
        exact hpq'
      have hu_eq_p : u = T.mass (side x L) := le_antisymm (hqp ▸ hu_le_q) hp_le
      exact hup hu_eq_p

/-- A first crossing that is a strict ancestor of `x` prevents Pac-Man from ending at `x`. -/

private theorem pacPoint_ne_of_strict_ancestor_crossing {T : RoutedTree X} (hT : T.IsGood)
    {h : I} {k : ℕ} {z x L : X}
    (hact : (T.pacState (h : ℝ) k).stopped = false)
    (hB : (T.pacState (h : ℝ) (k + 1)).B = z)
    (hLk : (T.pacState (h : ℝ) k).L = L)
    (hzx : IsStrictAncestor T.root z x)
    (hx_side : x ∈ side z L) :
    T.pacPoint h ≠ x := by
  by_cases hstopN : (T.pacState (h : ℝ) (k + 1)).stopped = true
  · intro hπ
    have hπz : T.pacPoint h = z := by
      rw [T.pacPoint_of_stopped h (k + 1) hstopN, hB]
    exact hzx.2 (hπz.symm.trans hπ)
  · have hNact : (T.pacState (h : ℝ) (k + 1)).stopped = false :=
      Bool.eq_false_of_not_eq_true hstopN
    let L' := (T.pacState (h : ℝ) (k + 1)).L
    have h0 : 0 ≤ (h : ℝ) := h.2.1
    have h1 : (h : ℝ) ≤ 1 := h.2.2
    have hside : side z L' = oppSide T.root z L := by
      have h := side_eq_oppSide_of_pacState hT h0 h1 hact hNact
      rw [hB, hLk] at h
      exact h
    have hx_not_opp : x ∉ oppSide T.root z L := by
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff]
      rintro (hxz | ⟨_, hnot⟩)
      · exact hzx.2 hxz.symm
      · exact hnot hx_side
    have hfuture : ∀ n ≥ k + 1, (T.pacState (h : ℝ) n).B ∈ side z L' := by
      intro n hn
      have hsub := pacState_remaining_side_subset_of_le hT h0 h1 (i := k + 1) (k := n) hn
      rw [hB, show (T.pacState (h : ℝ) (k + 1)).L = L' from rfl] at hsub
      exact hsub (mem_insert_iff.mpr (Or.inl rfl))
    have hz_L' : IsStrictAncestor T.root z L' := by
      have h := (pacState_good hT h0 h1 (k + 1)).hactive hNact
      rw [hB] at h
      exact h
    have hclosed : IsClosed (side z L') := side_closed hT.tree hz_L'
    have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
      pacState_tendsto_B hT h0 h1
    intro hπ
    have hmem_side : T.pacPoint h ∈ side z L' := by
      refine hclosed.mem_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      exact hfuture n hn
    exact hx_not_opp (hside ▸ hπ ▸ hmem_side)

/-- Companion to `accessible_recordState`: the accessible upper endpoints along the record. -/

private theorem accessible_upper_eq {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) {k : ℕ} (hk : k + 1 < N) :
    recordPrefixSum T x (k + 1) +
        T.mass (side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L) =
      recordPrefixSum T x k +
        T.crossingUpper (T.recordState x k).B (T.recordState x k).L
          (T.recordState x (k + 1)).B := by
  let Bk := (T.recordState x k).B
  let Lk := (T.recordState x k).L
  let Bk1 := (T.recordState x (k + 1)).B
  let Lk1 := (T.recordState x (k + 1)).L
  have hact : (T.recordState x k).stopped = false := hstop.2 k (by omega)
  have hstepB : Bk1 = meet Bk x Lk := recordState_succ_B_of_not_stopped T x hact
  have hne : Bk1 ≠ Bk := by
    have hstep := (recordState_inv_of_not_stopped hT x (k + 1)
      (hstop.2 (k + 1) hk)).hstep k (Nat.lt_succ_self k)
    intro hEq
    exact hstep.2 (by simpa [Bk, Bk1] using hEq.symm)
  have hq : T.crossingUpper Bk Lk Bk1 = T.mass (descendants T.root Bk1) :=
    crossingUpper_of_ne hne
  have hp : T.mass (side Bk1 Lk) = (T.recordState x (k + 1)).meal.toReal := by
    rw [recordState_succ_meal_toReal_eq (T := T) (x := x) hact]
  have hsum := recordPrefixSum_succ T x k
  have hm := record_mass_desc_of_lt hT hstop hk
  rw [hq]
  have hsum' : recordPrefixSum T x (k + 1) =
      recordPrefixSum T x k + T.mass (side Bk1 Lk) := by
    rw [hsum, hp]
  rw [hsum']
  linarith


private theorem record_oppSide_side_and_inter {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N k : ℕ} (hstop : RecordStopsAt T x N) (hk : k + 1 < N) :
    oppSide T.root (T.recordState x (k + 1)).B (T.recordState x k).L =
        side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L ∧
      side (T.recordState x (k + 1)).B (T.recordState x k).L ∩
        side (T.recordState x (k + 1)).B (T.recordState x (k + 1)).L ⊆
        {(T.recordState x (k + 1)).B} := by
  let Bk := (T.recordState x k).B
  let Lk := (T.recordState x k).L
  let Bk1 := (T.recordState x (k + 1)).B
  let Lk1 := (T.recordState x (k + 1)).L
  have hact : (T.recordState x k).stopped = false := hstop.2 k (by omega)
  have hstepB : Bk1 = meet Bk x Lk := recordState_succ_B_of_not_stopped T x hact
  have hbranch : IsBranchpoint Bk1 :=
    (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hk)).hBbranch (by omega)
  have invk := recordState_inv_of_not_stopped hT x k hact
  have hLk1_eq : Lk1 = T.Λ (oppSide T.root Bk1 Lk) := by
    have hbk := recordState_succ_L_eq_Λ_of_isBranchpoint T x hact (by
      rw [← hstepB]; exact hbranch)
    rw [← hstepB] at hbk
    exact hbk
  have hBk1Lk_seg : Bk1 ∈ RealTree.segment Bk Lk := by
    rw [hstepB]; exact meet_mem_right hT.tree Bk x Lk
  have hBk1_anc_Lk : IsAncestor T.root Bk1 Lk :=
    mem_segment_of_mem_segment_right invk.hBL hBk1Lk_seg
  have hBk1_ne_Lk : Bk1 ≠ Lk := fun hEq =>
    isLeaf_not_isBranchpoint hT (hEq ▸ invk.hLleaf) hbranch
  have hLk_strict : IsStrictAncestor T.root Bk1 Lk := ⟨hBk1_anc_Lk, hBk1_ne_Lk⟩
  have hLk1_opp_mem := (hT.side_image Bk1 Lk hbranch hLk_strict).2.2.1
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
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
    rcases hmem with h | ⟨_, hnot⟩
    · exact (hLk1_opp_mem.2 h).elim
    · exact hnot
  have hBk1_ne_root : Bk1 ≠ T.root := fun h =>
    PacManExhaustion.root_not_isBranchpoint hT (h ▸ hbranch)
  refine ⟨oppSide_eq_side hT.tree hT.binary hBk1_ne_root hbranch hLk_strict hLk1_strict hsep, ?_⟩
  rw [side_inter_side hT.tree hT.binary hBk1_ne_root hbranch hLk_strict hLk1_strict hsep]

/-- If `h` first falls below a record prefix sum at a step before the record of `x` ends,
Pac-Man cannot end at `x`. -/

private theorem pacPoint_ne_of_lower_gap {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) {h : I}
    (_hpos : 0 < (h : ℝ)) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    (hle : (h : ℝ) ≤ recordPrefixSum T x k)
    (hgt : recordPrefixSum T x (k - 1) < (h : ℝ)) :
    T.pacPoint h ≠ x := by
  set j := k - 1 with hjdef
  have hkj : j + 1 = k := by omega
  have hjN : j < N := by omega
  set Bj := (T.recordState x j).B
  set Lj := (T.recordState x j).L
  set Bk := (T.recordState x k).B
  set Sk1 := recordPrefixSum T x j
  set u : ℝ := (h : ℝ) - Sk1
  have hu0 : 0 < u := by dsimp [u, Sk1]; linarith
  have hact : (T.recordState x j).stopped = false := hstop.2 j hjN
  have hBk_eq_meet : Bk = meet Bj x Lj := by
    dsimp only [Bk, Bj, Lj]
    rw [← hkj]
    exact recordState_succ_B_of_not_stopped T x hact
  have hmeal : (T.recordState x k).meal.toReal = T.mass (side Bk Lj) := by
    have h := recordState_succ_meal_toReal_eq (T := T) (x := x) hact
    rw [hkj] at h
    exact h
  have hSk : recordPrefixSum T x k = Sk1 + (T.recordState x k).meal.toReal := by
    dsimp only [Sk1]
    rw [← hkj]
    exact recordPrefixSum_succ T x j
  have hu_le_meal : u ≤ (T.recordState x k).meal.toReal := by
    dsimp [u, Sk1]; rw [hSk] at hle; linarith
  have hBk_mem : Bk ∈ RealTree.segment Bj Lj := by
    rw [hBk_eq_meet]; exact meet_mem_right hT.tree Bj x Lj
  have hBk_anc_Lj : IsAncestor T.root Bk Lj :=
    mem_segment_of_mem_segment_right (recordState_inv_of_not_stopped hT x j hact).hBL hBk_mem
  have hule_d : u ≤ T.mass (side Bj Lj) := by
    have hsub : T.mass (side Bk Lj) ≤ T.mass (side Bj Lj) :=
      mass_mono T (side_subset_side_of_mem_segment hT.tree hBk_mem)
    rw [← hmeal] at hsub
    linarith
  have hacc := accessible_recordState hT hstop j hjN
  have hh : (h : ℝ) = recordPrefixSum T x j + u := by dsimp [u]; ring
  have hstate := hacc.hstate u hu0 (by simpa [hacc.hd] using hule_d)
  rw [← hh] at hstate
  have hactj : (T.pacState (h : ℝ) j).stopped = false := hstate.2.2.2
  have hB_j : (T.pacState (h : ℝ) j).B = Bj := hstate.1
  have hL_j : (T.pacState (h : ℝ) j).L = Lj := hstate.2.1
  have hH_j : (T.pacState (h : ℝ) j).H = u := hstate.2.2.1
  set z := T.firstCrossing Bj Lj u with hzdef
  have hz_mem : z ∈ RealTree.segment Bj Lj := firstCrossing_mem_segment hT Bj Lj hu0.le
  have hz_mass : T.mass (side z Lj) ≤ u := firstCrossing_mass_le hT Bj Lj hu0.le
  have hBnext : (T.pacState (h : ℝ) k).B = z := by
    have h := pacState_succ_B hactj
    rw [hB_j, hL_j, hH_j, hkj] at h
    simpa [hzdef] using h
  have hBk_ne_x : Bk ≠ x :=
    (recordState_inv_of_not_stopped hT x k (hstop.2 k hkN)).hBne (by omega)
  -- `z` cannot lie strictly between `B_j` and `B_k`.
  have hz_not_BjBk : ∀ (_hzB : z ∈ RealTree.segment Bj Bk), z ≠ Bk → False := by
    intro hzB hz_ne_Bk
    have hBj_anc_Bk : IsAncestor T.root Bj Bk := by
      have hstep := (recordState_inv_of_not_stopped hT x k (hstop.2 k hkN)).hstep j (by omega)
      simpa [Bk, Bj] using hstep.1
    have hz_anc_Bk : IsAncestor T.root z Bk :=
      mem_segment_of_mem_segment_right hBj_anc_Bk hzB
    have hstrict : IsStrictAncestor T.root z Bk := ⟨hz_anc_Bk, hz_ne_Bk⟩
    have hlt_mass : T.mass (descendants T.root Bk) < T.mass (side z Lj) :=
      mass_descendants_lt_mass_side hT hstrict hBk_anc_Lj
    have hle_mass : T.mass (side Bk Lj) ≤ T.mass (descendants T.root Bk) :=
      mass_mono T (side_subset_descendants hT.tree hBk_anc_Lj)
    rw [← hmeal] at hle_mass
    linarith
  have hz_in_BkLj : z ∈ RealTree.segment Bk Lj := by
    have hsplit := segment_split hT.tree hBk_mem
    have hz' : z ∈ RealTree.segment Bj Bk ∪ RealTree.segment Bk Lj := by
      rw [← hsplit]; exact hz_mem
    rcases hz' with hzB | hzL
    · by_cases hze : z = Bk
      · rw [hze]; exact RealTree.left_mem_segment Bk Lj
      · exact (hz_not_BjBk hzB hze).elim
    · exact hzL
  by_cases hzeq : z = Bk
  · -- Pac-Man stops at `B_k`.
    have hle' : T.mass (side Bk Lj) ≤ u := by rw [← hzeq]; exact hz_mass
    rw [← hmeal] at hle'
    have hueq : u = (T.recordState x k).meal.toReal := le_antisymm hu_le_meal hle'
    have hHk : (T.pacState (h : ℝ) k).H = 0 := by
      have h := pacState_succ_H hactj
      rw [hB_j, hL_j, hH_j, hkj] at h
      rw [h, ← hzdef, hzeq]
      rw [show ((T.ν : Measure X) (side Bk Lj)).toReal = T.mass (side Bk Lj) from
        (mass_eq_toReal (T := T) (side Bk Lj)).symm]
      linarith
    have hstopk : (T.pacState (h : ℝ) k).stopped = true := by
      have h := (pacState_succ_stopped_iff hactj).mpr (by
        rw [hB_j, hL_j, hH_j, ← hzdef, hzeq]
        rw [show ((T.ν : Measure X) (side Bk Lj)).toReal = T.mass (side Bk Lj) from
          (mass_eq_toReal (T := T) (side Bk Lj)).symm]
        linarith)
      rwa [hkj] at h
    intro hπ
    have hπB : T.pacPoint h = Bk := by
      rw [T.pacPoint_of_stopped h k hstopk, hBnext, hzeq]
    exact hBk_ne_x (hπB.symm.trans hπ)
  · -- Otherwise `z` is a strict descendant of `B_k`, and Pac-Man stays in `side B_k L_j`.
    have hz_anc_Bk : IsAncestor T.root Bk z :=
      mem_segment_of_mem_segment_left_of_mid hBk_anc_Lj hz_in_BkLj
    have hz_strict_Bk : IsStrictAncestor T.root Bk z := ⟨hz_anc_Bk, fun h => hzeq h.symm⟩
    have hz_side_Bk : z ∈ side Bk Lj := segment_subset_side hT.tree hz_in_BkLj
    have hx_side : x ∈ side Bk (T.recordState x k).L :=
      (recordState_inv_of_not_stopped hT x k (hstop.2 k hkN)).hxside
    have hBk_eq : Bk = (T.recordState x (j + 1)).B := by rw [hkj]
    have hLk_eq : (T.recordState x k).L = (T.recordState x (j + 1)).L := by rw [hkj]
    have hopp := (record_oppSide_side_and_inter hT hstop (k := j) (by omega)).1
    have hx_opp : x ∈ oppSide T.root Bk Lj := by
      have h1 := hopp
      rw [← hBk_eq, ← hLk_eq] at h1
      rw [h1]
      exact hx_side
    have hinter := (record_oppSide_side_and_inter hT hstop (k := j) (by omega)).2
    have hinter' : side Bk Lj ∩ side Bk (T.recordState x k).L ⊆ {Bk} := by
      have h1 := hinter
      rw [← hBk_eq, ← hLk_eq] at h1
      exact h1
    have hπ_side : T.pacPoint h ∈ side Bk Lj := by
      by_cases hstopk : (T.pacState (h : ℝ) k).stopped = true
      · rw [T.pacPoint_of_stopped h k hstopk, hBnext]
        exact hz_side_Bk
      · have hkact : (T.pacState (h : ℝ) k).stopped = false :=
          Bool.eq_false_of_not_eq_true hstopk
        let Lk := (T.pacState (h : ℝ) k).L
        have hside_k : side z Lk = oppSide T.root z Lj := by
          have hkact' : (T.pacState (h : ℝ) (j + 1)).stopped = false := by rwa [hkj]
          have h := side_eq_oppSide_of_pacState hT h.2.1 h.2.2 hactj hkact'
          rw [hkj] at h
          rw [hBnext, hL_j] at h
          exact h
        have hsub_side : side z Lk ⊆ side Bk Lj := by
          rw [hside_k]
          intro y hy
          simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hy ⊢
          rcases hy with rfl | ⟨hy_desc, _⟩
          · exact hz_side_Bk
          · exact mem_side_of_mem_side_of_isAncestor hT.tree hz_anc_Bk hy_desc hz_side_Bk hzeq
        have hz_Lk : IsStrictAncestor T.root z Lk := by
          have h := (pacState_good hT h.2.1 h.2.2 k).hactive hkact
          rwa [hBnext] at h
        have hclosed : IsClosed (side z Lk) := side_closed hT.tree hz_Lk
        have htend : Tendsto (fun n => (T.pacState (h : ℝ) n).B) atTop (𝓝 (T.pacPoint h)) :=
          pacState_tendsto_B hT h.2.1 h.2.2
        have hfuture : ∀ n ≥ k, (T.pacState (h : ℝ) n).B ∈ side z Lk := by
          intro n hn
          have hsub := pacState_remaining_side_subset_of_le hT h.2.1 h.2.2 (i := k) (k := n) hn
          rw [hBnext, show (T.pacState (h : ℝ) k).L = Lk from rfl] at hsub
          exact hsub (mem_insert_iff.mpr (Or.inl rfl))
        refine hsub_side (hclosed.mem_of_tendsto htend ?_)
        filter_upwards [eventually_ge_atTop k] with n hn
        exact hfuture n hn
    intro hπ
    have hx_in_both : x ∈ side Bk Lj ∩ side Bk (T.recordState x k).L :=
      ⟨hπ ▸ hπ_side, hx_side⟩
    have hx_eq_Bk : x = Bk := mem_singleton_iff.mp (hinter' hx_in_both)
    exact hBk_ne_x hx_eq_Bk.symm

/-- If `h` exceeds the last accessible upper endpoint of a record before the record ends,
Pac-Man cannot end at `x`. -/

private theorem pacPoint_ne_of_upper_gap {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) {h : I}
    (hgt : recordPrefixSum T x (N - 1) +
        T.mass (side (T.recordState x (N - 1)).B (T.recordState x (N - 1)).L) < (h : ℝ)) :
    T.pacPoint h ≠ x := by
  have hNpos : 1 ≤ N := record_stopsAt_pos hstop
  let P : ℕ → Prop := fun k =>
    (h : ℝ) ≤ recordPrefixSum T x k +
      T.mass (side (T.recordState x k).B (T.recordState x k).L)
  have hP0 : P 0 := by
    dsimp only [P]
    have hd : T.mass (side (T.recordState x 0).B (T.recordState x 0).L) = 1 := by
      rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
      exact mass_side_root_initialTarget hT
    rw [hd]
    simp [recordPrefixSum, h.2.2]
  have hPex : ∃ j, j ≤ N - 1 ∧ ¬ P j := by
    refine ⟨N - 1, le_rfl, ?_⟩
    exact not_le.mpr (by simpa [P] using hgt)
  let j := Nat.find hPex
  have hj_spec : j ≤ N - 1 ∧ ¬ P j := Nat.find_spec hPex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    exact hj_spec.2 (hj0 ▸ hP0)
  have hjN : j < N := by omega
  have hPj_min : ∀ m < j, P m := by
    intro m hm
    by_contra hnot
    have hmem : m ≤ N - 1 ∧ ¬ P m := ⟨le_trans (le_of_lt hm) hj_spec.1, hnot⟩
    exact Nat.find_min hPex hm hmem
  set K := j - 1 with hKdef
  have hKj : K + 1 = j := by omega
  have hKN : K + 1 < N := by omega
  have hPK : P K := hPj_min K (by omega)
  have hnotPj : ¬ P j := hj_spec.2
  set BK := (T.recordState x K).B
  set LK := (T.recordState x K).L
  set Sj := recordPrefixSum T x j
  set dK := T.mass (side BK LK)
  have hu0 : 0 < (h : ℝ) - recordPrefixSum T x K := by
    have hle : recordPrefixSum T x K ≤ Sj := by
      have hSj : Sj = recordPrefixSum T x (K + 1) := by
        dsimp only [Sj]
        rw [← hKj]
      rw [hSj, recordPrefixSum_succ]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    have hgtj : Sj < (h : ℝ) := by
      have h' := not_le.mp hnotPj
      have hm : 0 ≤ T.mass (side (T.recordState x j).B (T.recordState x j).L) := mass_nonneg T _
      dsimp only [Sj]
      linarith [h', hm]
    linarith
  have hub : (h : ℝ) - recordPrefixSum T x K ≤ dK := by
    have hPK' : (h : ℝ) ≤ recordPrefixSum T x K +
        T.mass (side (T.recordState x K).B (T.recordState x K).L) := hPK
    change (h : ℝ) - recordPrefixSum T x K ≤
      T.mass (side (T.recordState x K).B (T.recordState x K).L)
    linarith [hPK']
  have hacc := accessible_recordState hT hstop K (by omega)
  have hub' : (h : ℝ) - recordPrefixSum T x K ≤
      T.mass (side (T.recordState x K).B (T.recordState x K).L) := hub
  have hh : (h : ℝ) = recordPrefixSum T x K + ((h : ℝ) - recordPrefixSum T x K) := by ring
  have hstate := hacc.hstate ((h : ℝ) - recordPrefixSum T x K) hu0
    (by simpa [hacc.hd] using hub')
  rw [← hh] at hstate
  have hact : (T.pacState (h : ℝ) K).stopped = false := hstate.2.2.2
  have hBK : (T.pacState (h : ℝ) K).B = BK := hstate.1
  have hLK : (T.pacState (h : ℝ) K).L = LK := hstate.2.1
  have hHK : (T.pacState (h : ℝ) K).H = (h : ℝ) - recordPrefixSum T x K := hstate.2.2.1
  set u : ℝ := (h : ℝ) - recordPrefixSum T x K
  set Bj := (T.recordState x j).B
  set Lj := (T.recordState x j).L
  have hBj_mem : Bj ∈ RealTree.segment BK LK := by
    have hstep := recordState_succ_B_of_not_stopped T x (hstop.2 K (by omega))
    rw [hKj] at hstep
    dsimp only [Bj, BK, LK]
    rw [hstep]
    exact meet_mem_right hT.tree _ x _
  have hBK_anc_Bj : IsAncestor T.root BK Bj := by
    have hstep := (recordState_inv_of_not_stopped hT x j (hstop.2 j hjN)).hstep K (by omega)
    simpa [Bj, BK] using hstep.1
  have hBj_ne_BK : Bj ≠ BK := by
    have hstep := (recordState_inv_of_not_stopped hT x j (hstop.2 j hjN)).hstep K (by omega)
    intro hEq
    exact hstep.2 (by simpa [Bj, BK] using hEq.symm)
  have hq : T.crossingUpper (T.recordState x K).B (T.recordState x K).L Bj =
      T.mass (descendants T.root Bj) := by
    apply crossingUpper_of_ne
    simpa [BK] using hBj_ne_BK
  have hupper := accessible_upper_eq hT hstop hKN
  have hgtj_raw : recordPrefixSum T x j +
      T.mass (side (T.recordState x j).B (T.recordState x j).L) < (h : ℝ) := by
    exact not_le.mp hnotPj
  have hu_gt_q : T.mass (descendants T.root Bj) < u := by
    have h := hupper
    rw [hKj] at h
    have hq' : T.crossingUpper (T.recordState x K).B (T.recordState x K).L
        (T.recordState x j).B = T.mass (descendants T.root Bj) := by
      simpa [Bj] using hq
    rw [hq'] at h
    dsimp only [Sj, Bj, Lj, u] at h ⊢
    linarith
  have hBj_anc_x : IsAncestor T.root Bj x :=
    (recordState_inv_of_not_stopped hT x j (hstop.2 j hjN)).hBx
  have hBj_ne_x : Bj ≠ x := by
    have := (recordState_inv_of_not_stopped hT x j (hstop.2 j hjN)).hBne (by omega)
    simpa [Bj] using this
  set z := T.firstCrossing BK LK u with hzdef
  have hz_mem : z ∈ RealTree.segment BK LK := firstCrossing_mem_segment hT BK LK hu0.le
  have hu_le_sideright : u ≤ T.mass (side BK LK) := by
    have := hub
    simpa [dK] using this
  have hfc_z := (firstCrossing_eq_iff hT hacc.hbL.1 hz_mem hu0.le hu_le_sideright).mp rfl
  have hBK_anc_LK : IsAncestor T.root BK LK := hacc.hbL.1
  have hBj_anc_LK : IsAncestor T.root Bj LK :=
    mem_segment_of_mem_segment_right hBK_anc_LK hBj_mem
  have hz_ne_Bj : z ≠ Bj := by
    intro hEq
    have hfcBj := (firstCrossing_eq_iff hT hacc.hbL.1 hBj_mem hu0.le hu_le_sideright).mp
      (by rw [← hzdef, hEq])
    have hle : u ≤ T.crossingUpper BK LK Bj := hfcBj.2
    rw [hq] at hle
    linarith
  -- `z` is an ancestor of `Bj`, hence a strict ancestor of `x`.
  have hz_anc_Bj : IsAncestor T.root z Bj := by
    by_cases hzm : z = Bj
    · rw [hzm]; exact isAncestor_refl T.root Bj
    · have hsplit := segment_split hT.tree hBj_mem
      have hz' : z ∈ RealTree.segment BK Bj ∪ RealTree.segment Bj LK := by
        rw [← hsplit]; exact hz_mem
      rcases hz' with hzBK | hzL
      · exact mem_segment_of_mem_segment_right hBK_anc_Bj hzBK
      · exfalso
        have hBj_anc_z : IsAncestor T.root Bj z :=
          mem_segment_of_mem_segment_left_of_mid hBj_anc_LK hzL
        have hBj_strict_z : IsStrictAncestor T.root Bj z := ⟨hBj_anc_z, fun h => hzm h.symm⟩
        have hz_ne_BK : z ≠ BK := by
          intro hEq
          have hmem_BK : BK ∈ RealTree.segment Bj LK := by rwa [hEq] at hzL
          have hmem1 : BK ∈ RealTree.segment Bj T.root := by
            rw [RealTree.segment_comm]
            exact hBK_anc_Bj
          have hinter := segment_inter_eq_singleton_of_mem_segment hT.tree hBj_anc_LK
          have hmem : BK ∈ RealTree.segment Bj T.root ∩ RealTree.segment Bj LK :=
            ⟨hmem1, hmem_BK⟩
          rw [hinter] at hmem
          exact hBj_ne_BK (mem_singleton_iff.mp hmem).symm
        have hlt : T.mass (descendants T.root z) ≤ T.mass (descendants T.root Bj) :=
          mass_mono T (fun y hy => isAncestor_trans hT.tree hBj_strict_z.1 hy)
        have hle : u ≤ T.crossingUpper BK LK z := hfc_z.2
        have hcu : T.crossingUpper BK LK z = T.mass (descendants T.root z) :=
          crossingUpper_of_ne hz_ne_BK
        rw [hcu] at hle
        linarith
  have hz_strict_x : IsStrictAncestor T.root z x := by
    refine ⟨isAncestor_trans hT.tree hz_anc_Bj hBj_anc_x, ?_⟩
    intro hzx
    have hz_anc_Bj' : IsAncestor T.root x Bj := by rwa [hzx] at hz_anc_Bj
    exact hBj_ne_x (isAncestor_antisymm hT.tree hz_anc_Bj' hBj_anc_x).symm
  have hz_in_BK_Bj : z ∈ RealTree.segment BK Bj := by
    by_cases hzm : z = Bj
    · rw [hzm]; exact RealTree.right_mem_segment BK Bj
    · have hsplit := segment_split hT.tree hBj_mem
      have hz' : z ∈ RealTree.segment BK Bj ∪ RealTree.segment Bj LK := by
        rw [← hsplit]; exact hz_mem
      rcases hz' with hzBK | hzL
      · exact hzBK
      · exfalso
        have hmem1 : z ∈ RealTree.segment Bj T.root := by
          rw [RealTree.segment_comm]; exact hz_anc_Bj
        have hinter := segment_inter_eq_singleton_of_mem_segment hT.tree hBj_anc_LK
        have hmem : z ∈ RealTree.segment Bj T.root ∩ RealTree.segment Bj LK := ⟨hmem1, hzL⟩
        rw [hinter] at hmem
        exact hzm (mem_singleton_iff.mp hmem)
  have hz_side : x ∈ side z LK := by
    have hBj_in_side : Bj ∈ side z LK := by
      apply segment_subset_side hT.tree
      exact mem_segment_of_isAncestor_trans hz_in_BK_Bj hBj_mem
    exact mem_side_of_mem_side_of_isAncestor hT.tree hz_anc_Bj hBj_anc_x hBj_in_side
      (fun hEq : Bj = z => hz_ne_Bj hEq.symm)
  have hBnext : (T.pacState (h : ℝ) (K + 1)).B = z := by
    have h := pacState_succ_B hact
    rw [hBK, hLK, hHK] at h
    simpa [hzdef, K] using h
  exact pacPoint_ne_of_strict_ancestor_crossing hT hact hBnext hLK hz_strict_x hz_side

/-- For a non-leaf point `x`, an appetite whose Pac-Man final point is `x` is exactly `h₁ x`
or (at a branchpoint) `h₂ x`. -/

private theorem pacPoint_eq_h₁_or_h₂_of_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : ¬ RealTree.IsLeaf x) {N : ℕ} (hstop : RecordStopsAt T x N)
    {h : I} (hπ : T.pacPoint h = x) :
    (h : ℝ) = T.h₁ x ∨ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x) := by
  have hxroot : x ≠ T.root := fun hEq => hx (hEq ▸ isLeaf_root hT)
  have hNpos : 1 ≤ N := record_stopsAt_pos hstop
  set k := N - 1 with hkdef
  have hkN : k < N := by omega
  set S := recordPrefixSum T x k
  set d := T.mass (side (T.recordState x k).B (T.recordState x k).L)
  have hpos : 0 < (h : ℝ) := by
    rcases lt_or_eq_of_le h.2.1 with hlt | heq
    · exact hlt
    · exfalso
      have hh0 : h = 0 := Subtype.ext heq.symm
      have hzero : T.pacPoint (0 : I) = T.initialTarget := pacPoint_zero hT
      rw [hh0, hzero] at hπ
      exact hx (hπ ▸ hT.initialTarget_leaf.1)
  by_cases hleS : (h : ℝ) ≤ S
  · exfalso
    -- Find the first positive prefix sum reaching `h`.
    have hkpos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      have hle0 : (h : ℝ) ≤ recordPrefixSum T x 0 := by simpa [S, hk0'] using hleS
      simp [recordPrefixSum] at hle0
      linarith
    have hex : ∃ m, 1 ≤ m ∧ (h : ℝ) ≤ recordPrefixSum T x m := ⟨k, hkpos, hleS⟩
    let m := Nat.find hex
    have hm : 1 ≤ m ∧ (h : ℝ) ≤ recordPrefixSum T x m := Nat.find_spec hex
    have hmN : m < N := by
      have hle : m ≤ k := Nat.find_min' hex ⟨hkpos, hleS⟩
      omega
    have hgt : recordPrefixSum T x (m - 1) < (h : ℝ) := by
      by_cases hm0 : m - 1 = 0
      · rw [hm0]; simpa [recordPrefixSum] using hpos
      · have hlt : m - 1 < m := by omega
        have hnot : ¬ (1 ≤ m - 1 ∧ (h : ℝ) ≤ recordPrefixSum T x (m - 1)) :=
          Nat.find_min hex hlt
        have hge1 : 1 ≤ m - 1 := by omega
        have : ¬ ((h : ℝ) ≤ recordPrefixSum T x (m - 1)) := by
          intro hle'; exact hnot ⟨hge1, hle'⟩
        exact lt_of_not_ge this
    exact pacPoint_ne_of_lower_gap hT hstop hpos hm.1 hmN hm.2 hgt hπ
  · have hSlt : S < (h : ℝ) := lt_of_not_ge hleS
    by_cases hub : (h : ℝ) ≤ S + d
    · have hu0 : 0 < (h : ℝ) - S := by linarith
      have hud : (h : ℝ) - S ≤ d := by linarith
      have hmid := last_step_geometry hT hstop hxroot h hu0 hud hπ
      rcases hmid with hp | ⟨hbr, hq⟩
      · left
        have h1 := record_prefixSum_succ_eq hT hstop
        have h1' : T.h₁ x = S + T.mass (side x (T.recordState x k).L) := by
          rw [← recordPrefixSum_eq_h₁ hstop]
          simpa [S, k] using h1
        rw [h1']
        linarith
      · refine Or.inr ⟨hbr, ?_⟩
        have h1 := record_prefixSum_succ_eq hT hstop
        have h1' : T.h₁ x = S + T.mass (side x (T.recordState x k).L) := by
          rw [← recordPrefixSum_eq_h₁ hstop]
          simpa [S, k] using h1
        have hdesc := record_mass_descendants_eq hT hstop hx
        have hk1 : k + 1 = N := by omega
        have hdesc' : T.mass (descendants T.root x) =
            T.mass (side x (T.recordState x k).L) + T.mass (side x (T.outgoingTarget x)) := by
          simpa [k] using hdesc
        have hq' : (h : ℝ) - S = T.mass (descendants T.root x) := by
          simpa [S, k] using hq
        rw [T.h₂_def x, h1']
        linarith [hq', hdesc']
    · exfalso
      have hgt : S + d < (h : ℝ) := lt_of_not_ge hub
      exact pacPoint_ne_of_upper_gap hT hstop (by simpa [S, d, k] using hgt) hπ

/-- At the initial target, `h₁` vanishes. -/

private theorem h₁_initialTarget {T : RoutedTree X} (hT : T.IsGood) :
    T.h₁ T.initialTarget = 0 := by
  classical
  have hfirst : T.firstCrossing T.root T.initialTarget 0 = T.initialTarget :=
    PacManExhaustion.firstCrossing_root_zero hT
  have hst : (T.recordState T.initialTarget 1).stopped = true := by
    have h := recordState_succ_of_mem_segment hT.tree
      (x := T.initialTarget) (n := 0) (by simp) (RealTree.right_mem_segment T.root T.initialTarget)
    exact h.2.1
  have hmeal : (T.recordState T.initialTarget 1).meal = 0 := by
    have h := recordState_succ_of_mem_segment hT.tree
      (x := T.initialTarget) (n := 0) (by simp) (RealTree.right_mem_segment T.root T.initialTarget)
    rw [h.2.2]
    change (T.ν : Measure X) (side T.initialTarget T.initialTarget) = 0
    rw [side_self]
    exact hT.no_atoms T.initialTarget
  rw [T.h₁_eq_sum_range_of_stopped T.initialTarget hst]
  simp only [Finset.range_one, Finset.sum_singleton, zero_add]
  rw [hmeal]
  simp

/-- For every point `x ≠ root` with a finite record, an appetite whose Pac-Man final point is
`x` is exactly `h₁ x` or (at a branchpoint) `h₂ x`. -/

private theorem pacPoint_eq_h₁_or_h₂_of_recordStopsAt {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxroot : x ≠ T.root)
    {h : I} (hπ : T.pacPoint h = x) :
    (h : ℝ) = T.h₁ x ∨ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x) := by
  by_cases hxleaf : RealTree.IsLeaf x
  · -- Leaf case: `h₁ x` can be `0` only at the initial target.
    have hpos_or : (h : ℝ) = 0 ∨ 0 < (h : ℝ) := by
      rcases eq_or_lt_of_le h.2.1 with h0 | hlt
      · exact Or.inl h0.symm
      · exact Or.inr hlt
    rcases hpos_or with hh0 | hpos
    · have hzero : T.pacPoint (⟨0, by norm_num⟩ : I) = T.initialTarget := pacPoint_zero hT
      have hEq : (⟨0, by norm_num⟩ : I) = h := Subtype.ext hh0.symm
      have hx0 : x = T.initialTarget := by
        rw [← hπ]
        rw [← hEq]
        exact hzero
      left
      rw [hh0, hx0, h₁_initialTarget hT]
    · have hNpos : 1 ≤ N := record_stopsAt_pos hstop
      set k := N - 1 with hkdef
      have hkN : k < N := by omega
      set S := recordPrefixSum T x k
      set d := T.mass (side (T.recordState x k).B (T.recordState x k).L)
      by_cases hleS : (h : ℝ) ≤ S
      · exfalso
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          have hle0 : (h : ℝ) ≤ recordPrefixSum T x 0 := by simpa [S, hk0'] using hleS
          simp [recordPrefixSum] at hle0
          linarith
        have hex : ∃ m, 1 ≤ m ∧ (h : ℝ) ≤ recordPrefixSum T x m := ⟨k, hkpos, hleS⟩
        let m := Nat.find hex
        have hm : 1 ≤ m ∧ (h : ℝ) ≤ recordPrefixSum T x m := Nat.find_spec hex
        have hmN : m < N := by
          have hle : m ≤ k := Nat.find_min' hex ⟨hkpos, hleS⟩
          omega
        have hgt : recordPrefixSum T x (m - 1) < (h : ℝ) := by
          by_cases hm0 : m - 1 = 0
          · rw [hm0]; simpa [recordPrefixSum] using hpos
          · have hlt : m - 1 < m := by omega
            have hnot : ¬ (1 ≤ m - 1 ∧ (h : ℝ) ≤ recordPrefixSum T x (m - 1)) :=
              Nat.find_min hex hlt
            have hge1 : 1 ≤ m - 1 := by omega
            have : ¬ ((h : ℝ) ≤ recordPrefixSum T x (m - 1)) := by
              intro hle'; exact hnot ⟨hge1, hle'⟩
            exact lt_of_not_ge this
        exact pacPoint_ne_of_lower_gap hT hstop hpos hm.1 hmN hm.2 hgt hπ
      · have hSlt : S < (h : ℝ) := lt_of_not_ge hleS
        by_cases hub : (h : ℝ) ≤ S + d
        · have hu0 : 0 < (h : ℝ) - S := by linarith
          have hud : (h : ℝ) - S ≤ d := by linarith
          have hmid := last_step_geometry hT hstop hxroot h hu0 hud hπ
          rcases hmid with hp | ⟨hbr, hq⟩
          · left
            have h1' : T.h₁ x = S + T.mass (side x (T.recordState x k).L) := by
              rw [← recordPrefixSum_eq_h₁ hstop]
              simpa [S, k] using record_prefixSum_succ_eq hT hstop
            rw [h1']
            linarith
          · exact absurd hxleaf (isLeaf_not_isBranchpoint hT · hbr)
        · exfalso
          have hgt : S + d < (h : ℝ) := lt_of_not_ge hub
          exact pacPoint_ne_of_upper_gap hT hstop (by simpa [S, d, k] using hgt) hπ
  · exact pacPoint_eq_h₁_or_h₂_of_not_isLeaf hT hxleaf hstop hπ

/-- Before the record of `x` stops, the record of every strict descendant `y` agrees with it. -/

private theorem recordState_eq_of_isStrictAncestor {T : RoutedTree X} (hT : T.IsGood)
    {x y : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hxy : IsStrictAncestor T.root x y) :
    ∀ k < N, T.recordState y k = T.recordState x k := by
  classical
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hkN
      have hkprev : k < N := by omega
      have hk1 : k + 1 < N := hkN
      have hstep := ih hkprev
      set Bk := (T.recordState x k).B
      set Lk := (T.recordState x k).L
      have hactx : (T.recordState x k).stopped = false := hstop.2 k hkprev
      have hBk_anc_x : IsAncestor T.root Bk x :=
        (recordState_inv_of_not_stopped hT x k hactx).hBx
      have hxk_y : IsAncestor Bk x y :=
        mem_segment_of_isAncestor_trans hBk_anc_x hxy.1
      have hstepBx : (T.recordState x (k + 1)).B = meet Bk x Lk := by
        dsimp only [Bk, Lk]
        exact recordState_succ_B_of_not_stopped T x hactx
      have hBnext_ne_x : (T.recordState x (k + 1)).B ≠ x :=
        (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hk1)).hBne (by omega)
      have hmeet_strict : IsStrictAncestor Bk (meet Bk x Lk) x := by
        refine ⟨meet_mem_left hT.tree Bk x Lk, ?_⟩
        intro hEq
        exact hBnext_ne_x (by rw [hstepBx]; exact hEq)
      have hmeet_eq : meet Bk y Lk = meet Bk x Lk :=
        meet_eq_of_meet_strict_of_isAncestor hT.tree hxk_y hmeet_strict
      have hBnext_ne_y : (T.recordState x (k + 1)).B ≠ y := by
        intro hEq
        have hanc : IsAncestor T.root y x := by
          rw [← hEq]
          exact (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hk1)).hBx
        exact hxy.2 (isAncestor_antisymm hT.tree hxy.1 hanc)
      have hbr : IsBranchpoint (meet Bk x Lk) := by
        have h := (recordState_inv_of_not_stopped hT x (k + 1) (hstop.2 (k + 1) hk1)).hBbranch (by omega)
        have h' : IsBranchpoint (T.recordState x (k + 1)).B := by simpa [Bk, Lk] using h
        rwa [hstepBx] at h'
      have hrecordStep : T.recordStep y (T.recordState x k) = T.recordStep x (T.recordState x k) := by
        have hBne_x : meet Bk x Lk ≠ x := by
          intro hEq; exact hBnext_ne_x (by rw [hstepBx]; exact hEq)
        have hBne_y : meet Bk x Lk ≠ y := by
          intro hEq; exact hBnext_ne_y (by rw [hstepBx]; exact hEq)
        dsimp only [Bk, Lk] at hmeet_eq hBne_x hBne_y
        simp [RoutedTree.recordStep, hactx, hmeet_eq, hBne_x, hBne_y]
      rw [RoutedTree.recordState_succ, RoutedTree.recordState_succ, hstep]
      exact hrecordStep


private theorem mem_segment_of_isAncestor_chain {X : Type*} [MetricSpace X] (_ht : RealTree.IsRealTree X)
    {r x y z : X} (hxy : IsAncestor r x y) (hyz : IsAncestor r y z) :
    y ∈ RealTree.segment x z := by
  have h1 : dist r x + dist x y = dist r y := hxy
  have h2 : dist r y + dist y z = dist r z := hyz
  have h3 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  have h4 : dist r z ≤ dist r x + dist x z := dist_triangle r x z
  rw [RealTree.mem_segment_iff]
  linarith

/-- Real form of the `h₂` weighted record sum at a branchpoint. -/

private theorem pacValue_h₂_eq_sum_of_isBranchpoint {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) (hbr : IsBranchpoint x)
    (hI : T.h₂ x ∈ Icc (0 : ℝ) 1) :
    T.pacValue ⟨T.h₂ x, hI⟩ =
      (∑ n ∈ Finset.range N,
        (T.τ (T.recordState x (n + 1)).B).toReal *
          (T.recordState x (n + 1)).meal.toReal) +
      (T.τ x).toReal * T.mass (side x (T.outgoingTarget x)) := by
  rw [RoutedTree.pacValue_def, pacValueENN_h₂_eq_sum hT hstop hbr hI]
  have hxnonleaf : ¬ RealTree.IsLeaf x := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hbr
  have hsum_fin : (∑ n ∈ Finset.range N,
      T.τ (T.recordState x (n + 1)).B * (T.recordState x (n + 1)).meal) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr ?_
    intro n hn
    have hnN : n < N := Finset.mem_range.mp hn
    have hb : IsBranchpoint (T.recordState x (n + 1)).B :=
      recordState_B_isBranchpoint_of_lt hT hstop.1 hstop.2 hbr hnN
    have hnl : ¬ RealTree.IsLeaf (T.recordState x (n + 1)).B :=
      fun hleaf => isLeaf_not_isBranchpoint hT hleaf hb
    exact ENNReal.mul_ne_top (hT.finite_clock _ hnl) (T.recordState_meal_ne_top x (n + 1))
  have hextra_fin : T.τ x * (T.ν : Measure X) (side x (T.outgoingTarget x)) ≠ ⊤ :=
    ENNReal.mul_ne_top (hT.finite_clock x hxnonleaf) (measure_ne_top _ _)
  have hfin : ∀ n ∈ Finset.range N,
      T.τ (T.recordState x (n + 1)).B * (T.recordState x (n + 1)).meal ≠ ⊤ := by
    intro n hn
    have hnN : n < N := Finset.mem_range.mp hn
    have hb : IsBranchpoint (T.recordState x (n + 1)).B :=
      recordState_B_isBranchpoint_of_lt hT hstop.1 hstop.2 hbr hnN
    have hnl : ¬ RealTree.IsLeaf (T.recordState x (n + 1)).B :=
      fun hleaf => isLeaf_not_isBranchpoint hT hleaf hb
    exact ENNReal.mul_ne_top (hT.finite_clock _ hnl) (T.recordState_meal_ne_top x (n + 1))
  rw [ENNReal.toReal_add hsum_fin hextra_fin, ENNReal.toReal_sum hfin]
  simp_rw [ENNReal.toReal_mul]
  rw [mass_eq_toReal]

/-- Summation by parts in tail-sum form. -/

private theorem recordState_B_Nx_ancestor {T : RoutedTree X} (hT : T.IsGood)
    {x y : X} {Nx : ℕ} (hstopx : RecordStopsAt T x Nx)
    (hxy : IsStrictAncestor T.root x y) :
    IsAncestor T.root x (T.recordState y Nx).B := by
  have hNpos : 1 ≤ Nx := record_stopsAt_pos hstopx
  set k := Nx - 1 with hkdef
  have hkN : k < Nx := by omega
  have hk1 : k + 1 = Nx := by omega
  set B := (T.recordState x k).B
  set L := (T.recordState x k).L
  have hprefix := recordState_eq_of_isStrictAncestor hT hstopx hxy k hkN
  have hactx : (T.recordState x k).stopped = false := hstopx.2 k hkN
  have hBy : (T.recordState y Nx).B = meet B y L := by
    rw [← hk1]
    have hacty : (T.recordState y k).stopped = false := by rw [hprefix]; exact hactx
    have hB := recordState_succ_B_of_not_stopped T y hacty
    rw [hprefix] at hB
    exact hB
  have hBx : (T.recordState x Nx).B = meet B x L := by
    rw [← hk1]
    exact recordState_succ_B_of_not_stopped T x hactx
  have hBNx : (T.recordState x Nx).B = x := recordState_B_eq_of_stopped hstopx.1 hstopx.2
  have hx_meet : x = meet B x L := hBNx.symm.trans hBx
  have hx_BL : x ∈ RealTree.segment B L := by
    rw [hx_meet]; exact meet_mem_right hT.tree B x L
  have hBx_anc : IsAncestor T.root B x :=
    (recordState_inv_of_not_stopped hT x k hactx).hBx
  have hx_By : x ∈ RealTree.segment B y :=
    mem_segment_of_isAncestor_chain hT.tree hBx_anc hxy.1
  have hB_anc_y : IsAncestor T.root B y := isAncestor_trans hT.tree hBx_anc hxy.1
  have hz_By : (T.recordState y Nx).B ∈ RealTree.segment B y := by
    rw [hBy]; exact meet_mem_left hT.tree B y L
  have hz_anc_y : IsAncestor T.root (T.recordState y Nx).B y :=
    mem_segment_of_mem_segment_right hB_anc_y hz_By
  rcases isAncestor_total_of_ancestor hT.tree hxy.1 hz_anc_y with hxz | hzx
  · exact hxz
  · by_cases hzeq : (T.recordState y Nx).B = x
    · rw [hzeq]; exact isAncestor_refl T.root x
    · exfalso
      set z := (T.recordState y Nx).B
      have hz_x : IsAncestor T.root z x := hzx
      have hx_zy : x ∈ RealTree.segment z y :=
        mem_segment_of_isAncestor_chain hT.tree hz_x hxy.1
      have hz_yL : z ∈ RealTree.segment y L := by
        rw [hBy]; exact meet_mem_segment_xy hT.tree B y L
      have hx_yL : x ∈ RealTree.segment y L :=
        segment_prefix hT.tree hz_yL (by rwa [RealTree.segment_comm] at hx_zy)
      have hmeet := meet_eq_of_isAncestor_of_mem_segment hT.tree
        (r := B) (x := y) (y := L) (z := x) (by simpa [IsAncestor] using hx_By)
        (by simpa [IsAncestor] using hx_BL) hx_yL
      exact hzeq (hBy.trans hmeet)

/-- The tail of the record meals of a non-leaf target `y`, with an extra terminal meal bounded by
the outgoing side, is bounded by the descendant mass at the tail's start. -/

private theorem recordState_B_ancestor_of_le_fin {T : RoutedTree X} (hT : T.IsGood)
    {y : X} {Ny : ℕ} (hstop : RecordStopsAt T y Ny) {i j : ℕ} (hij : i ≤ j) (hjN : j ≤ Ny) :
    IsAncestor T.root (T.recordState y i).B (T.recordState y j).B := by
  by_cases hj0 : j = 0
  · subst hj0
    have hi0 : i = 0 := by omega
    subst hi0
    exact isAncestor_refl T.root _
  · by_cases hjlt : j < Ny
    · by_cases hijeq : i = j
      · subst hijeq; exact isAncestor_refl T.root _
      · exact (recordState_inv_of_not_stopped hT y j (hstop.2 j hjlt)).hstep i
          (lt_of_le_of_ne hij hijeq) |>.1
    · have hjNy : j = Ny := by omega
      rw [hjNy, recordState_B_eq_of_stopped hstop.1 hstop.2]
      by_cases hiN : i = Ny
      · rw [hiN, recordState_B_eq_of_stopped hstop.1 hstop.2]
        exact isAncestor_refl T.root y
      · have hi_lt : i < Ny := by omega
        exact (recordState_inv_of_not_stopped hT y i (hstop.2 i hi_lt)).hBx


private theorem recordStopsAt_root_one {T : RoutedTree X} (hT : T.IsGood) :
    RecordStopsAt T T.root 1 := by
  have h := recordState_succ_of_mem_segment hT.tree (x := T.root) (n := 0) (by simp)
    (RealTree.left_mem_segment T.root T.initialTarget)
  refine ⟨h.2.1, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp

/-- The terminal extra appetite `ν(side x outgoingTarget x)` when the appetite is `h₂ x`. -/

private noncomputable def recordExtraMass (T : RoutedTree X) (x : X) (h : I) : ℝ := by
  classical
  exact if IsBranchpoint x ∧ (h : ℝ) = T.h₂ x then
    T.mass (side x (T.outgoingTarget x)) else 0


omit [BorelSpace X] in
private lemma recordExtraMass_nonneg (T : RoutedTree X) (x : X) (h : I) :
    0 ≤ recordExtraMass T x h := by
  classical
  unfold recordExtraMass
  split_ifs
  · exact mass_nonneg T _
  · exact le_rfl


private lemma h_eq_recordPrefixSum_add_extraMass {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N) {h : I}
    (hcase : (h : ℝ) = T.h₁ x ∨ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x)) :
    (h : ℝ) = recordPrefixSum T x N + recordExtraMass T x h := by
  classical
  have h1eq : recordPrefixSum T x N = T.h₁ x := recordPrefixSum_eq_h₁ hstop
  rcases hcase with h1 | ⟨hbr, h2⟩
  · have hno : ¬ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x) := by
      rintro ⟨hbr', h2'⟩
      have hpos : 0 < T.mass (side x (T.outgoingTarget x)) :=
        outgoingTarget_mass_pos hT hstop hbr'
      have h21 : T.h₂ x = T.h₁ x + T.mass (side x (T.outgoingTarget x)) := rfl
      linarith
    have hex0 : recordExtraMass T x h = 0 := by
      unfold recordExtraMass
      rw [ite_eq_right hno]
    rw [hex0, add_zero, h1eq, h1]
  · have hcond : IsBranchpoint x ∧ (h : ℝ) = T.h₂ x := ⟨hbr, h2⟩
    have hex : recordExtraMass T x h = T.mass (side x (T.outgoingTarget x)) := by
      unfold recordExtraMass
      rw [ite_eq_left hcond]
    rw [hex, h1eq, h2, T.h₂_def x]

/-- The terminal extra weighted meal when the appetite is `h₂ x` at a branchpoint. -/

private noncomputable def recordExtra (T : RoutedTree X) (x : X) (h : I) : ℝ := by
  classical
  exact if IsBranchpoint x ∧ (h : ℝ) = T.h₂ x then
    (T.τ x).toReal * T.mass (side x (T.outgoingTarget x)) else 0


private lemma recordExtra_eq_zero_of_not {T : RoutedTree X} {x : X} {h : I}
    (hno : ¬ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x)) : recordExtra T x h = 0 := by
  classical
  change (if IsBranchpoint x ∧ (h : ℝ) = T.h₂ x then
    (T.τ x).toReal * T.mass (side x (T.outgoingTarget x)) else 0) = 0
  exact ite_eq_right hno


private lemma recordExtra_eq_of {T : RoutedTree X} {x : X} {h : I}
    (hc : IsBranchpoint x ∧ (h : ℝ) = T.h₂ x) :
    recordExtra T x h = (T.τ x).toReal * T.mass (side x (T.outgoingTarget x)) := by
  classical
  change (if IsBranchpoint x ∧ (h : ℝ) = T.h₂ x then
    (T.τ x).toReal * T.mass (side x (T.outgoingTarget x)) else 0) = _
  exact ite_eq_left hc


private lemma recordExtra_eq_mul_extraMass (T : RoutedTree X) (x : X) (h : I) :
    recordExtra T x h = (T.τ x).toReal * recordExtraMass T x h := by
  classical
  unfold recordExtra recordExtraMass
  split_ifs <;> simp

/-- The real Pac-Man value at `h₁ x` or `h₂ x` as a record sum. -/

private theorem pacValue_record_sum {T : RoutedTree X} (hT : T.IsGood)
    {x : X} {N : ℕ} (hstop : RecordStopsAt T x N)
    (hxroot_or_nonleaf : x = T.root ∨ ¬ RealTree.IsLeaf x) {h : I}
    (hcase : (h : ℝ) = T.h₁ x ∨ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x)) :
    T.pacValue h =
      (∑ n ∈ Finset.range N,
        (T.τ (T.recordState x (n + 1)).B).toReal * (T.recordState x (n + 1)).meal.toReal) +
      recordExtra T x h := by
  rcases hxroot_or_nonleaf with hxr | hxnl
  · subst hxr
    have hN1 : N = 1 := by
      have hNpos : 1 ≤ N := record_stopsAt_pos hstop
      by_contra hne
      have hlt : 1 < N := by omega
      have hfalse := hstop.2 1 hlt
      rw [(recordStopsAt_root_one hT).1] at hfalse
      exact Bool.noConfusion hfalse
    have h1root : T.h₁ T.root = 1 := PacManExhaustion.h₁_root hT
    have hval : h = 1 := by
      rcases hcase with h1 | ⟨hbr, _⟩
      · exact Subtype.ext (h1.trans h1root)
      · exact (PacManExhaustion.root_not_isBranchpoint hT hbr).elim
    have hnotbr : ¬ IsBranchpoint T.root := PacManExhaustion.root_not_isBranchpoint hT
    rw [recordExtra_eq_zero_of_not (fun hc => hnotbr hc.1), add_zero, hN1, hval,
      PacManExhaustion.pacValue_one hT]
    rw [Finset.sum_range_one]
    have hB1 : (T.recordState T.root 1).B = T.root := by
      have h := recordState_succ_of_mem_segment hT.tree (x := T.root) (n := 0) (by simp)
        (RealTree.left_mem_segment T.root T.initialTarget)
      simpa using h.1
    rw [show (0 : ℕ) + 1 = 1 by omega, hB1, PacManExhaustion.τ_root hT]
    simp
  · rcases hcase with h1 | ⟨hbr, h2⟩
    · have hno : ¬ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x) := by
        rintro ⟨hbr', h2'⟩
        have hpos : 0 < T.mass (side x (T.outgoingTarget x)) :=
          outgoingTarget_mass_pos hT hstop hbr'
        have h21 : T.h₂ x = T.h₁ x + T.mass (side x (T.outgoingTarget x)) := rfl
        linarith
      rw [recordExtra_eq_zero_of_not hno, add_zero]
      have hI : T.h₁ x ∈ Icc (0 : ℝ) 1 := h₁_mem_I_of_not_isLeaf hT hstop hxnl
      have hsub : h = ⟨T.h₁ x, hI⟩ := Subtype.ext h1
      rw [hsub]
      exact pacValue_h₁_eq_sum_of_not_isLeaf hT hstop hxnl hI
    · have hcond : IsBranchpoint x ∧ (h : ℝ) = T.h₂ x := ⟨hbr, h2⟩
      rw [recordExtra_eq_of hcond]
      have hxnl' : ¬ RealTree.IsLeaf x := fun hleaf =>
        isLeaf_not_isBranchpoint hT hleaf hbr
      have hI : T.h₂ x ∈ Icc (0 : ℝ) 1 := h₂_mem_I_of_not_isLeaf hT hstop hxnl'
      have hsub : h = ⟨T.h₂ x, hI⟩ := Subtype.ext h2
      rw [hsub]
      exact pacValue_h₂_eq_sum_of_isBranchpoint hT hstop hbr hI

/-- A successor position in a finite non-leaf record is not a leaf. -/

private theorem recordState_B_succ_not_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    {y : X} {Ny : ℕ} (hstop : RecordStopsAt T y Ny) (hy : ¬ RealTree.IsLeaf y)
    {k : ℕ} (hk : k < Ny) : ¬ RealTree.IsLeaf (T.recordState y (k + 1)).B := by
  by_cases hlt : k + 1 < Ny
  · have hbr := (recordState_inv_of_not_stopped hT y (k + 1) (hstop.2 (k + 1) hlt)).hBbranch
      (Nat.succ_ne_zero k)
    exact fun hleaf => isLeaf_not_isBranchpoint hT hleaf hbr
  · have heq : k + 1 = Ny := by omega
    rw [heq, recordState_B_eq_of_stopped hstop.1 hstop.2]
    exact hy

/-- Consecutive finite record positions are strictly increasing. -/

private theorem recordState_B_step_strict_of_finite {T : RoutedTree X} (hT : T.IsGood)
    {y : X} {Ny : ℕ} (hstop : RecordStopsAt T y Ny) (hy : ¬ RealTree.IsLeaf y)
    {k : ℕ} (hk : k < Ny) :
    IsStrictAncestor T.root (T.recordState y k).B (T.recordState y (k + 1)).B := by
  by_cases hlt : k + 1 < Ny
  · exact (recordState_inv_of_not_stopped hT y (k + 1) (hstop.2 (k + 1) hlt)).hstep k
      (Nat.lt_succ_self k)
  · have heq : k + 1 = Ny := by omega
    rw [heq, recordState_B_eq_of_stopped hstop.1 hstop.2]
    by_cases hk0 : k = 0
    · subst k
      exact ⟨RealTree.left_mem_segment T.root y,
        fun h => hy (h ▸ isLeaf_root hT)⟩
    · have inv := recordState_inv_of_not_stopped hT y k (hstop.2 k hk)
      exact ⟨inv.hBx, inv.hBne hk0⟩

/-- Every meal before a finite non-leaf record stops has positive mass. -/

private theorem recordState_meal_pos_of_finite {T : RoutedTree X} (hT : T.IsGood)
    {y : X} {Ny : ℕ} (hstop : RecordStopsAt T y Ny) (hy : ¬ RealTree.IsLeaf y)
    {k : ℕ} (hk : k < Ny) : 0 < (T.recordState y (k + 1)).meal.toReal := by
  have hact : (T.recordState y k).stopped = false := hstop.2 k hk
  have hBnl := recordState_B_succ_not_isLeaf hT hstop hy hk
  have invk := recordState_inv_of_not_stopped hT y k hact
  have hBmem : (T.recordState y (k + 1)).B ∈
      RealTree.segment (T.recordState y k).B (T.recordState y k).L := by
    rw [recordState_succ_B_of_not_stopped T y hact]
    exact meet_mem_right hT.tree _ _ _
  have hanc : IsAncestor T.root (T.recordState y (k + 1)).B (T.recordState y k).L :=
    mem_segment_of_mem_segment_right invk.hBL hBmem
  have hne : (T.recordState y (k + 1)).B ≠ (T.recordState y k).L := fun h =>
    hBnl (h ▸ invk.hLleaf)
  rw [recordState_succ_meal_toReal_eq (T := T) (x := y) (k := k) hact]
  exact mass_side_pos_of_isStrictAncestor hT ⟨hanc, hne⟩


private theorem clock_ne_top_of_root_or_nonleaf {T : RoutedTree X} (hT : T.IsGood)
    {x : X} (hx : x = T.root ∨ ¬ RealTree.IsLeaf x) : T.τ x ≠ ⊤ := by
  rcases hx with rfl | hx
  · rw [PacManExhaustion.τ_root hT]
    exact ENNReal.zero_ne_top
  · exact hT.finite_clock x hx

/-- The deterministic Lipschitz bound for finite non-leaf targets. -/

theorem driftedPacValue_lt_of_finite {T : RoutedTree X} (hT : T.IsGood)
    {x y : X} (hxy : IsStrictAncestor T.root x y) (hy : ¬ RealTree.IsLeaf y)
    (hxroot_or_nonleaf : x = T.root ∨ ¬ RealTree.IsLeaf x)
    {h h' : I} (hπx : T.pacPoint h = x) (hπy : T.pacPoint h' = y) :
    T.driftedPacValue (T.τ x).toReal h < T.driftedPacValue (T.τ x).toReal h' := by
  classical
  -- Choose finite records for `x` and `y`.
  have hstopx_ex : ∃ Nx, RecordStopsAt T x Nx := by
    rcases hxroot_or_nonleaf with hxr | hxnl
    · exact ⟨1, hxr ▸ recordStopsAt_root_one hT⟩
    · exact exists_recordStopsAt_of_not_isLeaf hT hxnl
  obtain ⟨Nx, hstopx⟩ := hstopx_ex
  obtain ⟨Ny, hstopy⟩ := exists_recordStopsAt_of_not_isLeaf hT hy
  -- Characterize the two appetites.
  have hcase_x : (h : ℝ) = T.h₁ x ∨ (IsBranchpoint x ∧ (h : ℝ) = T.h₂ x) := by
    rcases hxroot_or_nonleaf with hxr | hxnl
    · left
      have h1 : T.pacPoint h = T.root := by rw [hπx, hxr]
      have hh1 : h = 1 := (PacTarget.pacPoint_eq_root_iff hT h).mp h1
      rw [hh1, hxr]
      exact (PacManExhaustion.h₁_root hT).symm
    · exact pacPoint_eq_h₁_or_h₂_of_not_isLeaf hT hxnl hstopx hπx
  have hcase_y : (h' : ℝ) = T.h₁ y ∨ (IsBranchpoint y ∧ (h' : ℝ) = T.h₂ y) :=
    pacPoint_eq_h₁_or_h₂_of_not_isLeaf hT hy hstopy hπy
  -- Prefix agreement and index bounds.
  have hNxpos : 1 ≤ Nx := record_stopsAt_pos hstopx
  have hNxle : Nx ≤ Ny := by
    by_contra hnot
    have hlt : Ny < Nx := by omega
    have hpref := recordState_eq_of_isStrictAncestor hT hstopx hxy Ny hlt
    have htrue : (T.recordState x Ny).stopped = true := by rw [← hpref]; exact hstopy.1
    have hfalse := hstopx.2 Ny hlt
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  let P := Nx - 1
  let L := Ny - Nx + 1
  let ex := recordExtraMass T x h
  let ey := recordExtraMass T y h'
  let rx : ℕ → ℝ := fun n => (T.recordState x (n + 1)).meal.toReal
  let tx : ℕ → ℝ := fun n => (T.τ (T.recordState x (n + 1)).B).toReal
  let ry : ℕ → ℝ := fun n => (T.recordState y (n + 1)).meal.toReal
  let ty : ℕ → ℝ := fun n => (T.τ (T.recordState y (n + 1)).B).toReal
  let m : ℕ → ℝ := fun k =>
    (T.recordState y (Nx + k)).meal.toReal +
      (if Nx + k = Ny then ey else 0)
  have hP_eq : P = Nx - 1 := rfl
  have hL_eq : L = Ny - Nx + 1 := rfl
  have hPaddL : P + L = Ny := by dsimp only [P, L]; omega
  have hPle : P ≤ Ny := by omega
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  -- Prefix equality of records.
  have hpref : ∀ n < P, ry n = rx n ∧ ty n = tx n := by
    intro n hn
    have hnlt : n + 1 < Nx := by dsimp only [P] at hn; omega
    have heq := recordState_eq_of_isStrictAncestor hT hstopx hxy (n + 1) hnlt
    constructor
    · dsimp only [ry, rx]; rw [heq]
    · dsimp only [ty, tx]; rw [heq]
  have hPrefixWeighted : (∑ n ∈ Finset.range P, ty n * ry n) =
      (∑ n ∈ Finset.range P, tx n * rx n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnlt : n < P := Finset.mem_range.mp hn
    rcases hpref n hnlt with ⟨hr, ht⟩
    rw [hr, ht]
  have hPrefixApp : (∑ n ∈ Finset.range P, ry n) = (∑ n ∈ Finset.range P, rx n) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact (hpref n (Finset.mem_range.mp hn)).1
  -- Values and appetites as sums.
  have hval_x := pacValue_record_sum hT hstopx hxroot_or_nonleaf hcase_x
  have hval_y := pacValue_record_sum hT hstopy (Or.inr hy) hcase_y
  have happ_x := h_eq_recordPrefixSum_add_extraMass hT hstopx hcase_x
  have happ_y := h_eq_recordPrefixSum_add_extraMass hT hstopy hcase_y
  have hFh : T.pacValue h =
      (∑ n ∈ Finset.range P, tx n * rx n) +
        (T.τ x).toReal * (rx P + ex) := by
    rw [hval_x, recordExtra_eq_mul_extraMass]
    have hsplit : (∑ n ∈ Finset.range Nx, tx n * rx n) =
        (∑ n ∈ Finset.range P, tx n * rx n) + tx P * rx P := by
      have hP : P + 1 = Nx := by dsimp only [P]; omega
      have h := Finset.sum_range_succ (fun n => tx n * rx n) P
      rw [hP] at h
      exact h
    have htxP : tx P = (T.τ x).toReal := by
      dsimp only [tx, P]
      rw [show Nx - 1 + 1 = Nx by omega, recordState_B_eq_of_stopped hstopx.1 hstopx.2]
    rw [hsplit, htxP]
    ring
  have hFh' : T.pacValue h' =
      (∑ n ∈ Finset.range P, ty n * ry n) +
        (∑ k ∈ Finset.range L, ty (P + k) * m k) := by
    rw [hval_y, recordExtra_eq_mul_extraMass]
    have hsplit : (∑ n ∈ Finset.range Ny, ty n * ry n) =
        (∑ n ∈ Finset.range P, ty n * ry n) +
          (∑ k ∈ Finset.range L, ty (P + k) * ry (P + k)) := by
      have h := Finset.sum_range_add (fun n => ty n * ry n) P L
      rw [hPaddL] at h
      exact h
    have hsum_ite : (∑ k ∈ Finset.range L, if Nx + k = Ny then ey else 0) = ey := by
      rw [Finset.sum_eq_single (L - 1)]
      · have hc : Nx + (L - 1) = Ny := by dsimp only [L]; omega
        rw [ite_eq_left hc]
      · intro k hk hne
        have hklt : k < L := Finset.mem_range.mp hk
        have hne' : Nx + k ≠ Ny := by dsimp only [L] at hklt ⊢; omega
        rw [ite_eq_right hne']
      · intro hnotin
        exfalso
        apply hnotin
        rw [Finset.mem_range]
        omega
    have hsum_m : (∑ k ∈ Finset.range L, m k) =
        (∑ k ∈ Finset.range L, ry (P + k)) +
          (∑ k ∈ Finset.range L, if Nx + k = Ny then ey else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [m]
      simp only [ry]
      have hidx : P + k + 1 = Nx + k := by dsimp only [P]; omega
      rw [hidx]
    have hweighted_extra : (∑ k ∈ Finset.range L,
          ty (P + k) * (if Nx + k = Ny then ey else 0)) =
        (T.τ y).toReal * ey := by
      rw [Finset.sum_eq_single (L - 1)]
      · have hc : Nx + (L - 1) = Ny := by dsimp only [L]; omega
        rw [ite_eq_left hc]
        have hidx : P + (L - 1) + 1 = Ny := by dsimp only [P, L]; omega
        have htyy : ty (P + (L - 1)) = (T.τ y).toReal := by
          dsimp only [ty]
          rw [hidx, recordState_B_eq_of_stopped hstopy.1 hstopy.2]
        rw [htyy]
      · intro k hk hne
        have hklt : k < L := Finset.mem_range.mp hk
        have hne' : Nx + k ≠ Ny := by dsimp only [L] at hklt ⊢; omega
        rw [ite_eq_right hne', mul_zero]
      · intro hnotin
        exfalso
        apply hnotin
        rw [Finset.mem_range]
        omega
    have htail_m : (∑ k ∈ Finset.range L, ty (P + k) * m k) =
        (∑ k ∈ Finset.range L, ty (P + k) * ry (P + k)) +
          (T.τ y).toReal * ey := by
      calc
        (∑ k ∈ Finset.range L, ty (P + k) * m k) =
            ∑ k ∈ Finset.range L,
              (ty (P + k) * ry (P + k) +
                ty (P + k) * (if Nx + k = Ny then ey else 0)) := by
              apply Finset.sum_congr rfl
              intro k hk
              dsimp only [m]
              simp only [ry]
              have hidx : P + k + 1 = Nx + k := by dsimp only [P]; omega
              rw [hidx, mul_add]
        _ = (∑ k ∈ Finset.range L, ty (P + k) * ry (P + k)) +
              (∑ k ∈ Finset.range L, ty (P + k) * (if Nx + k = Ny then ey else 0)) := by
              rw [Finset.sum_add_distrib]
        _ = _ := by rw [hweighted_extra]
    rw [hsplit, htail_m]
    dsimp only [ey]
    ring
  have hh_x : (h : ℝ) =
      (∑ n ∈ Finset.range P, rx n) + (rx P + ex) := by
    rw [happ_x]
    have hsplit : recordPrefixSum T x Nx =
        (∑ n ∈ Finset.range P, rx n) + rx P := by
      have hP : P + 1 = Nx := by dsimp only [P]; omega
      have h := Finset.sum_range_succ (fun n => (T.recordState x (n + 1)).meal.toReal) P
      rw [hP] at h
      dsimp only [recordPrefixSum, rx]
      rw [hP]
      exact h
    rw [hsplit]
    dsimp only [ex]
    ring
  have hh_y : (h' : ℝ) =
      (∑ n ∈ Finset.range P, ry n) + (∑ k ∈ Finset.range L, m k) := by
    rw [happ_y]
    have hsplit : recordPrefixSum T y Ny =
        (∑ n ∈ Finset.range P, ry n) + ∑ k ∈ Finset.range L, ry (P + k) := by
      have h := Finset.sum_range_add (fun n => (T.recordState y (n + 1)).meal.toReal) P L
      rw [hPaddL] at h
      dsimp only [recordPrefixSum, ry]
      exact h
    have hsum_m' : (∑ k ∈ Finset.range L, m k) =
        (∑ k ∈ Finset.range L, ry (P + k)) + ey := by
      have hsum_ite : (∑ k ∈ Finset.range L, if Nx + k = Ny then ey else 0) = ey := by
        rw [Finset.sum_eq_single (L - 1)]
        · have hc : Nx + (L - 1) = Ny := by dsimp only [L]; omega
          rw [ite_eq_left hc]
        · intro k hk hne
          have hklt : k < L := Finset.mem_range.mp hk
          have hne' : Nx + k ≠ Ny := by dsimp only [L] at hklt ⊢; omega
          rw [ite_eq_right hne']
        · intro hnotin
          exfalso; apply hnotin; rw [Finset.mem_range]; omega
      rw [← hsum_ite, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [m]
      simp only [ry]
      have hidx : P + k + 1 = Nx + k := by dsimp only [P]; omega
      rw [hidx]
    rw [hsplit, hsum_m']
    ring
  -- The signed identity.
  have hdiff_app : (h' : ℝ) - (h : ℝ) =
      (∑ k ∈ Finset.range L, m k) - (rx P + ex) := by
    rw [hh_y, hh_x, hPrefixApp]
    ring
  let Abel := ∑ k ∈ Finset.range L,
    ((T.τ (T.recordState y (Nx + k)).B).toReal - (T.τ x).toReal) * m k
  have hAbel_eq : Abel =
      (∑ k ∈ Finset.range L, ty (P + k) * m k) -
        (T.τ x).toReal * (∑ k ∈ Finset.range L, m k) := by
    have hrew : Abel = ∑ k ∈ Finset.range L,
        (ty (P + k) * m k - (T.τ x).toReal * m k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hidx : P + k + 1 = Nx + k := by dsimp only [P]; omega
      have hty : ty (P + k) = (T.τ (T.recordState y (Nx + k)).B).toReal := by
        dsimp only [ty]; rw [hidx]
      rw [hty]
      ring
    rw [hrew, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
  have hsigned : T.pacValue h' - T.pacValue h =
      Abel + (T.τ x).toReal * ((h' : ℝ) - (h : ℝ)) := by
    rw [hFh', hFh, hPrefixWeighted, hAbel_eq, hdiff_app]
    ring
  have hterm_nonneg : ∀ k ∈ Finset.range L,
      0 ≤ ((T.τ (T.recordState y (Nx + k)).B).toReal - (T.τ x).toReal) * m k := by
    intro k hk
    have hklt : k < L := Finset.mem_range.mp hk
    have hkNy : Nx + k ≤ Ny := by dsimp only [L] at hklt; omega
    have hBnl : ¬ RealTree.IsLeaf (T.recordState y (Nx + k)).B := by
      by_cases heq : Nx + k = Ny
      · rw [heq, recordState_B_eq_of_stopped hstopy.1 hstopy.2]
        exact hy
      · rw [show Nx + k = (Nx + k - 1) + 1 by omega]
        exact recordState_B_succ_not_isLeaf hT hstopy hy (by omega)
    have hanc : IsAncestor T.root x (T.recordState y (Nx + k)).B := by
      have h0 := recordState_B_Nx_ancestor hT hstopx hxy
      have h1 : IsAncestor T.root (T.recordState y Nx).B
          (T.recordState y (Nx + k)).B :=
        recordState_B_ancestor_of_le_fin hT hstopy (by omega) hkNy
      exact isAncestor_trans hT.tree h0 h1
    have hle := hT.clock_mono _ _ hanc
    have hτk : T.τ (T.recordState y (Nx + k)).B ≠ ⊤ := hT.finite_clock _ hBnl
    have hsub_nonneg : 0 ≤ (T.τ (T.recordState y (Nx + k)).B).toReal - (T.τ x).toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono hτk hle)
    have hm_nonneg : 0 ≤ m k := by
      dsimp only [m]
      have h1 : 0 ≤ (T.recordState y (Nx + k)).meal.toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ (if Nx + k = Ny then ey else 0) := by
        split_ifs
        · exact recordExtraMass_nonneg T y h'
        · exact le_rfl
      linarith
    exact mul_nonneg hsub_nonneg hm_nonneg
  have hτx_ne : T.τ x ≠ ⊤ := clock_ne_top_of_root_or_nonleaf hT hxroot_or_nonleaf
  have hAbel_pos : 0 < Abel := by
    apply Finset.sum_pos' hterm_nonneg
    by_cases hNxNy : Nx = Ny
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      have hBy : (T.recordState y (Nx + 0)).B = y := by
        rw [Nat.add_zero, hNxNy, recordState_B_eq_of_stopped hstopy.1 hstopy.2]
      have hτ : 0 < (T.τ (T.recordState y (Nx + 0)).B).toReal - (T.τ x).toReal := by
        rw [hBy]
        exact sub_pos.mpr ((ENNReal.toReal_lt_toReal hτx_ne (hT.finite_clock y hy)).mpr
          (hT.clock_strict x y hxy hy))
      have hmeal : 0 < (T.recordState y (Nx + 0)).meal.toReal := by
        rw [Nat.add_zero, show Nx = (Nx - 1) + 1 by
          have := record_stopsAt_pos hstopx; omega]
        exact recordState_meal_pos_of_finite hT hstopy hy (by omega)
      have hm : 0 < m 0 := by
        dsimp only [m]
        rw [Nat.add_zero, ite_eq_left hNxNy]
        exact add_pos_of_pos_of_nonneg hmeal (recordExtraMass_nonneg T y h')
      exact mul_pos hτ hm
    · have hlt : Nx < Ny := lt_of_le_of_ne hNxle hNxNy
      refine ⟨1, Finset.mem_range.mpr (by dsimp only [L]; omega), ?_⟩
      have hBnl : ¬ RealTree.IsLeaf (T.recordState y (Nx + 1)).B := by
        exact recordState_B_succ_not_isLeaf hT hstopy hy hlt
      have hstep : IsStrictAncestor T.root (T.recordState y Nx).B
          (T.recordState y (Nx + 1)).B :=
        recordState_B_step_strict_of_finite hT hstopy hy hlt
      have hxB0 := recordState_B_Nx_ancestor hT hstopx hxy
      have hxB1 : IsStrictAncestor T.root x (T.recordState y (Nx + 1)).B := by
        refine ⟨isAncestor_trans hT.tree hxB0 hstep.1, ?_⟩
        intro heq
        exact hstep.2 (isAncestor_antisymm hT.tree hstep.1 (heq ▸ hxB0))
      have hτ : 0 < (T.τ (T.recordState y (Nx + 1)).B).toReal - (T.τ x).toReal :=
        sub_pos.mpr ((ENNReal.toReal_lt_toReal hτx_ne (hT.finite_clock _ hBnl)).mpr
          (hT.clock_strict _ _ hxB1 hBnl))
      have hmeal : 0 < (T.recordState y (Nx + 1)).meal.toReal :=
        recordState_meal_pos_of_finite hT hstopy hy hlt
      have hm : 0 < m 1 := by
        dsimp only [m]
        have he : 0 ≤ (if Nx + 1 = Ny then ey else 0) := by
          split_ifs
          · exact recordExtraMass_nonneg T y h'
          · exact le_rfl
        linarith
      exact mul_pos hτ hm
  unfold RoutedTree.driftedPacValue
  linarith

/-- Upper-gap exclusion for an infinite record ending at a leaf `y`. -/

private theorem pacPoint_ne_of_upper_gap_infinite {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) {h : I} {j : ℕ}
    (hj1 : 1 ≤ j)
    (hPK : (h : ℝ) ≤ recordPrefixSum T y (j - 1) +
      T.mass (side (T.recordState y (j - 1)).B (T.recordState y (j - 1)).L))
    (hnotPj : recordPrefixSum T y j +
      T.mass (side (T.recordState y j).B (T.recordState y j).L) < (h : ℝ)) :
    T.pacPoint h ≠ y := by
  have hspec := PacTarget.recordStopsAt_recordState_of_recordLength_eq_top hT htop hj1
  set b := (T.recordState y j).B with hbdef
  obtain ⟨hstop_b, hprefBLM, hh1b⟩ := hspec
  have hprefB : ∀ k ≤ j, (T.recordState b k).B = (T.recordState y k).B :=
    fun k hk => (hprefBLM k hk).1
  have hprefL : ∀ k ≤ j, (T.recordState b k).L = (T.recordState y k).L :=
    fun k hk => (hprefBLM k hk).2.1
  have hprefM : ∀ k ≤ j, (T.recordState b k).meal = (T.recordState y k).meal :=
    fun k hk => (hprefBLM k hk).2.2
  have hbj : (T.recordState b j).B = b := recordState_B_eq_of_stopped hstop_b.1 hstop_b.2
  have hj_br : IsBranchpoint b :=
    (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop j).hBbranch (by omega)
  -- Accessible spine at step `j - 1` for the finite record of `b`.
  have hacc_b := accessible_recordState hT hstop_b (j - 1) (by omega)
  have hBK : (T.recordState b (j - 1)).B = (T.recordState y (j - 1)).B := hprefB (j - 1) (by omega)
  have hLK : (T.recordState b (j - 1)).L = (T.recordState y (j - 1)).L := hprefL (j - 1) (by omega)
  have hPrefixSum_b : recordPrefixSum T b (j - 1) = recordPrefixSum T y (j - 1) := by
    dsimp only [recordPrefixSum]
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < j - 1 := Finset.mem_range.mp hk
    rw [hprefM (k + 1) (by omega)]
  have hd_b : T.mass (side (T.recordState b (j - 1)).B (T.recordState b (j - 1)).L) =
      T.mass (side (T.recordState y (j - 1)).B (T.recordState y (j - 1)).L) := by
    rw [hBK, hLK]
  have hacc : Accessible T (j - 1) (T.recordState y (j - 1)).B
      (T.recordState y (j - 1)).L (recordPrefixSum T y (j - 1))
      (T.mass (side (T.recordState y (j - 1)).B (T.recordState y (j - 1)).L)) := by
    simpa [hBK, hLK, hPrefixSum_b, hd_b] using hacc_b
  set BC := (T.recordState y (j - 1)).B
  set LC := (T.recordState y (j - 1)).L
  have hSpos : 0 < (h : ℝ) - recordPrefixSum T y (j - 1) := by
    have hdN : 0 ≤ T.mass (side (T.recordState y j).B (T.recordState y j).L) := mass_nonneg T _
    have hle : recordPrefixSum T y (j - 1) ≤ recordPrefixSum T y j := by
      rw [show j = (j - 1) + 1 by omega, recordPrefixSum_succ]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    linarith
  have hu_le : (h : ℝ) - recordPrefixSum T y (j - 1) ≤
      T.mass (side BC LC) := by linarith
  have hh : (h : ℝ) = recordPrefixSum T y (j - 1) +
      ((h : ℝ) - recordPrefixSum T y (j - 1)) := by ring
  have hstate := hacc.hstate ((h : ℝ) - recordPrefixSum T y (j - 1)) hSpos
    (by simpa [hacc.hd] using hu_le)
  rw [← hh] at hstate
  have hact : (T.pacState (h : ℝ) (j - 1)).stopped = false := hstate.2.2.2
  have hBpos : (T.pacState (h : ℝ) (j - 1)).B = BC := hstate.1
  have hLpos : (T.pacState (h : ℝ) (j - 1)).L = LC := hstate.2.1
  have hHpos : (T.pacState (h : ℝ) (j - 1)).H =
      (h : ℝ) - recordPrefixSum T y (j - 1) := hstate.2.2.1
  -- The crossing identity at the boundary.
  have hb_mem : b ∈ RealTree.segment BC LC := by
    have hstep := recordState_succ_B_of_not_stopped T b (hstop_b.2 (j - 1) (by omega))
    have heq : j - 1 + 1 = j := by omega
    rw [heq] at hstep
    have hb_eq_meet : b = meet (T.recordState b (j - 1)).B b (T.recordState b (j - 1)).L :=
      hbj.symm.trans hstep
    have hmem := meet_mem_right hT.tree (T.recordState b (j - 1)).B b (T.recordState b (j - 1)).L
    rw [show BC = (T.recordState b (j - 1)).B from hBK.symm,
      show LC = (T.recordState b (j - 1)).L from hLK.symm]
    rwa [← hb_eq_meet] at hmem
  have hb_ne_BC : b ≠ BC := by
    have hs := RecordConvergence.recordState_B_strictAncestor_of_lt hT htop (m := j - 1) (n := j) (by omega)
    intro hEq
    exact hs.2 (by simpa [BC, b] using hEq.symm)
  have hq : T.crossingUpper BC LC b = T.mass (descendants T.root b) :=
    crossingUpper_of_ne (fun hEq : b = BC => hb_ne_BC hEq)
  have hmeal_y : (T.recordState y j).meal.toReal = T.mass (side b LC) := by
    have h := recordState_succ_meal_toReal_eq (T := T) (x := b) (k := j - 1)
      (hstop_b.2 (j - 1) (by omega))
    have heq : j - 1 + 1 = j := by omega
    rw [heq] at h
    rw [← hprefM j le_rfl]
    rw [h, hbj, ← hLK]
  have hdesc_b : T.mass (descendants T.root b) =
      T.mass (side b LC) + T.mass (side b (T.recordState y j).L) := by
    have hnl : ¬ RealTree.IsLeaf b := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hj_br
    have h := record_mass_descendants_eq hT hstop_b hnl
    have hout : T.outgoingTarget b = (T.recordState y j).L := by
      rw [← recordState_L_eq_outgoingTarget hstop_b, hprefL j le_rfl]
    rw [hout] at h
    rw [← hLK]
    exact h
  have hsumj : recordPrefixSum T y j =
      recordPrefixSum T y (j - 1) + (T.recordState y j).meal.toReal := by
    have h := recordPrefixSum_succ T y (j - 1)
    have heq : j - 1 + 1 = j := by omega
    rwa [heq] at h
  have hu_gt_q : T.mass (descendants T.root b) <
      (h : ℝ) - recordPrefixSum T y (j - 1) := by
    rw [hsumj, hmeal_y] at hnotPj
    linarith [hdesc_b, hnotPj]
  set z := T.firstCrossing BC LC ((h : ℝ) - recordPrefixSum T y (j - 1)) with hzdef
  have hz_mem : z ∈ RealTree.segment BC LC :=
    firstCrossing_mem_segment hT BC LC hSpos.le
  have hz_mass : T.mass (side z LC) ≤ (h : ℝ) - recordPrefixSum T y (j - 1) :=
    firstCrossing_mass_le hT BC LC hSpos.le
  have hfcz := firstCrossing_eq_iff hT hacc.hbL.1 hz_mem hSpos.le (by simpa [hacc.hd] using hu_le)
  have hfcb := firstCrossing_eq_iff hT hacc.hbL.1 hb_mem hSpos.le (by simpa [hacc.hd] using hu_le)
  have hBnext : (T.pacState (h : ℝ) j).B = z := by
    have h := pacState_succ_B hact
    rw [hBpos, hLpos, hHpos] at h
    rw [show j = (j - 1) + 1 by omega]
    simpa [hzdef] using h
  -- `z` lies on the ancestor segment `⟦BC, b⟧`, and is a strict ancestor of `y`.
  have hz_in_BCb : z ∈ RealTree.segment BC b := by
    by_contra hnot
    have hsplit := segment_split hT.tree hb_mem
    have hz' : z ∈ RealTree.segment BC b ∪ RealTree.segment b LC := by
      rw [← hsplit]; exact hz_mem
    rcases hz' with hzBC | hzBLC
    · exact hnot hzBC
    · exfalso
      have hBLb : IsAncestor T.root BC LC := by
        have h := (recordState_inv_of_not_stopped hT b (j - 1)
          (hstop_b.2 (j - 1) (by omega))).hBL
        rwa [hBK, hLK] at h
      have hb_anc_LC : IsAncestor T.root b LC :=
        mem_segment_of_mem_segment_right hBLb hb_mem
      have hz_anc : IsAncestor T.root b z :=
        mem_segment_of_mem_segment_left_of_mid hb_anc_LC hzBLC
      have hz_ne_BC : z ≠ BC := by
        intro hEq
        have hmem_BC : BC ∈ RealTree.segment b LC := by rwa [hEq] at hzBLC
        have hinter := segment_inter_eq_singleton_of_mem_segment hT.tree hb_mem
        have hmem : BC ∈ RealTree.segment b BC ∩ RealTree.segment b LC :=
          ⟨RealTree.right_mem_segment b BC, hmem_BC⟩
        rw [hinter] at hmem
        exact hb_ne_BC (mem_singleton_iff.mp hmem).symm
      have hcuz : T.crossingUpper BC LC z = T.mass (descendants T.root z) :=
        crossingUpper_of_ne hz_ne_BC
      have hle_mass : T.mass (descendants T.root z) ≤ T.mass (descendants T.root b) :=
        mass_mono T (fun w hw => isAncestor_trans hT.tree hz_anc hw)
      have hle_u : (h : ℝ) - recordPrefixSum T y (j - 1) ≤ T.crossingUpper BC LC z :=
        (hfcz.mp rfl).2
      rw [hcuz] at hle_u
      linarith
  have hBC_anc_b : IsAncestor T.root BC b := by
    have h := (recordState_inv_of_not_stopped hT b (j - 1)
      (hstop_b.2 (j - 1) (by omega))).hBx
    rwa [hBK] at h
  have hz_anc_b : IsAncestor T.root z b :=
    mem_segment_of_mem_segment_right hBC_anc_b hz_in_BCb
  have hz_ne_b : z ≠ b := by
    intro hEq
    have hz_eq_b : T.firstCrossing BC LC ((h : ℝ) - recordPrefixSum T y (j - 1)) = b := by
      rw [← hzdef, hEq]
    have hle_u := (hfcb.mp hz_eq_b).2
    rw [hq] at hle_u
    linarith
  have hz_strict_b : IsStrictAncestor T.root z b := ⟨hz_anc_b, hz_ne_b⟩
  have hb_anc_y : IsAncestor T.root b y :=
    (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop j).hBx
  have hz_strict_y : IsStrictAncestor T.root z y := by
    refine ⟨isAncestor_trans hT.tree hz_anc_b hb_anc_y, ?_⟩
    intro hzy
    have hzb_eq : z = b :=
      isAncestor_antisymm hT.tree hz_anc_b (by rwa [← hzy] at hb_anc_y)
    exact hz_ne_b hzb_eq
  -- Show `y ∈ side z LC`.
  have hb_in_side : b ∈ side z LC := by
    have hb_in_zLC : b ∈ RealTree.segment z LC := by
      have h1 := hz_in_BCb
      have h2 := hb_mem
      rw [RealTree.mem_segment_iff] at h1 h2 ⊢
      have htri1 : dist z LC ≤ dist z b + dist b LC := dist_triangle z b LC
      have htri2 : dist BC LC ≤ dist BC z + dist z LC := dist_triangle BC z LC
      have hsym1 : dist b z = dist z b := dist_comm b z
      linarith
    exact segment_subset_side hT.tree hb_in_zLC
  have hy_side : y ∈ side z LC :=
    mem_side_of_mem_side_of_isAncestor hT.tree hz_anc_b hb_anc_y hb_in_side hz_ne_b.symm
  have hBnext' : (T.pacState (h : ℝ) (j - 1 + 1)).B = z := by
    rw [show j - 1 + 1 = j by omega]
    exact hBnext
  exact pacPoint_ne_of_strict_ancestor_crossing hT hact hBnext' hLpos hz_strict_y hy_side

/-- For a point with infinite record, an appetite whose Pac-Man final point is `y` is `h₁ y`. -/

private theorem pacPoint_eq_h₁_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) {h : I} (hπ : T.pacPoint h = y) :
    (h : ℝ) = T.h₁ y := by
  have hy_leaf : RealTree.IsLeaf y := RecordConvergence.isLeaf_of_recordLength_eq_top hT htop
  have hy_ne_root : y ≠ T.root := by
    have h := RecordConvergence.recordState_zero_B_ne_of_recordLength_eq_top hT htop
    simpa [RoutedTree.recordState_zero_B] using h.symm
  have h0 : 0 ≤ (h : ℝ) := h.2.1
  have h1 : (h : ℝ) ≤ 1 := h.2.2
  have hpos : 0 < (h : ℝ) := by
    rcases lt_or_eq_of_le h0 with hlt | heq
    · exact hlt
    · exfalso
      have hh0 : (h : ℝ) = 0 := heq.symm
      have hzero : T.pacPoint (⟨0, by norm_num⟩ : I) = T.initialTarget := pacPoint_zero hT
      have hEq : (⟨0, by norm_num⟩ : I) = h := Subtype.ext hh0.symm
      have hy0 : y = T.initialTarget := by rw [← hπ, ← hEq, hzero]
      have hst : (T.recordState T.initialTarget 1).stopped = true := by
        have h := recordState_succ_of_mem_segment hT.tree (x := T.initialTarget) (n := 0)
          (by simp) (RealTree.right_mem_segment T.root T.initialTarget)
        exact h.2.1
      have hfalse := RecordConvergence.recordState_stopped_eq_false_of_recordLength_eq_top htop 1
      rw [hy0, hst] at hfalse
      exact Bool.noConfusion hfalse
  have hne1 : (h : ℝ) ≠ 1 := by
    intro hh1
    have hval : h = 1 := Subtype.ext hh1
    have hroot : T.pacPoint h = T.root := by rw [hval]; exact pacPoint_one hT
    exact hy_ne_root (hroot.symm.trans hπ).symm
  by_cases hlt : (h : ℝ) < T.h₁ y
  · exfalso
    have hPex : ∃ k, (h : ℝ) ≤ recordPrefixSum T y k := by
      have htend := PacTarget.recordPrefixSum_tendsto_h₁ hT htop
      have hev : ∀ᶠ k in atTop, (h : ℝ) < recordPrefixSum T y k :=
        (tendsto_order.mp htend).1 (h : ℝ) hlt
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
      exact ⟨k, le_of_lt (hk k le_rfl)⟩
    let k := Nat.find hPex
    have hk_spec : (h : ℝ) ≤ recordPrefixSum T y k := Nat.find_spec hPex
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      have := hk_spec
      rw [hk0'] at this
      simp [recordPrefixSum] at this
      linarith
    have hk_gt : recordPrefixSum T y (k - 1) < (h : ℝ) := by
      by_cases hk1 : k - 1 = 0
      · rw [hk1]; simp [recordPrefixSum]; exact hpos
      · have hlt' : k - 1 < k := by omega
        have hnot := Nat.find_min hPex hlt'
        have hge : 1 ≤ k - 1 := by omega
        exact lt_of_not_ge hnot
    obtain ⟨hstop_b, hprefBLM, hh1b⟩ :=
      PacTarget.recordStopsAt_recordState_of_recordLength_eq_top hT htop hk_pos
    set b := (T.recordState y k).B
    have hbr : IsBranchpoint b :=
      (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop k).hBbranch (by omega)
    have hb_ne_root : b ≠ T.root := fun hEq => PacManExhaustion.root_not_isBranchpoint hT (hEq ▸ hbr)
    have hBbk : (T.recordState b k).B = b := recordState_B_eq_of_stopped hstop_b.1 hstop_b.2
    have hLbk : (T.recordState b k).L = (T.recordState y k).L := (hprefBLM k le_rfl).2.1
    have hLprev : (T.recordState b (k - 1)).L = (T.recordState y (k - 1)).L :=
      (hprefBLM (k - 1) (by omega)).2.1
    have hmealy : (T.recordState y k).meal.toReal = T.mass (side b (T.recordState y (k - 1)).L) := by
      have h := recordState_succ_meal_toReal_eq (T := T) (x := b) (k := k - 1)
        (hstop_b.2 (k - 1) (by omega))
      have heq : k - 1 + 1 = k := by omega
      rw [heq] at h
      rw [← congrArg ENNReal.toReal (hprefBLM k le_rfl).2.2]
      rw [h, hBbk, hLprev]
    have hh0_b : T.h₀ b = recordPrefixSum T y (k - 1) := by
      have hfind : Nat.find (⟨k, hstop_b.1⟩ : ∃ n, (T.recordState b n).stopped = true) = k :=
        natFind_eq_of_recordStopsAt hstop_b
      have hin : T.incomingTarget b = (T.recordState b (k - 1)).L := by
        rw [T.incomingTarget_of_exists b ⟨k, hstop_b.1⟩]
        rw [hfind]
      have hsum : recordPrefixSum T y k =
          recordPrefixSum T y (k - 1) + (T.recordState y k).meal.toReal := by
        have h := recordPrefixSum_succ T y (k - 1)
        have heq : k - 1 + 1 = k := by omega
        rwa [heq] at h
      rw [T.h₀_of_isBranchpoint b hbr, hh1b, hin, hLprev, hsum, hmealy]
      ring
    have htgt := (PacTarget.RoutedTree.IsGood.pacPoint_target_direct hT b).2 hbr
    have hmem_in : T.pacPoint h ∈ side b (T.incomingTarget b) :=
      htgt.1 h (by
        rw [hh0_b, hh1b]
        exact ⟨hk_gt, hk_spec⟩)
    have hxside_y : y ∈ side b (T.recordState y k).L :=
      (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop k).hxside
    have hdec := recordState_decomp hT hstop_b.1 hstop_b.2 hbr (k := k - 1) (by omega)
    have hk1eq : k - 1 + 1 = k := by omega
    have hLk_strict : IsStrictAncestor T.root b (T.recordState y (k - 1)).L := by
      have h := hdec.hLk_strict
      rw [hk1eq] at h
      rwa [hBbk, hLprev] at h
    have hLk1_strict : IsStrictAncestor T.root b (T.recordState y k).L := by
      have h := hdec.hLk1_strict
      rw [hk1eq] at h
      rwa [hBbk, hLbk] at h
    have hsep : (T.recordState y k).L ∉ side b (T.recordState y (k - 1)).L := by
      have h := hdec.hsep
      rw [hk1eq] at h
      rwa [hBbk, hLbk, hLprev] at h
    have hinter : side b (T.recordState y (k - 1)).L ∩ side b (T.recordState y k).L ⊆ {b} := by
      rw [side_inter_side hT.tree hT.binary hb_ne_root hbr hLk_strict hLk1_strict hsep]
    have hin : T.incomingTarget b = (T.recordState y (k - 1)).L := by
      have hfind : Nat.find (⟨k, hstop_b.1⟩ : ∃ n, (T.recordState b n).stopped = true) = k :=
        natFind_eq_of_recordStopsAt hstop_b
      have hin0 : T.incomingTarget b = (T.recordState b (k - 1)).L := by
        rw [T.incomingTarget_of_exists b ⟨k, hstop_b.1⟩]
        rw [hfind]
      rwa [hLprev] at hin0
    have hy_eq_b : y = b := by
      have hmem_prev : y ∈ side b (T.recordState y (k - 1)).L := by
        rw [hπ] at hmem_in
        rwa [hin] at hmem_in
      have hmem : y ∈ side b (T.recordState y (k - 1)).L ∩ side b (T.recordState y k).L :=
        ⟨hmem_prev, hxside_y⟩
      exact mem_singleton_iff.mp (hinter hmem)
    exact (RecordConvergence.recordState_B_ne_of_recordLength_eq_top hT htop k) (hy_eq_b.symm)
  · have hge : T.h₁ y ≤ (h : ℝ) := le_of_not_gt hlt
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact heq.symm
    · exfalso
      -- Find the last index where the accessible upper endpoint covers `h`.
      have hdd : Tendsto (fun n => recordPrefixSum T y n +
          T.mass (side (T.recordState y n).B (T.recordState y n).L)) atTop (𝓝 (T.h₁ y)) := by
        have hS := PacTarget.recordPrefixSum_tendsto_h₁ hT htop
        have hB := (RoutedTree.IsGood.isLeaf_and_tendsto_of_recordLength_eq_top hT y htop).2
        have hdesc_enn := (hT.tendsto_descendants_mass_of_isLeaf hy_leaf hy_ne_root).comp hB
        have hdesc_real : Tendsto
            (fun n => ((T.ν : Measure X) (descendants T.root (T.recordState y n).B)).toReal)
            atTop (𝓝 0) := by
          have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hdesc_enn
          simpa [Function.comp_def] using h
        have hd_le : ∀ n, T.mass (side (T.recordState y n).B (T.recordState y n).L) ≤
            T.mass (descendants T.root (T.recordState y n).B) := fun n =>
          mass_mono T (side_subset_descendants hT.tree
            (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop n).hBL)
        have hd_nonneg : ∀ n, 0 ≤ T.mass (side (T.recordState y n).B (T.recordState y n).L) :=
          fun n => mass_nonneg T _
        have hd_tend : Tendsto (fun n => T.mass (side (T.recordState y n).B (T.recordState y n).L))
            atTop (𝓝 0) :=
          squeeze_zero' (Eventually.of_forall hd_nonneg) (Eventually.of_forall hd_le) hdesc_real
        simpa using hS.add hd_tend
      have hnotPex : ∃ j, ¬ ((h : ℝ) ≤ recordPrefixSum T y j +
          T.mass (side (T.recordState y j).B (T.recordState y j).L)) := by
        have hev := (tendsto_order.mp hdd).2 (h : ℝ) hgt
        obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp hev
        exact ⟨j, not_le.mpr (hj j le_rfl)⟩
      let j := Nat.find hnotPex
      have hj_not : ¬ ((h : ℝ) ≤ recordPrefixSum T y j +
          T.mass (side (T.recordState y j).B (T.recordState y j).L)) := Nat.find_spec hnotPex
      have hj_lt : recordPrefixSum T y j +
          T.mass (side (T.recordState y j).B (T.recordState y j).L) < (h : ℝ) :=
        lt_of_not_ge hj_not
      have hP0 : (h : ℝ) ≤ recordPrefixSum T y 0 +
          T.mass (side (T.recordState y 0).B (T.recordState y 0).L) := by
        have hd0 : T.mass (side (T.recordState y 0).B (T.recordState y 0).L) = 1 := by
          rw [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
          exact mass_side_root_initialTarget hT
        rw [hd0]
        simp [recordPrefixSum, h1]
      have hj_pos : 1 ≤ j := by
        by_contra hj0
        have hj0' : j = 0 := by omega
        exact hj_not (hj0' ▸ hP0)
      have hPprev : (h : ℝ) ≤ recordPrefixSum T y (j - 1) +
          T.mass (side (T.recordState y (j - 1)).B (T.recordState y (j - 1)).L) := by
        by_cases hjm : j - 1 = 0
        · rw [hjm]; exact hP0
        · by_contra hnot
          exact Nat.find_min hnotPex (show j - 1 < j by omega) hnot
      exact pacPoint_ne_of_upper_gap_infinite hT htop hj_pos hPprev hj_lt hπ


private theorem treeHeight_ne_top {T : RoutedTree X} (hT : T.IsGood) :
    treeHeight T.root ≠ ⊤ := by
  have hb := hT.compact.isBounded
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall T.root).mp hb
  have hle : treeHeight T.root ≤ ENNReal.ofReal C := by
    apply iSup_le
    intro x
    have hx : dist T.root x ≤ C := by
      have := hC (mem_univ x)
      simpa [Metric.mem_closedBall, dist_comm] using this
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hx
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle


private lemma recordPrefixSum_mem_Icc_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) (M : ℕ) :
    recordPrefixSum T y M ∈ Icc (0 : ℝ) 1 := by
  have hy_leaf := RecordConvergence.isLeaf_of_recordLength_eq_top hT htop
  have hI := PacManExhaustion.h₁_mem_Icc_of_isLeaf hT hy_leaf
  have hlt := PacTarget.recordPrefixSum_lt_h₁ hT htop M
  have hnonneg : 0 ≤ recordPrefixSum T y M := by
    dsimp only [recordPrefixSum]
    exact Finset.sum_nonneg (fun i hi => ENNReal.toReal_nonneg)
  exact ⟨hnonneg, le_trans (le_of_lt hlt) hI.2⟩


private lemma pacValue_recordPrefixSum_eq_sum {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) {M : ℕ} (hM : 1 ≤ M) :
    T.pacValue ⟨recordPrefixSum T y M, recordPrefixSum_mem_Icc_of_recordLength_eq_top hT htop M⟩ =
      ∑ n ∈ Finset.range M,
        ((T.τ (T.recordState y (n + 1)).B) *
          (T.recordState y (n + 1)).meal).toReal := by
  obtain ⟨hstop_b, hprefBLM, hh1b⟩ :=
    PacTarget.recordStopsAt_recordState_of_recordLength_eq_top hT htop hM
  set b := (T.recordState y M).B
  have hbr : IsBranchpoint b :=
    (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop M).hBbranch (by omega)
  have hbnl : ¬ RealTree.IsLeaf b := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hbr
  have hI_b : T.h₁ b ∈ Icc (0 : ℝ) 1 := h₁_mem_I_of_not_isLeaf hT hstop_b hbnl
  have hsub : (⟨recordPrefixSum T y M,
      recordPrefixSum_mem_Icc_of_recordLength_eq_top hT htop M⟩ : I) = ⟨T.h₁ b, hI_b⟩ := by
    apply Subtype.ext
    simpa [b] using hh1b.symm
  rw [hsub, pacValue_h₁_eq_sum_of_not_isLeaf hT hstop_b hbnl hI_b]
  apply Finset.sum_congr rfl
  intro n hn
  have hnM : n + 1 ≤ M := by
    have := Finset.mem_range.mp hn
    omega
  rcases hprefBLM (n + 1) hnM with ⟨hB, hL, hmeal⟩
  rw [hB, hmeal]
  rw [← ENNReal.toReal_mul]


private theorem pacValue_recordPrefixSum_tendsto {T : RoutedTree X} (hT : T.IsGood)
    {y : X} (htop : T.recordLength y = ⊤) :
    Tendsto (fun M => T.pacValue
        ⟨recordPrefixSum T y M, recordPrefixSum_mem_Icc_of_recordLength_eq_top hT htop M⟩)
      atTop (𝓝 (T.pacValue
        ⟨T.h₁ y, PacManExhaustion.h₁_mem_Icc_of_isLeaf hT
          (RecordConvergence.isLeaf_of_recordLength_eq_top hT htop)⟩)) := by
  let f : ℕ → ℝ≥0∞ := fun n =>
    T.τ (T.recordState y (n + 1)).B * (T.recordState y (n + 1)).meal
  have hf_ne : ∀ n, f n ≠ ⊤ := by
    intro n
    have hbr := (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop (n + 1)).hBbranch
      (by omega)
    have hnl : ¬ RealTree.IsLeaf (T.recordState y (n + 1)).B :=
      fun hleaf => isLeaf_not_isBranchpoint hT hleaf hbr
    exact ENNReal.mul_ne_top (hT.finite_clock _ hnl) (T.recordState_meal_ne_top y (n + 1))
  have htsum_eq : T.pacValueENN
      ⟨T.h₁ y, PacManExhaustion.h₁_mem_Icc_of_isLeaf hT
        (RecordConvergence.isLeaf_of_recordLength_eq_top hT htop)⟩ = ∑' n, f n := by
    rw [RoutedTree.pacValueENN_def]
    apply tsum_congr
    intro n
    have hrec := PacTarget.pacState_at_h₁_eq_recordState_of_recordLength_eq_top hT htop (n + 1)
    have hprev := PacTarget.pacState_at_h₁_eq_recordState_of_recordLength_eq_top hT htop n
    have hrecact := RecordConvergence.recordState_stopped_eq_false_of_recordLength_eq_top htop n
    have hy_leaf := RecordConvergence.isLeaf_of_recordLength_eq_top hT htop
    have hI : T.h₁ y ∈ Icc (0 : ℝ) 1 := PacManExhaustion.h₁_mem_Icc_of_isLeaf hT hy_leaf
    have hgood := pacState_good hT hI.1 hI.2 n
    have hfc : T.firstCrossing (T.recordState y n).B (T.recordState y n).L
        (T.pacState (T.h₁ y) n).H = (T.recordState y (n + 1)).B := by
      have hBn1_mem : (T.recordState y (n + 1)).B ∈
          RealTree.segment (T.recordState y n).B (T.recordState y n).L := by
        rw [recordState_succ_B_of_not_stopped T y hrecact]
        exact meet_mem_right hT.tree _ y _
      have hHle : (T.pacState (T.h₁ y) n).H ≤
          T.mass (side (T.recordState y n).B (T.recordState y n).L) := by
        have := hgood.hHle hprev.2.2.1
        rwa [hprev.1, hprev.2.1] at this
      have hbounds := PacTarget.record_crossing_bounds_of_recordLength_eq_top hT htop n
      apply (firstCrossing_eq_iff hT
        (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop n).hBL
        hBn1_mem hgood.hH0 hHle).mpr
      rw [hprev.2.2.2]
      exact hbounds
    have hmeal : (T.pacState (T.h₁ y) (n + 1)).meal = (T.recordState y (n + 1)).meal := by
      rw [pacState_succ_meal hprev.2.2.1, recordState_succ_meal_of_not_stopped T y hrecact,
        hprev.1, hprev.2.1, hfc, recordState_succ_B_of_not_stopped T y hrecact]
    rw [hrec.1, hmeal]
  have htsum_ne_top : (∑' n, f n) ≠ ⊤ := by
    rw [← htsum_eq]
    exact ne_top_of_le_ne_top (treeHeight_ne_top hT)
      ((le_iSup (fun h : I => T.pacValueENN h) _).trans
        (RoutedTree.IsGood.iSup_pacValueENN_le_treeHeight hT))
  let a : ℕ → ℝ := fun n => (f n).toReal
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => ENNReal.toReal_nonneg
  have ha_sum_le : ∀ M, ∑ n ∈ Finset.range M, a n ≤ (treeHeight T.root).toReal := by
    intro M
    have hsum_ne : (∑ n ∈ Finset.range M, f n) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun n hn => hf_ne n)
    have hle : (∑ n ∈ Finset.range M, f n) ≤ ∑' n, f n :=
      ENNReal.sum_le_tsum (Finset.range M)
    have hto := ENNReal.toReal_mono htsum_ne_top hle
    have hleft : (∑ n ∈ Finset.range M, f n).toReal = ∑ n ∈ Finset.range M, a n := by
      rw [ENNReal.toReal_sum (fun n hn => hf_ne n)]
    have htsum_le : (∑' n, f n).toReal ≤ (treeHeight T.root).toReal := by
      apply ENNReal.toReal_mono (treeHeight_ne_top hT)
      rw [← htsum_eq]
      exact (le_iSup (fun h : I => T.pacValueENN h) _).trans
        (RoutedTree.IsGood.iSup_pacValueENN_le_treeHeight hT)
    have := hto.trans htsum_le
    rwa [hleft] at this
  have hsumm : Summable a :=
    summable_of_sum_range_le (c := (treeHeight T.root).toReal) ha_nonneg
      (fun M => ha_sum_le M)
  have hpartial := hsumm.hasSum.tendsto_sum_nat
  have htsum_a : (∑' n, a n) = T.pacValue
      ⟨T.h₁ y, PacManExhaustion.h₁_mem_Icc_of_isLeaf hT
        (RecordConvergence.isLeaf_of_recordLength_eq_top hT htop)⟩ := by
    rw [RoutedTree.pacValue_def]
    have h1 : (∑' n, a n) = (∑' n, f n).toReal := by
      rw [ENNReal.tsum_toReal_eq hf_ne]
    rw [h1, ← htsum_eq]
  rw [← htsum_a]
  refine hpartial.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  rw [pacValue_recordPrefixSum_eq_sum hT htop hM]

/-- For an infinite record of `y`, every strict ancestor of `y` is eventually a strict ancestor
of the record positions. -/

private theorem eventually_recordState_strictAncestor {T : RoutedTree X} (hT : T.IsGood)
    {x y : X} (hxy : IsStrictAncestor T.root x y) (htop : T.recordLength y = ⊤) :
    ∀ᶠ M in atTop, IsStrictAncestor T.root x (T.recordState y M).B := by
  have hy_leaf := RecordConvergence.isLeaf_of_recordLength_eq_top hT htop
  have hB_tend := (RoutedTree.IsGood.isLeaf_and_tendsto_of_recordLength_eq_top hT y htop).2
  by_cases hxr : x = T.root
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    subst hxr
    simpa [RoutedTree.recordState_zero_B] using
      RecordConvergence.recordState_B_strictAncestor_of_lt hT htop (m := 0) (n := M) (by omega)
  · have hxleaf : ¬ RealTree.IsLeaf x := by
      intro hxleaf
      have hy_eq : y = x := eq_of_isLeaf_of_isAncestor_of_ne_root hxleaf hxr hxy.1
      exact hxy.2 hy_eq.symm
    have hxc : ∃ c, IsAncestor T.root x c ∧ IsStrictAncestor T.root c y ∧ IsBranchpoint c := by
      rcases RecordConvergence.branchpoint_between_or_self hT hy_leaf hxy hxleaf hxr with hxb | ⟨c, hcbr, hxc, hcy⟩
      · exact ⟨x, isAncestor_refl T.root x, hxy, hxb⟩
      · refine ⟨c, hxc.1, ⟨hcy, ?_⟩, hcbr⟩
        intro hcyeq
        exact isLeaf_not_isBranchpoint hT hy_leaf (hcyeq ▸ hcbr)
    obtain ⟨c, hxc, hcy, hcbr⟩ := hxc
    have hopen := strict_side_open hT.tree hcy
    have hy_in : y ∈ side c y \ {c} :=
      ⟨segment_subset_side hT.tree (RealTree.right_mem_segment c y), fun h => hcy.2 h.symm⟩
    have hev : ∀ᶠ M in atTop, (T.recordState y M).B ∈ side c y \ {c} :=
      hB_tend.eventually (hopen.mem_nhds hy_in)
    filter_upwards [hev] with M hMB
    set bM := (T.recordState y M).B
    have hbM_anc_y : IsAncestor T.root bM y :=
      (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop M).hBx
    have hbM_ne_c : bM ≠ c := hMB.2
    have hc_anc_bM : IsAncestor T.root c bM := by
      rcases isAncestor_total_of_ancestor hT.tree hcy.1 hbM_anc_y with hcb | hbc
      · exact hcb
      · exfalso
        have hc_seg : c ∈ RealTree.segment bM y :=
          mem_segment_of_isAncestor_chain hT.tree hbc hcy.1
        have hnot : bM ∉ side c y := by
          rw [mem_side_iff hT.tree]
          rintro (rfl | hnot)
          · exact hbM_ne_c rfl
          · exact hnot hc_seg
        exact hnot hMB.1
    refine ⟨isAncestor_trans hT.tree hxc hc_anc_bM, ?_⟩
    intro hxb
    have hcx : IsAncestor T.root c x := hxb ▸ hc_anc_bM
    exact hbM_ne_c (hxb.symm.trans (isAncestor_antisymm hT.tree hxc hcx))

/-- The deterministic Lipschitz bound for targets with infinite record. -/

private theorem recordStopsAt_outgoingTarget_and_h₁ {T : RoutedTree X} (hT : T.IsGood)
    {b : X} (hbr : IsBranchpoint b) {M : ℕ} (hstop_b : RecordStopsAt T b M) :
    RecordStopsAt T (T.outgoingTarget b) (M + 1) ∧
      T.h₁ (T.outgoingTarget b) = T.h₁ b := by
  have hy_ne_b : T.outgoingTarget b ≠ b :=
    fun hEq => (outgoingTarget_strictAncestor hT hstop_b hbr).2 hEq.symm
  have hb_anc_y : IsAncestor T.root b (T.outgoingTarget b) :=
    (outgoingTarget_strictAncestor hT hstop_b hbr).1
  have hMpos : 1 ≤ M := record_stopsAt_pos hstop_b
  set B := (T.recordState b (M - 1)).B
  set L := (T.recordState b (M - 1)).L
  have hactM : (T.recordState b (M - 1)).stopped = false := hstop_b.2 (M - 1) (by omega)
  have hMstop1 : M - 1 + 1 = M := by omega
  have hBN : (T.recordState b M).B = b := recordState_B_eq_of_stopped hstop_b.1 hstop_b.2
  have hLN : (T.recordState b M).L = T.outgoingTarget b := recordState_L_eq_outgoingTarget hstop_b
  have hmeet : meet B b L = b := by
    have hstep := recordState_succ_B_of_not_stopped T b hactM
    rw [hMstop1, hBN] at hstep
    exact hstep.symm
  have hBL : IsAncestor T.root B L :=
    (recordState_inv_of_not_stopped hT b (M - 1) hactM).hBL
  have hbL : IsAncestor T.root b L := by
    have hmem : b ∈ RealTree.segment B L := by
      rw [← hmeet]; exact meet_mem_right hT.tree B b L
    exact mem_segment_of_mem_segment_right hBL hmem
  have hbL_strict : IsStrictAncestor T.root b L := by
    refine ⟨hbL, ?_⟩
    intro hEq
    exact isLeaf_not_isBranchpoint hT
      (hEq ▸ (recordState_inv_of_not_stopped hT b (M - 1) hactM).hLleaf) hbr
  have hLnext : T.outgoingTarget b = T.Λ (oppSide T.root b L) := by
    have hstep := recordState_succ_L_eq_Λ_of_isBranchpoint T b hactM (by
      rw [hmeet]; exact hbr)
    rw [hMstop1, hLN, hmeet] at hstep
    exact hstep
  have hsideimg := hT.side_image b L hbr hbL_strict
  have hy_opp : T.outgoingTarget b ∈ oppSide T.root b L \ {b} := by
    rw [hLnext]; exact hsideimg.2.2.1
  have hy_not_side : T.outgoingTarget b ∉ side b L := by
    have h := hy_opp.1
    simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at h
    rcases h with h | ⟨_, hnot⟩
    · exact (hy_opp.2 h).elim
    · exact hnot
  have hb_seg_yL : b ∈ RealTree.segment (T.outgoingTarget b) L := by
    by_contra hnot
    exact hy_not_side ((mem_side_iff hT.tree b L (T.outgoingTarget b)).mpr (Or.inr hnot))
  have hB_anc_b : IsAncestor T.root B b :=
    (recordState_inv_of_not_stopped hT b (M - 1) hactM).hBx
  have hb_seg_By : b ∈ RealTree.segment B (T.outgoingTarget b) :=
    mem_segment_of_isAncestor_chain hT.tree hB_anc_b hb_anc_y
  have hb_seg_BL : b ∈ RealTree.segment B L := by
    rw [← hmeet]; exact meet_mem_right hT.tree B b L
  have hmeet_y : meet B (T.outgoingTarget b) L = b :=
    meet_eq_of_isAncestor_of_mem_segment hT.tree
      (by simpa [IsAncestor] using hb_seg_By)
      (by simpa [IsAncestor] using hb_seg_BL) hb_seg_yL
  -- The prefix of the record of the leaf agrees with the record of `b`.
  have hprefix := recordState_eq_of_isStrictAncestor hT hstop_b
    ⟨hb_anc_y, fun hEq => hy_ne_b hEq.symm⟩
  have hBprev : (T.recordState (T.outgoingTarget b) (M - 1)).B = B :=
    (hprefix (M - 1) (by omega)).symm ▸ rfl
  have hLprev : (T.recordState (T.outgoingTarget b) (M - 1)).L = L :=
    (hprefix (M - 1) (by omega)).symm ▸ rfl
  have hstopped_prev : (T.recordState (T.outgoingTarget b) (M - 1)).stopped = false := by
    rw [hprefix (M - 1) (by omega)]; exact hactM
  have hmeet_prev_y : meet (T.recordState (T.outgoingTarget b) (M - 1)).B
      (T.outgoingTarget b) (T.recordState (T.outgoingTarget b) (M - 1)).L = b := by
    rw [hBprev, hLprev]; exact hmeet_y
  have hyB : (T.recordState (T.outgoingTarget b) M).B = b := by
    have h := recordState_succ_B_of_not_stopped T (T.outgoingTarget b) hstopped_prev
    rw [hMstop1, hBprev, hLprev, hmeet_y] at h
    exact h
  have hyL : (T.recordState (T.outgoingTarget b) M).L = T.outgoingTarget b := by
    have h := recordState_succ_L_eq_Λ_of_isBranchpoint T (T.outgoingTarget b) hstopped_prev
      (by rw [hmeet_prev_y]; exact hbr)
    rw [hMstop1, hBprev, hLprev, hmeet_y] at h
    exact h.trans hLnext.symm
  have hyM_stopped : (T.recordState (T.outgoingTarget b) M).stopped = false := by
    have h := recordState_succ_stopped_iff T (T.outgoingTarget b) hstopped_prev
    rw [hMstop1, hBprev, hLprev, hmeet_y] at h
    cases hval : (T.recordState (T.outgoingTarget b) M).stopped with
    | false => rfl
    | true => exact (hy_ne_b (h.mp hval).symm).elim
  have hmealM : (T.recordState (T.outgoingTarget b) M).meal =
      (T.recordState b M).meal := by
    have h := recordState_succ_meal_of_not_stopped T (T.outgoingTarget b) hstopped_prev
    rw [hMstop1, hBprev, hLprev, hmeet_y] at h
    have hb : (T.recordState b M).meal = (T.ν : Measure X) (side b L) := by
      have h := recordState_succ_meal_of_not_stopped T b hactM
      rw [hMstop1, hmeet] at h
      exact h
    exact h.trans hb.symm
  have hstep2 := recordState_succ_of_mem_segment hT.tree
    (x := T.outgoingTarget b) (n := M) hyM_stopped
    (by rw [hyB, hyL]; exact RealTree.right_mem_segment b (T.outgoingTarget b))
  have hstops : RecordStopsAt T (T.outgoingTarget b) (M + 1) := by
    refine ⟨hstep2.2.1, ?_⟩
    intro k hk
    by_cases hkM : k < M
    · rw [hprefix k hkM]
      exact hstop_b.2 k hkM
    · have hkM' : k = M := by omega
      rw [hkM']
      exact hyM_stopped
  have h₁eq : T.h₁ (T.outgoingTarget b) = T.h₁ b := by
    rw [← recordPrefixSum_eq_h₁ hstops, ← recordPrefixSum_eq_h₁ hstop_b]
    dsimp only [recordPrefixSum]
    have hsum1 : (∑ n ∈ Finset.range (M + 1),
        (T.recordState (T.outgoingTarget b) (n + 1)).meal.toReal) =
        (∑ n ∈ Finset.range M,
          (T.recordState (T.outgoingTarget b) (n + 1)).meal.toReal) +
          (T.recordState (T.outgoingTarget b) (M + 1)).meal.toReal :=
      Finset.sum_range_succ _ M
    rw [hsum1, hstep2.2.2, hyL]
    have hzero : (T.ν : Measure X) (side (T.outgoingTarget b) (T.outgoingTarget b)) = 0 := by
      rw [side_self]; exact hT.no_atoms _
    rw [hzero]
    simp only [ENNReal.toReal_zero, add_zero]
    apply Finset.sum_congr rfl
    intro n hn
    have hnM : n < M := Finset.mem_range.mp hn
    by_cases hlt : n + 1 < M
    · rw [hprefix (n + 1) hlt]
    · have heq : n + 1 = M := by omega
      rw [heq]
      exact congrArg ENNReal.toReal hmealM
  exact ⟨hstops, h₁eq⟩


private theorem recordStopsAt_initialTarget_one {T : RoutedTree X} (hT : T.IsGood) :
    RecordStopsAt T T.initialTarget 1 := by
  have h := recordState_succ_of_mem_segment hT.tree (x := T.initialTarget) (n := 0)
    (by simp) (RealTree.right_mem_segment T.root T.initialTarget)
  refine ⟨h.2.1, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp

/-- The bound for the initial target `L₀`. -/

theorem pacPoint_ne_outgoingTarget {T : RoutedTree X} (hT : T.IsGood)
    {b : X} (hbr : IsBranchpoint b) {M : ℕ} (hstop_b : RecordStopsAt T b M)
    {h' : I} (hπy : T.pacPoint h' = T.outgoingTarget b) : False := by
  obtain ⟨hstop_y, h₁eq⟩ := recordStopsAt_outgoingTarget_and_h₁ hT hbr hstop_b
  have hy_leaf : RealTree.IsLeaf (T.outgoingTarget b) :=
    PacTarget.isLeaf_of_mem_targetLeaves hT
      (PacTarget.mem_targetLeaves_iff.mpr (Or.inr ⟨b, hbr, rfl⟩))
  have hy_ne_b : T.outgoingTarget b ≠ b :=
    fun hEq => (outgoingTarget_strictAncestor hT hstop_b hbr).2 hEq.symm
  have hyroot : T.outgoingTarget b ≠ T.root := by
    intro hRoot
    have hb_anc := (outgoingTarget_strictAncestor hT hstop_b hbr).1
    have hmem : b ∈ RealTree.segment T.root T.root := by
      rw [hRoot] at hb_anc
      exact hb_anc
    rw [RealTree.mem_segment_iff] at hmem
    have h0 : dist T.root b = 0 := by
      have hsym : dist b T.root = dist T.root b := dist_comm b T.root
      simp only [dist_self] at hmem
      linarith [dist_nonneg (x := T.root) (y := b)]
    have hb_eq : b = T.root := (dist_eq_zero.mp h0).symm
    exact PacManExhaustion.root_not_isBranchpoint hT (hb_eq ▸ hbr)
  have hcase := pacPoint_eq_h₁_or_h₂_of_recordStopsAt hT hstop_y hyroot hπy
  have h'val : (h' : ℝ) = T.h₁ b := by
    rcases hcase with h1 | ⟨hbr_y, _⟩
    · rw [h1, h₁eq]
    · exact (isLeaf_not_isBranchpoint hT hy_leaf hbr_y).elim
  have hI_b : T.h₁ b ∈ Icc (0 : ℝ) 1 := h₁_mem_I hT hstop_b hbr
  have h'sub : h' = (⟨T.h₁ b, hI_b⟩ : I) := Subtype.ext h'val
  have hπb : T.pacPoint ⟨T.h₁ b, hI_b⟩ = b := pacPoint_h₁_eq hT hstop_b hbr
  rw [← h'sub] at hπb
  exact hy_ne_b (hπb.symm.trans hπy).symm

/-- Strict drift growth at an infinite-record leaf follows by finite record approximation. -/

theorem driftedPacValue_lt_of_recordLength_eq_top {T : RoutedTree X} (hT : T.IsGood)
    {x y : X} (hxy : IsStrictAncestor T.root x y) (htop : T.recordLength y = ⊤)
    {h h' : I} (hπx : T.pacPoint h = x) (hπy : T.pacPoint h' = y) :
    T.driftedPacValue (T.τ x).toReal h < T.driftedPacValue (T.τ x).toReal h' := by
  have hxroot_or_nonleaf : x = T.root ∨ ¬ RealTree.IsLeaf x := by
    by_cases hxr : x = T.root
    · exact Or.inl hxr
    · right
      intro hxleaf
      have hy_eq : y = x := eq_of_isLeaf_of_isAncestor_of_ne_root hxleaf hxr hxy.1
      exact hxy.2 hy_eq.symm
  have hy_leaf : RealTree.IsLeaf y := RecordConvergence.isLeaf_of_recordLength_eq_top hT htop
  have hI_y : T.h₁ y ∈ Icc (0 : ℝ) 1 := PacManExhaustion.h₁_mem_Icc_of_isLeaf hT hy_leaf
  have h'eq : (h' : ℝ) = T.h₁ y := pacPoint_eq_h₁_of_recordLength_eq_top hT htop hπy
  have h'sub : h' = (⟨T.h₁ y, hI_y⟩ : I) := Subtype.ext h'eq
  have hS_tend : Tendsto (fun M => recordPrefixSum T y M) atTop (𝓝 (T.h₁ y)) :=
    PacTarget.recordPrefixSum_tendsto_h₁ hT htop
  have hPac_tend : Tendsto (fun M => T.pacValue
      ⟨recordPrefixSum T y M, recordPrefixSum_mem_Icc_of_recordLength_eq_top hT htop M⟩)
      atTop (𝓝 (T.pacValue h')) := by
    have ht := pacValue_recordPrefixSum_tendsto hT htop
    rwa [h'sub]
  obtain ⟨M, hxM, hM⟩ := ((eventually_recordState_strictAncestor hT hxy htop).and
    (eventually_ge_atTop (1 : ℕ))).exists
  obtain ⟨hstop_b, hprefBLM, hh1b⟩ :=
    PacTarget.recordStopsAt_recordState_of_recordLength_eq_top hT htop hM
  set b := (T.recordState y M).B
  have hbr : IsBranchpoint b :=
    (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop M).hBbranch (by omega)
  have hbnl : ¬ RealTree.IsLeaf b := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hbr
  have hI_b : T.h₁ b ∈ Icc (0 : ℝ) 1 := h₁_mem_I hT hstop_b hbr
  have hπ_b : T.pacPoint ⟨T.h₁ b, hI_b⟩ = b := pacPoint_h₁_eq hT hstop_b hbr
  have hfirst : T.driftedPacValue (T.τ x).toReal h <
      T.driftedPacValue (T.τ x).toReal ⟨T.h₁ b, hI_b⟩ :=
    driftedPacValue_lt_of_finite hT hxM hbnl hxroot_or_nonleaf hπx hπ_b
  have hD_tend : Tendsto (fun N => T.driftedPacValue (T.τ b).toReal
      ⟨recordPrefixSum T y N, recordPrefixSum_mem_Icc_of_recordLength_eq_top hT htop N⟩)
      atTop (𝓝 (T.driftedPacValue (T.τ b).toReal h')) := by
    have ht := hPac_tend.sub (hS_tend.const_mul (T.τ b).toReal)
    simpa only [RoutedTree.driftedPacValue, ← h'eq] using ht
  have hsecond : T.driftedPacValue (T.τ b).toReal ⟨T.h₁ b, hI_b⟩ ≤
      T.driftedPacValue (T.τ b).toReal h' := by
    apply ge_of_tendsto hD_tend
    filter_upwards [eventually_ge_atTop (M + 1)] with N hN
    obtain ⟨hstop_c, hprefCLM, hh1c⟩ :=
      PacTarget.recordStopsAt_recordState_of_recordLength_eq_top hT htop (by omega : 1 ≤ N)
    set c := (T.recordState y N).B
    have hcr : IsBranchpoint c :=
      (RecordConvergence.recordState_inv_of_recordLength_eq_top hT htop N).hBbranch (by omega)
    have hcnl : ¬ RealTree.IsLeaf c := fun hleaf => isLeaf_not_isBranchpoint hT hleaf hcr
    have hI_c : T.h₁ c ∈ Icc (0 : ℝ) 1 := h₁_mem_I hT hstop_c hcr
    have hπ_c : T.pacPoint ⟨T.h₁ c, hI_c⟩ = c := pacPoint_h₁_eq hT hstop_c hcr
    have hbc : IsStrictAncestor T.root b c :=
      RecordConvergence.recordState_B_strictAncestor_of_lt hT htop (by omega)
    have hlt := driftedPacValue_lt_of_finite hT hbc hcnl (Or.inr hbnl) hπ_b hπ_c
    have hsub : (⟨recordPrefixSum T y N,
        recordPrefixSum_mem_Icc_of_recordLength_eq_top hT htop N⟩ : I) = ⟨T.h₁ c, hI_c⟩ :=
      Subtype.ext hh1c.symm
    rw [hsub]
    exact hlt.le
  have happetite : T.h₁ b ≤ (h' : ℝ) := by
    rw [hh1b, h'eq]
    exact (PacTarget.recordPrefixSum_lt_h₁ hT htop M).le
  have hτle : (T.τ x).toReal ≤ (T.τ b).toReal := by
    exact ENNReal.toReal_mono (hT.finite_clock b hbnl) (hT.clock_mono x b hxM.1)
  have hprod : 0 ≤ ((T.τ b).toReal - (T.τ x).toReal) * ((h' : ℝ) - T.h₁ b) :=
    mul_nonneg (sub_nonneg.mpr hτle) (sub_nonneg.mpr happetite)
  have hb_le : T.driftedPacValue (T.τ x).toReal ⟨T.h₁ b, hI_b⟩ ≤
      T.driftedPacValue (T.τ x).toReal h' := by
    simp only [RoutedTree.driftedPacValue] at hsecond ⊢
    nlinarith
  exact hfirst.trans_le hb_le

/-- Positive appetite cannot have the initial target as its Pac-Man endpoint. -/

theorem eq_zero_of_pacPoint_eq_initialTarget {T : RoutedTree X} (hT : T.IsGood)
    {h : I} (hπ : T.pacPoint h = T.initialTarget) : (h : ℝ) = 0 := by
  have hcase := pacPoint_eq_h₁_or_h₂_of_recordStopsAt hT (recordStopsAt_initialTarget_one hT)
    hT.initialTarget_leaf.2 hπ
  rcases hcase with h1 | ⟨hbr, _⟩
  · rw [h1, h₁_initialTarget hT]
  · exact (isLeaf_not_isBranchpoint hT hT.initialTarget_leaf.1 hbr).elim


end PacDriftStrict

/-- **Lemma 3.12** (`lem:Ft`), deterministic form on a good routed tree. -/
theorem RoutedTree.IsGood.driftedPacValue_lt {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : RoutedTree X} (hT : T.IsGood) :
    ∀ x y, IsStrictAncestor T.root x y → ∀ h h' : I, T.pacPoint h = x → T.pacPoint h' = y →
      0 < (h' : ℝ) →
        T.driftedPacValue (T.τ x).toReal h < T.driftedPacValue (T.τ x).toReal h' := by
  intro x y hxy h h' hπx hπy hh'
  have hxroot_or_nonleaf : x = T.root ∨ ¬ RealTree.IsLeaf x := by
    by_cases hxr : x = T.root
    · exact Or.inl hxr
    · right
      intro hxleaf
      have hy_eq : y = x := PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hxleaf hxr hxy.1
      exact hxy.2 hy_eq.symm
  by_cases hy_leaf : RealTree.IsLeaf y
  · have hy_ne_root : y ≠ T.root := by
      intro hRoot
      have hxmem : x ∈ RealTree.segment T.root T.root := by
        rw [hRoot] at hxy
        exact hxy.1
      rw [RealTree.mem_segment_iff] at hxmem
      have h0 : dist T.root x = 0 := by
        have hsym : dist x T.root = dist T.root x := dist_comm x T.root
        simp only [dist_self] at hxmem
        linarith [dist_nonneg (x := T.root) (y := x)]
      have hxroot : x = T.root := (dist_eq_zero.mp h0).symm
      exact hxy.2 (hxroot.trans hRoot.symm)
    by_cases htop : T.recordLength y = ⊤
    · exact PacDriftStrict.driftedPacValue_lt_of_recordLength_eq_top hT hxy htop hπx hπy
    · have hymem : y ∈ T.targetLeaves :=
        PacTarget.mem_targetLeaves_of_isLeaf_of_ne_root_of_recordLength_ne_top hT hy_leaf hy_ne_root htop
      rcases PacTarget.mem_targetLeaves_iff.mp hymem with hyL0 | ⟨b, hbr, hbout⟩
      · rw [hyL0] at hπy
        have hzero := PacDriftStrict.eq_zero_of_pacPoint_eq_initialTarget hT hπy
        linarith
      · obtain ⟨M, hstop_b⟩ := PacManRecord.exists_recordStopsAt_of_isBranchpoint hT hbr
        have hπout : T.pacPoint h' = T.outgoingTarget b := by
          rw [hbout]
          exact hπy
        exact (PacDriftStrict.pacPoint_ne_outgoingTarget hT hbr hstop_b hπout).elim
  · exact PacDriftStrict.driftedPacValue_lt_of_finite hT hxy hy_leaf hxroot_or_nonleaf hπx hπy

end AdditiveCoalescentCoupling
