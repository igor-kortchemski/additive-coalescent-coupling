module

public import AdditiveCoalescentCoupling.Nodes.CutRecordsLeaf

/-!
# Orientation of the meals of a positive label (Proposition 3.18)

The natural indices `i, j` stand for the paper's positive labels `i + 1, j + 1`.
`Earlier f u p j i` is the paper's `j ◁ i`. Its witness is the first cut on the
connecting arc, on the root-to-`i` arc outside the root-to-`j` arc.
`separation f u p (i + 1) (j + 1)` is the extended nonnegative time `tᵢⱼ`.

`mealSide T x k` is `A_{k+1}`, the side at `B_{k+1}` containing the incoming
target `L_k`. Its measure is the corresponding record meal. `mealTime T x k`
is `s_{k+1} = τ(B_{k+1})`. For the positive-label runs used below every step
is active and occurs at a strict ancestor of the destination.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.RecordOrientation

open CutRecords CutUniqueness

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "S" => RealTree.segment

/-- The first cut separating the pair is on the arm towards label `i + 1`. -/
def Earlier (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) (j i : ℕ) : Prop :=
  ∃ c, IsFirstCut f u p (crtMark f u (i + 1)) (crtMark f u (j + 1)) c ∧
    c ∈ RealTree.segment (crtMark f u 0) (crtMark f u (i + 1)) \
      RealTree.segment (crtMark f u 0) (crtMark f u (j + 1))

/-- The eaten side of step `k + 1` of an infinite record run. -/
noncomputable def mealSide {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : RoutedTree Z) (x : Z) (k : ℕ) : Set Z :=
  side (R.recordState x (k + 1)).B (R.recordState x k).L

/-- The clock of step `k + 1` of an infinite record run. -/
noncomputable def mealTime {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : RoutedTree Z) (x : Z) (k : ℕ) : ℝ≥0∞ :=
  R.τ (R.recordState x (k + 1)).B

local notation "B[" i "," n "]" => RoutedTree.RecordState.B (RoutedTree.recordState T (L (i + 1)) n)
local notation "Q[" i "," n "]" => RoutedTree.RecordState.L (RoutedTree.recordState T (L (i + 1)) n)
local notation "c[" i "," k "]" => branchCut f u p (B[i, k + 1])

private theorem root_clock (h : BridgeData f u p) : (T).τ r = 0 := by
  change clock r ((T).ν : Measure Y) r = 0
  unfold clock
  have hz := RealTree.lengthMeasure_segment
    (RootedSampledReconstruction.fourPoint_of_isRealTree h.tree) (h.tree r r).1
  rw [dist_self, ENNReal.ofReal_zero] at hz
  exact setLIntegral_measure_zero _ _ hz

private theorem label_ne_root (h : BridgeData f u p) (ha : ArcGood f u p)
    (i : ℕ) : L (i + 1) ≠ r := by
  intro hi
  have ht := clock_positive_label_eq_top h ha i
  rw [hi, root_clock h] at ht
  exact ENNReal.zero_ne_top ht

private theorem nonleaf_of_branch (h : BridgeData f u p) {b : Y}
    (hb : IsBranchpoint b) : ¬ RealTree.IsLeaf b := by
  have : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  intro hl
  have hd : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [(isLeaf_iff_degree_eq_one h.tree b).mp hl] at hd
  norm_num at hd

private theorem meal_branch (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) : IsBranchpoint B[i, k + 1] := by
  rcases (record_invariant_leaf h ha i
    (recordState_stopped_false_leaf h ha i h0 (k + 1))).2.2.2 with he | hb
  · omega
  · exact hb.1

private theorem meal_meet_target (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) :
    B[i, k + 1] = meet r (L (i + 1)) Q[i, k] := by
  have hs := recordState_stopped_false_leaf h ha i h0 k
  have hi := record_invariant_leaf h ha i hs
  rw [PacManRecord.recordState_succ_B_of_not_stopped _ _ hs,
    meet_rebase h.tree hi.1 hi.2.2.1.1]

private theorem first_record_hit (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) :
    IsFirstCut f u p (U 0) (U (i + 1)) c[i, 0] ∧
      FirstHit f u p (S (U 0) (U (i + 1))) (mealTime T (L (i + 1)) 0).toReal := by
  -- An interior destination above the first meet has the same first record as the leaf.
  let b := meet r (L (i + 1)) (L 0)
  have hb : b ≠ L (i + 1) := by
    intro he
    have hm : IsAncestor r (L (i + 1)) (L 0) := he ▸ meet_le_right h.tree r _ _
    exact h0 (PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root
      (isLeaf_positive_label h ha i) (label_ne_root h ha i) hm)
  obtain ⟨z, hz, hzb, hzi⟩ := PacManCrossing.exists_midpoint_between h.tree hb
  have hzi' : IsStrictAncestor r z (L (i + 1)) :=
    ⟨segment_suffix h.tree (meet_le_left h.tree r _ (L 0)) hz, hzi⟩
  have hbz : IsStrictAncestor r b z :=
    ⟨PacManCrossing.mem_segment_of_mem_segment_left_of_mid
      (meet_le_left h.tree r _ (L 0)) hz, hzb.symm⟩
  have hm : meet r z (L 0) = b := by
    rw [meet_comm h.tree r z]
    have hb' : meet r (L 0) (L (i + 1)) = b := meet_comm h.tree _ _ _
    have hz' : meet r (L (i + 1)) z = z := (meet_eq_right_iff h.tree _ _ _).mpr hzi'.1
    have hab : IsStrictAncestor r (meet r (L 0) (L (i + 1)))
        (meet r (L (i + 1)) z) := by simpa only [hb', hz'] using hbz
    exact (meet_eq_of_meet_lt h.tree hab).trans hb'
  have hzrun : ((T).recordState z 1).stopped = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hs
    have he := (PacManRecord.recordState_succ_stopped_iff T z (n := 0) rfl).mp hs
    change meet r z (L 0) = z at he
    exact hzb (he.symm.trans hm)
  have hBz : ((T).recordState z 1).B = b := by
    rw [PacManRecord.recordState_succ_B_of_not_stopped T z (n := 0) rfl]
    exact hm
  have hBi : B[i, (0 + 1)] = b := meal_meet_target h ha h0 0
  have hh := record_first_cut h ha (fun hleaf => (hleaf b _ hz).elim hzb hzi) hzi' hzrun
  rw [hBz] at hh
  simpa only [mealTime, hBi] using hh

private theorem meal_target_strict (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) :
    IsStrictAncestor r B[i, k + 1] Q[i, k] := by
  refine ⟨?_, ?_⟩
  · rw [meal_meet_target h ha h0 k]
    exact meet_le_right h.tree r _ _
  · intro he
    have hl := (record_invariant_leaf h ha i
      (recordState_stopped_false_leaf h ha i h0 k)).2.1
    exact nonleaf_of_branch h (meal_branch h ha h0 k) (he ▸ hl)

private theorem meal_pair (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) :
    GenuineSide f u p B[i, k + 1] (mealSide T (L (i + 1)) k) ∧
      L (i + 1) ∈ descendants r B[i, k + 1] \ mealSide T (L (i + 1)) k := by
  have hb := meal_branch h ha h0 k
  have hq := meal_target_strict h ha h0 k
  have hi := (record_invariant_leaf h ha i
    (recordState_stopped_false_leaf h ha i h0 (k + 1))).1
  refine ⟨⟨hb, _, hq, Or.inl rfl⟩, hi, ?_⟩
  intro hiA
  rcases (mem_side_iff h.tree _ _ _).mp hiA with he | hn
  · exact nonleaf_of_branch h hb (he ▸ isLeaf_positive_label h ha i)
  · apply hn
    rw [meal_meet_target h ha h0 k]
    exact meet_mem_segment_xy h.tree r _ _

private theorem meal_descendant (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) :
    mealSide T (L (i + 1)) k ⊆ descendants r B[i, k + 1] :=
  (genuineSide_base h (meal_pair h ha h0 k).1).2.1

private theorem meal_mem_iff_meet (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) :
    L (j + 1) ∈ mealSide T (L (i + 1)) k ↔
      meet r (L (i + 1)) (L (j + 1)) = B[i, k + 1] := by
  obtain ⟨hA, hi⟩ := meal_pair h ha h0 k
  have hb := meal_branch h ha h0 k
  have hjb : L (j + 1) ≠ B[i, k + 1] :=
    fun he => nonleaf_of_branch h hb (he ▸ isLeaf_positive_label h ha j)
  constructor
  · intro hj
    rw [meet_comm h.tree]
    exact (crosses_meet h hA (i := j) (j := i) ⟨⟨hj, hjb⟩, hi⟩).1
  · intro hm
    have hj : IsStrictAncestor r B[i, k + 1] (L (j + 1)) :=
      ⟨hm ▸ meet_le_right h.tree r _ _, hjb.symm⟩
    have hi' : IsStrictAncestor r B[i, k + 1] (L (i + 1)) :=
      ⟨hi.1, by
        intro he
        apply nonleaf_of_branch h hb
        rw [he]
        exact isLeaf_positive_label h ha i⟩
    have hbr : B[i, k + 1] ≠ r := by
      intro he
      have hd : (3 : ℕ∞) ≤ RealTree.degree B[i, k + 1] := hb
      rw [he, h.root_degree] at hd
      norm_num at hd
    have hrest := oppSide_eq_side h.tree h.binary hbr hb
      (meal_target_strict h ha h0 k) hi' hi.2
    by_contra hnot
    have hj' : L (j + 1) ∈ oppSide r B[i, k + 1] Q[i, k] :=
      Or.inr ⟨hj.1, hnot⟩
    rw [hrest] at hj'
    exact ((same_side_iff h.tree hi' hj).mp hj').2 hm.symm

/-- At each step of the positive-label run the record meal is the mass of its eaten side. -/
theorem record_meal_eq_measure_mealSide (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) :
    ((T).recordState (L (i + 1)) (k + 1)).meal =
      ((T).ν : Measure Y) (mealSide T (L (i + 1)) k) := by
  have hs := recordState_stopped_false_leaf h ha i h0 k
  rw [mealSide, PacManRecord.recordState_succ_B_of_not_stopped _ _ hs]
  exact PacManRecord.recordState_succ_meal_of_not_stopped _ _ hs

private theorem meal_clock_ne_top (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) : mealTime T (L (i + 1)) k ≠ ⊤ :=
  h.finite_clock _ (nonleaf_of_branch h (meal_branch h ha h0 k))

private theorem meal_cut_mem (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ) :
    c[i, k] ∈ S (U 0) (U (i + 1)) ∩ K (mealTime T (L (i + 1)) k).toReal := by
  refine ⟨?_, branchCut_mem_cutSet h ha (meal_branch h ha h0 k)⟩
  induction k with
  | zero => exact (first_record_hit h ha h0).1.1
  | succ k ih =>
    have hs := recordState_stopped_false_leaf h ha i h0 (k + 2)
    have hc := (record_successive_cut_leaf h ha hs).1.1
    rw [RealTree.segment_comm] at hc
    exact segment_suffix (Coding.isRealTree (codedExcursion f)) ih hc

private theorem meal_clock_cofinal (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    ∃ k, t ≤ mealTime T (L (i + 1)) k := by
  by_contra! hbounded
  obtain ⟨N, hN⟩ := exists_nat_gt t.toReal
  have hfin : (S (U 0) (U (i + 1)) ∩ K N).Finite := by
    refine ((ha.finite 0 (i + 1) N).image Prod.snd).subset ?_
    rintro z ⟨hz, hzK⟩
    obtain ⟨s, hs, hatom⟩ := (mem_cutSet_iff_atom f u p (N : ℝ) z).mp hzK
    exact ⟨(s, z), ⟨⟨by simpa using hs, hz⟩, hatom⟩, rfl⟩
  -- An infinite run cannot fit inside a finite set of cuts on the sampled arc.
  have hinj : Function.Injective (fun k : ℕ => c[i, k]) := by
    have hanti : StrictAnti (fun k : ℕ => dist (U (i + 1)) c[i, k]) := by
      apply strictAnti_nat_of_succ_lt
      intro k
      have hs := recordState_stopped_false_leaf h ha i h0 (k + 2)
      obtain ⟨hm, hne⟩ := (record_successive_cut_leaf h ha hs).1
      have hd := RealTree.mem_segment_iff.mp hm
      have hpos : 0 < dist c[i, (k + 1)] c[i, k] := dist_pos.mpr hne
      linarith
    intro a b hab
    exact hanti.injective (congrArg (dist (U (i + 1))) hab)
  apply (Set.infinite_range_of_injective hinj)
  apply hfin.subset
  rintro z ⟨k, rfl⟩
  obtain ⟨hk, hkK⟩ := meal_cut_mem h ha h0 k
  exact ⟨hk, cutSet_mono f u p
    ((ENNReal.toReal_mono ht (hbounded k).le).trans hN.le) hkK⟩

private theorem pair_crosses (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (hne : L (i + 1) ≠ L (j + 1)) :
    let b := meet r (L (i + 1)) (L (j + 1))
    GenuineSide f u p b (side b (L (i + 1))) ∧
      Crosses f u p b (side b (L (i + 1))) i j := by
  dsimp only
  have hi := isLeaf_positive_label h ha i
  have hj := isLeaf_positive_label h ha j
  have hir := label_ne_root h ha i
  have hjr := label_ne_root h ha j
  have hin : ¬ IsAncestor r (L (i + 1)) (L (j + 1)) :=
    fun hanc => hne (PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hi hir hanc).symm
  have hjn : ¬ IsAncestor r (L (j + 1)) (L (i + 1)) :=
    fun hanc => hne (PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hj hjr hanc)
  have : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  have hr := (isLeaf_iff_degree_eq_one h.tree r).mpr h.root_degree
  obtain ⟨hbi, _, hjout, _⟩ := meet_strictAncestors_of_not_isAncestor h.tree hin hjn
  have hb := meet_branch_of_not_isAncestor_of_isLeaf h.tree hr hir hjr hin hjn
  refine ⟨⟨hb, _, hbi, Or.inl rfl⟩, ⟨?_, hbi.2.symm⟩, hjout⟩
  rw [side]
  exact Or.inr (mem_connectedComponentIn (by simpa using hbi.2.symm))

private theorem same_clock_same_branch (h : BridgeData f u p)
    {b d x : Y} (hb : IsBranchpoint b) (hd : IsBranchpoint d)
    (hbx : IsAncestor r b x) (hdx : IsAncestor r d x) (he : (T).τ b = (T).τ d) : b = d := by
  by_contra hne
  rcases isAncestor_total_of_ancestor h.tree hbx hdx with hbd | hdb
  · exact (ne_of_lt (h.clock_strict _ _ ⟨hbd, hne⟩ (nonleaf_of_branch h hd))) he
  · exact (ne_of_lt (h.clock_strict _ _ ⟨hdb, Ne.symm hne⟩ (nonleaf_of_branch h hb))) he.symm

/-- A label in an eaten side separates from the destination at the time of that meal. -/
theorem separation_eq_mealTime_of_mem (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) (hij : i ≠ j) {k : ℕ}
    (hj : L (j + 1) ∈ mealSide T (L (i + 1)) k) :
    separation f u p (i + 1) (j + 1) = mealTime T (L (i + 1)) k := by
  rw [mealTime, ← (meal_mem_iff_meet h ha h0 k).mp hj, h.pair_clock i j hij]


private theorem distinct_cutLabels_of_earlier (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (hij : i ≠ j) (he : Earlier f u p j i) :
    L (i + 1) ≠ L (j + 1) := by
  obtain ⟨c, _, hci, hcj⟩ := he
  have hU : U (i + 1) ≠ U (j + 1) := fun hu => hcj (hu ▸ hci)
  obtain ⟨n, z, hz, hzK⟩ := ha.hit (i + 1) (j + 1) _ _
    (RealTree.left_mem_segment _ _) (RealTree.right_mem_segment _ _) hU
  have hle := (arc_hits_iff f u p h.first_sep (i + 1) (j + 1) (Nat.cast_nonneg n)).mp
    ⟨z, (RealTree.mem_openSegment_iff.mp hz).1, hzK⟩
  intro hl
  rw [← h.pair_clock i j hij, hl, meet_self h.tree, clock_positive_label_eq_top h ha] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

private theorem exists_meal_of_earlier (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) (hij : i ≠ j) (he : Earlier f u p j i) :
    ∃ k, L (j + 1) ∈ mealSide T (L (i + 1)) k := by
  obtain ⟨hA, hcross⟩ := pair_crosses h ha (distinct_cutLabels_of_earlier h ha hij he)
  obtain ⟨c, hc, hci, hcj⟩ := he
  let m := meet r (L (i + 1)) (L (j + 1))
  let t := (T).τ m
  have hhit := (crossing_firstHit h ha hA hcross hc).1
  have hcK : c ∈ K t.toReal := hc.2 _ ((hhit.2 _).mpr le_rfl)
  have ht : t ≠ ⊤ := h.finite_clock m (nonleaf_of_branch h hA.1)
  have hex := meal_clock_cofinal h ha h0 t ht
  classical
  let k := Nat.find hex
  have hk : t ≤ mealTime T (L (i + 1)) k := Nat.find_spec hex
  have hle : (mealTime T (L (i + 1)) k).toReal ≤ t.toReal := by
    dsimp only [k]
    generalize hfind : Nat.find hex = n
    cases n with
    | zero => exact ((first_record_hit h ha h0).2.2 _).mp ⟨c, hci, hcK⟩
    | succ l =>
      have hlt : mealTime T (L (i + 1)) l < t :=
        not_le.mp (Nat.find_min hex (show l < Nat.find hex from hfind.symm ▸ Nat.lt_succ_self l))
      obtain ⟨hl, hlK⟩ := meal_cut_mem h ha h0 l
      let htree := Coding.isRealTree (codedExcursion f)
      -- Before separation the preceding cut lies on the shared part of the root arcs.
      have hlj : c[i, l] ∈ S (U 0) (U (j + 1)) := by
        rcases segment_subset_union htree (U 0) (U (i + 1)) (U (j + 1)) hl with hj | hpair
        · exact hj
        · rw [RealTree.segment_comm] at hpair
          exact (not_lt_of_ge ((hhit.2 _).mp ⟨_, hpair, hlK⟩)
            ((ENNReal.toReal_lt_toReal (meal_clock_ne_top h ha h0 l) ht).mpr hlt)).elim
      have hcs : c ∈ S (U (i + 1)) c[i, l] \ {c[i, l]} := by
        have hn : c ∉ S (U 0) c[i, l] := fun hp => hcj (segment_prefix htree hlj hp)
        rw [segment_split htree hl] at hci
        refine ⟨?_, ?_⟩
        · rw [RealTree.segment_comm]
          exact hci.resolve_left hn
        · intro hm
          exact hcj ((Set.mem_singleton_iff.mp hm).symm ▸ hlj)
      have hs := recordState_stopped_false_leaf h ha i h0 (l + 2)
      exact ((record_successive_cut_leaf h ha hs).2.1.2 _).mp ⟨c, hcs, hcK⟩
  have heq : mealTime T (L (i + 1)) k = t :=
    le_antisymm ((ENNReal.toReal_le_toReal (meal_clock_ne_top h ha h0 k) ht).mp hle) hk
  have hb : B[i, k + 1] = m := same_clock_same_branch h (meal_branch h ha h0 k) hA.1
    (record_invariant_leaf h ha i (recordState_stopped_false_leaf h ha i h0 (k + 1))).1
    (meet_le_left h.tree r _ _) heq
  exact ⟨k, (meal_mem_iff_meet h ha h0 k).mpr hb.symm⟩

private theorem first_meal_root_arc_clean (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) (hj : L (j + 1) ∈ mealSide T (L (i + 1)) 0)
    (hc : IsFirstCut f u p (U (j + 1)) (U (i + 1)) c[i, 0]) :
    Disjoint (S (U 0) (U (j + 1))) (K (mealTime T (L (i + 1)) 0).toReal) := by
  obtain ⟨hA, hi⟩ := meal_pair h ha h0 0
  have hq : IsStrictAncestor r B[i, 1] (L 0) := meal_target_strict h ha h0 0
  have hjb : L (j + 1) ≠ B[i, 1] := fun he =>
    nonleaf_of_branch h hA.1 (he ▸ isLeaf_positive_label h ha j)
  have hcross : Crosses f u p B[i, 1] (mealSide T (L (i + 1)) 0) j i :=
    ⟨⟨hj, hjb⟩, hi⟩
  have hmem : L 0 ∈ side B[i, 1] (L 0) \ {B[i, 1]} := by
    refine ⟨?_, hq.2.symm⟩
    rw [side]
    exact Or.inr (mem_connectedComponentIn (by simpa using hq.2.symm))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (strict_side_open h.tree hq) _ hmem
  obtain ⟨N, hN⟩ := exists_nat_gt (mealTime T (L (i + 1)) 0).toReal
  obtain ⟨k, hkclean, hkdist⟩ := exists_positive_proxy h ha 0 N hε
  have hk : L (k + 1) ∈ mealSide T (L (i + 1)) 0 \ {B[i, 1]} :=
    hball (by simpa only [Metric.mem_ball, dist_comm] using hkdist)
  have hkclean' := (side_label_iff_disjoint h ha hA hcross hc k).mp hk
  refine Set.disjoint_left.mpr fun z hz hzK => ?_
  rcases segment_subset_union (Coding.isRealTree (codedExcursion f))
      (U 0) (U (j + 1)) (U (k + 1)) hz with hz0 | hzj
  · exact Set.disjoint_left.mp hkclean hz0 (cutSet_mono f u p hN.le hzK)
  · rw [RealTree.segment_comm] at hzj
    exact Set.disjoint_left.mp hkclean' hzj hzK

private theorem later_meal_attachment_clean (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) (k : ℕ)
    (hj : L (j + 1) ∈ mealSide T (L (i + 1)) (k + 1)) :
    Disjoint (S (U (j + 1)) c[i, k] \ {c[i, k]})
      (K (mealTime T (L (i + 1)) (k + 1)).toReal) := by
  let b := B[i, k + 1]
  let d := B[i, k + 2]
  let q := Q[i, k + 1]
  let A := oppSide r b Q[i, k]
  have hb : IsBranchpoint b := meal_branch h ha h0 k
  have hd : IsBranchpoint d := meal_branch h ha h0 (k + 1)
  have hbne : b ≠ r := by
    intro he
    have hh : (3 : ℕ∞) ≤ RealTree.degree b := hb
    rw [he, h.root_degree] at hh
    norm_num at hh
  have hsb := recordState_stopped_false_leaf h ha i h0 (k + 1)
  have hsi := recordState_stopped_false_leaf h ha i h0 (k + 2)
  have hbi := (record_invariant_leaf h ha i hsb).1
  have hdi := (record_invariant_leaf h ha i hsi).1
  have hbi' : IsStrictAncestor r b (L (i + 1)) :=
    ⟨hbi, by
      intro he
      apply nonleaf_of_branch h hb
      rw [he]
      exact isLeaf_positive_label h ha i⟩
  have hA : GenuineSide f u p b A := ⟨hb, _, meal_target_strict h ha h0 k, Or.inr rfl⟩
  have hAeq : A = side b (L (i + 1)) :=
    oppSide_eq_side h.tree h.binary hbne hb (meal_target_strict h ha h0 k)
      hbi' (meal_pair h ha h0 k).2.2
  have hbd : IsStrictAncestor r b d := by
    refine ⟨?_, ?_⟩
    · have hdm : d ∈ S b (L (i + 1)) := by
        change B[i, k + 1 + 1] ∈ S b (L (i + 1))
        rw [PacManRecord.recordState_succ_B_of_not_stopped _ _ hsb]
        exact meet_mem_left h.tree _ _ _
      exact PacManCrossing.mem_segment_of_mem_segment_left_of_mid hbi hdm
    · exact fun he => (ne_of_lt (record_successive_cut_leaf h ha hsi).2.2) (congrArg (T).τ he)
  have hjdesc := meal_descendant h ha h0 (k + 1) hj
  have hjA : L (j + 1) ∈ A \ {b} := by
    rw [hAeq]
    refine ⟨PacManCrossing.descendants_subset_side_of_isStrictAncestor h.tree hbd hdi hjdesc, ?_⟩
    intro he
    apply nonleaf_of_branch h hb
    rw [← Set.mem_singleton_iff.mp he]
    exact isLeaf_positive_label h ha j
  have hq : q = cutSideImage f u p A := by
    have hs := recordState_stopped_false_leaf h ha i h0 k
    have hbm : IsBranchpoint (meet B[i, k] (L (i + 1)) Q[i, k]) := by
      rw [← PacManRecord.recordState_succ_B_of_not_stopped _ _ hs]
      exact hb
    have hq' := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint (T) _ hs hbm
    rw [← PacManRecord.recordState_succ_B_of_not_stopped _ _ hs] at hq'
    exact hq'
  obtain ⟨a, a', ha'⟩ := exists_crosses h ha hA
  have ham := (crosses_meet h hA ha').1
  have hane : L (a + 1) ≠ L (a' + 1) :=
    fun he => ha'.2.2 (he ▸ ha'.1.1)
  have hcut := branchCut_spec h ha hb hane ham
  obtain ⟨z, hz, hzunique⟩ := existsUnique_isSideImage h ha hA
  have hqimg : IsSideImage f u p A q := by
    rw [hq, cutSideImage_eq_of_unique' hz hzunique]
    exact hz
  -- The meet with the current target gives the first hit from the previous attachment to j.
  have hlim := (isSideImage_iff_survivorLimit h ha hA ha' hcut q).mp hqimg
  obtain ⟨s, _, hms, hfirst⟩ := survivorLimit_meet h ha hA ha' hcut hlim hjA
  have hdq := meal_target_strict h ha h0 (k + 1)
  have hdj : IsStrictAncestor r d (L (j + 1)) :=
    ⟨hjdesc, by
      intro he
      apply nonleaf_of_branch h hd
      rw [he]
      exact isLeaf_positive_label h ha j⟩
  have hdm := (same_side_iff h.tree hdq hdj).mp hj
  let m := meet r (L (j + 1)) q
  rw [meet_comm h.tree] at hdm
  have hnonleaf : ¬ RealTree.IsLeaf m := by
    intro hl
    rcases hl r (L (j + 1)) (meet_le_left h.tree r _ _) with hr | he
    · have hdm' : IsAncestor r d m := hdm.1
      rw [hr] at hdm'
      have hdr := isAncestor_antisymm h.tree hdm' (RealTree.left_mem_segment r d)
      exact hdm.2 (hdr.trans hr.symm)
    · have htop : (T).τ m = ⊤ := by rw [he, clock_positive_label_eq_top h ha]
      exact ENNReal.ofReal_ne_top (hms.symm.trans htop)
  have hlt := h.clock_strict _ _ hdm hnonleaf
  have hslt : (mealTime T (L (i + 1)) (k + 1)).toReal < s := by
    change (T).τ d < (T).τ m at hlt
    rw [hms] at hlt
    have hreal := (ENNReal.toReal_lt_toReal (meal_clock_ne_top h ha h0 (k + 1))
      ENNReal.ofReal_ne_top).mpr hlt
    simpa only [ENNReal.toReal_ofReal hfirst.1] using hreal
  exact Set.disjoint_left.mpr fun x hx hxK => (not_le_of_gt hslt) ((hfirst.2 _).mp ⟨x, hx, hxK⟩)

private theorem earlier_of_mem_meal (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) {k : ℕ}
    (hj : L (j + 1) ∈ mealSide T (L (i + 1)) k) : Earlier f u p j i := by
  have hne : L (i + 1) ≠ L (j + 1) := fun he => (meal_pair h ha h0 k).2.2 (he.symm ▸ hj)
  have hm := (meal_mem_iff_meet h ha h0 k).mp hj
  have hc := branchCut_spec h ha (meal_branch h ha h0 k) hne hm
  obtain ⟨hci, hcK⟩ := meal_cut_mem h ha h0 k
  refine ⟨c[i, k], hc, hci, ?_⟩
  intro hcj
  cases k with
  | zero =>
    have hrev : IsFirstCut f u p (U (j + 1)) (U (i + 1)) c[i, 0] := by
      unfold IsFirstCut at *
      simpa only [RealTree.segment_comm (U (j + 1)) (U (i + 1))] using hc
    exact Set.disjoint_left.mp (first_meal_root_arc_clean h ha h0 hj hrev) hcj hcK
  | succ k =>
    have hs := recordState_stopped_false_leaf h ha i h0 (k + 2)
    obtain ⟨hcseg, hcne⟩ := (record_successive_cut_leaf h ha hs).1
    rcases segment_subset_union (Coding.isRealTree (codedExcursion f))
        (U 0) (U (j + 1)) c[i, k] hcj with hpre | hpost
    · have hp := RealTree.mem_segment_iff.mp hpre
      have hprev := RealTree.mem_segment_iff.mp (meal_cut_mem h ha h0 k).1
      have hcur := RealTree.mem_segment_iff.mp hci
      have hstep := RealTree.mem_segment_iff.mp hcseg
      have hpos : 0 < dist c[i, (k + 1)] c[i, k] := dist_pos.mpr hcne
      rw [dist_comm (U (i + 1)) c[i, (k + 1)], dist_comm (U (i + 1)) c[i, k]] at hstep
      linarith only [hp, hprev, hcur, hstep, hpos]
    · rw [RealTree.segment_comm] at hpost
      exact Set.disjoint_left.mp (later_meal_attachment_clean h ha h0 k hj) ⟨hpost, hcne⟩ hcK

/-- A positive label contributes to at most one meal of the destination's record run. -/
theorem record_meal_index_unique (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) (hij : i ≠ j) {k l : ℕ}
    (hk : L (j + 1) ∈ mealSide T (L (i + 1)) k)
    (hl : L (j + 1) ∈ mealSide T (L (i + 1)) l) : k = l := by
  have hmono : StrictMono (mealTime T (L (i + 1))) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (record_successive_cut_leaf h ha
      (recordState_stopped_false_leaf h ha i h0 (n + 2))).2.2
  exact hmono.injective ((separation_eq_mealTime_of_mem h ha h0 hij hk).symm.trans
    (separation_eq_mealTime_of_mem h ha h0 hij hl))

/-- Global root orientation is equivalent to membership in an actual record meal of the
destination label. -/
theorem earlier_iff_record_meal (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (h0 : L 0 ≠ L (i + 1)) (hij : i ≠ j) :
    Earlier f u p j i ↔ ∃ k, L (j + 1) ∈ mealSide T (L (i + 1)) k :=
  ⟨exists_meal_of_earlier h ha h0 hij, fun ⟨_, hk⟩ => earlier_of_mem_meal h ha h0 hk⟩

/-- Almost surely the orientation and the time identity hold simultaneously for every pair
of distinct positive labels of the routed cut-tree. -/
theorem ae_earlier_iff_record_meal
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      let R := routedCutTree (e ω) (v ω) (points ω)
      let lab := cutLabel (e ω) (v ω) (points ω)
      (Earlier (e ω) (v ω) (points ω) j i ↔
        ∃ k, lab (j + 1) ∈ mealSide R (lab (i + 1)) k) ∧
      ∀ k, lab (j + 1) ∈ mealSide R (lab (i + 1)) k →
        separation (e ω) (v ω) (points ω) (i + 1) (j + 1) = mealTime R (lab (i + 1)) k := by
  filter_upwards [ae_bridgeData hP, ae_arcGood hP, ae_recordLength_leaf_eq_top hP]
    with ω h ha hlen i j hij
  have h0 : cutLabel (e ω) (v ω) (points ω) 0 ≠ cutLabel (e ω) (v ω) (points ω) (i + 1) :=
    fun he => recordLength_ne_top_of_initialTarget_eq h i he (hlen i)
  exact ⟨earlier_iff_record_meal h ha h0 hij,
    fun _ hj => separation_eq_mealTime_of_mem h ha h0 hij hj⟩

end AdditiveCoalescentCoupling.RecordOrientation
