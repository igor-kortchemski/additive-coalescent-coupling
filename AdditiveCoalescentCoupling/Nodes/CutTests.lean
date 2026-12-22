module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.ArcCountIdentities
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.CutComponents
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockZero
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.CutSideImage
public import AdditiveCoalescentCoupling.Nodes.ClockDecoder
public import AdditiveCoalescentCoupling.Nodes.CountDecoder
public import AdditiveCoalescentCoupling.Nodes.GridConsequences

/-!
# Zero-cut and one-cut tests (R1b and R1c, Theorem 4.2)

This file defines the zero-cut predicate `Clean` (`E_D` in R1.2) and the punctured-arm
predicate `OneCut` (`A_D` in R1.3) on an arbitrary routed distance array, proves their
measurability, and establishes the almost-sure identifications with disjointness, zero rain
count, survival near the first cut, and a single cut location.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutTests

open ClockDecoder

/-! ## Definitions on an arbitrary routed array -/

/-- The zero-cut test `E_D(q,i,j)`: either the two labels coincide (`D = 0`) or the decoded
clock at their meet is strictly larger than `q`. -/
def Clean (D : RoutedArray) (q : ℚ≥0) (i j : ℕ) : Prop :=
  D (labelIdx i) (labelIdx j) = 0 ∨
    (q : ℝ≥0∞) < decodedClock D (labelIdx i) (labelIdx j)

/-- The one-cut test `A_D(q,a,b)`: the positive-positive arc is already cut by `q` and both
punctured arms towards the first cutpoint are clean through `q`. -/
def OneCut (D : RoutedArray) (q : ℚ≥0) (a b : ℕ) : Prop :=
  ¬ Clean D q (a + 1) (b + 1) ∧
    (q : ℝ≥0∞) < decodedClock D (labelIdx (a + 1)) (routeIdx a b) ∧
    (q : ℝ≥0∞) < decodedClock D (labelIdx (b + 1)) (routeIdx b a)

/-- The meet clause of the side-image specification (B6W), isolated for use in R1c. -/
def SideImageMeetClause (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) : Prop :=
  ∀ (b y : CutTreeCarrier f u p), IsBranchpoint b →
    IsStrictAncestor (cutTreeRoot f u p) b y →
    ∀ A : Set (CutTreeCarrier f u p),
      (A = side b y ∨ A = oppSide (cutTreeRoot f u p) b y) →
      ∀ (i j : ℕ) (c : CRT f),
        cutLabel f u p (i + 1) ∈ A \ {b} →
        cutLabel f u p (j + 1) ∈ descendants (cutTreeRoot f u p) b \ A →
        IsFirstCut f u p (crtMark f u (i + 1)) (crtMark f u (j + 1)) c →
        ∀ k : ℕ, cutLabel f u p (k + 1) ∈ A \ {b} →
          ∃ t : ℝ,
            (routedCutTree f u p).τ b < ENNReal.ofReal t ∧
            (routedCutTree f u p).τ
                (meet (cutTreeRoot f u p) (cutLabel f u p (k + 1))
                  (cutSideImage f u p A)) =
              ENNReal.ofReal t ∧
            ∀ s : ℝ, SurvivesNear f u p c (crtMark f u (k + 1)) s ↔ s < t

/-- The simultaneous good-event data for R1b and R1c. -/
structure CutTestsGood (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) : Prop where
  /-- The routing bridge data (B6). -/
  bridge : BridgeData f u p
  /-- The simultaneous arc event (B6P). -/
  arc : ArcGood f u p
  /-- The decoded clock evaluates to the cut-tree clock at the meet (R1a). -/
  clock_eq : ∀ a b : RoutedCutIndex,
    decodedClock (routedCutCode f u p) a b =
      (routedCutTree f u p).τ
        (meet (cutTreeRoot f u p) (routedCutPoint f u p a) (routedCutPoint f u p b))
  /-- The meet clock for the initial label and a positive label is their first separation (B3c). -/
  zero_meet_clock : ∀ i : ℕ,
    (routedCutTree f u p).τ
        (meet (cutTreeRoot f u p) (cutLabel f u p 0) (cutLabel f u p (i + 1))) =
      separation f u p 0 (i + 1)
  /-- The clock at the initial label is infinite. -/
  zero_label_clock_top : (routedCutTree f u p).τ (cutLabel f u p 0) = ⊤
  /-- The side-image meet clause (B6W). -/
  side_image_meet : SideImageMeetClause f u p

/-! ## Measurability -/

/-- The zero-cut test is measurable in the distance array. -/
theorem measurableSet_clean (q : ℚ≥0) (i j : ℕ) :
    MeasurableSet {D : RoutedArray | Clean D q i j} := by
  unfold Clean
  have hDij : Measurable (fun D : RoutedArray => D (labelIdx i) (labelIdx j)) :=
    (measurable_pi_apply (labelIdx j)).comp (measurable_pi_apply (labelIdx i))
  have h0 : MeasurableSet {D : RoutedArray | D (labelIdx i) (labelIdx j) = 0} :=
    measurableSet_eq_fun hDij measurable_const
  have hlt : MeasurableSet {D : RoutedArray |
      (q : ℝ≥0∞) < decodedClock D (labelIdx i) (labelIdx j)} :=
    measurableSet_lt measurable_const (measurable_decodedClock (labelIdx i) (labelIdx j))
  exact h0.union hlt

/-- The one-cut test is measurable in the distance array. -/
theorem measurableSet_oneCut (q : ℚ≥0) (a b : ℕ) :
    MeasurableSet {D : RoutedArray | OneCut D q a b} := by
  unfold OneCut
  have h1 : MeasurableSet {D : RoutedArray | ¬ Clean D q (a + 1) (b + 1)} :=
    (measurableSet_clean q (a + 1) (b + 1)).compl
  have h2 : MeasurableSet {D : RoutedArray |
      (q : ℝ≥0∞) < decodedClock D (labelIdx (a + 1)) (routeIdx a b)} :=
    measurableSet_lt measurable_const (measurable_decodedClock (labelIdx (a + 1)) (routeIdx a b))
  have h3 : MeasurableSet {D : RoutedArray |
      (q : ℝ≥0∞) < decodedClock D (labelIdx (b + 1)) (routeIdx b a)} :=
    measurableSet_lt measurable_const (measurable_decodedClock (labelIdx (b + 1)) (routeIdx b a))
  exact h1.inter (h2.inter h3)

/-! ## Deterministic helpers -/

section Deterministic

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "D" => routedCutCode f u p
local notation "P" => routedCutPoint f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "S" => RealTree.segment

/-- Symmetry of the first separation time. -/
theorem separation_comm_node (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (i j : ℕ) : separation f u p i j = separation f u p j i := by
  unfold separation
  exact firstSeparation_comm (cutSet f u p) (crtMark f u i) (crtMark f u j)

/-- The clock at any label is infinite on the good event. -/
theorem label_clock_eq_top (h : CutTestsGood f u p) (i : ℕ) :
    (T).τ (L i) = ⊤ := by
  cases i with
  | zero => exact h.zero_label_clock_top
  | succ a => exact clock_positive_label_eq_top h.bridge h.arc a

/-- Every positive label differs from the root. -/
theorem positive_label_ne_root (h : BridgeData f u p) (hg : ArcGood f u p) (i : ℕ) :
    L (i + 1) ≠ r := by
  intro hEq
  have htop := clock_positive_label_eq_top h hg i
  rw [hEq, CutComponents.clock_root_eq_zero h] at htop
  exact ENNReal.zero_ne_top htop

/-- If two CRT marks coincide then their cut-tree labels have distance zero. -/
theorem dist_cutLabel_eq_zero_of_crtMark_eq (h : BridgeData f u p) {i j : ℕ}
    (hU : U i = U j) : dist (L i) (L j) = 0 := by
  rw [dist_cutLabel_eq_integral h i j]
  have hsep : separation f u p i j = ⊤ := by
    show firstSeparation (cutSet f u p) (crtMark f u i) (crtMark f u j) = ⊤
    rw [hU]
    simp [firstSeparation, separationTimes]
  have hempty : {s : ℝ | 0 ≤ s ∧ separation f u p i j ≤ ENNReal.ofReal s} = ∅ := by
    ext s
    simp [hsep]
  rw [hempty]
  simp

/-- The meet clock of two distinct labels is their first separation time. -/
theorem meet_clock_eq_separation_of_ne (h : CutTestsGood f u p) {i j : ℕ}
    (hij : i ≠ j) :
    (T).τ (meet r (L i) (L j)) = separation f u p i j := by
  rcases i with _ | a <;> rcases j with _ | b
  · exact (hij rfl).elim
  · exact h.zero_meet_clock b
  · have hcomm : separation f u p (a + 1) 0 = separation f u p 0 (a + 1) :=
      separation_comm_node f u p (a + 1) 0
    rw [hcomm, ← h.zero_meet_clock a]
    exact congrArg (fun z : Y => (T).τ z) (meet_comm h.bridge.tree r (L (a + 1)) (L 0))
  · have hab : a ≠ b := by
      intro hEq
      exact hij (by rw [hEq])
    exact h.bridge.pair_clock a b hab

/-- The meet of two distinct positive labels is a branchpoint strictly below both, and the
second label lies in the descendants minus the side of the first. -/
theorem meet_positive_spec (h : BridgeData f u p) (hg : ArcGood f u p) {a b : ℕ}
    (hne : L (a + 1) ≠ L (b + 1)) :
    IsBranchpoint (meet r (L (a + 1)) (L (b + 1))) ∧
      IsStrictAncestor r (meet r (L (a + 1)) (L (b + 1))) (L (a + 1)) ∧
      IsStrictAncestor r (meet r (L (a + 1)) (L (b + 1))) (L (b + 1)) ∧
      L (b + 1) ∈ descendants r (meet r (L (a + 1)) (L (b + 1))) \
        side (meet r (L (a + 1)) (L (b + 1))) (L (a + 1)) := by
  let cutTestsNontrivial : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  have hr : RealTree.IsLeaf r := (isLeaf_iff_degree_eq_one h.tree r).mpr h.root_degree
  have hLa : RealTree.IsLeaf (L (a + 1)) := isLeaf_positive_label h hg a
  have hLb : RealTree.IsLeaf (L (b + 1)) := isLeaf_positive_label h hg b
  have hLa_ne_r : L (a + 1) ≠ r := positive_label_ne_root h hg a
  have hLb_ne_r : L (b + 1) ≠ r := positive_label_ne_root h hg b
  have hxy : ¬ IsAncestor r (L (a + 1)) (L (b + 1)) := by
    intro hmem
    rcases hLa r (L (b + 1)) hmem with h' | h'
    · exact hLa_ne_r h'
    · exact hne h'
  have hyx : ¬ IsAncestor r (L (b + 1)) (L (a + 1)) := by
    intro hmem
    rcases hLb r (L (a + 1)) hmem with h' | h'
    · exact hLb_ne_r h'
    · exact hne h'.symm
  have hstrict := meet_strictAncestors_of_not_isAncestor h.tree hxy hyx
  exact ⟨meet_branch_of_not_isAncestor_of_isLeaf h.tree hr hLa_ne_r hLb_ne_r hxy hyx,
    hstrict.1, hstrict.2.1, hstrict.2.2.1⟩

/-- Symmetry of `Clean` on the realized routed code. -/
theorem clean_comm (h : BridgeData f u p)
    (hclock : ∀ a b : RoutedCutIndex,
      decodedClock D a b = (T).τ (meet r (P a) (P b)))
    (q : ℚ≥0) (i j : ℕ) : Clean D q i j ↔ Clean D q j i := by
  unfold Clean
  have hdist : (D (labelIdx i) (labelIdx j) = 0) ↔
      (D (labelIdx j) (labelIdx i) = 0) := by
    change dist (L i) (L j) = 0 ↔ dist (L j) (L i) = 0
    rw [dist_comm]
  have hclk : decodedClock D (labelIdx i) (labelIdx j) =
      decodedClock D (labelIdx j) (labelIdx i) := by
    rw [hclock (labelIdx i) (labelIdx j), hclock (labelIdx j) (labelIdx i)]
    change (T).τ (meet r (L i) (L j)) = (T).τ (meet r (L j) (L i))
    rw [meet_comm h.tree]
  rw [hdist, hclk]

/-- Symmetry of `IsFirstCut`. -/
theorem isFirstCut_comm {a b c : X} (hc : IsFirstCut f u p a b c) :
    IsFirstCut f u p b a c := by
  refine ⟨by simpa [RealTree.segment_comm] using hc.1, fun s hs => hc.2 s ?_⟩
  · simpa [RealTree.segment_comm] using hs

/-- The decoded clock at two labels is the cut-tree clock at their meet. -/
theorem decodedClock_label_eq (h : CutTestsGood f u p) (i j : ℕ) :
    decodedClock D (labelIdx i) (labelIdx j) = (T).τ (meet r (L i) (L j)) := by
  simpa [labelIdx, routedCutPoint] using h.clock_eq (labelIdx i) (labelIdx j)

/-- The decoded clock at a positive label and a routing index is the cut-tree clock at their
meet. -/
theorem decodedClock_route_eq (h : CutTestsGood f u p) (a b k : ℕ) :
    decodedClock D (labelIdx (k + 1)) (routeIdx a b) =
      (T).τ (meet r (L (k + 1)) (cutRouting f u p a b)) := by
  simpa [labelIdx, routeIdx, routedCutPoint] using h.clock_eq (labelIdx (k + 1)) (routeIdx a b)

/-! ## R1b: the zero-cut test -/

/-- R1.2, disjointness form: on the good event, `Clean` is equivalent to disjointness of the
sampled arc from the cut set through `q`. -/
theorem clean_iff_disjoint (h : CutTestsGood f u p) (q : ℚ≥0) (i j : ℕ) :
    Clean D q i j ↔ Disjoint (S (U i) (U j)) (K (q : ℝ)) := by
  have hb := h.bridge
  have ha := h.arc
  by_cases hij : i = j
  · subst hij
    have hclean : Clean D q i i := by
      left
      change dist (L i) (L i) = 0
      simp
    refine ⟨fun _ => ?_, fun _ => hclean⟩
    rw [GridConsequences.segment_self_eq_singleton]
    exact Set.disjoint_singleton_left.mpr (ha.uncut i (q : ℝ))
  · by_cases hUeq : U i = U j
    · have hdist0 : dist (L i) (L j) = 0 := dist_cutLabel_eq_zero_of_crtMark_eq hb hUeq
      have hclean : Clean D q i j := by
        left
        exact hdist0
      refine ⟨fun _ => ?_, fun _ => hclean⟩
      rw [← hUeq, GridConsequences.segment_self_eq_singleton]
      exact Set.disjoint_singleton_left.mpr (ha.uncut i (q : ℝ))
    · have hfs : separation f u p i j ≤ (q : ℝ≥0∞) ↔
          ¬ Disjoint (S (U i) (U j)) (K (q : ℝ)) := by
        exact hb.first_sep i j (q : ℝ≥0)
      have hiff : Disjoint (S (U i) (U j)) (K (q : ℝ)) ↔
          (q : ℝ≥0∞) < separation f u p i j := by
        constructor
        · intro hd
          by_contra hnot
          exact hfs.mp (le_of_not_gt hnot) hd
        · intro hlt
          by_contra hnd
          exact (not_lt_of_ge (hfs.mpr hnd)) hlt
      have hdist_imp : dist (L i) (L j) = 0 → (q : ℝ≥0∞) < separation f u p i j := by
        intro h0
        have hLij : L i = L j := dist_eq_zero.mp h0
        have hmeet : meet r (L i) (L j) = L i := by
          rw [hLij, meet_self hb.tree]
        have hsep : separation f u p i j = ⊤ := by
          rw [← meet_clock_eq_separation_of_ne h hij, hmeet, label_clock_eq_top h i]
        rw [hsep]
        exact WithTop.coe_lt_top (q : ℝ≥0)
      have hclean_iff : Clean D q i j ↔ (q : ℝ≥0∞) < separation f u p i j := by
        unfold Clean
        rw [decodedClock_label_eq h i j, meet_clock_eq_separation_of_ne h hij]
        constructor
        · rintro (h0 | hlt)
          · exact hdist_imp h0
          · exact hlt
        · intro hlt
          exact Or.inr hlt
      exact hclean_iff.trans hiff.symm

/-- R1.2, count form: on the good event, `Clean` is equivalent to the rain count on the closed
arc through `q` being zero. -/
theorem clean_iff_count_eq_zero (h : CutTestsGood f u p) (q : ℚ≥0) (i j : ℕ) :
    Clean D q i j ↔
      ArcCountIdentities.N f u p (q : ℝ≥0) (U i) (U j) = 0 := by
  rw [clean_iff_disjoint h q i j]
  exact (GridConsequences.N_eq_zero_iff_disjoint f u p (q : ℝ≥0) (U i) (U j)).symm

/-- R1.2, library count form: the zero-count test with the library count `arcCount` at the
coding times of the marks (`arcCount_markTime_eq_N`). -/
theorem clean_iff_arcCount_eq_zero (h : CutTestsGood f u p) (q : ℚ≥0) (i j : ℕ) :
    Clean D q i j ↔
      BGW.Fragmentation.BrownianCutDistanceLaw.arcCount f u p
        (BGW.Fragmentation.BrownianCutDistanceLaw.markTime u i)
        (BGW.Fragmentation.BrownianCutDistanceLaw.markTime u j) (q : ℝ) = 0 := by
  rw [clean_iff_count_eq_zero h q i j,
    ← ArcCountIdentities.arcCount_markTime_eq_N f u p i j q]

/-! ## R1c: the punctured-arm test -/

/-- R1.3, one-arm form: on a dirty positive-positive arc, the decoded clock at the first cut
exceeds `q` exactly when the sample `U (a+1)` survives near the first cutpoint through `q`. -/
theorem routing_arm_iff (h : CutTestsGood f u p) {q : ℚ≥0} {a b : ℕ} {c : X}
    (hc : IsFirstCut f u p (U (a + 1)) (U (b + 1)) c)
    (hdirty : ¬ Clean D q (a + 1) (b + 1)) :
    (q : ℝ≥0∞) < decodedClock D (labelIdx (a + 1)) (routeIdx a b) ↔
      SurvivesNear f u p c (U (a + 1)) (q : ℝ) := by
  have hdist : dist (L (a + 1)) (L (b + 1)) ≠ 0 := by
    intro h0
    exact hdirty (Or.inl h0)
  have hLne : L (a + 1) ≠ L (b + 1) := fun hEq => hdist (dist_eq_zero.mpr hEq)
  obtain ⟨hbr, hstrict_a, hstrict_b, hmem_b⟩ := meet_positive_spec h.bridge h.arc hLne
  let B := meet r (L (a + 1)) (L (b + 1))
  let A : Set Y := side B (L (a + 1))
  have hLa_ne_B : L (a + 1) ≠ B := hstrict_a.2.symm
  have hLa_mem : L (a + 1) ∈ A \ {B} := by
    refine ⟨?_, hLa_ne_B⟩
    dsimp only [A]
    rw [side]
    exact Or.inr (mem_connectedComponentIn (by simpa using hLa_ne_B))
  have hLb_mem : L (b + 1) ∈ descendants r B \ A := hmem_b
  have hspec := h.side_image_meet B (L (a + 1)) hbr hstrict_a A (Or.inl rfl)
    a b c hLa_mem hLb_mem hc a hLa_mem
  obtain ⟨t, -, hτmeet, hsurv⟩ := hspec
  rw [decodedClock_route_eq h a b a]
  have hcsi : cutRouting f u p a b = cutSideImage f u p A := rfl
  rw [hcsi, hτmeet]
  have hq : (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
    rw [show (q : ℝ≥0∞) = ((q : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_nnreal_eq]
    rfl
  rw [hq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ))]
  exact (hsurv (q : ℝ)).symm

/-- R1.3 in location form: the punctured-arm test holds iff the sampled arc meets the cut set
through `q` in exactly one point. -/
theorem oneCut_iff_single_location (h : CutTestsGood f u p) (q : ℚ≥0) (a b : ℕ) :
    OneCut D q a b ↔
      ∃ c : X, S (U (a + 1)) (U (b + 1)) ∩ K (q : ℝ) = {c} := by
  let htX : RealTree.IsRealTree X := Coding.isRealTree (codedExcursion f)
  constructor
  · rintro ⟨hnotclean, hca, hcb⟩
    have hdist : dist (L (a + 1)) (L (b + 1)) ≠ 0 := by
      intro h0
      exact hnotclean (Or.inl h0)
    have hLne : L (a + 1) ≠ L (b + 1) := fun hEq => hdist (dist_eq_zero.mpr hEq)
    have hUne : U (a + 1) ≠ U (b + 1) := by
      intro hU
      exact hLne (dist_eq_zero.mp (dist_cutLabel_eq_zero_of_crtMark_eq h.bridge hU))
    obtain ⟨c, hc, -⟩ := existsUnique_isFirstCut h.bridge h.arc hUne
    refine ⟨c, ?_⟩
    have hKnonempty : (S (U (a + 1)) (U (b + 1)) ∩ K (q : ℝ)).Nonempty := by
      rw [← Set.not_disjoint_iff_nonempty_inter]
      intro hdisj
      exact hnotclean ((clean_iff_disjoint h q (a + 1) (b + 1)).mpr hdisj)
    have hcK : c ∈ K (q : ℝ) := hc.2 (q : ℝ) hKnonempty
    have hc_mem : c ∈ S (U (a + 1)) (U (b + 1)) ∩ K (q : ℝ) := ⟨hc.1, hcK⟩
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hc_mem)
    intro x hx
    rw [Set.mem_singleton_iff]
    have hsurv_a : SurvivesNear f u p c (U (a + 1)) (q : ℝ) :=
      (routing_arm_iff h hc hnotclean).mp hca
    have hnotclean' : ¬ Clean D q (b + 1) (a + 1) := by
      intro hc'
      exact hnotclean ((clean_comm h.bridge h.clock_eq q (a + 1) (b + 1)).mpr hc')
    have hsurv_b : SurvivesNear f u p c (U (b + 1)) (q : ℝ) :=
      (routing_arm_iff h (isFirstCut_comm hc) hnotclean').mp hcb
    obtain ⟨hxS, hxK⟩ := hx
    have hsplit : x ∈ S (U (a + 1)) c ∪ S c (U (b + 1)) := by
      rw [← segment_split (x := U (a + 1)) (y := U (b + 1)) (z := c) htX hc.1]
      exact hxS
    rcases hsplit with hx1 | hx2
    · by_contra hxc
      exact Set.disjoint_left.mp hsurv_a ⟨hx1, hxc⟩ hxK
    · by_contra hxc
      have hx2' : x ∈ S (U (b + 1)) c := by
        rwa [RealTree.segment_comm] at hx2
      exact Set.disjoint_left.mp hsurv_b ⟨hx2', hxc⟩ hxK
  · rintro ⟨c, hsingle⟩
    have hc_mem : c ∈ S (U (a + 1)) (U (b + 1)) ∩ K (q : ℝ) := by
      rw [hsingle]
      exact Set.mem_singleton c
    have hcS : c ∈ S (U (a + 1)) (U (b + 1)) := hc_mem.1
    have hcK : c ∈ K (q : ℝ) := hc_mem.2
    have hnonempty : (S (U (a + 1)) (U (b + 1)) ∩ K (q : ℝ)).Nonempty := ⟨c, hc_mem⟩
    have hnotclean : ¬ Clean D q (a + 1) (b + 1) := by
      intro hclean
      exact Set.disjoint_left.mp ((clean_iff_disjoint h q (a + 1) (b + 1)).mp hclean)
        hc_mem.1 hc_mem.2
    have hdist : dist (L (a + 1)) (L (b + 1)) ≠ 0 := by
      intro h0
      exact hnotclean (Or.inl h0)
    have hLne : L (a + 1) ≠ L (b + 1) := fun hEq => hdist (dist_eq_zero.mpr hEq)
    have hUne : U (a + 1) ≠ U (b + 1) := by
      intro hU
      exact hLne (dist_eq_zero.mp (dist_cutLabel_eq_zero_of_crtMark_eq h.bridge hU))
    obtain ⟨c₀, hc₀, -⟩ := existsUnique_isFirstCut h.bridge h.arc hUne
    have hc₀_mem : c₀ ∈ S (U (a + 1)) (U (b + 1)) ∩ K (q : ℝ) :=
      ⟨hc₀.1, hc₀.2 (q : ℝ) hnonempty⟩
    have hc₀_eq : c₀ = c := by
      have : c₀ ∈ ({c} : Set X) := by rwa [← hsingle]
      exact Set.mem_singleton_iff.mp this
    have hc : IsFirstCut f u p (U (a + 1)) (U (b + 1)) c := by
      rwa [hc₀_eq] at hc₀
    have hsurv_clean : ∀ (x : X), x ∈ S (U (a + 1)) (U (b + 1)) → x ≠ c →
        x ∉ K (q : ℝ) := by
      intro x hxS hxc hxK
      have hx_sing : x ∈ ({c} : Set X) := by
        rw [← hsingle]
        exact ⟨hxS, hxK⟩
      exact hxc (Set.mem_singleton_iff.mp hx_sing)
    refine ⟨hnotclean, ?_, ?_⟩
    · refine (routing_arm_iff h hc hnotclean).mpr ?_
      rw [SurvivesNear, Set.disjoint_left]
      intro x hx
      exact hsurv_clean x (segment_prefix (x := U (a + 1)) (y := U (b + 1)) (z := c)
        htX hcS hx.1) hx.2
    · have hnotclean' : ¬ Clean D q (b + 1) (a + 1) := by
        intro hc'
        exact hnotclean ((clean_comm h.bridge h.clock_eq q (a + 1) (b + 1)).mpr hc')
      refine (routing_arm_iff h (isFirstCut_comm hc) hnotclean').mpr ?_
      rw [SurvivesNear, Set.disjoint_left]
      intro x hx
      have hx' : x ∈ S c (U (b + 1)) := by
        rw [RealTree.segment_comm]
        exact hx.1
      exact hsurv_clean x (segment_suffix (x := U (a + 1)) (y := U (b + 1)) (z := c)
        htX hcS hx') hx.2

end Deterministic

/-! ## Almost-sure assembly -/

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- B6W almost surely: the side-image meet clause holds for every branchpoint side. -/
theorem ae_sideImageMeetClause (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), SideImageMeetClause (e ω) (v ω) (points ω) := by
  filter_upwards [ae_cutSideImage_spec hP] with ω h
  dsimp only at h
  intro b y hb hy A hAy i j c hi hj hc k hk
  exact (((h b y hb hy A hAy).2.2.2.2 i j c hi hj hc).2.2) k hk

/-- One almost-sure event carrying all simultaneous inputs for R1b and R1c. -/
theorem ae_cutTestsGood (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), CutTestsGood (e ω) (v ω) (points ω) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP,
    ClockDecoder.ae_decodedClock_eq hP, CutTreeClock.ae_cutTree_meet_zero_clock hP,
    CountDecoder.ae_cutTree_zero_label_clock_eq_top hP,
    ae_sideImageMeetClause hP] with ω hb ha hclock hzero hzerotop hside
  exact ⟨hb, ha, hclock, hzero, hzerotop, hside⟩

/-- R1.2, disjointness form, almost surely and simultaneously in all indices and horizons. -/
theorem ae_clean_iff_disjoint (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (q : ℚ≥0) (i j : ℕ),
      Clean (routedCutCode (e ω) (v ω) (points ω)) q i j ↔
        Disjoint (RealTree.segment (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j))
          (cutSet (e ω) (v ω) (points ω) (q : ℝ)) := by
  filter_upwards [ae_cutTestsGood hP] with ω h
  exact clean_iff_disjoint h

/-- R1.2, library count form, almost surely and simultaneously in all indices and horizons. -/
theorem ae_clean_iff_arcCount_eq_zero (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (q : ℚ≥0) (i j : ℕ),
      Clean (routedCutCode (e ω) (v ω) (points ω)) q i j ↔
        BGW.Fragmentation.BrownianCutDistanceLaw.arcCount (e ω) (v ω) (points ω)
          (BGW.Fragmentation.BrownianCutDistanceLaw.markTime (v ω) i)
          (BGW.Fragmentation.BrownianCutDistanceLaw.markTime (v ω) j) (q : ℝ) = 0 := by
  filter_upwards [ae_cutTestsGood hP] with ω h
  exact clean_iff_arcCount_eq_zero h

/-- R1.2, count form, almost surely and simultaneously in all indices and horizons. -/
theorem ae_clean_iff_count_eq_zero (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (q : ℚ≥0) (i j : ℕ),
      Clean (routedCutCode (e ω) (v ω) (points ω)) q i j ↔
        ArcCountIdentities.N (e ω) (v ω) (points ω) (q : ℝ≥0)
          (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j) = 0 := by
  filter_upwards [ae_cutTestsGood hP] with ω h
  exact clean_iff_count_eq_zero h

/-- R1.3, one-arm form, almost surely and simultaneously in all indices and horizons. -/
theorem ae_routing_arm_iff (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (q : ℚ≥0) (a b : ℕ) (c : CRT (e ω)),
      IsFirstCut (e ω) (v ω) (points ω)
        (crtMark (e ω) (v ω) (a + 1)) (crtMark (e ω) (v ω) (b + 1)) c →
      ¬ Clean (routedCutCode (e ω) (v ω) (points ω)) q (a + 1) (b + 1) →
      ((q : ℝ≥0∞) < decodedClock (routedCutCode (e ω) (v ω) (points ω))
          (labelIdx (a + 1)) (routeIdx a b) ↔
        SurvivesNear (e ω) (v ω) (points ω) c
          (crtMark (e ω) (v ω) (a + 1)) (q : ℝ)) := by
  filter_upwards [ae_cutTestsGood hP] with ω h
  exact fun q a b c hc hd =>
    routing_arm_iff (q := q) (a := a) (b := b) (c := c) h hc hd

/-- R1.3 in location form, almost surely and simultaneously in all positive indices and
horizons. -/
theorem ae_oneCut_iff_single_location (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (q : ℚ≥0) (a b : ℕ),
      OneCut (routedCutCode (e ω) (v ω) (points ω)) q a b ↔
        ∃ c : CRT (e ω),
          RealTree.segment (crtMark (e ω) (v ω) (a + 1))
              (crtMark (e ω) (v ω) (b + 1)) ∩
            cutSet (e ω) (v ω) (points ω) (q : ℝ) = {c} := by
  filter_upwards [ae_cutTestsGood hP] with ω h
  exact oneCut_iff_single_location h

/-- Bundled R1b and R1c: one almost-sure event carries all four deterministic identifications
simultaneously for all indices and horizons. -/
theorem ae_cutTests (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (∀ (q : ℚ≥0) (i j : ℕ),
        Clean (routedCutCode (e ω) (v ω) (points ω)) q i j ↔
          Disjoint (RealTree.segment (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j))
            (cutSet (e ω) (v ω) (points ω) (q : ℝ))) ∧
      (∀ (q : ℚ≥0) (i j : ℕ),
        Clean (routedCutCode (e ω) (v ω) (points ω)) q i j ↔
          ArcCountIdentities.N (e ω) (v ω) (points ω) (q : ℝ≥0)
            (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j) = 0) ∧
      (∀ (q : ℚ≥0) (a b : ℕ) (c : CRT (e ω)),
        IsFirstCut (e ω) (v ω) (points ω)
          (crtMark (e ω) (v ω) (a + 1)) (crtMark (e ω) (v ω) (b + 1)) c →
        ¬ Clean (routedCutCode (e ω) (v ω) (points ω)) q (a + 1) (b + 1) →
        ((q : ℝ≥0∞) < decodedClock (routedCutCode (e ω) (v ω) (points ω))
            (labelIdx (a + 1)) (routeIdx a b) ↔
          SurvivesNear (e ω) (v ω) (points ω) c
            (crtMark (e ω) (v ω) (a + 1)) (q : ℝ))) ∧
      (∀ (q : ℚ≥0) (a b : ℕ),
        OneCut (routedCutCode (e ω) (v ω) (points ω)) q a b ↔
          ∃ c : CRT (e ω),
            RealTree.segment (crtMark (e ω) (v ω) (a + 1))
                (crtMark (e ω) (v ω) (b + 1)) ∩
              cutSet (e ω) (v ω) (points ω) (q : ℝ) = {c}) := by
  filter_upwards [ae_cutTestsGood hP] with ω h
  refine ⟨clean_iff_disjoint h, clean_iff_count_eq_zero h, ?_,
    oneCut_iff_single_location h⟩
  exact fun q a b c hc hd =>
    routing_arm_iff (q := q) (a := a) (b := b) (c := c) h hc hd

end AlmostSurely

end CutTests

end AdditiveCoalescentCoupling
