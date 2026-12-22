module

public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.CutTreeClock
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockLaw
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.CutTreeMass
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.CutSideImage
public import AdditiveCoalescentCoupling.Nodes.CutRecords
public import AdditiveCoalescentCoupling.Nodes.CutTails
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import BGW.ContinuumTrees.LengthMeasure

/-!
# Components of the CRT cut complement and sides of the cut-tree (Node B4)

Under `BridgeData` and `ArcGood`, for every time `t ≥ 0`, positive labels whose CRT samples
lie in the same connected component of `(cutSet t)ᶜ` are exactly those whose cut-tree labels
lie in the same side `side x y` with `τ x = t` and `x ≺ y`.  This yields the label-indexed
component/side correspondence, its all-`t` almost-sure form, and the fixed-`t` mass-preserving
bijection of Lemma 2.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutComponents

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "ν" => ProbabilityMeasure.toMeasure (RoutedTree.ν (routedCutTree f u p))
local notation "M" => brownianCutMass f u p
local notation "S" => RealTree.segment

/-- Positive-mass connected components of the CRT complement of `cutSet t`. -/
abbrev ComponentAt (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) (t : ℝ) : Type :=
  {C : Set (CRT f) // C ∈ componentsOf (cutSet f u p t)ᶜ ∧ 0 < crtMass f C}

/-- Sides of the cut-tree with clock `t` and a strict descendant. -/
abbrev SideAt (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) (t : ℝ) : Type :=
  {A : Set (CutTreeCarrier f u p) //
    ∃ x y, (routedCutTree f u p).τ x = ENNReal.ofReal t ∧
      IsStrictAncestor (cutTreeRoot f u p) x y ∧ A = side x y}

/-! ## Elementary real-tree and clock facts -/

/-- A point of an open segment is not a leaf. -/
lemma not_isLeaf_of_mem_openSegment {Z : Type*} [MetricSpace Z] {x y z : Z}
    (hz : z ∈ RealTree.openSegment x y) : ¬ RealTree.IsLeaf z := by
  intro hleaf
  obtain ⟨hseg, hzx, hzy⟩ := RealTree.mem_openSegment_iff.mp hz
  rcases hleaf x y hseg with rfl | rfl
  · exact hzx rfl
  · exact hzy rfl

/-- A metric segment of a real tree is preconnected. -/
lemma isPreconnected_segment {Z : Type*} [MetricSpace Z] (ht : RealTree.IsRealTree Z) (a b : Z) :
    IsPreconnected (RealTree.segment a b) := by
  obtain ⟨γ, hγ⟩ := (ht a b).1
  have h4 : RealTree.FourPoint Z :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  rw [RealTree.segment_eq_image h4 hγ]
  exact isPreconnected_Icc.image γ hγ.continuousOn

/-- The clock at the root vanishes. -/
lemma clock_root_eq_zero (h : BridgeData f u p) : (T).τ r = 0 := by
  have h4 : RealTree.FourPoint Y :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree h.tree
  have hseg : ∃ γ : ℝ → Y, RealTree.IsSegment r r γ := (h.tree r r).1
  have hlen : RealTree.lengthMeasure Y (S r r) = 0 := by
    rw [RealTree.lengthMeasure_segment h4 hseg, dist_self, ENNReal.ofReal_zero]
  change ∫⁻ z in S r r, (ν (descendants r z))⁻¹ ∂(RealTree.lengthMeasure Y) = 0
  exact setLIntegral_measure_zero _ _ hlen

/-- On an ancestral segment, a point closer to the root is a strict ancestor of a point farther
from the root. -/
lemma isStrictAncestor_of_mem_segment_of_dist_lt (h : BridgeData f u p) {z x y : Y}
    (hx : x ∈ S r z) (hy : y ∈ S r z) (hxy : dist r x < dist r y) :
    IsStrictAncestor r x y := by
  rcases isAncestor_total_of_ancestor h.tree hx hy with hle | hge
  · exact ⟨hle, fun hEq => (ne_of_lt hxy) (by rw [hEq])⟩
  · exfalso
    have hsum : dist r x = dist r y + dist y x := by
      change y ∈ RealTree.segment r x at hge
      rw [RealTree.mem_segment_iff] at hge
      linarith [dist_comm y x]
    have : dist r y ≤ dist r x := by
      rw [hsum]
      exact le_add_of_nonneg_right dist_nonneg
    linarith

/-- There is a positive label whose separation from `a` is larger than any prescribed real
time. -/
lemma exists_separation_gt (h : BridgeData f u p) (ha : ArcGood f u p)
    (a : ℕ) (t : ℝ) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≠ a ∧ ENNReal.ofReal t < separation f u p a b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max t 0)
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_right t 0) hn
  have htn : t < (n : ℝ) := lt_of_le_of_lt (le_max_left t 0) hn
  obtain ⟨k, hUk, hdisj⟩ := exists_distinct_near_label h ha a n
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_, ?_⟩
  · intro hEq
    exact hUk (by simp [hEq])
  · have hgt : ENNReal.ofReal (n : ℝ) < separation f u p a (k + 1) := by
      have hnotle : ¬ separation f u p a (k + 1) ≤ ENNReal.ofReal (n : ℝ) := by
        intro hle
        have hhit := (arc_hits_iff f u p h.first_sep a (k + 1) (Nat.cast_nonneg n)).mpr hle
        obtain ⟨z, hzS, hzK⟩ := hhit
        exact Set.disjoint_left.mp hdisj hzS hzK
      exact not_le.mp hnotle
    exact lt_trans (by
      rw [ENNReal.ofReal_lt_ofReal_iff hnpos]
      exact htn) hgt

/-- For a positive label and a nonnegative time, there is a unique point on its ancestral
segment where the clock equals that time. -/
theorem existsUnique_clockPoint (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (ha1 : 1 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    ∃! x : Y, x ∈ S r (L a) ∧ (T).τ x = ENNReal.ofReal t := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hLa_ne_r : L (a' + 1) ≠ r := by
    intro hEq
    have htop := clock_positive_label_eq_top h ha a'
    rw [hEq] at htop
    rw [clock_root_eq_zero h] at htop
    exact ENNReal.zero_ne_top htop
  have hla_leaf : RealTree.IsLeaf (L (a' + 1)) := isLeaf_positive_label h ha a'
  have hclock_La : (T).τ (L (a' + 1)) = ⊤ := clock_positive_label_eq_top h ha a'
  have huniq : ∀ x y : Y, x ∈ S r (L (a' + 1)) ∧ (T).τ x = ENNReal.ofReal t →
      y ∈ S r (L (a' + 1)) ∧ (T).τ y = ENNReal.ofReal t → x = y := by
    intro x y hx hy
    by_cases hxy : dist r x = dist r y
    · exact CutTreeGeometry.eq_of_mem_segment_of_dist_eq h.tree hx.1 hy.1 hxy
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hstrict := isStrictAncestor_of_mem_segment_of_dist_lt h hx.1 hy.1 hlt
        have hy_ne_La : y ≠ L (a' + 1) := by
          intro hEq
          rw [hEq, hclock_La] at hy
          exact ENNReal.ofReal_ne_top hy.2.symm
        have hy_ne_r : y ≠ r := by
          intro hEq
          rw [hEq] at hlt
          have h0 : dist r r = 0 := dist_self r
          rw [h0] at hlt
          have hnonneg : 0 ≤ dist r x := dist_nonneg
          linarith
        have hy_nonleaf : ¬ RealTree.IsLeaf y :=
          not_isLeaf_of_mem_openSegment
            (RealTree.mem_openSegment_iff.mpr ⟨hy.1, hy_ne_r, hy_ne_La⟩)
        have hltclock := h.clock_strict x y hstrict hy_nonleaf
        rw [hx.2, hy.2] at hltclock
        exact (lt_irrefl _ hltclock).elim
      · have hstrict := isStrictAncestor_of_mem_segment_of_dist_lt h hy.1 hx.1 hgt
        have hx_ne_La : x ≠ L (a' + 1) := by
          intro hEq
          rw [hEq, hclock_La] at hx
          exact ENNReal.ofReal_ne_top hx.2.symm
        have hx_ne_r : x ≠ r := by
          intro hEq
          rw [hEq] at hgt
          have h0 : dist r r = 0 := dist_self r
          rw [h0] at hgt
          have hnonneg : 0 ≤ dist r y := dist_nonneg
          linarith
        have hx_nonleaf : ¬ RealTree.IsLeaf x :=
          not_isLeaf_of_mem_openSegment
            (RealTree.mem_openSegment_iff.mpr ⟨hx.1, hx_ne_r, hx_ne_La⟩)
        have hltclock := h.clock_strict y x hstrict hx_nonleaf
        rw [hx.2, hy.2] at hltclock
        exact (lt_irrefl _ hltclock).elim
  have hex : ∃ x : Y, x ∈ S r (L (a' + 1)) ∧ (T).τ x = ENNReal.ofReal t := by
    by_cases ht0 : t = 0
    · refine ⟨r, ?_, ?_⟩
      · exact RealTree.left_mem_segment r (L (a' + 1))
      · rw [clock_root_eq_zero h, ht0, ENNReal.ofReal_zero]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨b, hb1, hba, hsep_gt⟩ := exists_separation_gt h ha (a' + 1) t
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hba' : a' ≠ b' := by
        intro hEq
        exact hba (by rw [hEq])
      have hLab : L (a' + 1) ≠ L (b' + 1) := hdistinct a' b' hba'
      let x2 : Y := meet r (L (a' + 1)) (L (b' + 1))
      have hx2_seg : x2 ∈ S r (L (a' + 1)) :=
        meet_mem_left h.tree r (L (a' + 1)) (L (b' + 1))
      have hx2_clock : (T).τ x2 = separation f u p (a' + 1) (b' + 1) :=
        h.pair_clock a' b' hba'
      have hx2_clock_gt : ENNReal.ofReal t < (T).τ x2 := by
        rw [hx2_clock]
        exact hsep_gt
      have hx2_ne_r : x2 ≠ r := by
        intro hEq
        rw [hEq, clock_root_eq_zero h] at hx2_clock_gt
        simp at hx2_clock_gt
      have hx2_ne_La : x2 ≠ L (a' + 1) := by
        intro hEq
        have hanc : IsAncestor r (L (a' + 1)) (L (b' + 1)) := by
          have h := meet_le_right h.tree r (L (a' + 1)) (L (b' + 1))
          rwa [show meet r (L (a' + 1)) (L (b' + 1)) = L (a' + 1) from hEq] at h
        rcases hla_leaf r (L (b' + 1)) hanc with hEqr | hEqb
        · exact hLa_ne_r hEqr
        · exact hLab hEqb
      have hx2_nonleaf : ¬ RealTree.IsLeaf x2 :=
        not_isLeaf_of_mem_openSegment
          (RealTree.mem_openSegment_iff.mpr ⟨hx2_seg, hx2_ne_r, hx2_ne_La⟩)
      have hcont : ContinuousOn (fun z : Y => ((T).τ z).toReal) (S r x2) :=
        h.continuousOn_τ_toReal hx2_nonleaf
      have hfin_x2 : (T).τ x2 ≠ ⊤ := h.finite_clock x2 hx2_nonleaf
      have hmem_Icc : t ∈ Set.Icc ((fun z : Y => ((T).τ z).toReal) r)
          ((fun z : Y => ((T).τ z).toReal) x2) := by
        refine ⟨?_, ?_⟩
        · change ((T).τ r).toReal ≤ t
          rw [clock_root_eq_zero h, ENNReal.toReal_zero]
          exact ht
        · exact le_of_lt ((ENNReal.ofReal_lt_iff_lt_toReal ht hfin_x2).mp hx2_clock_gt)
      obtain ⟨z, hz_seg, hz_val⟩ :=
        (isPreconnected_segment h.tree r x2).intermediate_value
          (RealTree.left_mem_segment r x2) (RealTree.right_mem_segment r x2)
          hcont hmem_Icc
      have hz_seg_La : z ∈ S r (L (a' + 1)) := segment_prefix h.tree hx2_seg hz_seg
      have hfin_z : (T).τ z ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_x2 (h.clock_mono z x2 hz_seg)
      change ((T).τ z).toReal = t at hz_val
      refine ⟨z, hz_seg_La, ?_⟩
      calc
        (T).τ z = ENNReal.ofReal (((T).τ z).toReal) := (ENNReal.ofReal_toReal hfin_z).symm
        _ = ENNReal.ofReal t := by rw [hz_val]
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, hx, fun y hy => huniq y x hy hx⟩

/-- Positive labels are distinct from the root. -/
lemma positive_label_ne_root (h : BridgeData f u p) (ha : ArcGood f u p) (i : ℕ) :
    L (i + 1) ≠ r := by
  intro hEq
  have htop := clock_positive_label_eq_top h ha i
  rw [hEq, clock_root_eq_zero h] at htop
  exact ENNReal.zero_ne_top htop

/-- The meet of two distinct positive labels is not a leaf. -/
lemma meet_not_isLeaf (h : BridgeData f u p) (ha : ArcGood f u p) {a b : ℕ}
    (hab : L (a + 1) ≠ L (b + 1)) :
    ¬ RealTree.IsLeaf (meet r (L (a + 1)) (L (b + 1))) := by
  let m := meet r (L (a + 1)) (L (b + 1))
  have hm_seg : m ∈ S (L (a + 1)) (L (b + 1)) :=
    meet_mem_segment_xy h.tree r (L (a + 1)) (L (b + 1))
  have hm_ne_La : m ≠ L (a + 1) := by
    intro hEq
    have hanc : IsAncestor r (L (a + 1)) (L (b + 1)) := by
      have h : IsAncestor r m (L (b + 1)) :=
        meet_le_right h.tree r (L (a + 1)) (L (b + 1))
      rwa [show m = L (a + 1) from hEq] at h
    rcases isLeaf_positive_label h ha a r (L (b + 1)) hanc with hEqr | hEqb
    · exact positive_label_ne_root h ha a hEqr
    · exact hab hEqb
  have hm_ne_Lb : m ≠ L (b + 1) := by
    intro hEq
    have hanc : IsAncestor r (L (b + 1)) (L (a + 1)) := by
      have h : IsAncestor r m (L (a + 1)) :=
        meet_le_left h.tree r (L (a + 1)) (L (b + 1))
      rwa [show m = L (b + 1) from hEq] at h
    rcases isLeaf_positive_label h ha b r (L (a + 1)) hanc with hEqr | hEqb
    · exact positive_label_ne_root h ha b hEqr
    · exact hab hEqb.symm
  exact not_isLeaf_of_mem_openSegment
    (RealTree.mem_openSegment_iff.mpr ⟨hm_seg, hm_ne_La, hm_ne_Lb⟩)

/-- The unique point on the ancestral segment of the `a`-th positive label at clock `t`. -/
noncomputable def clockPoint (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (ha1 : 1 ≤ a) (t : ℝ) (ht : 0 ≤ t) : Y :=
  (existsUnique_clockPoint h ha hdistinct a ha1 t ht).choose

lemma clockPoint_mem_segment (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (ha1 : 1 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    clockPoint h ha hdistinct a ha1 t ht ∈ S r (L a) :=
  (existsUnique_clockPoint h ha hdistinct a ha1 t ht).choose_spec.1.1

lemma clockPoint_clock (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (ha1 : 1 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    (T).τ (clockPoint h ha hdistinct a ha1 t ht) = ENNReal.ofReal t :=
  (existsUnique_clockPoint h ha hdistinct a ha1 t ht).choose_spec.1.2

lemma clockPoint_eq_of_mem (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (ha1 : 1 ≤ a) (t : ℝ) (ht : 0 ≤ t) {x : Y}
    (hx : x ∈ S r (L a)) (hclock : (T).τ x = ENNReal.ofReal t) :
    x = clockPoint h ha hdistinct a ha1 t ht :=
  (existsUnique_clockPoint h ha hdistinct a ha1 t ht).choose_spec.2 x ⟨hx, hclock⟩

/-- At positive time, the clock point is a strict ancestor of the positive label. -/
lemma clockPoint_strictAncestor (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (ha1 : 1 ≤ a) {t : ℝ} (ht : 0 < t) :
    IsStrictAncestor r (clockPoint h ha hdistinct a ha1 t (le_of_lt ht)) (L a) := by
  have h0 : 0 ≤ t := le_of_lt ht
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hmem := clockPoint_mem_segment h ha hdistinct (a' + 1) ha1 t h0
  have hclock := clockPoint_clock h ha hdistinct (a' + 1) ha1 t h0
  have hne : clockPoint h ha hdistinct (a' + 1) ha1 t h0 ≠ L (a' + 1) := by
    intro hEq
    have htop := clock_positive_label_eq_top h ha a'
    rw [hEq, htop] at hclock
    exact ENNReal.ofReal_ne_top hclock.symm
  exact ⟨hmem, hne⟩

/-- At positive time, the clock point is not a leaf. -/
lemma clockPoint_not_isLeaf (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (ha1 : 1 ≤ a) {t : ℝ} (ht : 0 < t) :
    ¬ RealTree.IsLeaf (clockPoint h ha hdistinct a ha1 t (le_of_lt ht)) := by
  have h0 : 0 ≤ t := le_of_lt ht
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hmem := clockPoint_mem_segment h ha hdistinct (a' + 1) ha1 t h0
  have hclock := clockPoint_clock h ha hdistinct (a' + 1) ha1 t h0
  have hne_r : clockPoint h ha hdistinct (a' + 1) ha1 t h0 ≠ r := by
    intro hEq
    rw [hEq, clock_root_eq_zero h] at hclock
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
    rw [hclock] at hpos
    exact lt_irrefl _ hpos
  have hstrict := clockPoint_strictAncestor h ha hdistinct (a' + 1) ha1 ht
  exact not_isLeaf_of_mem_openSegment
    (RealTree.mem_openSegment_iff.mpr ⟨hmem, hne_r, hstrict.2⟩)

/-- Two positive labels lie in the same CRT component at time `t` exactly when their
cut-tree labels lie in the same side of the clock point. -/
lemma mem_component_iff_mem_side (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    U (b + 1) ∈ connectedComponentIn (K t)ᶜ (U (a + 1)) ↔
      L (b + 1) ∈ side (clockPoint h ha hdistinct (a + 1)
        (Nat.succ_le_succ (Nat.zero_le a)) t (le_of_lt ht)) (L (a + 1)) := by
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1 : 1 ≤ a + 1 := Nat.succ_le_succ (Nat.zero_le a)
  let x := clockPoint h ha hdistinct (a + 1) h1 t ht0
  have hx_mem : x ∈ S r (L (a + 1)) := clockPoint_mem_segment h ha hdistinct (a + 1) h1 t ht0
  have hx_clock : (T).τ x = ENNReal.ofReal t := clockPoint_clock h ha hdistinct (a + 1) h1 t ht0
  have hcomp_iff : U (b + 1) ∈ connectedComponentIn (K t)ᶜ (U (a + 1)) ↔
      Disjoint (S (U (a + 1)) (U (b + 1))) (K t) := by
    simpa [fullComponent] using
      (BGW.Fragmentation.mem_fullComponent_iff_disjoint_segment
        (Coding.fourPoint (codedExcursion f))
        (fun x y => (Coding.isRealTree (codedExcursion f) x y).1)
        K t (U (a + 1)) (U (b + 1)))
  have hdisj_iff : Disjoint (S (U (a + 1)) (U (b + 1))) (K t) ↔
      ENNReal.ofReal t < separation f u p (a + 1) (b + 1) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      not_congr (arc_hits_iff f u p h.first_sep (a + 1) (b + 1) ht0), not_le]
  change U (b + 1) ∈ connectedComponentIn (K t)ᶜ (U (a + 1)) ↔
    L (b + 1) ∈ side x (L (a + 1))
  rw [hcomp_iff, hdisj_iff]
  by_cases hab : a = b
  · subst b
    have hx_strict := clockPoint_strictAncestor h ha hdistinct (a + 1) h1 ht
    have hx_ne : L (a + 1) ≠ x := hx_strict.2.symm
    have hmem_side : L (a + 1) ∈ side x (L (a + 1)) := by
      simp only [side, Set.mem_insert_iff]
      exact Or.inr (mem_connectedComponentIn (by simpa using hx_ne))
    have hsep : ENNReal.ofReal t < separation f u p (a + 1) (a + 1) := by
      rw [CutTreeClock.separation_self]
      exact ENNReal.ofReal_lt_top
    exact ⟨fun _ => hmem_side, fun _ => hsep⟩
  · have hne : L (a + 1) ≠ L (b + 1) := hdistinct a b hab
    have hx_strict : IsStrictAncestor r x (L (a + 1)) :=
      clockPoint_strictAncestor h ha hdistinct (a + 1) h1 ht
    have hx_nonleaf : ¬ RealTree.IsLeaf x :=
      clockPoint_not_isLeaf h ha hdistinct (a + 1) h1 ht
    have hx_ne_Lb : L (b + 1) ≠ x := by
      intro hEq
      apply hx_nonleaf
      rw [← hEq]
      exact isLeaf_positive_label h ha b
    rw [CutTreeClock.mem_side_iff_meet_strict h.tree hx_strict hx_ne_Lb]
    have hmeet_notleaf := meet_not_isLeaf h ha hne
    have hmem_meet : meet r (L (a + 1)) (L (b + 1)) ∈ S r (L (a + 1)) :=
      meet_mem_left h.tree r (L (a + 1)) (L (b + 1))
    have hmeet_clock : (T).τ (meet r (L (a + 1)) (L (b + 1))) =
        separation f u p (a + 1) (b + 1) := h.pair_clock a b hab
    have hlt_iff : IsStrictAncestor r x (meet r (L (a + 1)) (L (b + 1))) ↔
        ENNReal.ofReal t < separation f u p (a + 1) (b + 1) := by
      rw [← hmeet_clock]
      constructor
      · intro hstrict
        have := h.clock_strict x _ hstrict hmeet_notleaf
        exact hx_clock ▸ this
      · intro hlt
        rcases isAncestor_total_of_ancestor h.tree hx_mem hmem_meet with hle | hge
        · have hne' : x ≠ meet r (L (a + 1)) (L (b + 1)) := by
            intro hEq
            rw [← hx_clock, hEq] at hlt
            exact (lt_irrefl _) hlt
          exact ⟨hle, hne'⟩
        · have hle' := h.clock_mono _ _ hge
          rw [hx_clock] at hle'
          exact (not_le_of_gt hlt hle').elim
    exact hlt_iff.symm

/-- Two points in the same strict side at a basepoint determine the same side. -/
lemma side_eq_of_mem_side_diff {Z : Type*} [MetricSpace Z] {b x y z : Z}
    (hyx : y ∈ side b x \ {b}) (hyz : y ∈ side b z \ {b}) :
    side b x = side b z := by
  have hyx' : y ∈ connectedComponentIn ({b}ᶜ) x := by
    rcases hyx.1 with h | h
    · exact (hyx.2 h).elim
    · exact h
  have hyz' : y ∈ connectedComponentIn ({b}ᶜ) z := by
    rcases hyz.1 with h | h
    · exact (hyz.2 h).elim
    · exact h
  have hx : connectedComponentIn ({b}ᶜ) x = connectedComponentIn ({b}ᶜ) y :=
    connectedComponentIn_eq hyx'
  have hz : connectedComponentIn ({b}ᶜ) z = connectedComponentIn ({b}ᶜ) y :=
    connectedComponentIn_eq hyz'
  simp only [side]
  rw [hx, hz]

/-- If a positive label lies in the side of a clock point, then that clock point is the
clock point of the positive label. -/
lemma clockPoint_eq_of_mem_side (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) {t : ℝ} (ht : 0 < t)
    (hside : L b ∈ side (clockPoint h ha hdistinct a ha1 t (le_of_lt ht)) (L a)) :
    clockPoint h ha hdistinct b hb1 t (le_of_lt ht) =
      clockPoint h ha hdistinct a ha1 t (le_of_lt ht) := by
  have ht0 : 0 ≤ t := le_of_lt ht
  let x := clockPoint h ha hdistinct a ha1 t ht0
  have hx_strict : IsStrictAncestor r x (L a) :=
    clockPoint_strictAncestor h ha hdistinct a ha1 ht
  have hx_nonleaf : ¬ RealTree.IsLeaf x :=
    clockPoint_not_isLeaf h ha hdistinct a ha1 ht
  have hx_clock : (T).τ x = ENNReal.ofReal t :=
    clockPoint_clock h ha hdistinct a ha1 t ht0
  have hx_desc : IsAncestor r x (L b) :=
    side_subset_descendants h.tree hx_strict.1 (by simpa [x] using hside)
  have hx_ne : x ≠ L b := by
    intro hEq
    apply hx_nonleaf
    rw [hEq]
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact isLeaf_positive_label h ha b'
  have hx_mem_b : x ∈ S r (L b) := hx_desc
  have := clockPoint_eq_of_mem h ha hdistinct b hb1 t ht0 hx_mem_b hx_clock
  exact this.symm

/-- The side attached to a positive label at time `t`. -/
noncomputable def labelSide (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (a : ℕ) (t : ℝ) (ht : 0 ≤ t) : Set Y :=
  side (clockPoint h ha hdistinct (a + 1) (Nat.succ_le_succ (Nat.zero_le a)) t ht)
    (L (a + 1))

/-- Labels in the same CRT component have the same attached side. -/
lemma labelSide_eq_of_sameComp (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {a b : ℕ} {t : ℝ} (ht : 0 < t)
    (hcomp : U (b + 1) ∈ connectedComponentIn (K t)ᶜ (U (a + 1))) :
    labelSide h ha hdistinct b t (le_of_lt ht) =
      labelSide h ha hdistinct a t (le_of_lt ht) := by
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1a : 1 ≤ a + 1 := Nat.succ_le_succ (Nat.zero_le a)
  have h1b : 1 ≤ b + 1 := Nat.succ_le_succ (Nat.zero_le b)
  let xa := clockPoint h ha hdistinct (a + 1) h1a t ht0
  let xb := clockPoint h ha hdistinct (b + 1) h1b t ht0
  have hside : L (b + 1) ∈ side xa (L (a + 1)) := by
    simpa [xa] using (mem_component_iff_mem_side h ha hdistinct a b ht).mp hcomp
  have hxb_eq : xb = xa := by
    exact clockPoint_eq_of_mem_side h ha hdistinct h1a h1b ht hside
  have hx_strict : IsStrictAncestor r xa (L (a + 1)) :=
    clockPoint_strictAncestor h ha hdistinct (a + 1) h1a ht
  have hx_nonleaf : ¬ RealTree.IsLeaf xa :=
    clockPoint_not_isLeaf h ha hdistinct (a + 1) h1a ht
  have hxa_ne_La : L (a + 1) ≠ xa := hx_strict.2.symm
  have hxa_ne_Lb : L (b + 1) ≠ xa := by
    intro hEq
    apply hx_nonleaf
    rw [← hEq]
    exact isLeaf_positive_label h ha b
  have hside_mem : L (b + 1) ∈ side xa (L (a + 1)) \ {xa} :=
    ⟨hside, by simpa using hxa_ne_Lb⟩
  have hLb_mem : L (b + 1) ∈ side xa (L (b + 1)) \ {xa} := by
    refine ⟨?_, by simpa using hxa_ne_Lb⟩
    simp only [side, Set.mem_insert_iff]
    right
    exact mem_connectedComponentIn (by simpa using hxa_ne_Lb)
  have hside_eq : side xa (L (a + 1)) = side xa (L (b + 1)) :=
    side_eq_of_mem_side_diff hside_mem hLb_mem
  change side xb (L (b + 1)) = side xa (L (a + 1))
  rw [hxb_eq, hside_eq]

/-- Equal attached sides imply that the positive labels lie in the same CRT component. -/
lemma sameComp_of_labelSide_eq (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {a b : ℕ} {t : ℝ} (ht : 0 < t)
    (hside : labelSide h ha hdistinct b t (le_of_lt ht) =
      labelSide h ha hdistinct a t (le_of_lt ht)) :
    U (b + 1) ∈ connectedComponentIn (K t)ᶜ (U (a + 1)) := by
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1a : 1 ≤ a + 1 := Nat.succ_le_succ (Nat.zero_le a)
  have h1b : 1 ≤ b + 1 := Nat.succ_le_succ (Nat.zero_le b)
  let xa := clockPoint h ha hdistinct (a + 1) h1a t ht0
  let xb := clockPoint h ha hdistinct (b + 1) h1b t ht0
  have hxb_strict : IsStrictAncestor r xb (L (b + 1)) :=
    clockPoint_strictAncestor h ha hdistinct (b + 1) h1b ht
  have hxb_nonleaf : ¬ RealTree.IsLeaf xb :=
    clockPoint_not_isLeaf h ha hdistinct (b + 1) h1b ht
  have hxb_ne : L (b + 1) ≠ xb := hxb_strict.2.symm
  have hLb_mem : L (b + 1) ∈ side xb (L (b + 1)) := by
    simp only [side, Set.mem_insert_iff]
    right
    exact mem_connectedComponentIn (by simpa using hxb_ne)
  have hLb_mem' : L (b + 1) ∈ labelSide h ha hdistinct b t ht0 := by
    simpa [labelSide, xb] using hLb_mem
  have hmem' : L (b + 1) ∈ labelSide h ha hdistinct a t ht0 := hside ▸ hLb_mem'
  have hmem : L (b + 1) ∈ side xa (L (a + 1)) := by
    simpa [labelSide, xa] using hmem' 
  exact (mem_component_iff_mem_side h ha hdistinct a b ht).mpr (by simpa [xa] using hmem)

/-- Every side `side x y` with `τ x = t > 0` and `x ≺ y` is the attached side of a positive
label. -/
lemma exists_labelSide_eq (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {t : ℝ} (ht : 0 < t) {x y : Y}
    (hclock : (T).τ x = ENNReal.ofReal t) (hxy : IsStrictAncestor r x y) :
    ∃ a : ℕ, labelSide h ha hdistinct a t (le_of_lt ht) = side x y := by
  have ht0 : 0 ≤ t := le_of_lt ht
  have hx_nonleaf : ¬ RealTree.IsLeaf x := by
    by_contra hleaf
    rcases hleaf r y hxy.1 with hxr | hxy'
    · have := clock_root_eq_zero h
      rw [hxr] at hclock
      rw [this] at hclock
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
      rw [← hclock] at hpos
      exact (lt_irrefl _) hpos
    · exact hxy.2 hxy'
  have hopen : IsOpen (side x y \ {x}) :=
    AdditiveCoalescentCoupling.strict_side_open h.tree hxy
  have hne : (side x y \ {x}).Nonempty := by
    refine ⟨y, ?_, ?_⟩
    · simp only [side, Set.mem_insert_iff]
      right
      exact mem_connectedComponentIn (by simpa using hxy.2.symm)
    · simpa using hxy.2.symm
  obtain ⟨k, hk⟩ := h.dense.exists_mem_open hopen hne
  refine ⟨k, ?_⟩
  have hLk_mem : L (k + 1) ∈ side x y \ {x} := hk
  have hx_Lk : IsAncestor r x (L (k + 1)) :=
    side_subset_descendants h.tree hxy.1 hLk_mem.1
  have hx_ne_Lk : x ≠ L (k + 1) := by
    intro hEq
    exact hLk_mem.2 hEq.symm
  have hx_strict_Lk : IsStrictAncestor r x (L (k + 1)) := ⟨hx_Lk, hx_ne_Lk⟩
  have hx_mem : x ∈ S r (L (k + 1)) := hx_Lk
  have hxp : clockPoint h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t ht0 = x :=
    (clockPoint_eq_of_mem h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t ht0
      hx_mem hclock).symm
  have hLa_mem : L (k + 1) ∈ side x (L (k + 1)) \ {x} := by
    refine ⟨?_, ?_⟩
    · simp only [side, Set.mem_insert_iff]
      right
      exact mem_connectedComponentIn (by simpa using hx_ne_Lk.symm)
    · simpa using hx_ne_Lk.symm
  have hLk_mem' : L (k + 1) ∈ side x y \ {x} := hLk_mem
  have hside_eq : side x (L (k + 1)) = side x y :=
    side_eq_of_mem_side_diff hLa_mem hLk_mem'
  simp only [labelSide]
  rw [hxp]
  exact hside_eq

/-- Symmetry of the first separation time. -/
lemma separation_comm (i j : ℕ) :
    separation f u p i j = separation f u p j i :=
  firstSeparation_comm (K) (U i) (U j)

/-- If a component contains two points, they are in the same connected component. -/
lemma mem_connectedComponentIn_of_mem_componentsOf {A : Set X} {C : Set X}
    (hC : C ∈ componentsOf A) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    y ∈ connectedComponentIn A x := by
  obtain ⟨x0, hx0, rfl⟩ := hC
  have hx' : x ∈ connectedComponentIn A x0 := hx
  have hEq : connectedComponentIn A x = connectedComponentIn A x0 :=
    (connectedComponentIn_eq hx').symm
  rwa [hEq]

/-- A connected component containing a point is the connected component of that point. -/
lemma connectedComponentIn_eq_of_mem_componentsOf {A : Set X} {C : Set X}
    (hC : C ∈ componentsOf A) {x : X} (hx : x ∈ C) :
    connectedComponentIn A x = C := by
  obtain ⟨x0, hx0, rfl⟩ := hC
  have hx' : x ∈ connectedComponentIn A x0 := hx
  exact (connectedComponentIn_eq hx').symm

/-- The component of a positive label is a component of the cut complement. -/
lemma connectedComponentIn_mem_componentsOf (ha : ArcGood f u p) (k : ℕ) (t : ℝ) :
    connectedComponentIn (K t)ᶜ (U (k + 1)) ∈ componentsOf (K t)ᶜ := by
  refine ⟨U (k + 1), ?_, rfl⟩
  simpa using ha.uncut (k + 1) t

/-- The component of a positive label has positive CRT mass when positive-label component masses
are positive. -/
lemma crtMass_component_pos_of_posM
    (hposM : ∀ i : ℕ, 1 ≤ i → ∀ s : ℝ, 0 ≤ s → 0 < M i s)
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    0 < crtMass f (connectedComponentIn (K t)ᶜ (U (k + 1))) := by
  have h := hposM (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t ht0
  have heq : M (k + 1) t =
      (crtMass f).real (connectedComponentIn (K t)ᶜ (U (k + 1))) := by
    simp [brownianCutMass, fullComponentMass, fullComponent, crtMass]
  rw [heq] at h
  by_contra hnot
  have hzero : crtMass f (connectedComponentIn (K t)ᶜ (U (k + 1))) = 0 :=
    le_antisymm (le_of_not_gt hnot) (by simp)
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

/-- A clock point is a strict ancestor of a meet with a point on its ancestral segment exactly
when its clock is strictly below the meet clock. -/
lemma isStrictAncestor_clockPoint_meet_iff (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {a : ℕ} (ha1 : 1 ≤ a) {t : ℝ} (ht : 0 < t) {y : Y} :
    IsStrictAncestor r (clockPoint h ha hdistinct a ha1 t (le_of_lt ht))
        (meet r (L a) y) ↔
      ENNReal.ofReal t < (T).τ (meet r (L a) y) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1 : 1 ≤ a' + 1 := Nat.succ_le_succ (Nat.zero_le a')
  set x : Y := clockPoint h ha hdistinct (a' + 1) h1 t ht0 with hxdef
  set m : Y := meet r (L (a' + 1)) y with hmdef
  have hx_mem : x ∈ S r (L (a' + 1)) := by
    rw [hxdef]
    exact clockPoint_mem_segment h ha hdistinct (a' + 1) h1 t ht0
  have hx_clock : (T).τ x = ENNReal.ofReal t := by
    rw [hxdef]
    exact clockPoint_clock h ha hdistinct (a' + 1) h1 t ht0
  have hm_mem : m ∈ S r (L (a' + 1)) := by
    rw [hmdef]
    exact meet_mem_left h.tree r (L (a' + 1)) y
  by_cases hxm : x = m
  · rw [hxm]
    constructor
    · intro hstrict
      exact (isStrictAncestor_irrefl r m hstrict).elim
    · intro hlt
      rw [← hxm] at hlt
      rw [hx_clock] at hlt
      exact (lt_irrefl _ hlt).elim
  · by_cases hleaf : RealTree.IsLeaf m
    · have hm_seg : m ∈ S r (L (a' + 1)) := hm_mem
      rcases hleaf r (L (a' + 1)) hm_seg with hmr | hmLa
      · rw [hmr] at hxm ⊢
        have hx_ne_r : x ≠ r := by
          intro hEq
          rw [hEq, clock_root_eq_zero h] at hx_clock
          have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
          rw [← hx_clock] at hpos
          exact (lt_irrefl _) hpos
        constructor
        · intro hstrict
          have hxr : x = r := by
            have hmem : x ∈ S r r := hstrict.1
            rw [RealTree.mem_segment_iff] at hmem
            rw [dist_comm r x] at hmem
            have h0 : dist x r = 0 := by
              have := dist_self r
              linarith
            exact dist_eq_zero.mp h0
          exact (hx_ne_r hxr).elim
        · intro hlt
          exfalso
          rw [clock_root_eq_zero h] at hlt
          exact (not_lt_of_ge (by simp)) hlt
      · rw [hmLa] at hxm ⊢
        have hx_ne_La : x ≠ L (a' + 1) := by
          rw [hxdef]
          exact (clockPoint_strictAncestor h ha hdistinct (a' + 1) h1 ht).2
        have hx_strict : IsStrictAncestor r x (L (a' + 1)) := by
          rw [hxdef]
          exact clockPoint_strictAncestor h ha hdistinct (a' + 1) h1 ht
        constructor
        · intro _
          rw [clock_positive_label_eq_top h ha a']
          exact ENNReal.ofReal_lt_top
        · intro _
          exact hx_strict
    · constructor
      · intro hstrict
        have := h.clock_strict x m hstrict hleaf
        exact hx_clock ▸ this
      · intro hlt
        rcases isAncestor_total_of_ancestor h.tree hx_mem hm_mem with hle | hge
        · exact ⟨hle, hxm⟩
        · exfalso
          have hle' := h.clock_mono m x hge
          rw [hx_clock] at hle'
          exact not_le_of_gt hlt hle'

/-- Label compatibility for the initial label at a clock point. -/
lemma mem_component_zero_iff_mem_side (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (hzero : ∀ i : ℕ, (T).τ (meet r (L 0) (L (i + 1))) = separation f u p 0 (i + 1))
    (a : ℕ) {t : ℝ} (ht : 0 < t) :
    U 0 ∈ connectedComponentIn (K t)ᶜ (U (a + 1)) ↔
      L 0 ∈ side (clockPoint h ha hdistinct (a + 1)
        (Nat.succ_le_succ (Nat.zero_le a)) t (le_of_lt ht)) (L (a + 1)) := by
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1 : 1 ≤ a + 1 := Nat.succ_le_succ (Nat.zero_le a)
  let x := clockPoint h ha hdistinct (a + 1) h1 t ht0
  have hx_strict : IsStrictAncestor r x (L (a + 1)) :=
    clockPoint_strictAncestor h ha hdistinct (a + 1) h1 ht
  have hx_nonleaf : ¬ RealTree.IsLeaf x :=
    clockPoint_not_isLeaf h ha hdistinct (a + 1) h1 ht
  have hL0_leaf : RealTree.IsLeaf (L 0) := h.root_label.1
  have hL0_ne_x : L 0 ≠ x := by
    intro hEq
    apply hx_nonleaf
    rw [← hEq]
    exact hL0_leaf
  have hcomp_iff : U 0 ∈ connectedComponentIn (K t)ᶜ (U (a + 1)) ↔
      Disjoint (S (U 0) (U (a + 1))) (K t) := by
    have h := BGW.Fragmentation.mem_fullComponent_iff_disjoint_segment
      (Coding.fourPoint (codedExcursion f))
      (fun x y => (Coding.isRealTree (codedExcursion f) x y).1)
      K t (U (a + 1)) (U 0)
    rw [RealTree.segment_comm] at h
    simpa [fullComponent] using h
  have hdisj_iff : Disjoint (S (U 0) (U (a + 1))) (K t) ↔
      ENNReal.ofReal t < separation f u p 0 (a + 1) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      not_congr (arc_hits_iff f u p h.first_sep 0 (a + 1) ht0), not_le]
  rw [hcomp_iff, hdisj_iff, CutTreeClock.mem_side_iff_meet_strict h.tree hx_strict hL0_ne_x]
  have hmeet_eq : meet r (L (a + 1)) (L 0) = meet r (L 0) (L (a + 1)) :=
    (meet_comm h.tree r (L 0) (L (a + 1))).symm
  have hmeet_clock : (T).τ (meet r (L (a + 1)) (L 0)) = separation f u p 0 (a + 1) := by
    rw [hmeet_eq, hzero a]
  have hiff := isStrictAncestor_clockPoint_meet_iff h ha hdistinct h1 ht (y := L 0)
  rw [← hmeet_clock]
  exact hiff.symm

/-- The side subtype attached to a positive label at time `t`. -/
noncomputable def labelSideSubtype (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (k : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht : 0 < t) :
    {A : Set Y // ∃ x y, (T).τ x = ENNReal.ofReal t ∧ IsStrictAncestor r x y ∧ A = side x y} :=
  ⟨labelSide h ha hdistinct k t ht0,
    ⟨clockPoint h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t ht0,
      L (k + 1),
      clockPoint_clock h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t ht0,
      clockPoint_strictAncestor h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) ht,
      rfl⟩⟩

/-- Every side with `τ x = t > 0` and `x ≺ y` is the attached side of some positive label. -/
lemma exists_labelSide_of_side (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {t : ℝ} (ht : 0 < t) {A : Set Y}
    (hS : ∃ x y, (T).τ x = ENNReal.ofReal t ∧ IsStrictAncestor r x y ∧ A = side x y) :
    ∃ k : ℕ, labelSide h ha hdistinct k t (le_of_lt ht) = A := by
  obtain ⟨x, y, hclock, hxy, rfl⟩ := hS
  exact exists_labelSide_eq h ha hdistinct ht hclock hxy

/-- **Deterministic all-label component/side bijection** under `BridgeData`, `ArcGood`, positive
component masses, the label-hitting property for positive-mass components, the clock/mass
identity and the label-zero meet clock. -/
theorem exists_bijection_of_bridgeData_arcGood
    (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    (hposM : ∀ i : ℕ, 1 ≤ i → ∀ s : ℝ, 0 ≤ s → 0 < M i s)
    {t : ℝ} (ht : 0 < t)
    (hlabel : ∀ C ∈ componentsOf (K t)ᶜ, 0 < crtMass f C → ∃ k : ℕ, U (k + 1) ∈ C)
    (hmass : ∀ i : ℕ, 1 ≤ i → ∀ x : Y, x ∈ S r (L i) → (T).τ x ≠ ⊤ →
      ν (side x (L i)) = ENNReal.ofReal (M i ((T).τ x).toReal))
    (hzero : ∀ i : ℕ, (T).τ (meet r (L 0) (L (i + 1))) = separation f u p 0 (i + 1)) :
    ∃ Φ : ComponentAt f u p t ≃ SideAt f u p t,
      (∀ C : ComponentAt f u p t, ν (Φ C : Set Y) = crtMass f (C : Set X)) ∧
      (∀ (C : ComponentAt f u p t) (i : ℕ), U i ∈ (C : Set X) ↔ L i ∈ (Φ C : Set Y)) := by
  classical
  let Ltype := ComponentAt f u p t
  let Rtype := SideAt f u p t
  let Φ : Ltype → Rtype := fun C =>
    let k := (hlabel C.1 C.2.1 C.2.2).choose
    labelSideSubtype h ha hdistinct k t (le_of_lt ht) ht
  let Ψ : Rtype → Ltype := fun A =>
    let a := (exists_labelSide_of_side h ha hdistinct ht A.2).choose
    let C := connectedComponentIn (K t)ᶜ (U (a + 1))
    ⟨C, ⟨connectedComponentIn_mem_componentsOf ha a t,
          crtMass_component_pos_of_posM hposM a (le_of_lt ht)⟩⟩
  have hΦ_spec : ∀ (C : Ltype) {k : ℕ}, U (k + 1) ∈ C.1 →
      Φ C = labelSideSubtype h ha hdistinct k t (le_of_lt ht) ht := by
    intro C k hk
    dsimp only [Φ]
    apply Subtype.ext
    have hchoose : U ((hlabel C.1 C.2.1 C.2.2).choose + 1) ∈ C.1 :=
      (hlabel C.1 C.2.1 C.2.2).choose_spec
    have hsame : U (k + 1) ∈ connectedComponentIn (K t)ᶜ
        (U ((hlabel C.1 C.2.1 C.2.2).choose + 1)) :=
      mem_connectedComponentIn_of_mem_componentsOf C.2.1 hchoose hk
    exact (labelSide_eq_of_sameComp h ha hdistinct ht hsame).symm
  have hΨ_spec : ∀ (A : Rtype) {a : ℕ},
      labelSide h ha hdistinct a t (le_of_lt ht) = A.1 →
      (Ψ A).1 = connectedComponentIn (K t)ᶜ (U (a + 1)) := by
    intro A a ha_eq
    dsimp only [Ψ]
    set a0 := (exists_labelSide_of_side h ha hdistinct ht A.2).choose with ha0def
    have ha0 : labelSide h ha hdistinct a0 t (le_of_lt ht) = A.1 :=
      (exists_labelSide_of_side h ha hdistinct ht A.2).choose_spec
    have hsame : U (a + 1) ∈ connectedComponentIn (K t)ᶜ (U (a0 + 1)) := by
      apply sameComp_of_labelSide_eq h ha hdistinct ht
      rw [ha_eq, ha0]
    exact connectedComponentIn_eq hsame
  have left_inv : Function.LeftInverse Ψ Φ := by
    intro C
    apply Subtype.ext
    set k := (hlabel C.1 C.2.1 C.2.2).choose with hkdef
    have hk : U (k + 1) ∈ C.1 := (hlabel C.1 C.2.1 C.2.2).choose_spec
    have hΦ := hΦ_spec C hk
    have hΦval : (Φ C).1 = labelSide h ha hdistinct k t (le_of_lt ht) := by
      rw [hΦ]
      rfl
    have hΨ := hΨ_spec (Φ C) (a := k) hΦval
    rw [hΨ]
    exact connectedComponentIn_eq_of_mem_componentsOf C.2.1 hk
  have right_inv : Function.RightInverse Ψ Φ := by
    intro A
    apply Subtype.ext
    set a0 := (exists_labelSide_of_side h ha hdistinct ht A.2).choose with ha0def
    have ha0 : labelSide h ha hdistinct a0 t (le_of_lt ht) = A.1 :=
      (exists_labelSide_of_side h ha hdistinct ht A.2).choose_spec
    have hmem : U (a0 + 1) ∈ (Ψ A).1 := by
      dsimp only [Ψ]
      exact mem_connectedComponentIn (by simpa using ha.uncut (a0 + 1) t)
    have hΦ := hΦ_spec (Ψ A) hmem
    have hval : (Φ (Ψ A)).1 = A.1 := by
      rw [hΦ]
      exact ha0
    exact hval
  let Φ_equiv : Ltype ≃ Rtype := ⟨Φ, Ψ, left_inv, right_inv⟩
  refine ⟨Φ_equiv, ?_, ?_⟩
  · intro C
    set k := (hlabel C.1 C.2.1 C.2.2).choose with hkdef
    have hk : U (k + 1) ∈ C.1 := (hlabel C.1 C.2.1 C.2.2).choose_spec
    have hΦ := hΦ_spec C hk
    let x := clockPoint h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hx_mem : x ∈ S r (L (k + 1)) :=
      clockPoint_mem_segment h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hx_clock : (T).τ x = ENNReal.ofReal t :=
      clockPoint_clock h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hx_fin : (T).τ x ≠ ⊤ := by
      rw [hx_clock]
      exact ENNReal.ofReal_ne_top
    have hside_eq : (Φ_equiv C).1 = side x (L (k + 1)) := by
      change (Φ C).1 = side x (L (k + 1))
      rw [hΦ]
      rfl
    have hm := hmass (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) x hx_mem hx_fin
    have hx_toReal : ((T).τ x).toReal = t := by
      rw [hx_clock, ENNReal.toReal_ofReal (le_of_lt ht)]
    have hCeq : C.1 = connectedComponentIn (K t)ᶜ (U (k + 1)) :=
      (connectedComponentIn_eq_of_mem_componentsOf C.2.1 hk).symm
    have hM : M (k + 1) t = (crtMass f).real C.1 := by
      rw [hCeq]
      simp [brownianCutMass, fullComponentMass, fullComponent, crtMass]
    have hreal : ENNReal.ofReal ((crtMass f).real C.1) = crtMass f C.1 := by
      rw [measureReal_def]
      exact ENNReal.ofReal_toReal (measure_ne_top (crtMass f) C.1)
    calc
      ν ((Φ_equiv C) : Set Y) = ν (side x (L (k + 1))) := by rw [hside_eq]
      _ = ENNReal.ofReal (M (k + 1) ((T).τ x).toReal) := hm
      _ = ENNReal.ofReal (M (k + 1) t) := by rw [hx_toReal]
      _ = ENNReal.ofReal ((crtMass f).real C.1) := by rw [hM]
      _ = crtMass f C.1 := hreal
  · intro C i
    set k := (hlabel C.1 C.2.1 C.2.2).choose with hkdef
    have hk : U (k + 1) ∈ C.1 := (hlabel C.1 C.2.1 C.2.2).choose_spec
    have hΦ := hΦ_spec C hk
    let x := clockPoint h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hside_eq : (Φ_equiv C : Set Y) = side x (L (k + 1)) := by
      change (Φ C).1 = side x (L (k + 1))
      rw [hΦ]
      rfl
    have hCeq : C.1 = connectedComponentIn (K t)ᶜ (U (k + 1)) :=
      (connectedComponentIn_eq_of_mem_componentsOf C.2.1 hk).symm
    rw [hside_eq]
    by_cases hi : i = 0
    · subst i
      rw [hCeq]
      simpa [x] using (mem_component_zero_iff_mem_side h ha hdistinct hzero k ht)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hCeq]
      simpa [x] using (mem_component_iff_mem_side h ha hdistinct k j ht)

/-- Components of the cut complement which contain a positive label. -/
abbrev LabelComponentAt (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) (t : ℝ) : Type :=
  {C : Set (CRT f) // C ∈ componentsOf (cutSet f u p t)ᶜ ∧
    ∃ k : ℕ, crtMark f u (k + 1) ∈ C}

/-- **Deterministic label-indexed component/side bijection** without any positive-mass
assumption: components of `(cutSet t)ᶜ` containing a positive label are in mass-preserving,
label-compatible bijection with the sides `side x y` of clock `t > 0`. -/
theorem exists_bijection_labeledComponents
    (h : BridgeData f u p) (ha : ArcGood f u p)
    (hdistinct : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {t : ℝ} (ht : 0 < t)
    (hmass : ∀ i : ℕ, 1 ≤ i → ∀ x : Y, x ∈ S r (L i) → (T).τ x ≠ ⊤ →
      ν (side x (L i)) = ENNReal.ofReal (M i ((T).τ x).toReal))
    (hzero : ∀ i : ℕ, (T).τ (meet r (L 0) (L (i + 1))) = separation f u p 0 (i + 1)) :
    ∃ Φ : LabelComponentAt f u p t ≃ SideAt f u p t,
      (∀ C : LabelComponentAt f u p t, ν (Φ C : Set Y) = crtMass f (C : Set X)) ∧
      (∀ (C : LabelComponentAt f u p t) (i : ℕ), U i ∈ (C : Set X) ↔ L i ∈ (Φ C : Set Y)) := by
  classical
  let Ltype := LabelComponentAt f u p t
  let Rtype := SideAt f u p t
  let Φ : Ltype → Rtype := fun C =>
    let k := C.2.2.choose
    labelSideSubtype h ha hdistinct k t (le_of_lt ht) ht
  let Ψ : Rtype → Ltype := fun A =>
    let a := (exists_labelSide_of_side h ha hdistinct ht A.2).choose
    let C := connectedComponentIn (K t)ᶜ (U (a + 1))
    ⟨C, ⟨connectedComponentIn_mem_componentsOf ha a t,
          ⟨a, mem_connectedComponentIn (by simpa using ha.uncut (a + 1) t)⟩⟩⟩
  have hΦ_spec : ∀ (C : Ltype) {k : ℕ}, U (k + 1) ∈ C.1 →
      Φ C = labelSideSubtype h ha hdistinct k t (le_of_lt ht) ht := by
    intro C k hk
    dsimp only [Φ]
    apply Subtype.ext
    have hchoose : U (C.2.2.choose + 1) ∈ C.1 := C.2.2.choose_spec
    have hsame : U (k + 1) ∈ connectedComponentIn (K t)ᶜ
        (U (C.2.2.choose + 1)) :=
      mem_connectedComponentIn_of_mem_componentsOf C.2.1 hchoose hk
    exact (labelSide_eq_of_sameComp h ha hdistinct ht hsame).symm
  have hΨ_spec : ∀ (A : Rtype) {a : ℕ},
      labelSide h ha hdistinct a t (le_of_lt ht) = A.1 →
      (Ψ A).1 = connectedComponentIn (K t)ᶜ (U (a + 1)) := by
    intro A a ha_eq
    dsimp only [Ψ]
    set a0 := (exists_labelSide_of_side h ha hdistinct ht A.2).choose with ha0def
    have ha0 : labelSide h ha hdistinct a0 t (le_of_lt ht) = A.1 :=
      (exists_labelSide_of_side h ha hdistinct ht A.2).choose_spec
    have hsame : U (a + 1) ∈ connectedComponentIn (K t)ᶜ (U (a0 + 1)) := by
      apply sameComp_of_labelSide_eq h ha hdistinct ht
      rw [ha_eq, ha0]
    exact connectedComponentIn_eq hsame
  have left_inv : Function.LeftInverse Ψ Φ := by
    intro C
    apply Subtype.ext
    set k := C.2.2.choose with hkdef
    have hk : U (k + 1) ∈ C.1 := C.2.2.choose_spec
    have hΦ := hΦ_spec C hk
    have hΦval : (Φ C).1 = labelSide h ha hdistinct k t (le_of_lt ht) := by
      rw [hΦ]
      rfl
    have hΨ := hΨ_spec (Φ C) (a := k) hΦval
    rw [hΨ]
    exact connectedComponentIn_eq_of_mem_componentsOf C.2.1 hk
  have right_inv : Function.RightInverse Ψ Φ := by
    intro A
    apply Subtype.ext
    set a0 := (exists_labelSide_of_side h ha hdistinct ht A.2).choose with ha0def
    have ha0 : labelSide h ha hdistinct a0 t (le_of_lt ht) = A.1 :=
      (exists_labelSide_of_side h ha hdistinct ht A.2).choose_spec
    have hmem : U (a0 + 1) ∈ (Ψ A).1 := by
      dsimp only [Ψ]
      exact mem_connectedComponentIn (by simpa using ha.uncut (a0 + 1) t)
    have hΦ := hΦ_spec (Ψ A) hmem
    have hval : (Φ (Ψ A)).1 = A.1 := by
      rw [hΦ]
      exact ha0
    exact hval
  let Φ_equiv : Ltype ≃ Rtype := ⟨Φ, Ψ, left_inv, right_inv⟩
  refine ⟨Φ_equiv, ?_, ?_⟩
  · intro C
    set k := C.2.2.choose with hkdef
    have hk : U (k + 1) ∈ C.1 := C.2.2.choose_spec
    have hΦ := hΦ_spec C hk
    let x := clockPoint h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hx_mem : x ∈ S r (L (k + 1)) :=
      clockPoint_mem_segment h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hx_clock : (T).τ x = ENNReal.ofReal t :=
      clockPoint_clock h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hx_fin : (T).τ x ≠ ⊤ := by
      rw [hx_clock]
      exact ENNReal.ofReal_ne_top
    have hside_eq : (Φ_equiv C).1 = side x (L (k + 1)) := by
      change (Φ C).1 = side x (L (k + 1))
      rw [hΦ]
      rfl
    have hm := hmass (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) x hx_mem hx_fin
    have hx_toReal : ((T).τ x).toReal = t := by
      rw [hx_clock, ENNReal.toReal_ofReal (le_of_lt ht)]
    have hCeq : C.1 = connectedComponentIn (K t)ᶜ (U (k + 1)) :=
      (connectedComponentIn_eq_of_mem_componentsOf C.2.1 hk).symm
    have hM : M (k + 1) t = (crtMass f).real C.1 := by
      rw [hCeq]
      simp [brownianCutMass, fullComponentMass, fullComponent, crtMass]
    have hreal : ENNReal.ofReal ((crtMass f).real C.1) = crtMass f C.1 := by
      rw [measureReal_def]
      exact ENNReal.ofReal_toReal (measure_ne_top (crtMass f) C.1)
    calc
      ν ((Φ_equiv C) : Set Y) = ν (side x (L (k + 1))) := by rw [hside_eq]
      _ = ENNReal.ofReal (M (k + 1) ((T).τ x).toReal) := hm
      _ = ENNReal.ofReal (M (k + 1) t) := by rw [hx_toReal]
      _ = ENNReal.ofReal ((crtMass f).real C.1) := by rw [hM]
      _ = crtMass f C.1 := hreal
  · intro C i
    set k := C.2.2.choose with hkdef
    have hk : U (k + 1) ∈ C.1 := C.2.2.choose_spec
    have hΦ := hΦ_spec C hk
    let x := clockPoint h ha hdistinct (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t (le_of_lt ht)
    have hside_eq : (Φ_equiv C : Set Y) = side x (L (k + 1)) := by
      change (Φ C).1 = side x (L (k + 1))
      rw [hΦ]
      rfl
    have hCeq : C.1 = connectedComponentIn (K t)ᶜ (U (k + 1)) :=
      (connectedComponentIn_eq_of_mem_componentsOf C.2.1 hk).symm
    rw [hside_eq]
    by_cases hi : i = 0
    · subst i
      rw [hCeq]
      simpa [x] using (mem_component_zero_iff_mem_side h ha hdistinct hzero k ht)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hCeq]
      simpa [x] using (mem_component_iff_mem_side h ha hdistinct k j ht)

/-- Full mass coverage by label connections at the integer horizons suffices at every
real horizon, by monotonicity of the cut sets. -/
private theorem label_hit_of_ae_integer_survivors
    (hs : ∀ n : ℕ, ∀ᵐ z ∂crtMass f, ∃ k : ℕ,
      Disjoint (S z (U (k + 1))) (K n)) :
    ∀ t : ℝ, ∀ C ∈ componentsOf (K t)ᶜ, 0 < crtMass f C →
      ∃ k : ℕ, U (k + 1) ∈ C := by
  intro t C hC hmass
  obtain ⟨n, hn⟩ := exists_nat_ge t
  by_contra hnone
  have hout : ∀ᵐ z ∂crtMass f, z ∉ C := by
    filter_upwards [hs n] with z hz hzC
    obtain ⟨k, hk⟩ := hz
    have hsurvive : Disjoint (S z (U (k + 1))) (K t) :=
      hk.mono_right (cutSet_mono f u p hn)
    have hmem := (mem_fullComponent_iff_disjoint_segment
      (Coding.fourPoint (codedExcursion f))
      (fun a b => (Coding.isRealTree (codedExcursion f) a b).1)
      K t z (U (k + 1))).mpr hsurvive
    change U (k + 1) ∈ connectedComponentIn (K t)ᶜ z at hmem
    rw [connectedComponentIn_eq_of_mem_componentsOf hC hzC] at hmem
    exact hnone ⟨k, hmem⟩
  exact hmass.ne' (measure_eq_zero_iff_ae_notMem.mpr hout)

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

open BGW.Fragmentation.BrownianCutDistanceLaw in
private theorem arcCount_eq_zero_iff_survives (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (a : I) (k : ℕ) (s : ℝ) :
    arcCount f u p a (u k) s = 0 ↔
      Disjoint (RealTree.segment (Coding.projection (codedExcursion f) a)
        (crtMark f u (k + 1))) (cutSet f u p s) := by
  exact geomMeasure_arcStrip_eq_zero_iff _ _ _ _ _ _ _

open BGW.Fragmentation.BrownianCutDistanceLaw in
private theorem ae_integer_survivors (hP : IsBrownianCutRainSource P e v points ξ) (n : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ z ∂crtMass (e ω), ∃ k : ℕ,
      Disjoint (RealTree.segment z (crtMark (e ω) (v ω) (k + 1)))
        (cutSet (e ω) (v ω) (points ω) n) := by
  let G (z : Ω × I) := ∃ k : ℕ,
    arcCount (e z.1) (v z.1) (points z.1) z.2 (v z.1 k) (n : ℝ) = 0
  have hG : MeasurableSet {z | G z} := by
    simp only [G, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun
        (measurable_arcCount (hP.measurable_excursion.comp measurable_fst)
          (hP.measurable_times.comp measurable_fst)
          (fun q => (hP.measurable_points q).comp measurable_fst)
          measurable_snd ((measurable_pi_apply k).comp
            (hP.measurable_times.comp measurable_fst)) measurable_const) measurable_const
  have hsections : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ a ∂(volume : Measure I), G (ω, a) := by
    apply (Measure.ae_ae_comm hG).2
    refine ae_of_all _ fun a => ?_
    filter_upwards [ae_probe_survivors hP (a := fun _ => a) measurable_const] with ω hω
    obtain ⟨k, -, hk⟩ := hω n 1 zero_lt_one
    exact ⟨k, (arcCount_eq_zero_iff_survives _ _ _ _ _ _).mpr hk⟩
  filter_upwards [hsections] with ω hω
  let g := codedExcursion (e ω)
  let A (z : CRT (e ω)) := ∃ k : ℕ,
    Disjoint (RealTree.segment z (crtMark (e ω) (v ω) (k + 1)))
      (cutSet (e ω) (v ω) (points ω) n)
  have hA : MeasurableSet {z | A z} := by
    simp only [A, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    simp_rw [RealTree.segment_comm _ (crtMark (e ω) (v ω) (k + 1))]
    exact measurableSet_geomArcSurvivors (Coding.fourPoint g)
      (fun a b => (Coding.isRealTree g a b).1) (codedMarks (e ω) (v ω))
      (points ω) _ _
  change ∀ᵐ z ∂(volume : Measure I).map (Coding.projection g), A z
  apply (ae_map_iff (Coding.measurable_projection g).aemeasurable hA).2
  filter_upwards [hω] with a ha
  obtain ⟨k, hk⟩ := ha
  exact ⟨k, (arcCount_eq_zero_iff_survives _ _ _ _ _ _).mp hk⟩

/-- Almost surely, every positive-mass component at every positive horizon contains a
positive CRT label. -/
theorem ae_label_hit (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t →
      ∀ C ∈ componentsOf (cutSet (e ω) (v ω) (points ω) t)ᶜ,
        0 < crtMass (e ω) C → ∃ k : ℕ, crtMark (e ω) (v ω) (k + 1) ∈ C := by
  filter_upwards [ae_all_iff.mpr (ae_integer_survivors hP)] with ω hω t _
  exact label_hit_of_ae_integer_survivors hω t

/-- Almost surely, simultaneously for every `t > 0`, the components of `(cutSet t)ᶜ`
containing a positive label are in mass-preserving, label-compatible bijection with the sides
`side x y` of clock `t`. -/
theorem ae_labeledComponents_bijection (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t →
      ∃ Φ : LabelComponentAt (e ω) (v ω) (points ω) t ≃
          SideAt (e ω) (v ω) (points ω) t,
        (∀ C : LabelComponentAt (e ω) (v ω) (points ω) t,
          ((routedCutTree (e ω) (v ω) (points ω)).ν :
            Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
            (Φ C : Set (CutTreeCarrier (e ω) (v ω) (points ω))) =
          crtMass (e ω) (C : Set (CRT (e ω)))) ∧
        (∀ (C : LabelComponentAt (e ω) (v ω) (points ω) t) (i : ℕ),
          crtMark (e ω) (v ω) i ∈ (C : Set (CRT (e ω))) ↔
            cutLabel (e ω) (v ω) (points ω) i ∈
              (Φ C : Set (CutTreeCarrier (e ω) (v ω) (points ω)))) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP,
    CutTreeClock.ae_cutTree_positive_labels_distinct hP,
    CutTreeClock.ae_cutTree_clock_mass_identities_of_source hP,
    CutTreeClock.ae_cutTree_meet_zero_clock hP]
    with ω hb ha hdist hmass0 hzero0 t ht
  let f := e ω
  let u := v ω
  let p := points ω
  have hmass : ∀ i : ℕ, 1 ≤ i → ∀ x : CutTreeCarrier f u p,
      x ∈ RealTree.segment (cutTreeRoot f u p) (cutLabel f u p i) →
      (routedCutTree f u p).τ x ≠ ⊤ →
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
          (side x (cutLabel f u p i)) =
        ENNReal.ofReal (brownianCutMass f u p i ((routedCutTree f u p).τ x).toReal) := by
    intro i hi x hx hfin
    have h := hmass0 i hi x hx hfin
    simpa [CutTreeClock.cutMassAt] using h.2.2
  exact exists_bijection_labeledComponents (f := f) (u := u) (p := p) hb ha hdist ht hmass hzero0

/-- **B4, conditional on the label-hitting property**: almost surely, simultaneously for all
`t > 0`, positive-mass components of `(cutSet t)ᶜ` are in mass-preserving, label-compatible
bijection with the cut-tree sides `side x y`, `τ_x = t`, `x ≺ y`. -/
theorem ae_components_bijection_of_label_hit (hP : IsBrownianCutRainSource P e v points ξ)
    (hlabel : ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t →
      ∀ C ∈ componentsOf (cutSet (e ω) (v ω) (points ω) t)ᶜ,
        0 < crtMass (e ω) C → ∃ k : ℕ, crtMark (e ω) (v ω) (k + 1) ∈ C) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t →
      ∃ Φ : ComponentAt (e ω) (v ω) (points ω) t ≃ SideAt (e ω) (v ω) (points ω) t,
        (∀ C : ComponentAt (e ω) (v ω) (points ω) t,
          ((routedCutTree (e ω) (v ω) (points ω)).ν :
            Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
            (Φ C : Set (CutTreeCarrier (e ω) (v ω) (points ω))) =
          crtMass (e ω) (C : Set (CRT (e ω)))) ∧
        (∀ (C : ComponentAt (e ω) (v ω) (points ω) t) (i : ℕ),
          crtMark (e ω) (v ω) i ∈ (C : Set (CRT (e ω))) ↔
            cutLabel (e ω) (v ω) (points ω) i ∈
              (Φ C : Set (CutTreeCarrier (e ω) (v ω) (points ω)))) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP,
    CutTreeClock.ae_cutTree_positive_labels_distinct hP,
    CutTreeClock.ae_brownianCutMass_pos hP,
    CutTreeClock.ae_cutTree_clock_mass_identities_of_source hP,
    CutTreeClock.ae_cutTree_meet_zero_clock hP, hlabel]
    with ω hb ha hdist hposMω hmass0 hzero0 hlabelω t ht
  let f := e ω
  let u := v ω
  let p := points ω
  have hmass : ∀ i : ℕ, 1 ≤ i → ∀ x : CutTreeCarrier f u p,
      x ∈ RealTree.segment (cutTreeRoot f u p) (cutLabel f u p i) →
      (routedCutTree f u p).τ x ≠ ⊤ →
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
          (side x (cutLabel f u p i)) =
        ENNReal.ofReal (brownianCutMass f u p i ((routedCutTree f u p).τ x).toReal) := by
    intro i hi x hx hfin
    have h := hmass0 i hi x hx hfin
    simpa [CutTreeClock.cutMassAt] using h.2.2
  exact exists_bijection_of_bridgeData_arcGood (f := f) (u := u) (p := p)
    hb ha hdist hposMω ht (hlabelω t ht) hmass hzero0

/-- **Lemma 2.2 body, conditional on the label-hitting property**: the fixed-`t` mass-preserving
bijection of positive-mass components with the sides of clock `t`, in the exact shape of
`lemma_2_2`. -/
theorem ae_lemma_2_2_body_of_label_hit (hP : IsBrownianCutRainSource P e v points ξ)
    (hlabel : ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t →
      ∀ C ∈ componentsOf (cutSet (e ω) (v ω) (points ω) t)ᶜ,
        0 < crtMass (e ω) C → ∃ k : ℕ, crtMark (e ω) (v ω) (k + 1) ∈ C)
    (t : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let Tr := routedCutTree (e ω) (v ω) (points ω)
      ∃ Φ : {C : Set (CRT (e ω)) //
          C ∈ componentsOf (cutSet (e ω) (v ω) (points ω) t)ᶜ ∧ 0 < crtMass (e ω) C} ≃
        {A : Set (CutTreeCarrier (e ω) (v ω) (points ω)) //
          ∃ x y, Tr.τ x = ENNReal.ofReal t ∧ IsStrictAncestor Tr.root x y ∧ A = side x y},
        ∀ C, (Tr.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))) (Φ C : Set _) =
          crtMass (e ω) (C : Set (CRT (e ω))) := by
  filter_upwards [ae_components_bijection_of_label_hit hP hlabel] with ω hω
  obtain ⟨Φ, hmass, -⟩ := hω t ht
  exact ⟨Φ, hmass⟩

/-- Almost surely, simultaneously for all positive horizons, the positive-mass CRT components
and the cut-tree sides at that clock are in mass-preserving, label-compatible bijection. -/
theorem ae_components_bijection (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t →
      ∃ Φ : ComponentAt (e ω) (v ω) (points ω) t ≃ SideAt (e ω) (v ω) (points ω) t,
        (∀ C : ComponentAt (e ω) (v ω) (points ω) t,
          ((routedCutTree (e ω) (v ω) (points ω)).ν :
            Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
            (Φ C : Set (CutTreeCarrier (e ω) (v ω) (points ω))) =
          crtMass (e ω) (C : Set (CRT (e ω)))) ∧
        (∀ (C : ComponentAt (e ω) (v ω) (points ω) t) (i : ℕ),
          crtMark (e ω) (v ω) i ∈ (C : Set (CRT (e ω))) ↔
            cutLabel (e ω) (v ω) (points ω) i ∈
              (Φ C : Set (CutTreeCarrier (e ω) (v ω) (points ω)))) :=
  ae_components_bijection_of_label_hit hP (ae_label_hit hP)

/-- The fixed-horizon mass-preserving bijection of Lemma 2.2. -/
theorem ae_lemma_2_2_body (hP : IsBrownianCutRainSource P e v points ξ)
    (t : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let Tr := routedCutTree (e ω) (v ω) (points ω)
      ∃ Φ : {C : Set (CRT (e ω)) //
          C ∈ componentsOf (cutSet (e ω) (v ω) (points ω) t)ᶜ ∧ 0 < crtMass (e ω) C} ≃
        {A : Set (CutTreeCarrier (e ω) (v ω) (points ω)) //
          ∃ x y, Tr.τ x = ENNReal.ofReal t ∧ IsStrictAncestor Tr.root x y ∧ A = side x y},
        ∀ C, (Tr.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))) (Φ C : Set _) =
          crtMass (e ω) (C : Set (CRT (e ω))) :=
  ae_lemma_2_2_body_of_label_hit hP (ae_label_hit hP) t ht

end AlmostSurely

end CutComponents

end AdditiveCoalescentCoupling
