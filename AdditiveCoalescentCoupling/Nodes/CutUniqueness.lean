module

public import AdditiveCoalescentCoupling.Nodes.CutTails
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockLaw
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockZero
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.CutTreeMass
public import AdditiveCoalescentCoupling.Nodes.Genealogy

/-!
# Positive leaves, label-zero reduction and unique first cuts (Node B6D2)

Deterministic consequences of the bridge data `BridgeData` and the arc event `ArcGood`
(D6, D7 and D8), together with the label-zero first-cut theorem (D9) obtained from a clean
positive proxy and D8.  Almost-sure versions under a Brownian cut-rain source are also
provided.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

section Deterministic

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "S" => RealTree.segment

namespace CutUniqueness

/-! ## Elementary real-tree geometry -/

/-- A point on the degenerate segment from `x` to `x` is `x`. -/
private theorem eq_of_mem_segment_self {Z : Type*} [MetricSpace Z] {x y : Z}
    (h : y ∈ RealTree.segment x x) : y = x := by
  rw [RealTree.mem_segment_iff] at h
  rw [dist_self] at h
  have hsym : dist y x = dist x y := dist_comm y x
  have h0 : dist x y = 0 := by linarith [dist_nonneg (x := x) (y := y)]
  exact (dist_eq_zero.mp h0).symm

/-- On a segment from `p` to `q`, distances from `p` determine distance to the segment. -/
private theorem dist_eq_abs_dist_left_of_mem_segment {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {p q x y : Z}
    (hx : x ∈ RealTree.segment p q) (hy : y ∈ RealTree.segment p q) :
    dist x y = |dist p x - dist p y| := by
  rcases isAncestor_total_of_ancestor ht hx hy with hxy | hyx
  · have h := RealTree.mem_segment_iff.mp hxy
    have hle : dist p x ≤ dist p y := by
      linarith [dist_nonneg (x := x) (y := y)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [dist_comm x y]
  · have h := RealTree.mem_segment_iff.mp hyx
    have hle : dist p y ≤ dist p x := by
      linarith [dist_nonneg (x := y) (y := x)]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [dist_comm y x]

/-- Points of a segment closer to the left endpoint lie on the corresponding prefix. -/
private theorem mem_segment_of_mem_segment_of_dist_le {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {p q x y : Z}
    (hx : x ∈ RealTree.segment p q) (hy : y ∈ RealTree.segment p q)
    (hle : dist p x ≤ dist p y) : x ∈ RealTree.segment p y := by
  rw [RealTree.mem_segment_iff]
  have h := dist_eq_abs_dist_left_of_mem_segment ht hx hy
  rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
  linarith

/-- Coordinate parametrization of a subsegment. -/
private theorem segment_coord_eq_image {Z : Type*} [MetricSpace Z] (ht : RealTree.IsRealTree Z)
    {a b : Z} {γ : ℝ → Z} (hγ : RealTree.IsSegment a b γ) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (dist a b)) (ht' : t ∈ Set.Icc 0 (dist a b)) (hst : s ≤ t) :
    RealTree.segment (γ s) (γ t) = γ '' Set.Icc s t := by
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  ext c
  constructor
  · intro hc
    have hγt_ab : γ t ∈ RealTree.segment a b := by
      rw [RealTree.segment_eq_image h4 hγ]
      exact ⟨t, ht', rfl⟩
    have hγs_aγt : γ s ∈ RealTree.segment a (γ t) := by
      rw [RealTree.mem_segment_iff, hγ.dist_left hs, hγ.dist_left ht']
      have hdist : dist (γ s) (γ t) = |s - t| := hγ.2.2 s hs t ht'
      rw [hdist, abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    have hc_ab : c ∈ RealTree.segment a b :=
      segment_prefix ht hγt_ab (segment_suffix ht hγs_aγt hc)
    rw [RealTree.segment_eq_image h4 hγ] at hc_ab
    obtain ⟨u, hu, rfl⟩ := hc_ab
    have hc' := hc
    rw [RealTree.mem_segment_iff] at hc'
    have hsu : dist (γ s) (γ u) = |s - u| := hγ.2.2 s hs u hu
    have hut : dist (γ u) (γ t) = |u - t| := hγ.2.2 u hu t ht'
    have hst_dist : dist (γ s) (γ t) = |s - t| := hγ.2.2 s hs t ht'
    rw [hsu, hut, hst_dist, abs_of_nonpos (sub_nonpos.mpr hst)] at hc'
    have hsu_le : s ≤ u := by
      by_contra hnot
      have hus : u < s := lt_of_not_ge hnot
      have h1 : |s - u| = s - u := abs_of_nonneg (sub_nonneg.mpr hus.le)
      have h2 : |u - t| = t - u := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hus.le.trans hst))]
        ring
      rw [h1, h2] at hc'
      linarith
    have hu_le : u ≤ t := by
      by_contra hnot
      have htu : t < u := lt_of_not_ge hnot
      have h1 : |u - t| = u - t := abs_of_nonneg (sub_nonneg.mpr htu.le)
      have h2 : |s - u| = u - s := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hst.trans htu.le))]
        ring
      rw [h1, h2] at hc'
      linarith
    exact ⟨u, ⟨hsu_le, hu_le⟩, rfl⟩
  · rintro ⟨u, ⟨hsu, hut⟩, rfl⟩
    rw [RealTree.mem_segment_iff]
    have hu : u ∈ Set.Icc 0 (dist a b) := ⟨hs.1.trans hsu, hut.trans ht'.2⟩
    rw [hγ.2.2 s hs u hu, hγ.2.2 u hu t ht', hγ.2.2 s hs t ht']
    have h1 : |s - u| = u - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hsu)]
      ring
    have h2 : |u - t| = t - u := by
      rw [abs_of_nonpos (sub_nonpos.mpr hut)]
      ring
    have h3 : |s - t| = t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    rw [h1, h2, h3]
    ring

/-- A segment between two points of a segment stays in that segment. -/
private theorem segment_subset_of_mem_segment {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {a b x y : Z}
    (hx : x ∈ RealTree.segment a b) (hy : y ∈ RealTree.segment a b) :
    RealTree.segment x y ⊆ RealTree.segment a b := by
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  obtain ⟨γ, hγ⟩ := (ht a b).1
  let dx := dist a x
  let dy := dist a y
  have hxcoord : γ dx = x := RealTree.eq_of_dist_add_dist h4 hγ hx
  have hycoord : γ dy = y := RealTree.eq_of_dist_add_dist h4 hγ hy
  have hdxI : dx ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hx
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := x) (y := b)]⟩
  have hdyI : dy ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hy
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := y) (y := b)]⟩
  rcases le_total dx dy with hle | hle
  · have hsub := segment_coord_eq_image ht hγ hdxI hdyI hle
    rw [hxcoord, hycoord] at hsub
    intro c hc
    rw [hsub] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨u, ⟨hdxI.1.trans hu.1, hu.2.trans hdyI.2⟩, rfl⟩
  · have hsub := segment_coord_eq_image ht hγ hdyI hdxI hle
    rw [hycoord, hxcoord] at hsub
    intro c hc
    rw [RealTree.segment_comm] at hc
    rw [hsub] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨u, ⟨hdyI.1.trans hu.1, hu.2.trans hdxI.2⟩, rfl⟩

/-- Two distinct points of a segment are separated by every strictly intermediate endpoint. -/
private theorem eq_or_eq_left_of_left_mem_segment {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {p x y q : Z}
    (hx : x ∈ RealTree.segment p q) (hy : y ∈ RealTree.segment p q)
    (hp : p ∈ RealTree.segment x y) : x = p ∨ y = p := by
  rcases isAncestor_total_of_ancestor ht hx hy with hxy | hyx
  · left
    have h1 := RealTree.mem_segment_iff.mp hxy
    have h2 := RealTree.mem_segment_iff.mp hp
    have h0 : dist p x = 0 := by
      have hcomm : dist x p = dist p x := dist_comm x p
      have hcomm2 : dist x y = dist y x := dist_comm x y
      have hcomm3 : dist p y = dist y p := dist_comm p y
      linarith [dist_nonneg (x := p) (y := x)]
    exact (dist_eq_zero.mp h0).symm
  · right
    have h1 := RealTree.mem_segment_iff.mp hyx
    have h2 := RealTree.mem_segment_iff.mp hp
    have h0 : dist p y = 0 := by
      have hcomm : dist y p = dist p y := dist_comm y p
      have hcomm2 : dist y x = dist x y := dist_comm y x
      have hcomm3 : dist p x = dist x p := dist_comm p x
      linarith [dist_nonneg (x := p) (y := y)]
    exact (dist_eq_zero.mp h0).symm


/-- If `c` lies on the segment from `x` to `L` and `y` lies on `x` to `c`, then `y` lies on `x` to `L`. -/
private theorem mem_segment_of_mem_segment_of_mem_segment {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {a b c d : Z}
    (hbc : b ∈ RealTree.segment a c) (hcd : c ∈ RealTree.segment a d) :
    c ∈ RealTree.segment b d := by
  have hbd : b ∈ RealTree.segment a d := segment_prefix ht hcd hbc
  rw [RealTree.mem_segment_iff] at hbc hcd hbd ⊢
  linarith

/-- If `x` lies on `y` to `L` and `y` lies on `x` to `L`, then `x = y`. -/
private theorem eq_of_mem_segment_swap {Z : Type*} [MetricSpace Z] {x y e : Z}
    (hxy : x ∈ RealTree.segment y e) (hyx : y ∈ RealTree.segment x e) : x = y := by
  rw [RealTree.mem_segment_iff] at hxy hyx
  have h0 : dist x y = 0 := by
    have hcomm : dist y x = dist x y := dist_comm y x
    have hnonneg : 0 ≤ dist x y := dist_nonneg
    linarith
  exact dist_eq_zero.mp h0

/-- The meet `meet p w q` lies on every segment from `w` to a point of `⟦p,q⟧`. -/
private theorem meet_mem_segment_of_mem_segment {Z : Type*} [MetricSpace Z]
    (ht : RealTree.IsRealTree Z) {p w q z : Z}
    (hz : z ∈ RealTree.segment p q) :
    meet p w q ∈ RealTree.segment w z := by
  set m := meet p w q with hm_def
  have hm_pq : m ∈ RealTree.segment p q := meet_mem_right ht p w q
  have hm_pw : m ∈ RealTree.segment p w := meet_mem_left ht p w q
  have hm_wq : m ∈ RealTree.segment w q := meet_mem_segment_xy ht p w q
  by_cases hwm : w = m
  · rw [← hwm]
    exact RealTree.left_mem_segment w z
  by_cases hzm_eq : z = m
  · rw [← hzm_eq]
    exact RealTree.right_mem_segment w z
  rcases isAncestor_total_of_ancestor ht hm_pq hz with hmz | hzm
  · -- `m ∈ ⟦p,z⟧`, so `z ∈ ⟦m,q⟧`; then `m` separates `w` and `z`.
    change m ∈ RealTree.segment p z at hmz
    have hz_mq : z ∈ RealTree.segment m q := by
      rw [RealTree.mem_segment_iff] at hmz hz hm_pq
      rw [RealTree.mem_segment_iff]
      have hcomm1 : dist q m = dist m q := dist_comm q m
      have hcomm2 : dist q z = dist z q := dist_comm q z
      linarith
    have hQ_cc_z : q ∈ connectedComponentIn ({m}ᶜ) z := by
      rw [mem_component_iff ht z q m]
      intro hmzq
      have hm_eq_z : m = z := eq_of_mem_segment_swap (x := m) (y := z) (e := q) hmzq hz_mq
      exact (Ne.symm hzm_eq) hm_eq_z
    have hQ_not_cc_w : q ∉ connectedComponentIn ({m}ᶜ) w := by
      rw [mem_component_iff ht w q m]
      exact not_not_intro hm_wq
    by_contra hm_wz
    have hz_cc_w : z ∈ connectedComponentIn ({m}ᶜ) w :=
      (mem_component_iff ht w z m).mpr hm_wz
    have hQ_cc_w : q ∈ connectedComponentIn ({m}ᶜ) w := by
      rw [connectedComponentIn_eq hz_cc_w]
      exact hQ_cc_z
    exact hQ_not_cc_w hQ_cc_w
  · -- `z ∈ ⟦p,m⟧`, so `z ∈ ⟦p,w⟧`; rebase the meet at `z`.
    change z ∈ RealTree.segment p m at hzm
    have hz_w : z ∈ RealTree.segment p w := segment_prefix ht hm_pw hzm
    have hmeet : meet z w q = m := by
      rw [meet_rebase ht hz_w hz]
    have hmem : meet z w q ∈ RealTree.segment z w := meet_mem_left ht z w q
    rw [hmeet] at hmem
    rwa [RealTree.segment_comm]

/-- The first separation time of a pair whose arc has first hit `a` is `a`. -/
private theorem separation_eq_ofReal_of_firstHit (h : BridgeData f u p)
    {i j : ℕ} {a : ℝ} (hfirst : FirstHit f u p (S (U i) (U j)) a) :
    separation f u p i j = ENNReal.ofReal a := by
  apply le_antisymm
  · exact (arc_hits_iff f u p h.first_sep i j hfirst.1).mp ((hfirst.2 a).mpr le_rfl)
  · apply ENNReal.le_of_forall_nnreal_lt
    intro y hy
    have hy' : ENNReal.ofReal (y : ℝ) < ENNReal.ofReal a := by simpa using hy
    have hylt : (y : ℝ) < a := ((ENNReal.ofReal_lt_ofReal_iff').mp hy').1
    have hnonneg : 0 ≤ (y : ℝ) := y.coe_nonneg
    have hnot : ¬ separation f u p i j ≤ ENNReal.ofReal (y : ℝ) := by
      intro hle
      have hne : (S (U i) (U j) ∩ K (y : ℝ)).Nonempty :=
        (arc_hits_iff f u p h.first_sep i j hnonneg).mpr hle
      exact not_lt_of_ge ((hfirst.2 (y : ℝ)).mp hne) hylt
    have : (y : ℝ≥0∞) < separation f u p i j := by simpa using not_le.mp hnot
    exact le_of_lt this

/-- The clock is monotone along the genealogical order. -/
private theorem clock_mono_of_isAncestor {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (ht : RealTree.IsRealTree Z) (root : Z) (ν : Measure Z) {x y : Z}
    (hxy : IsAncestor root x y) : clock root ν x ≤ clock root ν y := by
  unfold clock
  exact lintegral_mono_set (segment_prefix ht hxy)

/-- Finiteness of the clock at non-leaves gives strict monotonicity below them. -/
private theorem clock_strict_of_finite_clock {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (ht : RealTree.IsRealTree Z) (root : Z) (ν : Measure Z)
    [IsProbabilityMeasure ν] [Nontrivial Z]
    (hfinite : ∀ z, ¬ RealTree.IsLeaf z → clock root ν z ≠ ⊤)
    {x y : Z} (hxy : IsStrictAncestor root x y) (hy : ¬ RealTree.IsLeaf y) :
    clock root ν x < clock root ν y := by
  have hpos : 0 < ν (descendants root y) :=
    descendants_mass_pos_of_finite_clock ht root ν hfinite hy
  exact clock_lt_of_strictAncestor ht root y ν hpos (isAncestor_refl root y) hxy

/-- The clock at the root is zero. -/
private theorem clock_root_eq_zero_of_realTree {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (ht : RealTree.IsRealTree Z) (root : Z) (ν : Measure Z) :
    clock root ν root = 0 := by
  unfold clock
  have hzero := RealTree.lengthMeasure_segment
    (BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht) (ht root root).1
  rw [dist_self, ENNReal.ofReal_zero] at hzero
  exact setLIntegral_measure_zero _ _ hzero

/-- Every positive label differs from the cut-tree root. -/
private theorem positive_label_ne_root (h : BridgeData f u p) (k : ℕ) :
    L (k+1) ≠ r := by
  have hpos : ∀ m : ℕ, 0 < separation f u p (m+1) (k+1) ∨ U (m+1) = U (k+1) := by
    intro m
    by_cases hm : U (m+1) = U (k+1)
    · exact Or.inr hm
    · left
      by_contra hnot
      have hzero : separation f u p (m+1) (k+1) = 0 :=
        le_antisymm (le_of_not_gt hnot) (by exact bot_le)
      have hne : (S (U (m+1)) (U (k+1)) ∩ K 0).Nonempty :=
        (arc_hits_iff f u p h.first_sep (m+1) (k+1) le_rfl).mpr (by simp [hzero])
      rw [cutSet_nonpos f u p le_rfl] at hne
      simp at hne
  have hex : ∃ m : ℕ, U (m+1) ≠ U (k+1) := by
    by_contra hno
    have hno_all : ∀ m : ℕ, U (m+1) = U (k+1) := by
      intro m
      by_contra hm
      exact hno ⟨m, hm⟩
    have hconst : ∀ m : ℕ, L (m+1) = L (k+1) := by
      intro m
      apply dist_eq_zero.mp
      rw [dist_cutLabel_eq_integral h (m+1) (k+1)]
      have hsep : separation f u p (m+1) (k+1) = ⊤ := by
        show firstSeparation (cutSet f u p) (U (m+1)) (U (k+1)) = ⊤
        rw [hno_all m]
        simp [firstSeparation, separationTimes]
      have hempty : {s : ℝ | 0 ≤ s ∧ separation f u p (m+1) (k+1) ≤ ENNReal.ofReal s} = ∅ := by
        ext s
        simp [hsep]
      rw [hempty]
      simp
    have hcl : closure (range fun m : ℕ => L (m+1)) = univ := h.dense.closure_range
    have hsub : range (fun m : ℕ => L (m+1)) ⊆ {L (k+1)} := by
      rintro _ ⟨m, rfl⟩
      exact hconst m
    have hr : r = L (k+1) := by
      have : r ∈ closure (range fun m : ℕ => L (m+1)) := by rw [hcl]; trivial
      exact (closure_minimal hsub isClosed_singleton) this
    have hL0 : L 0 = L (k+1) := by
      have : L 0 ∈ closure (range fun m : ℕ => L (m+1)) := by rw [hcl]; trivial
      exact (closure_minimal hsub isClosed_singleton) this
    exact h.root_label.2 (hL0.trans hr.symm)
  obtain ⟨m, hm⟩ := hex
  intro hroot
  have hmk : m ≠ k := by
    intro hmk
    exact hm (by rw [hmk])
  have hpair := h.pair_clock m k hmk
  have hmeet : meet r (L (m+1)) (L (k+1)) = r := by
    rw [hroot]
    exact (meet_eq_right_iff h.tree r (L (m+1)) r).mpr (RealTree.left_mem_segment r (L (m+1)))
  have hτ0 : (routedCutTree f u p).τ r = 0 := by
    change clock r ((routedCutTree f u p).ν : Measure Y) r = 0
    exact clock_root_eq_zero_of_realTree h.tree r ((routedCutTree f u p).ν : Measure Y)
  have hsep_eq : separation f u p (m+1) (k+1) = 0 := by
    rw [← hpair, hmeet]
    exact hτ0
  have hsep_pos : 0 < separation f u p (m+1) (k+1) := by
    rcases hpos m with hpos | heq
    · exact hpos
    · exact (hm heq).elim
  rw [hsep_eq] at hsep_pos
  exact lt_irrefl 0 hsep_pos

/-- For each CRT mark `U i` there is another CRT mark. -/
private theorem exists_crtMark_ne (h : BridgeData f u p) (i : ℕ) :
    ∃ j : ℕ, U j ≠ U i := by
  by_contra hno
  have hallU : ∀ j : ℕ, U j = U i := by
    intro j
    by_contra hj
    exact hno ⟨j, hj⟩
  have hconst : ∀ m : ℕ, L (m+1) = L i := by
    intro m
    apply dist_eq_zero.mp
    rw [dist_cutLabel_eq_integral h (m+1) i]
    have hsep : separation f u p (m+1) i = ⊤ := by
      show firstSeparation (cutSet f u p) (U (m+1)) (U i) = ⊤
      rw [hallU (m+1)]
      simp [firstSeparation, separationTimes]
    have hempty : {s : ℝ | 0 ≤ s ∧ separation f u p (m+1) i ≤ ENNReal.ofReal s} = ∅ := by
      ext s
      simp [hsep]
    rw [hempty]
    simp
  have hcl : closure (range fun m : ℕ => L (m+1)) = univ := h.dense.closure_range
  have hsub : range (fun m : ℕ => L (m+1)) ⊆ {L i} := by
    rintro _ ⟨m, rfl⟩
    exact hconst m
  have hr : r = L i := by
    have : r ∈ closure (range fun m : ℕ => L (m+1)) := by rw [hcl]; trivial
    exact (closure_minimal hsub isClosed_singleton) this
  have hL0 : L 0 = L i := by
    have : L 0 ∈ closure (range fun m : ℕ => L (m+1)) := by rw [hcl]; trivial
    exact (closure_minimal hsub isClosed_singleton) this
  exact h.root_label.2 (hL0.trans hr.symm)


/-- Real interval arithmetic: the sum of distances to two endpoints is the endpoint distance
exactly on their closed interval. -/
private lemma mem_Icc_of_abs_add_eq {a b z : ℝ}
    (h : |a - z| + |z - b| = |a - b|) :
    z ∈ Set.Icc (min a b) (max a b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, Set.mem_Icc]
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    constructor
    · by_contra hnot
      have hza : z < a := lt_of_not_ge hnot
      have h1 : |a - z| = a - z := abs_of_nonneg (sub_nonneg.mpr hza.le)
      have h2 : |z - b| = b - z := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hza.le.trans hab))]
        ring
      rw [h1, h2] at h
      linarith
    · by_contra hnot
      have hbz : b < z := lt_of_not_ge hnot
      have h1 : |a - z| = z - a := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hab.trans hbz.le))]
        ring
      have h2 : |z - b| = z - b := abs_of_nonneg (sub_nonneg.mpr hbz.le)
      rw [h1, h2] at h
      linarith
  · rw [min_eq_right hba, max_eq_left hba, Set.mem_Icc]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    constructor
    · by_contra hnot
      have hzb : z < b := lt_of_not_ge hnot
      have h1 : |a - z| = a - z := abs_of_nonneg (sub_nonneg.mpr (hzb.le.trans hba))
      have h2 : |z - b| = b - z := by
        rw [abs_of_nonpos (sub_nonpos.mpr hzb.le)]
        ring
      rw [h1, h2] at h
      linarith
    · by_contra hnot
      have haz : a < z := lt_of_not_ge hnot
      have h1 : |a - z| = z - a := by
        rw [abs_of_nonpos (sub_nonpos.mpr haz.le)]
        ring
      have h2 : |z - b| = z - b := abs_of_nonneg (sub_nonneg.mpr (hba.trans haz.le))
      rw [h1, h2] at h
      linarith

/-- Real interval arithmetic: being closer to `z` than both endpoints puts `z` strictly between
them. -/
private lemma mem_Ioo_of_abs_sub_lt {a b z m : ℝ}
    (hz : z ∈ Set.Icc (min a b) (max a b))
    (hm1 : |z - m| < |z - a|) (hm2 : |z - m| < |z - b|) :
    m ∈ Set.Ioo (min a b) (max a b) := by
  rcases le_total a b with hab | hba
  · have hza : |z - a| = z - a :=
      abs_of_nonneg (sub_nonneg.mpr (by simpa [min_eq_left hab] using hz.1))
    have hzb : |z - b| = b - z := by
      rw [abs_of_nonpos (sub_nonpos.mpr (by simpa [max_eq_right hab] using hz.2))]
      ring
    rw [hza] at hm1
    rw [hzb] at hm2
    simp only [min_eq_left hab, max_eq_right hab, Set.mem_Ioo]
    constructor
    · linarith [(abs_lt.mp hm1).2]
    · linarith [(abs_lt.mp hm2).1]
  · have hza : |z - a| = a - z := by
      rw [abs_of_nonpos (sub_nonpos.mpr (by simpa [max_eq_left hba] using hz.2))]
      ring
    have hzb : |z - b| = z - b :=
      abs_of_nonneg (sub_nonneg.mpr (by simpa [min_eq_right hba] using hz.1))
    rw [hza] at hm1
    rw [hzb] at hm2
    simp only [min_eq_right hba, max_eq_left hba, Set.mem_Ioo]
    constructor
    · linarith [(abs_lt.mp hm2).2]
    · linarith [(abs_lt.mp hm1).1]

/-- Real interval arithmetic: on an open interval, the two distances add up to the endpoint
distance. -/
private lemma abs_add_eq_of_mem_Ioo {a b m : ℝ}
    (hm : m ∈ Set.Ioo (min a b) (max a b)) :
    |a - m| + |m - b| = |a - b| := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hm
    rw [abs_of_nonpos (sub_nonpos.mpr hm.1.le), abs_of_nonpos (sub_nonpos.mpr hm.2.le),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, max_eq_left hba] at hm
    rw [abs_of_nonneg (sub_nonneg.mpr hm.2.le), abs_of_nonneg (sub_nonneg.mpr hm.1.le),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- A point of `⟦P,Q⟧` closer to `z` than both `c` and `d`, with `z ∈ ⟦c,d⟧`, lies in the open
segment `⟦c,d⟧`. -/
private theorem mem_openSegment_of_mem_segment_of_dist_lt (htX : RealTree.IsRealTree X)
    {P Q c d z m : X}
    (hcE : c ∈ S P Q) (hdE : d ∈ S P Q) (hzE : z ∈ S P Q)
    (hmE : m ∈ S P Q) (hz_cd : z ∈ S c d)
    (hzm_c : dist z m < dist z c) (hzm_d : dist z m < dist z d) :
    m ∈ RealTree.openSegment c d := by
  let sc := dist P c
  let sd := dist P d
  let sz := dist P z
  let sm := dist P m
  have hzc : dist z c = |sz - sc| :=
    dist_eq_abs_dist_left_of_mem_segment htX hzE hcE
  have hzd : dist z d = |sz - sd| :=
    dist_eq_abs_dist_left_of_mem_segment htX hzE hdE
  have hzm : dist z m = |sz - sm| :=
    dist_eq_abs_dist_left_of_mem_segment htX hzE hmE
  have hcd : dist c d = |sc - sd| :=
    dist_eq_abs_dist_left_of_mem_segment htX hcE hdE
  have hcm : dist c m = |sc - sm| :=
    dist_eq_abs_dist_left_of_mem_segment htX hcE hmE
  have hmd : dist m d = |sm - sd| :=
    dist_eq_abs_dist_left_of_mem_segment htX hmE hdE
  have hzI : sz ∈ Set.Icc (min sc sd) (max sc sd) := by
    apply mem_Icc_of_abs_add_eq (a := sc) (b := sd) (z := sz)
    have h := RealTree.mem_segment_iff.mp hz_cd
    rw [dist_comm c z] at h
    rw [hzc, hzd, hcd] at h
    rw [abs_sub_comm sc sz]
    exact h
  have hmI : sm ∈ Set.Ioo (min sc sd) (max sc sd) := by
    apply mem_Ioo_of_abs_sub_lt hzI
    · rw [← hzm, ← hzc]
      exact hzm_c
    · rw [← hzm, ← hzd]
      exact hzm_d
  have hseg : m ∈ S c d := by
    rw [RealTree.mem_segment_iff]
    rw [hcm, hmd, hcd]
    exact abs_add_eq_of_mem_Ioo hmI
  have hm_ne_c : m ≠ c := by
    intro h
    have hsm : sm = sc := by simp [sm, sc, h]
    rcases le_total sc sd with hle | hle
    · rw [min_eq_left hle] at hmI
      linarith [hmI.1, hsm]
    · rw [max_eq_left hle] at hmI
      linarith [hmI.2, hsm]
  have hm_ne_d : m ≠ d := by
    intro h
    have hsm : sm = sd := by simp [sm, sd, h]
    rcases le_total sc sd with hle | hle
    · rw [max_eq_right hle] at hmI
      linarith [hmI.2, hsm]
    · rw [min_eq_right hle] at hmI
      linarith [hmI.1, hsm]
  exact RealTree.mem_openSegment_iff.mpr ⟨hseg, hm_ne_c, hm_ne_d⟩

/-- If `m ∈ ⟦c,d⟧` with `c,d,m ∈ ⟦P,Q⟧` and `c` is closer to `P` than `d`, then `c` lies on
`⟦P,W⟧` and `d` on `⟦Q,W⟧` whenever `m` lies on both `⟦P,W⟧` and `⟦W,Q⟧`. -/
private theorem side_arcs_of_meet_segment (htX : RealTree.IsRealTree X) {P Q W c d m : X}
    (hcE : c ∈ S P Q) (hdE : d ∈ S P Q) (hm_E : m ∈ S P Q)
    (hm_cd : m ∈ S c d) (hm_ne_c : m ≠ c) (hm_ne_d : m ≠ d)
    (hm_PW : m ∈ S P W) (hm_WQ : m ∈ S W Q)
    (hc_le_hd : dist P c ≤ dist P d) :
    c ∈ S P W ∧ d ∈ S Q W := by
  have hcd_ord : c ∈ S P d :=
    mem_segment_of_mem_segment_of_dist_le htX hcE hdE hc_le_hd
  have hm_Pd : m ∈ S P d := by
    have hdPd : d ∈ S P d := RealTree.right_mem_segment P d
    exact segment_subset_of_mem_segment htX hcd_ord hdPd hm_cd
  have hc_Pm : c ∈ S P m := by
    rcases isAncestor_total_of_ancestor htX hcE hm_E with hcm | hmc
    · exact hcm
    · change m ∈ S P c at hmc
      have hcmd : c ∈ S m d := mem_segment_of_mem_segment_of_mem_segment htX hmc hcd_ord
      have hm_eq_c : m = c := eq_of_mem_segment_swap hm_cd hcmd
      exact (hm_ne_c hm_eq_c).elim
  have hc_PW : c ∈ S P W := segment_prefix htX hm_PW hc_Pm
  have hd_Pm_false : d ∉ S P m := by
    intro hdPm
    have hdm : d = m := isAncestor_antisymm htX hdPm hm_Pd
    exact hm_ne_d hdm.symm
  have hd_mQ : d ∈ S m Q := by
    have hd_split : d ∈ S P m ∪ S m Q := by
      have := segment_split htX hm_E
      rwa [this] at hdE
    rcases hd_split with h | h
    · exact (hd_Pm_false h).elim
    · exact h
  have hd_WQ : d ∈ S W Q := segment_suffix htX hm_WQ hd_mQ
  exact ⟨hc_PW, by rwa [RealTree.segment_comm Q W]⟩

/-- A clean proxy arc transfers the first-hit time to either endpoint arc. -/
private theorem firstHit_of_clean_proxy
    {i j k : ℕ} {a : ℝ} {N : ℕ} {z : X}
    (hfirst : FirstHit f u p (S (U i) (U j)) a)
    (hzE : z ∈ S (U i) (U j))
    (haN : a < (N : ℝ))
    (hclean : Disjoint (S z (U k)) (K N))
    (hcut : (S (U i) (U k) ∩ K a).Nonempty) :
    FirstHit f u p (S (U i) (U k)) a := by
  let htX : RealTree.IsRealTree X := Coding.isRealTree (codedExcursion f)
  refine ⟨hfirst.1, fun s => ?_⟩
  constructor
  · rintro ⟨x, hxS, hxK⟩
    by_contra hnot
    have hsa : s < a := lt_of_not_ge hnot
    have hx_union : x ∈ S (U i) z ∪ S z (U k) :=
      segment_subset_union htX (U i) (U k) z hxS
    rcases hx_union with hx1 | hx2
    · have hxE : x ∈ S (U i) (U j) := segment_prefix htX hzE hx1
      exact hnot ((hfirst.2 s).mp ⟨x, hxE, hxK⟩)
    · have hsN : s < (N : ℝ) := lt_trans hsa haN
      have hxKN : x ∈ K N := cutSet_mono f u p (le_of_lt hsN) hxK
      exact Set.disjoint_left.mp hclean hx2 hxKN
  · intro has
    obtain ⟨x, hxS, hxK⟩ := hcut
    exact ⟨x, hxS, cutSet_mono f u p has hxK⟩

/-- The root of the cut-tree is a leaf. -/
private theorem isLeaf_root (h : BridgeData f u p) : RealTree.IsLeaf r := by
  have : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  exact (isLeaf_iff_degree_eq_one h.tree r).mpr h.root_degree

/-- The meet of two distinct leaves different from the root is a branchpoint strictly below
both. -/
private theorem branchpoint_meet_of_leaves (h : BridgeData f u p) {x y : Y}
    (hx : RealTree.IsLeaf x) (hy : RealTree.IsLeaf y)
    (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y) :
    IsBranchpoint (meet r x y) ∧ IsStrictAncestor r (meet r x y) x ∧
      IsStrictAncestor r (meet r x y) y := by
  have hrootleaf : RealTree.IsLeaf r := isLeaf_root h
  have hnotxy : ¬ IsAncestor r x y := by
    intro hmem
    rcases hx r y hmem with h | h
    · exact hxr h
    · exact hxy h
  have hnotyx : ¬ IsAncestor r y x := by
    intro hmem
    rcases hy r x hmem with h | h
    · exact hyr h
    · exact hxy h.symm
  have hbr := meet_branch_of_not_isAncestor_of_isLeaf h.tree hrootleaf hxr hyr hnotxy hnotyx
  have hstrict := meet_strictAncestors_of_not_isAncestor h.tree hnotxy hnotyx
  exact ⟨hbr, hstrict.1, hstrict.2.1⟩

/-- The meet of two distinct positive leaves is not a leaf. -/
private theorem not_isLeaf_meet_positive (h : BridgeData f u p) {x y : Y}
    (hx : RealTree.IsLeaf x) (hy : RealTree.IsLeaf y)
    (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y) :
    ¬ RealTree.IsLeaf (meet r x y) := by
  have : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  intro hleaf
  have hdeg1 := (isLeaf_iff_degree_eq_one h.tree (meet r x y)).mp hleaf
  have hbr := (branchpoint_meet_of_leaves h hx hy hxr hyr hxy).1
  have h3 : (3 : ℕ∞) ≤ RealTree.degree (meet r x y) := hbr
  rw [hdeg1] at h3
  norm_num at h3


/-- A clean proxy arc sharing the target endpoint transfers the first-hit time to the
positive-positive arc. -/
private theorem firstHit_of_clean_shared_endpoint
    {a b w : X} {t : ℝ} {N : ℕ}
    (hfirst : FirstHit f u p (S a b) t)
    (htN : t < (N : ℝ))
    (hclean : Disjoint (S a w) (K N))
    (hcut : (S w b ∩ K t).Nonempty) :
    FirstHit f u p (S w b) t := by
  let htX : RealTree.IsRealTree X := Coding.isRealTree (codedExcursion f)
  refine ⟨hfirst.1, fun s => ?_⟩
  constructor
  · rintro ⟨x, hxS, hxK⟩
    by_contra hnot
    have hst : s < t := lt_of_not_ge hnot
    have hx_union : x ∈ S w a ∪ S a b :=
      segment_subset_union htX w b a hxS
    rw [RealTree.segment_comm w a] at hx_union
    rcases hx_union with hx1 | hx2
    · have hsN : s < (N : ℝ) := lt_trans hst htN
      have hxKN : x ∈ K N := cutSet_mono f u p (le_of_lt hsN) hxK
      exact Set.disjoint_left.mp hclean hx1 hxKN
    · exact hnot ((hfirst.2 s).mp ⟨x, hx2, hxK⟩)
  · intro hts
    obtain ⟨x, hxS, hxK⟩ := hcut
    exact ⟨x, hxS, cutSet_mono f u p hts hxK⟩

end CutUniqueness

/-! ## D6: positive labels are leaves -/

/-- D6: near every mark `U i` there is a distinct positive mark whose arc to `U i` is clean at
horizon `n`. -/
theorem exists_distinct_near_label (h : BridgeData f u p) (ha : ArcGood f u p)
    (i n : ℕ) :
    ∃ k : ℕ, U (k+1) ≠ U i ∧ Disjoint (S (U i) (U (k+1))) (K n) := by
  let htX : RealTree.IsRealTree X := Coding.isRealTree (codedExcursion f)
  obtain ⟨j, hji⟩ := CutUniqueness.exists_crtMark_ne h i
  have hUij : U i ≠ U j := Ne.symm hji
  have hz_exists : ∃ z : X, z ∈ ProbeRange f u i j ∧ z ∈ S (U i) (U j) ∧ z ≠ U i ∧
      Disjoint (S (U i) z) (K n) := by
    let E : Set X := S (U i) (U j)
    have hAfin : (E ∩ K n).Finite := by
      have hsub : E ∩ K n ⊆ Prod.snd '' (ArcAtoms f u p i j n) := by
        rintro c ⟨hcE, hcK⟩
        obtain ⟨t, ht, hatom⟩ := (mem_cutSet_iff_atom f u p (n : ℝ) c).mp hcK
        refine ⟨(t, c), ?_, rfl⟩
        exact ⟨⟨by simpa using ht, hcE⟩, hatom⟩
      exact ((ha.finite i j n).image Prod.snd).subset hsub
    by_cases hAne : (E ∩ K n).Nonempty
    · obtain ⟨c0, hc0A, hmin⟩ :=
        Set.exists_min_image (E ∩ K n) (fun c => dist (U i) c) hAfin hAne
      have hc0E : c0 ∈ E := hc0A.1
      have hc0K : c0 ∈ K n := hc0A.2
      have hc0_ne : U i ≠ c0 := by
        intro heq
        exact ha.uncut i n (heq.symm ▸ hc0K)
      obtain ⟨z, hzRange, hzopen⟩ :=
        probe_between f u i j (RealTree.left_mem_segment (U i) (U j)) hc0E hc0_ne
      have hzseg : z ∈ S (U i) c0 := (RealTree.mem_openSegment_iff.mp hzopen).1
      have hz_ne : z ≠ U i := (RealTree.mem_openSegment_iff.mp hzopen).2.1
      have hzE : z ∈ E := segment_prefix htX hc0E hzseg
      have hzlt : dist (U i) z < dist (U i) c0 := by
        have hmem := RealTree.mem_segment_iff.mp hzseg
        have hne : z ≠ c0 := (RealTree.mem_openSegment_iff.mp hzopen).2.2
        have hpos : 0 < dist z c0 := dist_pos.mpr hne
        linarith [dist_comm (U i) z]
      have hclean : Disjoint (S (U i) z) (K n) := by
        rw [Set.disjoint_left]
        intro x hxS hxK
        have hxE : x ∈ E := segment_prefix htX hc0E (segment_prefix htX hzseg hxS)
        have hle : dist (U i) x ≤ dist (U i) z := by
          have hmem := RealTree.mem_segment_iff.mp hxS
          linarith [dist_nonneg (x := x) (y := z)]
        exact not_lt_of_ge (hmin x ⟨hxE, hxK⟩) (lt_of_le_of_lt hle hzlt)
      exact ⟨z, hzRange, hzE, hz_ne, hclean⟩
    · have hAempty : E ∩ K n = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
      obtain ⟨z, hzRange, hzopen⟩ :=
        probe_between f u i j (RealTree.left_mem_segment (U i) (U j))
          (RealTree.right_mem_segment (U i) (U j)) hUij
      have hzseg : z ∈ S (U i) (U j) := (RealTree.mem_openSegment_iff.mp hzopen).1
      have hz_ne : z ≠ U i := (RealTree.mem_openSegment_iff.mp hzopen).2.1
      have hclean : Disjoint (S (U i) z) (K n) := by
        rw [Set.disjoint_left]
        intro x hxS hxK
        have hxE : x ∈ E := segment_prefix htX hzseg hxS
        have hmem : x ∈ E ∩ K n := ⟨hxE, hxK⟩
        rw [hAempty] at hmem
        exact hmem
      exact ⟨z, hzRange, hzseg, hz_ne, hclean⟩
  obtain ⟨z, hzRange, hzE, hz_ne, hclean⟩ := hz_exists
  let ε : ℝ := dist z (U i)
  have hε : 0 < ε := dist_pos.mpr hz_ne
  obtain ⟨k, hkdist, hkclean⟩ := ha.near i j z hzRange n ε hε
  refine ⟨k, ?_, ?_⟩
  · intro heq
    have : dist z (U (k+1)) = ε := by rw [heq]
    linarith
  · rw [Set.disjoint_left]
    intro x hxS hxK
    have hx_union : x ∈ S (U i) z ∪ S z (U (k+1)) :=
      segment_subset_union htX (U i) (U (k+1)) z hxS
    rcases hx_union with hx1 | hx2
    · exact Set.disjoint_left.mp hclean hx1 hxK
    · exact Set.disjoint_left.mp hkclean hx2 hxK

/-- D6: the clock at every positive label is infinite. -/
theorem clock_positive_label_eq_top (h : BridgeData f u p) (ha : ArcGood f u p) (i : ℕ) :
    (routedCutTree f u p).τ (L (i+1)) = ⊤ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  apply iSup_le
  intro n
  obtain ⟨k, hUk, hdisj⟩ := exists_distinct_near_label h ha (i+1) n
  have hik : i ≠ k := by
    intro heq
    exact hUk (by simp [heq])
  have hsep_gt : ENNReal.ofReal (n : ℝ) < separation f u p (i+1) (k+1) := by
    have hne : ¬ separation f u p (i+1) (k+1) ≤ ENNReal.ofReal (n : ℝ) := by
      intro hle
      have hhit := (arc_hits_iff f u p h.first_sep (i+1) (k+1) (Nat.cast_nonneg n)).mpr hle
      obtain ⟨x, hxS, hxK⟩ := hhit
      exact Set.disjoint_left.mp hdisj hxS hxK
    exact not_le.mp hne
  have hclock_le : separation f u p (i+1) (k+1) ≤ (routedCutTree f u p).τ (L (i+1)) := by
    calc separation f u p (i+1) (k+1)
        = (routedCutTree f u p).τ (meet r (L (i+1)) (L (k+1))) := (h.pair_clock i k hik).symm
      _ ≤ (routedCutTree f u p).τ (L (i+1)) :=
          h.clock_mono _ _ (meet_le_left h.tree r (L (i+1)) (L (k+1)))
  exact le_of_lt (lt_of_lt_of_le (by simpa [ENNReal.ofReal_natCast] using hsep_gt) hclock_le)

/-- D6: every positive label is a leaf. -/
theorem isLeaf_positive_label (h : BridgeData f u p) (ha : ArcGood f u p) (i : ℕ) :
    RealTree.IsLeaf (L (i+1)) := by
  by_contra hnot
  exact h.finite_clock _ hnot (clock_positive_label_eq_top h ha i)

/-! ## D7: positive proxies -/

/-- D7: every label, including label zero, has clean positive proxies at every horizon, with cut
distance below any prescribed positive bound. -/
theorem exists_positive_proxy (h : BridgeData f u p) (ha : ArcGood f u p)
    (i n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      Disjoint (S (U i) (U (k+1))) (K n) ∧
      dist (L i) (L (k+1)) < ε := by
  obtain ⟨N0, hN0⟩ := uniform_dist_of_survival h ha ε hε
  let N : ℕ := max n N0
  obtain ⟨k, _, hdisjN⟩ := exists_distinct_near_label h ha i N
  have hdisjn : Disjoint (S (U i) (U (k+1))) (K n) := by
    rw [Set.disjoint_left] at hdisjN ⊢
    intro x hxS hxK
    exact hdisjN hxS (cutSet_mono f u p (by exact_mod_cast le_max_left n N0) hxK)
  have hdist : dist (L i) (L (k+1)) < ε :=
    hN0 N (le_max_right n N0) i (k+1) hdisjN
  exact ⟨k, hdisjn, hdist⟩


/-! ## D8: at most one first location -/

/-- D8: at most one point of a sampled arc can be a first cut location. -/
theorem first_locations_subsingleton (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} {a : ℝ}
    (hfirst : FirstHit f u p (S (U (i+1)) (U (j+1))) a) :
    (S (U (i+1)) (U (j+1)) ∩ K a).Subsingleton := by
  let htX : RealTree.IsRealTree X := Coding.isRealTree (codedExcursion f)
  let P : X := U (i+1)
  let Q : X := U (j+1)
  intro c hc d hd
  by_contra hcd
  have hcE : c ∈ S P Q := hc.1
  have hcK : c ∈ K a := hc.2
  have hdE : d ∈ S P Q := hd.1
  have hdK : d ∈ K a := hd.2
  have hc_ne_P : c ≠ P := by
    intro hcp
    have hPK : P ∈ K a := hcp ▸ hcK
    exact ha.uncut (i+1) a (by simpa [P] using hPK)
  have hc_ne_Q : c ≠ Q := by
    intro hcq
    have hQK : Q ∈ K a := hcq ▸ hcK
    exact ha.uncut (j+1) a (by simpa [Q] using hQK)
  have hd_ne_P : d ≠ P := by
    intro hdp
    have hPK : P ∈ K a := hdp ▸ hdK
    exact ha.uncut (i+1) a (by simpa [P] using hPK)
  have hd_ne_Q : d ≠ Q := by
    intro hdq
    have hQK : Q ∈ K a := hdq ▸ hdK
    exact ha.uncut (j+1) a (by simpa [Q] using hQK)
  have hP_ne_Q : P ≠ Q := by
    intro hPQ
    have hc_self : c ∈ S P P := by simpa [hPQ] using hcE
    exact hc_ne_P (CutUniqueness.eq_of_mem_segment_self hc_self)
  obtain ⟨z, hzRange, hzopen⟩ := probe_between f u (i+1) (j+1) hcE hdE hcd
  have hzseg : z ∈ S c d := (RealTree.mem_openSegment_iff.mp hzopen).1
  have hz_ne_c : z ≠ c := (RealTree.mem_openSegment_iff.mp hzopen).2.1
  have hz_ne_d : z ≠ d := (RealTree.mem_openSegment_iff.mp hzopen).2.2
  have hzE : z ∈ S P Q := by
    have hdE' := hdE
    rw [segment_split htX hcE] at hdE'
    rcases hdE' with hdPc | hdcQ
    · have hsub : S c d ⊆ S P c :=
        CutUniqueness.segment_subset_of_mem_segment htX (RealTree.right_mem_segment P c) hdPc
      exact segment_prefix htX hcE (hsub hzseg)
    · have hsub : S c d ⊆ S c Q :=
        CutUniqueness.segment_subset_of_mem_segment htX (RealTree.left_mem_segment c Q) hdcQ
      exact segment_suffix htX hcE (hsub hzseg)
  have hz_ne_P : z ≠ P := by
    intro hzP
    have hPcd : P ∈ S c d := by rwa [hzP] at hzseg
    rcases CutUniqueness.eq_or_eq_left_of_left_mem_segment htX hcE hdE hPcd with hcP | hdP
    · exact hc_ne_P hcP
    · exact hd_ne_P hdP
  have hz_ne_Q : z ≠ Q := by
    intro hzQ
    have hQcd : Q ∈ S c d := by rwa [hzQ] at hzseg
    have hcE' : c ∈ S Q P := by rwa [RealTree.segment_comm P Q] at hcE
    have hdE' : d ∈ S Q P := by rwa [RealTree.segment_comm P Q] at hdE
    rcases CutUniqueness.eq_or_eq_left_of_left_mem_segment htX (p := Q) (q := P) hcE' hdE' hQcd with hcQ | hdQ
    · exact hc_ne_Q hcQ
    · exact hd_ne_Q hdQ
  obtain ⟨N, hN⟩ := exists_nat_gt a
  let δ : ℝ := min (dist z c) (min (dist z d) (min (dist z P) (dist z Q)))
  have hδpos : 0 < δ := by
    have h1 : 0 < dist z c := dist_pos.mpr hz_ne_c
    have h2 : 0 < dist z d := dist_pos.mpr hz_ne_d
    have h3 : 0 < dist z P := dist_pos.mpr hz_ne_P
    have h4 : 0 < dist z Q := dist_pos.mpr hz_ne_Q
    exact lt_min h1 (lt_min h2 (lt_min h3 h4))
  obtain ⟨k, hkdist, hkclean⟩ :=
    ha.near (i+1) (j+1) z hzRange N (δ / 2) (by positivity)
  let W : X := U (k+1)
  have hδ_c : δ ≤ dist z c := min_le_left _ _
  have hδ_d : δ ≤ dist z d := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_P : δ ≤ dist z P := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_Q : δ ≤ dist z Q := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hdist_c : dist z W < dist z c := by
    have hk' : dist z W < δ / 2 := hkdist
    linarith
  have hdist_d : dist z W < dist z d := by
    have hk' : dist z W < δ / 2 := hkdist
    linarith
  have hdist_P : dist z W < dist z P := by
    have hk' : dist z W < δ / 2 := hkdist
    linarith
  have hdist_Q : dist z W < dist z Q := by
    have hk' : dist z W < δ / 2 := hkdist
    linarith
  have hW_ne_P : W ≠ P := by
    intro hWP
    have : dist z W = dist z P := by rw [hWP]
    linarith
  have hW_ne_Q : W ≠ Q := by
    intro hWQ
    have : dist z W = dist z Q := by rw [hWQ]
    linarith
  let m : X := meet P W Q
  have hm_E : m ∈ S P Q := meet_mem_right htX P W Q
  have hm_PW : m ∈ S P W := meet_mem_left htX P W Q
  have hm_WQ : m ∈ S W Q := meet_mem_segment_xy htX P W Q
  have hm_Wz : m ∈ S W z := CutUniqueness.meet_mem_segment_of_mem_segment htX hzE
  have hzm_le : dist z m ≤ dist z W := by
    have hmem := RealTree.mem_segment_iff.mp hm_Wz
    have hcomm : dist z W = dist W z := dist_comm z W
    have hcomm2 : dist z m = dist m z := dist_comm z m
    linarith [dist_nonneg (x := W) (y := m)]
  have hzm_c : dist z m < dist z c := lt_of_le_of_lt hzm_le hdist_c
  have hzm_d : dist z m < dist z d := lt_of_le_of_lt hzm_le hdist_d
  have hm_open : m ∈ RealTree.openSegment c d :=
    CutUniqueness.mem_openSegment_of_mem_segment_of_dist_lt htX hcE hdE hzE hm_E hzseg hzm_c hzm_d
  have hm_cd : m ∈ S c d := (RealTree.mem_openSegment_iff.mp hm_open).1
  have hm_ne_c : m ≠ c := (RealTree.mem_openSegment_iff.mp hm_open).2.1
  have hm_ne_d : m ≠ d := (RealTree.mem_openSegment_iff.mp hm_open).2.2
  have harcs : (c ∈ S P W ∧ d ∈ S Q W) ∨ (d ∈ S P W ∧ c ∈ S Q W) := by
    rcases le_total (dist P c) (dist P d) with hle | hle
    · exact Or.inl (CutUniqueness.side_arcs_of_meet_segment htX hcE hdE hm_E hm_cd hm_ne_c hm_ne_d
        hm_PW hm_WQ hle)
    · have hm_dc : m ∈ S d c := by simpa [RealTree.segment_comm c d] using hm_cd
      exact Or.inr (CutUniqueness.side_arcs_of_meet_segment htX hdE hcE hm_E hm_dc hm_ne_d hm_ne_c
        hm_PW hm_WQ hle)
  have hsep_PQ : separation f u p (i+1) (j+1) = ENNReal.ofReal a :=
    CutUniqueness.separation_eq_ofReal_of_firstHit h (by simpa [P, Q] using hfirst)
  have hsep_PW : separation f u p (i+1) (k+1) = ENNReal.ofReal a := by
    have hcut_PW : (S P W ∩ K a).Nonempty := by
      rcases harcs with h | h
      · exact ⟨c, h.1, hcK⟩
      · exact ⟨d, h.1, hdK⟩
    have hfirst_PW : FirstHit f u p (S (U (i+1)) (U (k+1))) a :=
      CutUniqueness.firstHit_of_clean_proxy (i := i+1) (j := j+1) (k := k+1)
        (a := a) (N := N) (z := z) (by simpa [P, Q] using hfirst)
        (by simpa [P, Q] using hzE) hN (by simpa [W] using hkclean) hcut_PW
    exact CutUniqueness.separation_eq_ofReal_of_firstHit h hfirst_PW
  have hsep_QW : separation f u p (j+1) (k+1) = ENNReal.ofReal a := by
    have hcut_QW : (S Q W ∩ K a).Nonempty := by
      rcases harcs with h | h
      · exact ⟨d, h.2, hdK⟩
      · exact ⟨c, h.2, hcK⟩
    have hfirst_QP : FirstHit f u p (S (U (j+1)) (U (i+1))) a := by
      simpa [P, Q, RealTree.segment_comm] using hfirst
    have hzE_Q : z ∈ S (U (j+1)) (U (i+1)) := by
      simpa [P, Q, RealTree.segment_comm] using hzE
    have hfirst_QW : FirstHit f u p (S (U (j+1)) (U (k+1))) a :=
      CutUniqueness.firstHit_of_clean_proxy (i := j+1) (j := i+1) (k := k+1)
        (a := a) (N := N) (z := z) hfirst_QP hzE_Q hN (by simpa [W] using hkclean) hcut_QW
    exact CutUniqueness.separation_eq_ofReal_of_firstHit h hfirst_QW
  have hij : i ≠ j := by
    intro heq
    exact hP_ne_Q (by simp [P, Q, heq])
  have hik : i ≠ k := by
    intro heq
    exact hW_ne_P (by simp [W, P, heq])
  have hjk : j ≠ k := by
    intro heq
    exact hW_ne_Q (by simp [W, Q, heq])
  have hclock_PQ : (routedCutTree f u p).τ (meet r (L (i+1)) (L (j+1))) = ENNReal.ofReal a := by
    rw [h.pair_clock i j hij, hsep_PQ]
  have hclock_PW : (routedCutTree f u p).τ (meet r (L (i+1)) (L (k+1))) = ENNReal.ofReal a := by
    rw [h.pair_clock i k hik, hsep_PW]
  have hclock_QW : (routedCutTree f u p).τ (meet r (L (j+1)) (L (k+1))) = ENNReal.ofReal a := by
    rw [h.pair_clock j k hjk, hsep_QW]
  have hLP_leaf : RealTree.IsLeaf (L (i+1)) := isLeaf_positive_label h ha i
  have hLQ_leaf : RealTree.IsLeaf (L (j+1)) := isLeaf_positive_label h ha j
  have hLW_leaf : RealTree.IsLeaf (L (k+1)) := isLeaf_positive_label h ha k
  have hLP_r : L (i+1) ≠ r := CutUniqueness.positive_label_ne_root h i
  have hLQ_r : L (j+1) ≠ r := CutUniqueness.positive_label_ne_root h j
  have hLW_r : L (k+1) ≠ r := CutUniqueness.positive_label_ne_root h k
  have hLP_ne_LQ : L (i+1) ≠ L (j+1) := by
    intro hEq
    have hm : meet r (L (i+1)) (L (j+1)) = L (i+1) := by
      rw [hEq]
      exact meet_self h.tree r (L (j+1))
    have hτ : (routedCutTree f u p).τ (L (i+1)) = ENNReal.ofReal a := by
      have := hclock_PQ
      rwa [hm] at this
    have htop := clock_positive_label_eq_top h ha i
    rw [htop] at hτ
    exact ENNReal.ofReal_ne_top hτ.symm
  have hLP_ne_LW : L (i+1) ≠ L (k+1) := by
    intro hEq
    have hm : meet r (L (i+1)) (L (k+1)) = L (i+1) := by
      rw [hEq]
      exact meet_self h.tree r (L (k+1))
    have hτ : (routedCutTree f u p).τ (L (i+1)) = ENNReal.ofReal a := by
      have := hclock_PW
      rwa [hm] at this
    have htop := clock_positive_label_eq_top h ha i
    rw [htop] at hτ
    exact ENNReal.ofReal_ne_top hτ.symm
  have hLQ_ne_LW : L (j+1) ≠ L (k+1) := by
    intro hEq
    have hm : meet r (L (j+1)) (L (k+1)) = L (j+1) := by
      rw [hEq]
      exact meet_self h.tree r (L (k+1))
    have hτ : (routedCutTree f u p).τ (L (j+1)) = ENNReal.ofReal a := by
      have := hclock_QW
      rwa [hm] at this
    have htop := clock_positive_label_eq_top h ha j
    rw [htop] at hτ
    exact ENNReal.ofReal_ne_top hτ.symm
  have hbr_PQ := CutUniqueness.branchpoint_meet_of_leaves h hLP_leaf hLQ_leaf hLP_r hLQ_r hLP_ne_LQ
  have hbr_PW := CutUniqueness.branchpoint_meet_of_leaves h hLP_leaf hLW_leaf hLP_r hLW_r hLP_ne_LW
  have hbr_QW := CutUniqueness.branchpoint_meet_of_leaves h hLQ_leaf hLW_leaf hLQ_r hLW_r hLQ_ne_LW
  have hnotleaf_PQ := CutUniqueness.not_isLeaf_meet_positive h hLP_leaf hLQ_leaf hLP_r hLQ_r hLP_ne_LQ
  have hnotleaf_PW := CutUniqueness.not_isLeaf_meet_positive h hLP_leaf hLW_leaf hLP_r hLW_r hLP_ne_LW
  have hnotleaf_QW := CutUniqueness.not_isLeaf_meet_positive h hLQ_leaf hLW_leaf hLQ_r hLW_r hLQ_ne_LW
  have hmeet_PQ_PW : meet r (L (i+1)) (L (j+1)) = meet r (L (i+1)) (L (k+1)) := by
    by_contra hne
    have hcomp := isAncestor_total_of_ancestor h.tree
      (meet_mem_left h.tree r (L (i+1)) (L (j+1)))
      (meet_mem_left h.tree r (L (i+1)) (L (k+1)))
    rcases hcomp with hle | hle
    · change meet r (L (i+1)) (L (j+1)) ∈
        RealTree.segment r (meet r (L (i+1)) (L (k+1))) at hle
      have hstrict : IsStrictAncestor r (meet r (L (i+1)) (L (j+1)))
          (meet r (L (i+1)) (L (k+1))) := ⟨hle, hne⟩
      have hlt := h.clock_strict _ _ hstrict hnotleaf_PW
      rw [hclock_PQ, hclock_PW] at hlt
      exact lt_irrefl _ hlt
    · change meet r (L (i+1)) (L (k+1)) ∈
        RealTree.segment r (meet r (L (i+1)) (L (j+1))) at hle
      have hstrict : IsStrictAncestor r (meet r (L (i+1)) (L (k+1)))
          (meet r (L (i+1)) (L (j+1))) := ⟨hle, fun h => hne h.symm⟩
      have hlt := h.clock_strict _ _ hstrict hnotleaf_PQ
      rw [hclock_PW, hclock_PQ] at hlt
      exact lt_irrefl _ hlt
  have hmeet_PQ_QW : meet r (L (i+1)) (L (j+1)) = meet r (L (j+1)) (L (k+1)) := by
    by_contra hne
    have hcomp := isAncestor_total_of_ancestor h.tree
      (meet_mem_right h.tree r (L (i+1)) (L (j+1)))
      (meet_mem_left h.tree r (L (j+1)) (L (k+1)))
    rcases hcomp with hle | hle
    · change meet r (L (i+1)) (L (j+1)) ∈
        RealTree.segment r (meet r (L (j+1)) (L (k+1))) at hle
      have hstrict : IsStrictAncestor r (meet r (L (i+1)) (L (j+1)))
          (meet r (L (j+1)) (L (k+1))) := ⟨hle, hne⟩
      have hlt := h.clock_strict _ _ hstrict hnotleaf_QW
      rw [hclock_PQ, hclock_QW] at hlt
      exact lt_irrefl _ hlt
    · change meet r (L (j+1)) (L (k+1)) ∈
        RealTree.segment r (meet r (L (i+1)) (L (j+1))) at hle
      have hstrict : IsStrictAncestor r (meet r (L (j+1)) (L (k+1)))
          (meet r (L (i+1)) (L (j+1))) := ⟨hle, fun h => hne h.symm⟩
      have hlt := h.clock_strict _ _ hstrict hnotleaf_PQ
      rw [hclock_QW, hclock_PQ] at hlt
      exact lt_irrefl _ hlt
  let b : Y := meet r (L (i+1)) (L (j+1))
  have hb_PW : meet r (L (i+1)) (L (k+1)) = b := hmeet_PQ_PW.symm
  have hb_QW : meet r (L (j+1)) (L (k+1)) = b := hmeet_PQ_QW.symm
  have hb_strict_P : IsStrictAncestor r b (L (i+1)) := hbr_PQ.2.1
  have hb_strict_Q : IsStrictAncestor r b (L (j+1)) := hbr_PQ.2.2
  have hb_strict_W : IsStrictAncestor r b (L (k+1)) := by
    have := hbr_PW.2.2
    rwa [hb_PW] at this
  have hb_ne_r : b ≠ r := by
    change meet r (L (i+1)) (L (j+1)) ≠ r
    exact meet_ne_root_of_isLeaf h.tree (CutUniqueness.isLeaf_root h) hLP_r hLQ_r
  have hb_r_P : b ∈ S r (L (i+1)) := meet_mem_left h.tree r (L (i+1)) (L (j+1))
  have hb_r_Q : b ∈ S r (L (j+1)) := meet_mem_right h.tree r (L (i+1)) (L (j+1))
  have hb_r_W : b ∈ S r (L (k+1)) := by
    have := meet_mem_right h.tree r (L (i+1)) (L (k+1))
    rwa [hb_PW] at this
  have hb_P_Q : b ∈ S (L (i+1)) (L (j+1)) :=
    meet_mem_segment_xy h.tree r (L (i+1)) (L (j+1))
  have hb_P_W : b ∈ S (L (i+1)) (L (k+1)) := by
    have := meet_mem_segment_xy h.tree r (L (i+1)) (L (k+1))
    rwa [hb_PW] at this
  have hb_Q_W : b ∈ S (L (j+1)) (L (k+1)) := by
    have := meet_mem_segment_xy h.tree r (L (j+1)) (L (k+1))
    rwa [hb_QW] at this
  let pts : Fin 4 → Y := fun t =>
    if t = 0 then r
    else if t = 1 then L (i+1)
    else if t = 2 then L (j+1)
    else L (k+1)
  have hne_T : ∀ t : Fin 4, pts t ≠ b := by
    intro t
    fin_cases t <;> simp [pts]
    · exact Ne.symm hb_ne_r
    · exact Ne.symm hb_strict_P.2
    · exact Ne.symm hb_strict_Q.2
    · exact Ne.symm hb_strict_W.2
  have hcomp_T : ∀ s t : Fin 4, s ≠ t →
      pts t ∉ connectedComponentIn ({b}ᶜ) (pts s) := by
    intro s t hst hmem
    have hnot := (mem_component_iff h.tree (pts s) (pts t) b).mp hmem
    apply hnot
    fin_cases s <;> fin_cases t <;> simp [pts] at hst ⊢
    all_goals first
      | exact hb_r_P
      | exact hb_r_Q
      | exact hb_r_W
      | exact hb_P_Q
      | exact hb_P_W
      | exact hb_Q_W
      | (rw [RealTree.segment_comm]; exact hb_r_P)
      | (rw [RealTree.segment_comm]; exact hb_r_Q)
      | (rw [RealTree.segment_comm]; exact hb_r_W)
      | (rw [RealTree.segment_comm]; exact hb_P_Q)
      | (rw [RealTree.segment_comm]; exact hb_P_W)
      | (rw [RealTree.segment_comm]; exact hb_Q_W)
  have hdeg4 : (4 : ℕ∞) ≤ RealTree.degree b :=
    CutTreeGeometry.four_le_degree_of_four_distinct b pts hne_T hcomp_T
  have hdeg3 : RealTree.degree b ≤ 3 := h.binary b
  have hbad : (4 : ℕ∞) ≤ 3 := hdeg4.trans hdeg3
  norm_num at hbad

/-- D8: existence and uniqueness of the first cut location on a positive-positive arc. -/
theorem existsUnique_isFirstCut (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (hne : U (i+1) ≠ U (j+1)) :
    ∃! c, IsFirstCut f u p (U (i+1)) (U (j+1)) c := by
  let E : Set X := S (U (i+1)) (U (j+1))
  have hhit : ∃ s : ℝ, (E ∩ K s).Nonempty := by
    obtain ⟨n, x, hxopen, hxK⟩ :=
      ha.hit (i+1) (j+1) (U (i+1)) (U (j+1))
        (RealTree.left_mem_segment _ _) (RealTree.right_mem_segment _ _) hne
    exact ⟨n, x, (RealTree.mem_openSegment_iff.mp hxopen).1, hxK⟩
  obtain ⟨a, hfirst, c0, hc0E, hc0K⟩ :=
    exists_firstHit_of_subset f u p (i+1) (j+1) (ha.finite (i+1) (j+1))
      (subset_refl E) hhit
  have hc0_first : IsFirstCut f u p (U (i+1)) (U (j+1)) c0 := by
    refine ⟨hc0E, fun s hs => ?_⟩
    exact cutSet_mono f u p ((hfirst.2 s).mp hs) hc0K
  refine ⟨c0, hc0_first, ?_⟩
  intro c hc
  have hcKa : c ∈ K a := hc.2 a ((hfirst.2 a).mpr le_rfl)
  exact (first_locations_subsingleton h ha hfirst) ⟨hc.1, hcKa⟩ ⟨hc0E, hc0K⟩


/-! ## D9: the label-zero first-cut theorem -/

/-- D9: existence and uniqueness of the first cut location on the arc from `U 0` to `U (i+1)`. -/
theorem existsUnique_isFirstCut_zero (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (hne : L 0 ≠ L (i+1)) :
    ∃! c, IsFirstCut f u p (U 0) (U (i+1)) c := by
  have hU : U 0 ≠ U (i+1) := by
    intro hUeq
    apply hne
    apply dist_eq_zero.mp
    rw [dist_cutLabel_eq_integral h 0 (i+1)]
    have hsep : separation f u p 0 (i+1) = ⊤ := by
      show firstSeparation (cutSet f u p) (U 0) (U (i+1)) = ⊤
      rw [hUeq]
      simp [firstSeparation, separationTimes]
    have hempty : {s : ℝ | 0 ≤ s ∧ separation f u p 0 (i+1) ≤ ENNReal.ofReal s} = ∅ := by
      ext s
      simp [hsep]
    rw [hempty]
    simp
  let P : X := U 0
  let Q : X := U (i+1)
  have hhit : ∃ s : ℝ, (S P Q ∩ K s).Nonempty := by
    obtain ⟨n, x, hxopen, hxK⟩ :=
      ha.hit 0 (i+1) (U 0) (U (i+1))
        (RealTree.left_mem_segment _ _) (RealTree.right_mem_segment _ _) hU
    exact ⟨n, x, (RealTree.mem_openSegment_iff.mp hxopen).1, hxK⟩
  obtain ⟨a, hfirst, c0, hc0E, hc0K⟩ :=
    exists_firstHit_of_subset f u p 0 (i+1) (ha.finite 0 (i+1))
      (subset_refl (S P Q)) hhit
  have hc0_first : IsFirstCut f u p (U 0) (U (i+1)) c0 := by
    refine ⟨hc0E, fun s hs => ?_⟩
    exact cutSet_mono f u p ((hfirst.2 s).mp hs) hc0K
  refine ⟨c0, hc0_first, ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt a
  obtain ⟨k, hkdisj, _⟩ := exists_positive_proxy h ha 0 N one_pos
  let W : X := U (k+1)
  have hkdisj' : Disjoint (S P W) (K N) := by simpa [P, W] using hkdisj
  have hcKa : c ∈ K a := hc.2 a ((hfirst.2 a).mpr le_rfl)
  have hmem_WQ : ∀ x ∈ S P Q ∩ K a, x ∈ S W Q := by
    rintro x ⟨hxE0, hxKa⟩
    have hxKN : x ∈ K N := cutSet_mono f u p (le_of_lt hN) hxKa
    have hx_split : x ∈ S P W ∪ S W Q :=
      segment_subset_union (Coding.isRealTree (codedExcursion f)) P Q W hxE0
    rcases hx_split with hxPW | hxWQ
    · exact (Set.disjoint_left.mp hkdisj' hxPW hxKN).elim
    · exact hxWQ
  have hc_WQ : c ∈ S W Q := hmem_WQ c ⟨hc.1, hcKa⟩
  have hc0_WQ : c0 ∈ S W Q := hmem_WQ c0 ⟨hc0E, hc0K⟩
  have hfirst_WQ : FirstHit f u p (S (U (k+1)) (U (i+1))) a := by
    have hfirst' : FirstHit f u p (S P Q) a := hfirst
    have h := CutUniqueness.firstHit_of_clean_shared_endpoint (a := P) (b := Q) (w := W)
      (t := a) (N := N) hfirst' hN hkdisj' ⟨c0, hc0_WQ, hc0K⟩
    simpa [W, Q] using h
  have hsub := first_locations_subsingleton h ha (i := k) (j := i) hfirst_WQ
  exact hsub ⟨by simpa [W, Q] using hc_WQ, hcKa⟩ ⟨by simpa [W, Q] using hc0_WQ, hc0K⟩

end Deterministic



/-! ## Almost-sure versions under a Brownian cut-rain source -/

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

namespace CutUniqueness

/-- Under a Brownian cut-rain source, the routing bridge data holds almost surely. -/
theorem ae_bridgeData (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), BridgeData (e ω) (v ω) (points ω) := by
  have hdense_pos : ∀ᵐ ω ∂(P : Measure Ω),
      DenseRange (fun i : ℕ => cutLabel (e ω) (v ω) (points ω) (i+1)) := by
    filter_upwards [ae_brownianCutTree_reconstructionGood hP] with ω hω
    obtain ⟨hD, hdr⟩ := hω.2.1
    let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
    have hcut : cutArray (e ω) (v ω) (points ω) = (⟨D, hD⟩ : RootedFourPointArray) :=
      cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) hD
    have hd : DenseRange (rootedPositiveLabels (⟨D, hD⟩ : RootedFourPointArray)) := hdr
    change DenseRange (fun i : ℕ =>
      rootedLabelPoint (cutArray (e ω) (v ω) (points ω)) (some (i + 1)))
    rw [hcut]
    exact hd
  have hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0) :=
    ae_all_iff.mpr (ae_integrableOn_brownianCutMass hP)
  filter_upwards [ae_cutTree_compact_realTree hP, ae_cutTree_isBinary hP,
    ae_cutTree_degree_root hP, ae_cutTree_labels_leaves hP, hdense_pos,
    ae_cutTree_leafMass hP, CutTreeClock.ae_cutTree_clock_ne_top hP, CutTreeClock.ae_cutTree_pair_clock hP,
    ae_brownianCutTree_reconstructionGood hP, hint,
    ae_brownianFirstSeparation_le_iff hP]
    with ω hcomp hbin hroot hleaves hdense hleafmass hfinct hpair hgood hintω hfirst
  let f := e ω
  let u := v ω
  let p := points ω
  have htree : RealTree.IsRealTree (CutTreeCarrier f u p) := hcomp.2
  have hcompact : IsCompact (univ : Set (CutTreeCarrier f u p)) := by
    have : CompactSpace (CutTreeCarrier f u p) := hcomp.1
    exact isCompact_univ
  have : Nontrivial (CutTreeCarrier f u p) :=
    ⟨⟨cutLabel f u p 0, cutTreeRoot f u p, hleaves.2.1⟩⟩
  obtain ⟨hD, -⟩ := hgood.1
  have hD' : IsRootedFourPointArray (brownianCutDistanceArray f u p) := by
    simpa [f, u, p] using hD
  change BridgeData f u p
  refine ⟨htree, hcompact, hbin, hroot, ⟨hleaves.1, hleaves.2.1⟩, ?_, hleafmass,
    hfinct, ?_, ?_, hpair, hD', fun i => hintω i, ?_⟩
  · simpa [f, u, p] using hdense
  · intro x y hxy
    exact CutUniqueness.clock_mono_of_isAncestor htree (cutTreeRoot f u p)
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) hxy
  · intro x y hxy hy
    exact CutUniqueness.clock_strict_of_finite_clock htree (cutTreeRoot f u p)
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) hfinct hxy hy
  · intro i j s
    simpa [separation, crtMark, cutSet, f, u, p] using hfirst i j s

end CutUniqueness

/-- D6 almost surely: distinct clean positive neighbours exist at every horizon. -/
theorem ae_exists_distinct_near_label (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i n : ℕ,
      ∃ k : ℕ,
        crtMark (e ω) (v ω) (k+1) ≠ crtMark (e ω) (v ω) i ∧
        Disjoint (RealTree.segment (crtMark (e ω) (v ω) i)
            (crtMark (e ω) (v ω) (k+1)))
          (cutSet (e ω) (v ω) (points ω) n) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω hg i n
  exact exists_distinct_near_label hω hg i n

/-- D6 almost surely: every positive label has infinite clock. -/
theorem ae_clock_positive_label_eq_top (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      (routedCutTree (e ω) (v ω) (points ω)).τ
        (cutLabel (e ω) (v ω) (points ω) (i+1)) = ⊤ := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω hg i
  exact clock_positive_label_eq_top hω hg i

/-- D6 almost surely: every positive label is a leaf. -/
theorem ae_isLeaf_positive_label (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) (i+1)) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω hg i
  exact isLeaf_positive_label hω hg i

/-- D8 almost surely: a positive-positive arc has a unique first cut location. -/
theorem ae_existsUnique_isFirstCut (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ,
      crtMark (e ω) (v ω) (i+1) ≠ crtMark (e ω) (v ω) (j+1) →
        ∃! c, IsFirstCut (e ω) (v ω) (points ω)
          (crtMark (e ω) (v ω) (i+1)) (crtMark (e ω) (v ω) (j+1)) c := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω hg i j hij
  exact existsUnique_isFirstCut hω hg hij

/-- D9 almost surely: the label-zero arc has a unique first cut location. -/
theorem ae_existsUnique_isFirstCut_zero (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      cutLabel (e ω) (v ω) (points ω) 0 ≠
        cutLabel (e ω) (v ω) (points ω) (i+1) →
        ∃! c, IsFirstCut (e ω) (v ω) (points ω)
          (crtMark (e ω) (v ω) 0) (crtMark (e ω) (v ω) (i+1)) c := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω hg i hne
  exact existsUnique_isFirstCut_zero hω hg hne

end AlmostSurely

end AdditiveCoalescentCoupling
