module

public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.CutTails
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockLaw
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockZero
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Sides and their images (Node B6S)

Deterministic geometry of branchpoint sides and their survivor-time images (S1--S13), and the
countable almost-sure export identifying the frozen `IsSideImage` and discharging the fallback in
`cutSideImage`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

/-! ## Side vocabulary -/

/-- A genuine side at a branchpoint: one of the two subtrees above the branchpoint, rooted at it. -/
def GenuineSide (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (b : CutTreeCarrier f u p) (A : Set (CutTreeCarrier f u p)) : Prop :=
  IsBranchpoint b ∧
    ∃ y, IsStrictAncestor (cutTreeRoot f u p) b y ∧
      (A = side b y ∨ A = oppSide (cutTreeRoot f u p) b y)

/-- A crossing pair of positive labels for a side: one inside the strict side and one outside. -/
def Crosses (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (b : CutTreeCarrier f u p) (A : Set (CutTreeCarrier f u p)) (i j : ℕ) : Prop :=
  cutLabel f u p (i + 1) ∈ A \ {b} ∧
    cutLabel f u p (j + 1) ∈ descendants (cutTreeRoot f u p) b \ A

/-- A positive label of the strict side whose sample survives near the attachment through horizon
`n`. -/
def Survivor (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (b : CutTreeCarrier f u p) (A : Set (CutTreeCarrier f u p)) (c : CRT f)
    (n k : ℕ) : Prop :=
  cutLabel f u p (k + 1) ∈ A \ {b} ∧
    SurvivesNear f u p c (crtMark f u (k + 1)) n

/-- The uniform survivor-limit predicate: the labels of survivors converge uniformly to `z` as the
horizon tends to infinity. -/
def SurvivorLimit (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (b : CutTreeCarrier f u p) (A : Set (CutTreeCarrier f u p)) (c : CRT f)
    (z : CutTreeCarrier f u p) : Prop :=
  ∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ k : ℕ,
    Survivor f u p b A c n k → dist (cutLabel f u p (k + 1)) z < ε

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

/-! ## Elementary consequences of the bridge data -/

/-- A branchpoint of the cut-tree is not the root. -/
private theorem branchpoint_ne_root (h : BridgeData f u p) {b : Y} (hb : IsBranchpoint b) :
    b ≠ r := by
  intro hbr
  have h3 : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [hbr, h.root_degree] at h3
  norm_num at h3

/-- A branchpoint of the cut-tree is not a leaf. -/
private theorem branchpoint_not_isLeaf (h : BridgeData f u p) {b : Y}
    (hb : IsBranchpoint b) : ¬ RealTree.IsLeaf b := by
  let nodeCutSideImageNontrivial : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  intro hleaf
  have h1 : RealTree.degree b = 1 := (isLeaf_iff_degree_eq_one h.tree b).mp hleaf
  have h3 : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [h1] at h3
  norm_num at h3

/-- The root of the cut-tree is a leaf. -/
private theorem isLeaf_root (h : BridgeData f u p) : RealTree.IsLeaf r := by
  let nodeCutSideImageNontrivial : Nontrivial Y := ⟨⟨L 0, r, h.root_label.2⟩⟩
  exact (isLeaf_iff_degree_eq_one h.tree r).mpr h.root_degree

/-- In a real tree with the root as a leaf, the meet of two distinct non-root points is not the
root. -/
private theorem meet_ne_root_of_ne' (h : BridgeData f u p) {x y : Y}
    (hx : x ≠ r) (hy : y ≠ r) : meet r x y ≠ r :=
  meet_ne_root_of_isLeaf h.tree (isLeaf_root h) hx hy

/-- If two strict descendants of `b` lie in different components of `Y \ {b}`, their meet (for the
global root) is `b`. -/
private theorem meet_eq_of_not_mem_side (h : BridgeData f u p) {b x y : Y}
    (hxb : IsStrictAncestor r b x) (hyb : IsStrictAncestor r b y) (hyx : y ∉ side b x) :
    meet r x y = b := by
  set m := meet r x y
  have hbm : IsAncestor r b m := by
    rw [isAncestor_meet_iff h.tree r b x y]
    exact ⟨hxb.1, hyb.1⟩
  have hmx : IsAncestor r m x := meet_le_left h.tree r x y
  have hbx : IsAncestor r b x := isAncestor_trans h.tree hbm hmx
  rcases isAncestor_total_of_ancestor h.tree hbx hmx with hbmx | hmxb
  · by_contra hne
    exact hyx ((same_side_iff h.tree hxb hyb).mpr ⟨hbmx, Ne.symm hne⟩)
  · exact (isAncestor_antisymm h.tree hbm hmxb).symm

/-! ## S1: basepoint, crossing labels and meet -/

/-- S1: the basepoint of a genuine side belongs to it, the side lies in its descendant cone, and
the basepoint is characterized by containing `A` in its descendant cone. -/
theorem genuineSide_base (h : BridgeData f u p)
    {b : Y} {A : Set Y} (hA : GenuineSide f u p b A) :
    b ∈ A ∧ A ⊆ descendants r b ∧
      ∀ x ∈ A, A ⊆ descendants r x → x = b := by
  rcases hA with ⟨hb, y, hy, hAy⟩
  have hbA : b ∈ A := by
    rcases hAy with rfl | rfl <;> simp [side, oppSide]
  have hAdesc : A ⊆ descendants r b := by
    rcases hAy with rfl | rfl
    · exact side_subset_descendants h.tree hy.1
    · exact oppSide_subset_descendants r b y
  refine ⟨hbA, hAdesc, ?_⟩
  intro x hxA hAx
  exact (isAncestor_antisymm h.tree (hAdesc hxA) (hAx hbA)).symm

/-- A branchpoint with a strict descendant has a positive label outside the side of that
descendant. -/
private theorem exists_label_outside_side (h : BridgeData f u p) (ha : ArcGood f u p) {b y : Y}
    (hb : IsBranchpoint b) (_hy : IsStrictAncestor r b y) :
    ∃ j : ℕ, L (j + 1) ∈ descendants r b \ side b y := by
  obtain ⟨i, j, hij, hmeet⟩ :=
    CutTreeGeometry.exists_meet_eq_of_isBranchpoint h.tree r h.dense hb
  have hbi : IsAncestor r b (L (i + 1)) := by
    rw [← hmeet]
    exact meet_le_left h.tree r (L (i + 1)) (L (j + 1))
  have hbj : IsAncestor r b (L (j + 1)) := by
    rw [← hmeet]
    exact meet_le_right h.tree r (L (i + 1)) (L (j + 1))
  have hileaf := isLeaf_positive_label h ha i
  have hjleaf := isLeaf_positive_label h ha j
  have hb_nl := branchpoint_not_isLeaf h hb
  have hbi_ne : L (i + 1) ≠ b := fun hEq => hb_nl (hEq ▸ hileaf)
  have hbj_ne : L (j + 1) ≠ b := fun hEq => hb_nl (hEq ▸ hjleaf)
  by_cases hi : L (i + 1) ∈ side b y
  · refine ⟨j, hbj, ?_⟩
    intro hj
    have hcomp_i : L (i + 1) ∈ connectedComponentIn ({b}ᶜ) y := by
      rcases hi with hEq | hmem
      · exact (hbi_ne hEq).elim
      · exact hmem
    have hside_eq : side b (L (i + 1)) = side b y := by
      rw [side, side, connectedComponentIn_eq hcomp_i]
    have hmem : L (j + 1) ∈ side b (L (i + 1)) := by
      rw [hside_eq]
      exact hj
    have hstrict_i : IsStrictAncestor r b (L (i + 1)) := ⟨hbi, hbi_ne.symm⟩
    have hstrict_j : IsStrictAncestor r b (L (j + 1)) := ⟨hbj, hbj_ne.symm⟩
    have hmeet_lt : IsStrictAncestor r b (meet r (L (i + 1)) (L (j + 1))) :=
      (same_side_iff h.tree hstrict_i hstrict_j).mp hmem
    rw [hmeet] at hmeet_lt
    exact isStrictAncestor_irrefl r b hmeet_lt
  · exact ⟨i, hbi, hi⟩

/-- S1: every genuine side has a crossing pair of positive labels. -/
theorem exists_crosses (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} (hA : GenuineSide f u p b A) :
    ∃ i j : ℕ, Crosses f u p b A i j := by
  rcases hA with ⟨hb, y, hy, hAy⟩
  have hbr : b ≠ r := branchpoint_ne_root h hb
  let D : Set Y := Set.range (fun i : ℕ => L (i + 1))
  have hD : Dense D := by
    rw [dense_iff_closure_eq, h.dense.closure_range]
  obtain ⟨j0, hxj0desc, hxj0out⟩ := exists_label_outside_side h ha hb hy
  obtain ⟨z, hzD, hzside⟩ :=
    CutTreeGeometry.exists_mem_side_of_dense h.tree hD b y hy.2.symm
  obtain ⟨i0, rfl⟩ := hzD
  rcases hAy with rfl | hAopp
  · exact ⟨i0, j0, ⟨hzside.1, hzside.2⟩, ⟨hxj0desc, hxj0out⟩⟩
  · have hj0_ne_b : L (j0 + 1) ≠ b := by
      intro hEq
      have hb_nl := branchpoint_not_isLeaf h hb
      exact hb_nl (hEq ▸ isLeaf_positive_label h ha j0)
    have hj0_mem_A : L (j0 + 1) ∈ A \ {b} := by
      rw [hAopp]
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
      exact ⟨Or.inr ⟨hxj0desc, hxj0out⟩, hj0_ne_b⟩
    have hi0_mem_desc : L (i0 + 1) ∈ descendants r b :=
      side_subset_descendants h.tree hy.1 hzside.1
    have hi0_not_A : L (i0 + 1) ∉ A := by
      rw [hAopp]
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff]
      rintro (hEq | ⟨_, hnot⟩)
      · exact hzside.2 hEq
      · exact hnot hzside.1
    exact ⟨j0, i0, hj0_mem_A, ⟨hi0_mem_desc, hi0_not_A⟩⟩

/-- S1: the meet of a crossing pair is the branchpoint, and the side is the side of the first
label. -/
theorem crosses_meet (h : BridgeData f u p)
    {b : Y} {A : Set Y} {i j : ℕ}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j) :
    meet r (L (i + 1)) (L (j + 1)) = b ∧ A = side b (L (i + 1)) := by
  have hbA := (genuineSide_base h hA).1
  have hAdesc := (genuineSide_base h hA).2.1
  have hxiA : L (i + 1) ∈ A := hij.1.1
  have hxi_ne_b : L (i + 1) ≠ b := hij.1.2
  have hxj_desc : L (j + 1) ∈ descendants r b := hij.2.1
  have hxj_notA : L (j + 1) ∉ A := hij.2.2
  have hxj_ne_b : L (j + 1) ≠ b := fun hEq => hxj_notA (hEq ▸ hbA)
  have hxi_desc : L (i + 1) ∈ descendants r b := hAdesc hxiA
  have hxi_strict : IsStrictAncestor r b (L (i + 1)) := ⟨hxi_desc, hxi_ne_b.symm⟩
  have hxj_strict : IsStrictAncestor r b (L (j + 1)) := ⟨hxj_desc, hxj_ne_b.symm⟩
  rcases hA.2 with ⟨y, hy, hAy⟩
  rcases hAy with rfl | hAopp
  · have hcomp : L (i + 1) ∈ connectedComponentIn ({b}ᶜ) y := by
      rcases hxiA with hEq | hmem
      · exact (hxi_ne_b hEq).elim
      · exact hmem
    have hside_eq : side b y = side b (L (i + 1)) := by
      rw [side, side, connectedComponentIn_eq hcomp]
    have hxj_not_side : L (j + 1) ∉ side b (L (i + 1)) := by
      intro hmem
      apply hxj_notA
      rw [hside_eq]
      exact hmem
    exact ⟨meet_eq_of_not_mem_side h hxi_strict hxj_strict hxj_not_side, hside_eq⟩
  · have hxi_not_side_y : L (i + 1) ∉ side b y := by
      intro hmem
      have hmemA : L (i + 1) ∈ A := hxiA
      rw [hAopp] at hmemA
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hmemA
      rcases hmemA with hEq | ⟨_, hnot⟩
      · exact hxi_ne_b hEq
      · exact hnot hmem
    have hAeq : A = side b (L (i + 1)) := by
      rw [hAopp]
      exact oppSide_eq_side h.tree h.binary (branchpoint_ne_root h hA.1) hA.1 hy hxi_strict hxi_not_side_y
    have hxj_not_side : L (j + 1) ∉ side b (L (i + 1)) := by
      intro hmem
      apply hxj_notA
      rw [hAeq]
      exact hmem
    exact ⟨meet_eq_of_not_mem_side h hxi_strict hxj_strict hxj_not_side, hAeq⟩

/-- The positive labels of a crossing pair are distinct, and so are their CRT samples at the
branchpoint. -/
private theorem u_ne_of_crossing (h : BridgeData f u p)
    {b : Y} {A : Set Y} {i j : ℕ} (hA : GenuineSide f u p b A)
    (hij : Crosses f u p b A i j) : U (i + 1) ≠ U (j + 1) := by
  have hmeet := (crosses_meet h hA hij).1
  have hLne : L (i + 1) ≠ L (j + 1) := by
    intro hEq
    have hxi : L (i + 1) ∈ A := hij.1.1
    have hxj : L (j + 1) ∉ A := hij.2.2
    exact hxj (hEq ▸ hxi)
  have hij_ne : i ≠ j := by
    intro hEq
    exact hLne (by simp [hEq])
  have hidx : i + 1 ≠ j + 1 := by omega
  intro hU
  have hsep : separation f u p (i + 1) (j + 1) = ⊤ := by
    unfold separation firstSeparation separationTimes
    rw [hU]
    simp
  have hτ : (T).τ (meet r (L (i + 1)) (L (j + 1))) = ⊤ := by
    rw [h.pair_clock i j hij_ne]
    exact hsep
  rw [hmeet] at hτ
  exact h.finite_clock b (branchpoint_not_isLeaf h hA.1) hτ
/-! ## S2: sides are post-cut components on positive labels -/

/-- On the degenerate segment to a single point, the only point is that point. -/
private theorem mem_segment_self' {Z : Type*} [MetricSpace Z] {x y : Z}
    (h : y ∈ RealTree.segment x x) : y = x := by
  rw [RealTree.mem_segment_iff] at h
  rw [dist_self] at h
  have h1 : dist x y = 0 := by
    linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := x)]
  exact (dist_eq_zero.mp h1).symm

/-- The segment from a point to itself is a singleton. -/
private theorem segment_self_eq_singleton' {Z : Type*} [MetricSpace Z] (x : Z) :
    RealTree.segment x x = {x} := by
  ext y
  simp only [mem_singleton_iff]
  exact ⟨mem_segment_self', fun h => by rw [h]; exact RealTree.left_mem_segment x x⟩

/-- A point on the ancestor chain from `b` to `l` lies on the segment from `b` to `l`. -/
private theorem mem_segment_of_isAncestor_isAncestor (h : BridgeData f u p) {a b c : Y}
    (hab : IsAncestor (cutTreeRoot f u p) a b)
    (hbc : IsAncestor (cutTreeRoot f u p) b c) :
    b ∈ RealTree.segment a c := by
  have hac : a ∈ RealTree.segment (cutTreeRoot f u p) c :=
    segment_prefix h.tree hbc hab
  have hsplit := segment_split h.tree hac
  have hb : b ∈ RealTree.segment (cutTreeRoot f u p) a ∪ RealTree.segment a c := by
    rw [← hsplit]
    exact hbc
  rcases hb with hba | hbc'
  · have heq : a = b := isAncestor_antisymm h.tree hab hba
    rw [← heq]
    exact RealTree.left_mem_segment a c
  · exact hbc'

/-- The first-hit time of a sampled arc is the first separation time of its endpoints. -/
private theorem separation_eq_ofReal_of_firstHit (h : BridgeData f u p)
    {i j : ℕ} {t : ℝ} (hfirst : FirstHit f u p (S (U i) (U j)) t) :
    separation f u p i j = ENNReal.ofReal t := by
  apply le_antisymm
  · exact (arc_hits_iff f u p h.first_sep i j hfirst.1).mp ((hfirst.2 t).mpr le_rfl)
  · apply ENNReal.le_of_forall_nnreal_lt
    intro a ha
    have ha' : ENNReal.ofReal (a : ℝ) < ENNReal.ofReal t := by simpa using ha
    have halt : (a : ℝ) < t := ((ENNReal.ofReal_lt_ofReal_iff').mp ha').1
    have hnonneg : 0 ≤ (a : ℝ) := a.coe_nonneg
    have hnot : ¬ separation f u p i j ≤ ENNReal.ofReal (a : ℝ) := by
      intro hle
      have hne : (S (U i) (U j) ∩ K (a : ℝ)).Nonempty :=
        (arc_hits_iff f u p h.first_sep i j hnonneg).mpr hle
      exact not_lt_of_ge ((hfirst.2 (a : ℝ)).mp hne) halt
    have : (a : ℝ≥0∞) < separation f u p i j := by simpa using not_le.mp hnot
    exact le_of_lt this

/-- S2: the crossing arc has its first hit at the branchpoint clock, and its only point cut at
that time is the first-cut witness. -/
theorem crossing_firstHit (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c) :
    FirstHit f u p (S (U (i + 1)) (U (j + 1))) ((T).τ b).toReal ∧
      S (U (i + 1)) (U (j + 1)) ∩ K ((T).τ b).toReal = {c} := by
  have hmeet := (crosses_meet h hA hij).1
  have hUne := u_ne_of_crossing h hA hij
  have hij_ne : i ≠ j := by
    intro hEq
    exact hUne (by simp [hEq])
  have hτ_ne_top : (T).τ b ≠ ⊤ := h.finite_clock b (branchpoint_not_isLeaf h hA.1)
  have hsep : separation f u p (i + 1) (j + 1) = (T).τ b := by
    rw [← hmeet]
    exact (h.pair_clock i j hij_ne).symm
  have hτ_eq : (T).τ b = ENNReal.ofReal ((T).τ b).toReal :=
    (ENNReal.ofReal_toReal hτ_ne_top).symm
  have hfirst : FirstHit f u p (S (U (i + 1)) (U (j + 1))) ((T).τ b).toReal := by
    refine ⟨ENNReal.toReal_nonneg, fun s => ?_⟩
    constructor
    · rintro ⟨x, hxS, hxK⟩
      have hs0 : 0 ≤ s := by
        by_contra hneg
        have hneg' : s ≤ 0 := le_of_lt (lt_of_not_ge hneg)
        have hempty := cutSet_nonpos f u p hneg'
        simp [hempty] at hxK
      have hle : separation f u p (i + 1) (j + 1) ≤ ENNReal.ofReal s :=
        (arc_hits_iff f u p h.first_sep (i + 1) (j + 1) hs0).mp ⟨x, hxS, hxK⟩
      rw [hsep, hτ_eq] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hs0).mp hle
    · intro hle
      have hs0 : 0 ≤ s := ENNReal.toReal_nonneg.trans hle
      have hle' : separation f u p (i + 1) (j + 1) ≤ ENNReal.ofReal s := by
        rw [hsep, hτ_eq]
        exact (ENNReal.ofReal_le_ofReal_iff hs0).mpr hle
      exact (arc_hits_iff f u p h.first_sep (i + 1) (j + 1) hs0).mpr hle'
  refine ⟨hfirst, ?_⟩
  have hnonempty : (S (U (i + 1)) (U (j + 1)) ∩ K ((T).τ b).toReal).Nonempty :=
    (hfirst.2 ((T).τ b).toReal).mpr le_rfl
  obtain ⟨x0, hx0S, hx0K⟩ := hnonempty
  have hcK : c ∈ K ((T).τ b).toReal := hc.2 _ ⟨x0, hx0S, hx0K⟩
  have hcinter : c ∈ S (U (i + 1)) (U (j + 1)) ∩ K ((T).τ b).toReal := ⟨hc.1, hcK⟩
  apply Subset.antisymm
  · intro x hx
    exact first_locations_subsingleton h ha hfirst hx hcinter
  · intro x hx
    rw [mem_singleton_iff] at hx
    subst x
    exact hcinter

/-- A strict descendant of a branchpoint whose clock is strictly above the branchpoint clock. -/
private theorem clock_branchpoint_lt_meet_of_mem_side (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {m n : ℕ} (hb : IsBranchpoint b)
    (hm : IsStrictAncestor (cutTreeRoot f u p) b (cutLabel f u p (m + 1)))
    (hn : IsStrictAncestor (cutTreeRoot f u p) b (cutLabel f u p (n + 1)))
    (hside : cutLabel f u p (n + 1) ∈ side b (cutLabel f u p (m + 1))) :
    (routedCutTree f u p).τ b <
      (routedCutTree f u p).τ (meet (cutTreeRoot f u p)
        (cutLabel f u p (m + 1)) (cutLabel f u p (n + 1))) := by
  by_cases hmn : m = n
  · subst n
    rw [meet_self h.tree]
    rw [clock_positive_label_eq_top h ha m]
    exact lt_top_iff_ne_top.mpr (h.finite_clock b (branchpoint_not_isLeaf h hb))
  · have hmeet_strict := (same_side_iff h.tree hm hn).mp hside
    by_cases hleaf : RealTree.IsLeaf (meet (cutTreeRoot f u p)
        (cutLabel f u p (m + 1)) (cutLabel f u p (n + 1)))
    · have hmeet_eq : meet (cutTreeRoot f u p) (cutLabel f u p (m + 1))
          (cutLabel f u p (n + 1)) = cutLabel f u p (m + 1) := by
        by_contra hne
        have hmL : meet (cutTreeRoot f u p) (cutLabel f u p (m + 1))
            (cutLabel f u p (n + 1)) ∈ RealTree.segment b (cutLabel f u p (m + 1)) :=
          mem_segment_of_isAncestor_isAncestor h hmeet_strict.1
            (meet_le_left h.tree (cutTreeRoot f u p) (cutLabel f u p (m + 1))
              (cutLabel f u p (n + 1)))
        rcases hleaf b (cutLabel f u p (m + 1)) hmL with hEq | hEq
        · exact hmeet_strict.2 hEq.symm
        · exact hne hEq
      rw [hmeet_eq, clock_positive_label_eq_top h ha m]
      exact lt_top_iff_ne_top.mpr (h.finite_clock b (branchpoint_not_isLeaf h hb))
    · exact h.clock_strict _ _ hmeet_strict hleaf

/-- S2: a positive label lies in the strict side exactly when its arc from the first crossing
label avoids the cut set at the branchpoint clock. -/
theorem side_label_iff_disjoint (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (_hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c) (k : ℕ) :
    L (k + 1) ∈ A \ {b} ↔
      Disjoint (S (U (i + 1)) (U (k + 1))) (K ((T).τ b).toReal) := by
  have hcm := crosses_meet h hA hij
  have hmeet : meet r (L (i + 1)) (L (j + 1)) = b := hcm.1
  have hAeq : A = side b (L (i + 1)) := hcm.2
  have hbase := genuineSide_base h hA
  have hbA : b ∈ A := hbase.1
  have hAdesc := hbase.2.1
  have hxiA : L (i + 1) ∈ A := hij.1.1
  have hxi_ne_b : L (i + 1) ≠ b := hij.1.2
  have hxi_desc : L (i + 1) ∈ descendants r b := hAdesc hxiA
  have hxi_strict : IsStrictAncestor r b (L (i + 1)) := ⟨hxi_desc, hxi_ne_b.symm⟩
  have hτ_ne_top : (T).τ b ≠ ⊤ := h.finite_clock b (branchpoint_not_isLeaf h hA.1)
  have hτ_eq : (T).τ b = ENNReal.ofReal ((T).τ b).toReal :=
    (ENNReal.ofReal_toReal hτ_ne_top).symm
  have hUne := u_ne_of_crossing h hA hij
  have hij_ne : i ≠ j := by
    intro hEq
    exact hUne (by simp [hEq])
  have hsep_ij : separation f u p (i + 1) (j + 1) = (T).τ b := by
    rw [← hmeet]
    exact (h.pair_clock i j hij_ne).symm
  have hnonneg_a : 0 ≤ ((T).τ b).toReal := ENNReal.toReal_nonneg
  have hhit_iff := arc_hits_iff f u p h.first_sep (i + 1) (k + 1) hnonneg_a
  have hdisj_iff : Disjoint (S (U (i + 1)) (U (k + 1))) (K ((T).τ b).toReal) ↔
      ENNReal.ofReal ((T).τ b).toReal < separation f u p (i + 1) (k + 1) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rw [not_congr hhit_iff]
    rw [hτ_eq]
    exact not_le
  by_cases hki : k = i
  · subst k
    have hL : L (i + 1) ∈ A \ {b} := hij.1
    have hdisj : Disjoint (S (U (i + 1)) (U (i + 1))) (K ((T).τ b).toReal) := by
      rw [segment_self_eq_singleton']
      rw [Set.disjoint_singleton_left]
      exact ha.uncut (i + 1) ((T).τ b).toReal
    exact ⟨fun _ => hdisj, fun _ => hL⟩
  · have hxk_ne_b : L (k + 1) ≠ b := by
      intro hEq
      have hb_nl := branchpoint_not_isLeaf h hA.1
      exact hb_nl (hEq ▸ isLeaf_positive_label h ha k)
    have hpair := h.pair_clock i k (Ne.symm hki)
    rw [hAeq, Set.mem_sdiff, mem_singleton_iff]
    by_cases hdesc : L (k + 1) ∈ descendants r b
    · have hxk_strict : IsStrictAncestor r b (L (k + 1)) := ⟨hdesc, hxk_ne_b.symm⟩
      have hbm : IsAncestor r b (meet r (L (i + 1)) (L (k + 1))) := by
        rw [isAncestor_meet_iff h.tree r b (L (i + 1)) (L (k + 1))]
        exact ⟨hxi_desc, hdesc⟩
      have hside_iff : L (k + 1) ∈ side b (L (i + 1)) ∧ L (k + 1) ≠ b ↔
          b ≠ meet r (L (i + 1)) (L (k + 1)) := by
        constructor
        · rintro ⟨hside, -⟩ hEq
          have hstrict := (same_side_iff h.tree hxi_strict hxk_strict).mp hside
          exact hstrict.2 hEq
        · intro hne
          have hstrict : IsStrictAncestor r b (meet r (L (i + 1)) (L (k + 1))) :=
            ⟨hbm, hne⟩
          exact ⟨(same_side_iff h.tree hxi_strict hxk_strict).mpr hstrict, hxk_ne_b⟩
      rw [hside_iff, hdisj_iff, ← hpair]
      have hclock_iff : ENNReal.ofReal ((T).τ b).toReal <
          (T).τ (meet r (L (i + 1)) (L (k + 1))) ↔
          (T).τ b < (T).τ (meet r (L (i + 1)) (L (k + 1))) := by
        rw [← hτ_eq]
      rw [hclock_iff]
      constructor
      · intro hne
        by_cases hleaf : RealTree.IsLeaf (meet r (L (i + 1)) (L (k + 1)))
        · have hmeet_eq : meet r (L (i + 1)) (L (k + 1)) = L (i + 1) := by
            by_contra hneq
            have hmL : meet r (L (i + 1)) (L (k + 1)) ∈
                RealTree.segment b (L (i + 1)) :=
              mem_segment_of_isAncestor_isAncestor h hbm
                (meet_le_left h.tree r (L (i + 1)) (L (k + 1)))
            rcases hleaf b (L (i + 1)) hmL with hEq | hEq
            · exact hne hEq.symm
            · exact hneq hEq
          rw [hmeet_eq, clock_positive_label_eq_top h ha i]
          exact lt_top_iff_ne_top.mpr hτ_ne_top
        · exact h.clock_strict _ _ ⟨hbm, hne⟩ hleaf
      · intro hlt hEq
        rw [hEq] at hlt
        exact (lt_irrefl _ hlt).elim
    · have hxk_not_side : L (k + 1) ∉ side b (L (i + 1)) := by
        intro hside
        exact hdesc (side_subset_descendants h.tree hxi_strict.1 hside)
      have hm_lt : IsStrictAncestor r (meet r (L (i + 1)) (L (k + 1))) b := by
        have hmx : IsAncestor r (meet r (L (i + 1)) (L (k + 1))) (L (i + 1)) :=
          meet_le_left h.tree r (L (i + 1)) (L (k + 1))
        have hbx : IsAncestor r b (L (i + 1)) := hxi_desc
        have hcomp := isAncestor_total_of_ancestor h.tree hbx hmx
        have hmb : IsAncestor r (meet r (L (i + 1)) (L (k + 1))) b := by
          rcases hcomp with hbm | hmb
          · exfalso
            have hbk : IsAncestor r b (L (k + 1)) :=
              isAncestor_trans h.tree hbm (meet_le_right h.tree r (L (i + 1)) (L (k + 1)))
            exact hdesc hbk
          · exact hmb
        refine ⟨hmb, ?_⟩
        intro hEq
        apply hdesc
        rw [← hEq]
        exact meet_le_right h.tree r (L (i + 1)) (L (k + 1))
      have hlt : (T).τ (meet r (L (i + 1)) (L (k + 1))) < (T).τ b :=
        h.clock_strict _ _ hm_lt (branchpoint_not_isLeaf h hA.1)
      refine ⟨fun hside => (hxk_not_side hside.1).elim, fun hdisj => ?_⟩
      rw [hdisj_iff, ← hpair] at hdisj
      rw [← hτ_eq] at hdisj
      exact (not_lt_of_ge hlt.le hdisj).elim

/-- S2: a positive label lies in the strict side exactly when its CRT sample lies in the component
of the first crossing sample at the branchpoint clock. -/
theorem side_label_iff_component (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c) (k : ℕ) :
    L (k + 1) ∈ A \ {b} ↔
      U (k + 1) ∈ fullComponent K ((T).τ b).toReal (U (i + 1)) := by
  let htX : RealTree.IsRealTree (CRT f) := Coding.isRealTree (codedExcursion f)
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree htX
  have hseg : ∀ a b : CRT f, ∃ γ, RealTree.IsSegment a b γ := fun a b => (htX a b).1
  rw [side_label_iff_disjoint h ha hA hij hc k]
  exact (BGW.Fragmentation.mem_fullComponent_iff_disjoint_segment h4 hseg K
    ((T).τ b).toReal (U (i + 1)) (U (k + 1))).symm

/-! ## S3: independence of the witnessing pair -/

/-- S3: the first-cut location on the crossing arc does not depend on the crossing pair. -/
theorem firstCut_independent (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j i' j' : ℕ} {c c' : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    (hij' : Crosses f u p b A i' j')
    (hc' : IsFirstCut f u p (U (i' + 1)) (U (j' + 1)) c') :
    c = c' := by
  let htX : RealTree.IsRealTree (CRT f) := Coding.isRealTree (codedExcursion f)
  have hf := (crossing_firstHit h ha hA hij hc).1
  have hf' := (crossing_firstHit h ha hA hij' hc').1
  have hsing' := (crossing_firstHit h ha hA hij' hc').2
  have hcm := crosses_meet h hA hij
  have hcm' := crosses_meet h hA hij'
  have hmeet : meet r (L (i + 1)) (L (j + 1)) = b := hcm.1
  have hAeq : A = side b (L (i + 1)) := hcm.2
  have hmeet' : meet r (L (i' + 1)) (L (j' + 1)) = b := hcm'.1
  have hAeq' : A = side b (L (i' + 1)) := hcm'.2
  have hbase := genuineSide_base h hA
  have hbA : b ∈ A := hbase.1
  have hAdesc := hbase.2.1
  have hxi_strict : IsStrictAncestor r b (L (i + 1)) := by
    refine ⟨hAdesc hij.1.1, ?_⟩
    exact fun hEq => hij.1.2 hEq.symm
  have hxj_strict : IsStrictAncestor r b (L (j + 1)) := by
    have hxj_ne : L (j + 1) ≠ b := fun hEq => hij.2.2 (hEq ▸ hbA)
    exact ⟨hij.2.1, hxj_ne.symm⟩
  have hxi'_strict : IsStrictAncestor r b (L (i' + 1)) := by
    refine ⟨hAdesc hij'.1.1, ?_⟩
    exact fun hEq => hij'.1.2 hEq.symm
  have hxj'_strict : IsStrictAncestor r b (L (j' + 1)) := by
    have hxj'_ne : L (j' + 1) ≠ b := fun hEq => hij'.2.2 (hEq ▸ hbA)
    exact ⟨hij'.2.1, hxj'_ne.symm⟩
  have hτ_ne_top : (T).τ b ≠ ⊤ := h.finite_clock b (branchpoint_not_isLeaf h hA.1)
  have hτ_eq : (T).τ b = ENNReal.ofReal ((T).τ b).toReal :=
    (ENNReal.ofReal_toReal hτ_ne_top).symm
  -- `c` is cut at the common branchpoint clock.
  have hcK : c ∈ K ((T).τ b).toReal := by
    have hnon := (hf.2 ((T).τ b).toReal).mpr le_rfl
    obtain ⟨x0, hx0S, hx0K⟩ := hnon
    exact hc.2 _ ⟨x0, hx0S, hx0K⟩
  -- The first-side arc is clean at that clock.
  have hclean_ii' : Disjoint (S (U (i + 1)) (U (i' + 1))) (K ((T).τ b).toReal) :=
    (side_label_iff_disjoint h ha hA hij hc i').mp hij'.1
  -- The opposite-side arc is clean as well.
  have hclean_jj' : Disjoint (S (U (j + 1)) (U (j' + 1))) (K ((T).τ b).toReal) := by
    by_cases hjj : j = j'
    · subst j'
      rw [segment_self_eq_singleton', Set.disjoint_singleton_left]
      exact ha.uncut (j + 1) ((T).τ b).toReal
    · have hdesc_union := descendants_eq_side_union_of_meet h.tree h.binary
        (branchpoint_ne_root h hA.1) hA.1 hxi_strict hxj_strict hmeet
      have hxj'_mem_side : L (j' + 1) ∈ side b (L (j + 1)) := by
        have hmem_union : L (j' + 1) ∈ side b (L (i + 1)) ∪ side b (L (j + 1)) := by
          rw [← hdesc_union.1]
          exact hij'.2.1
        rcases hmem_union with h | h
        · apply (hij'.2.2).elim
          rw [hAeq]
          exact h
        · exact h
      have hclock_lt := clock_branchpoint_lt_meet_of_mem_side h ha hA.1
        hxj_strict hxj'_strict hxj'_mem_side
      have hsep_jj' : separation f u p (j + 1) (j' + 1) =
          (T).τ (meet r (L (j + 1)) (L (j' + 1))) :=
        (h.pair_clock j j' hjj).symm
      have hsep_gt : (T).τ b < separation f u p (j + 1) (j' + 1) := by
        rw [hsep_jj']
        exact hclock_lt
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne
      have hnonneg_a : 0 ≤ ((T).τ b).toReal := ENNReal.toReal_nonneg
      have hle : separation f u p (j + 1) (j' + 1) ≤
          ENNReal.ofReal ((T).τ b).toReal :=
        (arc_hits_iff f u p h.first_sep (j + 1) (j' + 1) hnonneg_a).mp hne
      rw [hτ_eq] at hsep_gt
      exact not_lt_of_ge hle hsep_gt
  -- Decompose the original crossing arc through the second pair.
  have hc_mem : c ∈ S (U (i' + 1)) (U (j' + 1)) := by
    by_contra hnot
    have hsplit1 : c ∈ S (U (i + 1)) (U (i' + 1)) ∪
        S (U (i' + 1)) (U (j + 1)) :=
      segment_subset_union htX (U (i + 1)) (U (j + 1)) (U (i' + 1)) hc.1
    rcases hsplit1 with h1 | h2
    · exact Set.disjoint_left.mp hclean_ii' h1 hcK
    · have hsplit2 : c ∈ S (U (i' + 1)) (U (j' + 1)) ∪
          S (U (j' + 1)) (U (j + 1)) :=
        segment_subset_union htX (U (i' + 1)) (U (j + 1)) (U (j' + 1)) h2
      rcases hsplit2 with h3 | h4
      · exact hnot h3
      · exact Set.disjoint_left.mp hclean_jj' (by rwa [RealTree.segment_comm]) hcK
  have hc_inter' : c ∈ S (U (i' + 1)) (U (j' + 1)) ∩ K ((T).τ b).toReal :=
    ⟨hc_mem, hcK⟩
  have hc'_inter' : c' ∈ S (U (i' + 1)) (U (j' + 1)) ∩ K ((T).τ b).toReal := by
    have hnon := (hf'.2 ((T).τ b).toReal).mpr le_rfl
    obtain ⟨x0, hx0S, hx0K⟩ := hnon
    exact ⟨hc'.1, hc'.2 _ ⟨x0, hx0S, hx0K⟩⟩
  exact first_locations_subsingleton h ha hf' hc_inter' hc'_inter' 

/-! ## S4: the path from a side label to the attachment -/

/-- Two points on a segment are equal if each lies on the segment from the left endpoint to the
other. -/
private theorem eq_right_of_mem_segment_of_mem_segment {Z : Type*} [MetricSpace Z]
    (_ht : RealTree.IsRealTree Z) {a b c : Z}
    (hac : c ∈ RealTree.segment a b) (hbc : b ∈ RealTree.segment a c) : b = c := by
  rw [RealTree.mem_segment_iff] at hac hbc
  have hcomm : dist c b = dist b c := dist_comm c b
  have h0 : dist b c = 0 := by linarith [dist_nonneg (x := b) (y := c)]
  exact dist_eq_zero.mp h0

/-- S4: every strict-side sample has the attachment on its arc to the opposite-side sample, and
survives near the attachment until the branchpoint clock. -/
theorem side_attachment (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {k : ℕ} (hk : L (k + 1) ∈ A \ {b}) :
    c ∈ S (U (k + 1)) (U (j + 1)) ∧
      c ≠ U (k + 1) ∧
      SurvivesNear f u p c (U (k + 1)) ((T).τ b).toReal := by
  have hij_kj : Crosses f u p b A k j := ⟨hk, hij.2⟩
  have hUne := u_ne_of_crossing h hA hij_kj
  obtain ⟨c', hc'_first, -⟩ := existsUnique_isFirstCut h ha hUne
  have hceq : c = c' := firstCut_independent h ha hA hij hc hij_kj hc'_first
  have hc_kj : IsFirstCut f u p (U (k + 1)) (U (j + 1)) c := by
    rw [hceq]
    exact hc'_first
  have hfirst_kj := (crossing_firstHit h ha hA hij_kj hc_kj).1
  have hsing_kj := (crossing_firstHit h ha hA hij_kj hc_kj).2
  have hcK : c ∈ K ((T).τ b).toReal := by
    have hnon := (hfirst_kj.2 ((T).τ b).toReal).mpr le_rfl
    obtain ⟨x0, hx0S, hx0K⟩ := hnon
    exact hc_kj.2 _ ⟨x0, hx0S, hx0K⟩
  have hc_ne : c ≠ U (k + 1) := by
    intro hEq
    exact ha.uncut (k + 1) ((T).τ b).toReal (hEq ▸ hcK)
  have hsurv : SurvivesNear f u p c (U (k + 1)) ((T).τ b).toReal := by
    rw [SurvivesNear, Set.disjoint_left]
    intro x hx hxK
    have hxseg : x ∈ S (U (k + 1)) (U (j + 1)) :=
      segment_prefix (Coding.isRealTree (codedExcursion f)) hc_kj.1 hx.1
    have hxinter : x ∈ S (U (k + 1)) (U (j + 1)) ∩ K ((T).τ b).toReal := ⟨hxseg, hxK⟩
    rw [hsing_kj] at hxinter
    exact hx.2 hxinter
  exact ⟨hc_kj.1, hc_ne, hsurv⟩

/-- S4: the attachment does not lie on the arc joining two strict-side samples. -/
theorem side_arc_avoids_attachment (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {k l : ℕ} (hk : L (k + 1) ∈ A \ {b}) (hl : L (l + 1) ∈ A \ {b}) :
    c ∉ S (U (k + 1)) (U (l + 1)) := by
  let hX : RealTree.IsRealTree (CRT f) := Coding.isRealTree (codedExcursion f)
  have hfirst := (crossing_firstHit h ha hA hij hc).1
  have hcK : c ∈ K ((T).τ b).toReal := by
    have hnon := (hfirst.2 ((T).τ b).toReal).mpr le_rfl
    obtain ⟨x0, hx0S, hx0K⟩ := hnon
    exact hc.2 _ ⟨x0, hx0S, hx0K⟩
  have hdisj_k := (side_label_iff_disjoint h ha hA hij hc k).mp hk
  have hdisj_l := (side_label_iff_disjoint h ha hA hij hc l).mp hl
  have hck : c ∉ S (U (i + 1)) (U (k + 1)) :=
    fun hmem => Set.disjoint_left.mp hdisj_k hmem hcK
  have hcl : c ∉ S (U (i + 1)) (U (l + 1)) :=
    fun hmem => Set.disjoint_left.mp hdisj_l hmem hcK
  have hkcomp : U (k + 1) ∈ connectedComponentIn ({c}ᶜ) (U (i + 1)) :=
    (mem_component_iff hX (U (i + 1)) (U (k + 1)) c).mpr hck
  have hlcomp : U (l + 1) ∈ connectedComponentIn ({c}ᶜ) (U (i + 1)) :=
    (mem_component_iff hX (U (i + 1)) (U (l + 1)) c).mpr hcl
  have hcomp_eq : connectedComponentIn ({c}ᶜ) (U (i + 1)) =
      connectedComponentIn ({c}ᶜ) (U (k + 1)) := connectedComponentIn_eq hkcomp
  have hlcomp_k : U (l + 1) ∈ connectedComponentIn ({c}ᶜ) (U (k + 1)) := by
    rw [← hcomp_eq]
    exact hlcomp
  exact (mem_component_iff hX (U (k + 1)) (U (l + 1)) c).mp hlcomp_k

/-! ## S5: existence of side survivors at all horizons -/

/-- The cuts on a subset of a sampled arc through a finite horizon form a finite set. -/
private theorem finite_inter_cutSet_of_subset (ha : ArcGood f u p) {i j : ℕ} {E : Set X}
    (hE : E ⊆ S (U i) (U j)) (n : ℕ) : (E ∩ K n).Finite := by
  have hsub : E ∩ K n ⊆ Prod.snd '' (ArcAtoms f u p i j n) := by
    rintro c ⟨hcE, hcK⟩
    obtain ⟨t, ht, hatom⟩ := (mem_cutSet_iff_atom f u p (n : ℝ) c).mp hcK
    refine ⟨(t, c), ?_, rfl⟩
    exact ⟨⟨by simpa using ht, hE hcE⟩, hatom⟩
  exact ((ha.finite i j n).image Prod.snd).subset hsub

/-- S5: for every horizon there is a strict-side positive label whose sample survives near the
attachment through that horizon. -/
theorem exists_survivor (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c) (n : ℕ) :
    ∃ k : ℕ, Survivor f u p b A c n k := by
  let htree : RealTree.IsRealTree (CRT f) := Coding.isRealTree (codedExcursion f)
  let a : ℝ := ((T).τ b).toReal
  obtain ⟨M, hM⟩ := exists_nat_gt a
  let N : ℕ := max n M
  have hnN : n ≤ N := le_max_left n M
  have hMN : M ≤ N := le_max_right n M
  have hNa : a < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hMN)
  have haN : a ≤ (N : ℝ) := le_of_lt hNa
  have hfirst_ij := (crossing_firstHit h ha hA hij hc).1
  have hcKa : c ∈ K a := by
    have hnon := (hfirst_ij.2 a).mpr le_rfl
    obtain ⟨x0, hx0S, hx0K⟩ := hnon
    exact hc.2 _ ⟨x0, hx0S, hx0K⟩
  have hcKN : c ∈ K (N : ℝ) := cutSet_mono f u p haN hcKa
  have hcS : c ∈ S (U (i + 1)) (U (j + 1)) := hc.1
  have hUic : U (i + 1) ≠ c := by
    intro hEq
    exact ha.uncut (i + 1) a (by rw [hEq]; exact hcKa)
  let T0 : Set X := {x | x ∈ S (U (i + 1)) c ∩ K (N : ℝ) ∧ x ≠ c}
  have hSc_sub : S (U (i + 1)) c ⊆ S (U (i + 1)) (U (j + 1)) :=
    segment_prefix htree hcS
  have hT0fin : T0.Finite := by
    have hfin : (S (U (i + 1)) (U (j + 1)) ∩ K (N : ℝ)).Finite :=
      finite_inter_cutSet_of_subset (f := f) (u := u) (p := p) ha (subset_refl _) N
    refine hfin.subset ?_
    rintro x ⟨⟨hxS, hxK⟩, _⟩
    exact ⟨hSc_sub hxS, hxK⟩
  have hz_exists : ∃ z : X, z ∈ ProbeRange f u (i + 1) (j + 1) ∧
      z ∈ S (U (i + 1)) c ∧ z ≠ c ∧ Disjoint (S z c \ {c}) (K (N : ℝ)) := by
    by_cases hT0ne : T0.Nonempty
    · obtain ⟨d0, hd0T0, hmin⟩ :=
        Set.exists_min_image T0 (fun x => dist c x) hT0fin hT0ne
      have hd0Sc : d0 ∈ S (U (i + 1)) c := hd0T0.1.1
      have hd0KN : d0 ∈ K (N : ℝ) := hd0T0.1.2
      have hd0_ne_c : d0 ≠ c := hd0T0.2
      obtain ⟨z, hzProbe, hzOpen⟩ :=
        probe_between f u (i + 1) (j + 1) (hSc_sub hd0Sc) hcS hd0_ne_c
      have hz_d0c : z ∈ S d0 c := (RealTree.mem_openSegment_iff.mp hzOpen).1
      have hz_ne_d0 : z ≠ d0 := (RealTree.mem_openSegment_iff.mp hzOpen).2.1
      have hz_ne_c : z ≠ c := (RealTree.mem_openSegment_iff.mp hzOpen).2.2
      have hz_ic : z ∈ S (U (i + 1)) c := segment_suffix htree hd0Sc hz_d0c
      have hclean : Disjoint (S z c \ {c}) (K (N : ℝ)) := by
        rw [Set.disjoint_left]
        intro x hx hxK
        have hxSc : x ∈ S (U (i + 1)) c :=
          segment_suffix htree hd0Sc (segment_suffix htree hz_d0c hx.1)
        have hxT0 : x ∈ T0 := ⟨⟨hxSc, hxK⟩, hx.2⟩
        have hdist_lt : dist c x < dist c d0 := by
          have hz_mem := RealTree.mem_segment_iff.mp hz_d0c
          have hx_mem := RealTree.mem_segment_iff.mp hx.1
          have hd0z_pos : 0 < dist d0 z := dist_pos.mpr (Ne.symm hz_ne_d0)
          rw [dist_comm c x, dist_comm c d0]
          linarith [dist_nonneg (x := z) (y := x), dist_nonneg (x := x) (y := c)]
        exact not_lt_of_ge (hmin x hxT0) hdist_lt
      exact ⟨z, hzProbe, hz_ic, hz_ne_c, hclean⟩
    · have hT0eq : T0 = ∅ := Set.not_nonempty_iff_eq_empty.mp hT0ne
      obtain ⟨z, hzProbe, hzOpen⟩ :=
        probe_between f u (i + 1) (j + 1)
          (RealTree.left_mem_segment (U (i + 1)) (U (j + 1))) hcS hUic
      have hz_ic : z ∈ S (U (i + 1)) c := (RealTree.mem_openSegment_iff.mp hzOpen).1
      have hz_ne_c : z ≠ c := (RealTree.mem_openSegment_iff.mp hzOpen).2.2
      have hclean : Disjoint (S z c \ {c}) (K (N : ℝ)) := by
        rw [Set.disjoint_left]
        intro x hx hxK
        have hxSc : x ∈ S (U (i + 1)) c := segment_suffix htree hz_ic hx.1
        have hxT0 : x ∈ T0 := ⟨⟨hxSc, hxK⟩, hx.2⟩
        rw [hT0eq] at hxT0
        exact hxT0
      exact ⟨z, hzProbe, hz_ic, hz_ne_c, hclean⟩
  obtain ⟨z, hzProbe, hz_ic, hz_ne_c, hclean_zc⟩ := hz_exists
  let ε : ℝ := dist z c
  have hε : 0 < ε := dist_pos.mpr hz_ne_c
  obtain ⟨k, hkdist, hclean_zk⟩ :=
    ha.near (i + 1) (j + 1) z hzProbe N ε hε
  have hsurv_i : SurvivesNear f u p c (U (i + 1)) a :=
    (side_attachment h ha hA hij hc hij.1).2.2
  have hc_not_Uiz : c ∉ S (U (i + 1)) z := by
    intro hmem
    exact hz_ne_c (eq_right_of_mem_segment_of_mem_segment htree hmem hz_ic)
  have hclean_iz_a : Disjoint (S (U (i + 1)) z) (K a) := by
    rw [Set.disjoint_left]
    intro x hx hxK
    have hxSc : x ∈ S (U (i + 1)) c := segment_prefix htree hz_ic hx
    have hx_ne_c : x ≠ c := by
      intro hEq
      exact hc_not_Uiz (hEq ▸ hx)
    exact Set.disjoint_left.mp hsurv_i ⟨hxSc, hx_ne_c⟩ hxK
  have hclean_zk_a : Disjoint (S z (U (k + 1))) (K a) :=
    hclean_zk.mono_right (cutSet_mono f u p haN)
  have hclean_ik_a : Disjoint (S (U (i + 1)) (U (k + 1))) (K a) := by
    rw [Set.disjoint_left]
    intro x hxS hxK
    rcases segment_subset_union htree (U (i + 1)) (U (k + 1)) z hxS with h1 | h2
    · exact Set.disjoint_left.mp hclean_iz_a h1 hxK
    · exact Set.disjoint_left.mp hclean_zk_a h2 hxK
  have hside_mem : L (k + 1) ∈ A \ {b} :=
    (side_label_iff_disjoint h ha hA hij hc k).mpr hclean_ik_a
  have hsurv_kN : SurvivesNear f u p c (U (k + 1)) (N : ℝ) := by
    rw [SurvivesNear, Set.disjoint_left]
    intro x hx hxK
    rcases segment_subset_union htree (U (k + 1)) c z hx.1 with h1 | h2
    · have hx_zk : x ∈ S z (U (k + 1)) := by
        rw [RealTree.segment_comm]
        exact h1
      exact Set.disjoint_left.mp hclean_zk hx_zk hxK
    · exact Set.disjoint_left.mp hclean_zc ⟨h2, hx.2⟩ hxK
  have hsurv_kn : SurvivesNear f u p c (U (k + 1)) n :=
    survivesNear_anti f u p c (U (k + 1)) (by exact_mod_cast hnN) hsurv_kN
  exact ⟨k, hside_mem, hsurv_kn⟩

/-! ## S6: nested survivor families have vanishing diameter -/

/-- S6: survival of a fixed label near the attachment is antitone in the horizon. -/
theorem survivor_anti {b : Y} {A : Set Y} {c : X} {m n k : ℕ} (hmn : m ≤ n) :
    Survivor f u p b A c n k → Survivor f u p b A c m k := by
  rintro ⟨hside, hsurv⟩
  exact ⟨hside, survivesNear_anti f u p c (U (k + 1)) (by exact_mod_cast hmn) hsurv⟩

/-- S6: the arcs joining two survivors through a common horizon are clean. -/
theorem survivors_disjoint (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {n k l : ℕ}
    (hk : Survivor f u p b A c n k) (hl : Survivor f u p b A c n l) :
    Disjoint (S (U (k + 1)) (U (l + 1))) (K n) := by
  let htree : RealTree.IsRealTree (CRT f) := Coding.isRealTree (codedExcursion f)
  have hc_avoid : c ∉ S (U (k + 1)) (U (l + 1)) :=
    side_arc_avoids_attachment h ha hA hij hc hk.1 hl.1
  rw [Set.disjoint_left]
  intro x hxS hxK
  have hx_ne_c : x ≠ c := fun hEq => hc_avoid (hEq ▸ hxS)
  rcases segment_subset_union htree (U (k + 1)) (U (l + 1)) c hxS with h1 | h2
  · exact Set.disjoint_left.mp hk.2 ⟨h1, hx_ne_c⟩ hxK
  · have h2' : x ∈ S (U (l + 1)) c := by
      rw [RealTree.segment_comm] at h2
      exact h2
    exact Set.disjoint_left.mp hl.2 ⟨h2', hx_ne_c⟩ hxK

/-- S6: the diameter of the survivor family tends to zero uniformly. -/
theorem survivor_diameter (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k l : ℕ,
      Survivor f u p b A c n k →
      Survivor f u p b A c n l →
      dist (L (k + 1)) (L (l + 1)) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_dist_of_survival h ha ε hε
  refine ⟨N, fun n hn k l hk hl => ?_⟩
  exact hN n hn (k + 1) (l + 1) (survivors_disjoint h ha hA hij hc hk hl)

/-! ## S7: the uniform survivor-limit predicate -/

/-- S7: a uniform survivor limit exists in the compact cut-tree. -/
theorem exists_survivorLimit (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c) :
    ∃ z : Y, SurvivorLimit f u p b A c z := by
  have hsurv : ∀ n : ℕ, ∃ k : ℕ, Survivor f u p b A c n k :=
    fun n => exists_survivor h ha hA hij hc n
  let kseq : ℕ → ℕ := fun n => Classical.choose (hsurv n)
  have hkseq : ∀ n : ℕ, Survivor f u p b A c n (kseq n) :=
    fun n => Classical.choose_spec (hsurv n)
  let seq : ℕ → Y := fun n => L (kseq n + 1)
  obtain ⟨z, -, φ, hφmono, hφlim⟩ :=
    h.compact.tendsto_subseq (x := seq) (fun n => mem_univ (seq n))
  refine ⟨z, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := survivor_diameter h ha hA hij hc (ε / 2) (by positivity)
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hφlim (ε / 2) (by positivity)
  let m0 : ℕ := max M N
  have hm0M : M ≤ m0 := le_max_left M N
  have hm0N : N ≤ m0 := le_max_right M N
  have hdist_z : dist (seq (φ m0)) z < ε / 2 := hM m0 hm0M
  have hφN : N ≤ φ m0 := hm0N.trans (hφmono.id_le m0)
  have hv : Survivor f u p b A c N (kseq (φ m0)) :=
    survivor_anti (f := f) (u := u) (p := p) (b := b) (A := A) (c := c) hφN
      (hkseq (φ m0))
  have hdist_l : dist (L (l + 1)) (seq (φ m0)) < ε / 2 := by
    have h := hN N le_rfl (kseq (φ m0)) l hv hl
    rw [dist_comm]
    simpa [seq] using h
  calc
    dist (L (l + 1)) z ≤ dist (L (l + 1)) (seq (φ m0)) + dist (seq (φ m0)) z :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist_l hdist_z
    _ = ε := by ring

/-- S7: every selector of survivors converges to the uniform survivor limit. -/
theorem survivorLimit_tendsto {b : Y} {A : Set Y} {c : X} {z : Y}
    (hz : SurvivorLimit f u p b A c z)
    {k : ℕ → ℕ} (hk : ∀ n, Survivor f u p b A c n (k n)) :
    Tendsto (fun n => L (k n + 1)) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hz ε hε
  refine ⟨N, fun n hn => ?_⟩
  exact hN (k n) (survivor_anti (f := f) (u := u) (p := p) (b := b) (A := A) (c := c)
    hn (hk n))

/-- S7: the uniform survivor limit is unique. -/
theorem survivorLimit_unique (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {z z' : Y}
    (hz : SurvivorLimit f u p b A c z)
    (hz' : SurvivorLimit f u p b A c z') :
    z = z' := by
  have hsurv : ∀ n : ℕ, ∃ k : ℕ, Survivor f u p b A c n k :=
    fun n => exists_survivor h ha hA hij hc n
  let kseq : ℕ → ℕ := fun n => Classical.choose (hsurv n)
  have hkseq : ∀ n : ℕ, Survivor f u p b A c n (kseq n) :=
    fun n => Classical.choose_spec (hsurv n)
  have ht1 := survivorLimit_tendsto (f := f) (u := u) (p := p) (b := b) (A := A) (c := c)
    (z := z) hz hkseq
  have ht2 := survivorLimit_tendsto (f := f) (u := u) (p := p) (b := b) (A := A) (c := c)
    (z := z') hz' hkseq
  exact tendsto_nhds_unique ht1 ht2

/-! ## S8: the limit belongs to the closed side -/

/-- A genuine side is closed. -/
private theorem isClosed_genuineSide (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} (hA : GenuineSide f u p b A) : IsClosed A := by
  rcases hA with ⟨hb, y, hy, hAy⟩
  rcases hAy with rfl | rfl
  · exact side_closed h.tree hy
  · obtain ⟨j, hxj⟩ := exists_label_outside_side h ha hb hy
    have hxj_ne_b : L (j + 1) ≠ b := by
      intro hEq
      exact hxj.2 (by simp [hEq, side])
    have hy' : IsStrictAncestor r b (L (j + 1)) := ⟨hxj.1, hxj_ne_b.symm⟩
    have hEq : oppSide r b y = side b (L (j + 1)) :=
      oppSide_eq_side h.tree h.binary (branchpoint_ne_root h hb) hb hy hy' hxj.2
    rw [hEq]
    exact side_closed h.tree hy'

/-- S8: the uniform survivor limit lies in the closed side. -/
theorem survivorLimit_mem_side (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {z : Y} (hz : SurvivorLimit f u p b A c z) :
    z ∈ A := by
  have hsurv : ∀ n : ℕ, ∃ k : ℕ, Survivor f u p b A c n k :=
    fun n => exists_survivor h ha hA hij hc n
  let kseq : ℕ → ℕ := fun n => Classical.choose (hsurv n)
  have hkseq : ∀ n : ℕ, Survivor f u p b A c n (kseq n) :=
    fun n => Classical.choose_spec (hsurv n)
  have ht := survivorLimit_tendsto (f := f) (u := u) (p := p) (b := b) (A := A) (c := c)
    (z := z) hz hkseq
  exact (isClosed_genuineSide h ha hA).mem_of_tendsto ht
    (Eventually.of_forall fun n => (hkseq n).1.1)

/-! ## S9: first hit on the half-open attachment arc -/

/-- S9: the half-open arc from a strict-side sample to the attachment has a first hit strictly
after the branchpoint clock. -/
theorem exists_attachment_firstHit (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {k : ℕ} (hk : L (k + 1) ∈ A \ {b}) :
    ∃ t : ℝ, ((T).τ b).toReal < t ∧
      FirstHit f u p (S (U (k + 1)) c \ {c}) t := by
  let htree : RealTree.IsRealTree (CRT f) := Coding.isRealTree (codedExcursion f)
  let a : ℝ := ((T).τ b).toReal
  have hattach := side_attachment h ha hA hij hc hk
  have hcS : c ∈ S (U (k + 1)) (U (j + 1)) := hattach.1
  have hc_ne : c ≠ U (k + 1) := hattach.2.1
  have hsurv : SurvivesNear f u p c (U (k + 1)) a := hattach.2.2
  let E : Set X := S (U (k + 1)) c \ {c}
  have hE_sub : E ⊆ S (U (k + 1)) (U (j + 1)) := by
    intro x hx
    exact segment_prefix htree hcS hx.1
  have hh : ∃ s : ℝ, (E ∩ K s).Nonempty := by
    obtain ⟨n, x, hxopen, hxK⟩ :=
      ha.hit (k + 1) (j + 1) c (U (k + 1)) hcS
        (RealTree.left_mem_segment (U (k + 1)) (U (j + 1))) hc_ne
    have hxE : x ∈ E := by
      have hxseg : x ∈ S c (U (k + 1)) := (RealTree.mem_openSegment_iff.mp hxopen).1
      have hxseg' : x ∈ S (U (k + 1)) c := by rwa [RealTree.segment_comm] at hxseg
      have hx_ne_c : x ≠ c := (RealTree.mem_openSegment_iff.mp hxopen).2.1
      exact ⟨hxseg', hx_ne_c⟩
    exact ⟨n, x, hxE, hxK⟩
  obtain ⟨t, hfirst, c0, hc0E, hc0K⟩ :=
    exists_firstHit_of_subset f u p (k + 1) (j + 1) (ha.finite (k + 1) (j + 1))
      hE_sub hh
  have hat : a < t := by
    by_contra hnot
    have hta : t ≤ a := le_of_not_gt hnot
    have hc0Ka : c0 ∈ K a := cutSet_mono f u p hta hc0K
    exact Set.disjoint_left.mp hsurv hc0E hc0Ka
  exact ⟨t, hat, hfirst⟩

/-! ## S10: stabilization of meets with long survivors -/

/-- S10: the first hit of the fixed-label arc at the half-open attachment time coincides with the
first hit of its arc to any long survivor, and records their meet clock. -/
theorem meet_survivor_clock (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {k : ℕ} (hk : L (k + 1) ∈ A \ {b})
    {t : ℝ} (ht : FirstHit f u p (S (U (k + 1)) c \ {c}) t)
    {n l : ℕ} (hnt : t ≤ (n : ℝ))
    (hl : Survivor f u p b A c n l) :
    FirstHit f u p (S (U (k + 1)) (U (l + 1))) t ∧
      (T).τ (meet r (L (k + 1)) (L (l + 1))) = ENNReal.ofReal t := by
  let htree : RealTree.IsRealTree (CRT f) := Coding.isRealTree (codedExcursion f)
  let Ek : Set X := S (U (k + 1)) c \ {c}
  let El : Set X := S (U (l + 1)) c \ {c}
  have hc_avoid : c ∉ S (U (k + 1)) (U (l + 1)) :=
    side_arc_avoids_attachment h ha hA hij hc hk hl.1
  have hfirst : FirstHit f u p (S (U (k + 1)) (U (l + 1))) t := by
    refine ⟨ht.1, fun s => ?_⟩
    constructor
    · intro hne
      by_contra hnot
      have hst : s < t := lt_of_not_ge hnot
      obtain ⟨x, hxS, hxK⟩ := hne
      have hx_ne_c : x ≠ c := fun hEq => hc_avoid (hEq ▸ hxS)
      rcases segment_subset_union htree (U (k + 1)) (U (l + 1)) c hxS with h1 | h2
      · have hxEk : x ∈ Ek := ⟨h1, hx_ne_c⟩
        exact not_lt_of_ge ((ht.2 s).mp ⟨x, hxEk, hxK⟩) hst
      · have h2' : x ∈ S (U (l + 1)) c := by
          rwa [RealTree.segment_comm] at h2
        have hxEl : x ∈ El := ⟨h2', hx_ne_c⟩
        have hsN : s ≤ (n : ℝ) := le_of_lt (lt_of_lt_of_le hst hnt)
        have hxKN : x ∈ K (n : ℝ) := cutSet_mono f u p hsN hxK
        exact Set.disjoint_left.mp hl.2 hxEl hxKN
    · intro hts
      obtain ⟨c0, hc0Ek, hc0Kt⟩ := (ht.2 t).mpr le_rfl
      have hc0_mem : c0 ∈ S (U (k + 1)) (U (l + 1)) := by
        by_contra hnot
        have hc0S_ic : c0 ∈ S (U (k + 1)) c := hc0Ek.1
        have hc0_ne_c : c0 ≠ c := hc0Ek.2
        rcases segment_subset_union htree (U (k + 1)) c (U (l + 1)) hc0S_ic with h1 | h2
        · exact hnot h1
        · have hc0El : c0 ∈ El := ⟨h2, hc0_ne_c⟩
          have hc0Kn : c0 ∈ K (n : ℝ) := cutSet_mono f u p hnt hc0Kt
          exact Set.disjoint_left.mp hl.2 hc0El hc0Kn
      exact ⟨c0, hc0_mem, cutSet_mono f u p hts hc0Kt⟩
  have hkl : k ≠ l := by
    intro hEq
    subst l
    obtain ⟨c0, hc0Ek, hc0Kt⟩ := (ht.2 t).mpr le_rfl
    have hc0Kn : c0 ∈ K (n : ℝ) := cutSet_mono f u p hnt hc0Kt
    exact Set.disjoint_left.mp hl.2 hc0Ek hc0Kn
  have hsep := separation_eq_ofReal_of_firstHit h hfirst
  refine ⟨hfirst, ?_⟩
  rw [h.pair_clock k l hkl]
  exact hsep

/-- Two ancestors of the same positive label with the same finite clock coincide. -/
private theorem eq_of_clock_eq_of_isAncestor (h : BridgeData f u p) (ha : ArcGood f u p)
    {x y : Y} {k : ℕ}
    (hx : IsAncestor r x (L (k + 1))) (hy : IsAncestor r y (L (k + 1)))
    (hτ : (T).τ x = (T).τ y) (hfin : (T).τ x ≠ ⊤) : x = y := by
  by_contra hne
  rcases isAncestor_total_of_ancestor h.tree hx hy with hxy | hyx
  · have hnotleaf : ¬ RealTree.IsLeaf y := by
      intro hleaf
      rcases hleaf r (L (k + 1)) hy with hry | hL
      · subst y
        have hxr : x = r := mem_segment_self' hxy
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
        have hyr : y = r := mem_segment_self' hyx
        exact hne hyr.symm
      · subst x
        have htop : (T).τ (L (k + 1)) = ⊤ := clock_positive_label_eq_top h ha k
        exact hfin htop
    have hlt : (T).τ y < (T).τ x := h.clock_strict y x ⟨hyx, Ne.symm hne⟩ hnotleaf
    rw [hτ] at hlt
    exact (lt_irrefl _ hlt).elim

/-! ## S11: meet property of the limit -/

/-- S11: the meet of a fixed strict-side label with the uniform survivor limit has the first-hit
clock of the half-open attachment arc. -/
theorem survivorLimit_meet (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {z : Y} (hz : SurvivorLimit f u p b A c z)
    {k : ℕ} (hk : L (k + 1) ∈ A \ {b}) :
    ∃ t : ℝ,
      (T).τ b < ENNReal.ofReal t ∧
      (T).τ (meet r (L (k + 1)) z) = ENNReal.ofReal t ∧
      FirstHit f u p (S (U (k + 1)) c \ {c}) t := by
  obtain ⟨t, hat, ht⟩ := exists_attachment_firstHit h ha hA hij hc hk
  refine ⟨t, ?_, ?_, ht⟩
  · have hτnontop : (T).τ b ≠ ⊤ := h.finite_clock b (branchpoint_not_isLeaf h hA.1)
    have hτeq : (T).τ b = ENNReal.ofReal ((T).τ b).toReal :=
      (ENNReal.ofReal_toReal hτnontop).symm
    rw [hτeq]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hat)).mpr hat
  · obtain ⟨N, hNt⟩ := exists_nat_gt t
    have hsurv : ∀ n : ℕ, ∃ l : ℕ, Survivor f u p b A c n l :=
      fun n => exists_survivor h ha hA hij hc n
    let kseq : ℕ → ℕ := fun n => Classical.choose (hsurv n)
    have hkseq : ∀ n : ℕ, Survivor f u p b A c n (kseq n) :=
      fun n => Classical.choose_spec (hsurv n)
    let m0 : Y := meet r (L (k + 1)) (L (kseq N + 1))
    have hhN : t ≤ (N : ℝ) := le_of_lt hNt
    have hclock0 : (T).τ m0 = ENNReal.ofReal t :=
      (meet_survivor_clock h ha hA hij hc hk ht hhN (hkseq N)).2
    have hev : ∀ᶠ n in atTop, meet r (L (k + 1)) (L (kseq n + 1)) = m0 := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have htn : t ≤ (n : ℝ) :=
        le_of_lt (lt_of_lt_of_le hNt (by exact_mod_cast hn))
      have hclockn : (T).τ (meet r (L (k + 1)) (L (kseq n + 1))) = ENNReal.ofReal t :=
        (meet_survivor_clock h ha hA hij hc hk ht htn (hkseq n)).2
      have hτeq : (T).τ (meet r (L (k + 1)) (L (kseq n + 1))) = (T).τ m0 := by
        rw [hclockn, hclock0]
      have hfin : (T).τ (meet r (L (k + 1)) (L (kseq n + 1))) ≠ ⊤ := by
        rw [hclockn]
        exact ENNReal.ofReal_ne_top
      exact eq_of_clock_eq_of_isAncestor h ha
        (meet_le_left h.tree r (L (k + 1)) (L (kseq n + 1)))
        (meet_le_left h.tree r (L (k + 1)) (L (kseq N + 1))) hτeq hfin
    have hseq := survivorLimit_tendsto (f := f) (u := u) (p := p) (b := b) (A := A)
      (c := c) (z := z) hz hkseq
    have hcont := meet_continuous_right h.tree r (L (k + 1))
    have htend : Tendsto (fun n => meet r (L (k + 1)) (L (kseq n + 1))) atTop
        (𝓝 (meet r (L (k + 1)) z)) := hcont.tendsto z |>.comp hseq
    have hconst : Tendsto (fun n => meet r (L (k + 1)) (L (kseq n + 1))) atTop (𝓝 m0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with n hn
      exact hn.symm
    have hmeet_eq : meet r (L (k + 1)) z = m0 := tendsto_nhds_unique htend hconst
    rw [hmeet_eq]
    exact hclock0

/-! ## S12: the uniform survivor limit is a leaf strictly inside the side -/

/-- S12: the clock at the uniform survivor limit is infinite. -/
theorem survivorLimit_clock_eq_top (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {z : Y} (hz : SurvivorLimit f u p b A c z) :
    (T).τ z = ⊤ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  apply iSup_le
  intro n
  obtain ⟨k, hk⟩ := exists_survivor h ha hA hij hc n
  obtain ⟨t, -, hτmeet, hfirst⟩ := survivorLimit_meet h ha hA hij hc hz hk.1
  have hnt : (n : ℝ) < t := by
    by_contra hnot
    have htn : t ≤ (n : ℝ) := le_of_not_gt hnot
    obtain ⟨c0, hc0E, hc0Kt⟩ := (hfirst.2 t).mpr le_rfl
    have hc0Kn : c0 ∈ K (n : ℝ) := cutSet_mono f u p htn hc0Kt
    exact Set.disjoint_left.mp hk.2 hc0E hc0Kn
  have hof : ENNReal.ofReal (n : ℝ) < ENNReal.ofReal t :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg n) hnt)).mpr hnt
  have hle : ENNReal.ofReal t ≤ (T).τ z := by
    rw [← hτmeet]
    exact h.clock_mono _ _ (meet_le_right h.tree r (L (k + 1)) z)
  have hnle : ENNReal.ofReal (n : ℝ) ≤ (T).τ z := le_of_lt (lt_of_lt_of_le hof hle)
  simpa [ENNReal.ofReal_natCast] using hnle

/-- S12: the uniform survivor limit is a leaf strictly inside the side. -/
theorem survivorLimit_leaf_mem (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    {z : Y} (hz : SurvivorLimit f u p b A c z) :
    RealTree.IsLeaf z ∧ z ∈ A \ {b} := by
  have hzA := survivorLimit_mem_side h ha hA hij hc hz
  have hτtop := survivorLimit_clock_eq_top h ha hA hij hc hz
  have hz_ne_b : z ≠ b := by
    intro hEq
    apply h.finite_clock b (branchpoint_not_isLeaf h hA.1)
    rw [← hEq]
    exact hτtop
  have hz_leaf : RealTree.IsLeaf z := by
    by_contra hn
    exact h.finite_clock z hn hτtop
  exact ⟨hz_leaf, hzA, by simpa using hz_ne_b⟩

/-! ## S13: identification of the frozen predicate and discharge of the choice fallback -/

/-- S13: on a genuine side with a crossing pair and its first cut, the frozen predicate
`IsSideImage` is the uniform survivor-limit predicate. -/
theorem isSideImage_iff_survivorLimit (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} {i j : ℕ} {c : X}
    (hA : GenuineSide f u p b A) (hij : Crosses f u p b A i j)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c) (z : Y) :
    IsSideImage f u p A z ↔ SurvivorLimit f u p b A c z := by
  constructor
  · intro hImg
    obtain ⟨x, hxA, hAdesc_x, i', j', c', hxi', hxj', hc', -, hconv⟩ := hImg
    have hxb : x = b := (genuineSide_base h hA).2.2 x hxA hAdesc_x
    subst x
    have hij' : Crosses f u p b A i' j' := ⟨hxi', hxj'⟩
    have hcc' : c = c' := firstCut_independent h ha hA hij hc hij' hc'
    subst c'
    intro ε hε
    obtain ⟨n, hn⟩ := hconv ε hε
    exact ⟨n, fun k hk => hn k hk.1 hk.2⟩
  · intro hz
    refine ⟨b, (genuineSide_base h hA).1, (genuineSide_base h hA).2.1, i, j, c,
      hij.1, hij.2, hc, ?_, ?_⟩
    · intro n
      obtain ⟨k, hk⟩ := exists_survivor h ha hA hij hc n
      exact ⟨k, hk.1, hk.2⟩
    · intro ε hε
      obtain ⟨n, hn⟩ := hz ε hε
      refine ⟨n, fun k hk1 hk2 => hn k ?_⟩
      exact ⟨hk1, hk2⟩

/-- S13: every genuine side has a unique side image. -/
theorem existsUnique_isSideImage (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} (hA : GenuineSide f u p b A) :
    ∃! z, IsSideImage f u p A z := by
  obtain ⟨i, j, hij⟩ := exists_crosses h ha hA
  have hUne := u_ne_of_crossing h hA hij
  obtain ⟨c, hc, -⟩ := existsUnique_isFirstCut h ha hUne
  obtain ⟨z, hz⟩ := exists_survivorLimit h ha hA hij hc
  have hImg : IsSideImage f u p A z :=
    (isSideImage_iff_survivorLimit h ha hA hij hc z).mpr hz
  refine ⟨z, hImg, ?_⟩
  intro w hw
  have hzw : SurvivorLimit f u p b A c w :=
    (isSideImage_iff_survivorLimit h ha hA hij hc w).mp hw
  exact (survivorLimit_unique h ha hA hij hc hz hzw).symm

/-- S13: the choice defining `cutSideImage` returns the unique side image when one exists and is
unique. -/
theorem cutSideImage_eq_of_unique' {A : Set Y} {z : Y}
    (hz : IsSideImage f u p A z)
    (hu : ∀ w, IsSideImage f u p A w → w = z) :
    cutSideImage f u p A = z := by
  classical
  unfold cutSideImage
  rw [dite_eq_left ⟨z, hz⟩]
  exact hu _ (Classical.choose_spec ⟨z, hz⟩)

/-! ## Helpers for the B6 exports -/

/-- First-cut witnesses are symmetric in the two endpoints. -/
private theorem isFirstCut_comm {a b c : X}
    (hc : IsFirstCut f u p a b c) : IsFirstCut f u p b a c := by
  refine ⟨by rw [RealTree.segment_comm b a]; exact hc.1, ?_⟩
  intro s hne
  apply hc.2 s
  have hne' : (S a b ∩ K s).Nonempty := by
    obtain ⟨x, hxS, hxK⟩ := hne
    refine ⟨x, ?_, hxK⟩
    rwa [RealTree.segment_comm b a] at hxS
  exact hne'

/-- Two samples with distinct positive labels whose meet is a branchpoint are distinct. -/
private theorem u_ne_of_meet_branchpoint (h : BridgeData f u p) {b : Y}
    (hb : IsBranchpoint b) {i j : ℕ} (hij : i ≠ j)
    (hmeet : meet r (L (i + 1)) (L (j + 1)) = b) : U (i + 1) ≠ U (j + 1) := by
  intro hU
  have hsep : separation f u p (i + 1) (j + 1) = ⊤ := by
    unfold separation firstSeparation separationTimes
    rw [hU]
    simp
  have hτ : (T).τ (meet r (L (i + 1)) (L (j + 1))) = ⊤ := by
    rw [h.pair_clock i j hij]
    exact hsep
  rw [hmeet] at hτ
  exact h.finite_clock b (branchpoint_not_isLeaf h hb) hτ

/-- At a branchpoint, the second point of a pair with meet `b` is not in the first point's
side. -/
private theorem not_mem_side_of_meet_eq_branchpoint (h : BridgeData f u p) {b x y : Y}
    (hx : IsStrictAncestor r b x) (hy : IsStrictAncestor r b y)
    (hmeet : meet r x y = b) : y ∉ side b x := by
  intro hmem
  have hstrict := (same_side_iff h.tree hx hy).mp hmem
  rw [hmeet] at hstrict
  exact isStrictAncestor_irrefl r b hstrict

/-- The side at a branchpoint and a strict descendant is a genuine side. -/
private theorem genuineSide_side_of_strict (_h : BridgeData f u p) {b y : Y}
    (hb : IsBranchpoint b) (hy : IsStrictAncestor r b y) :
    GenuineSide f u p b (side b y) :=
  ⟨hb, y, hy, Or.inl rfl⟩

/-- Membership of a strict side point in the side of another point of the same component. -/
private theorem side_eq_of_mem_side (_h : BridgeData f u p) {b x y : Y}
    (hxb : x ≠ b) (hxy : x ∈ side b y) : side b x = side b y := by
  have hcomp : x ∈ connectedComponentIn ({b}ᶜ) y := by
    rcases hxy with hEq | hmem
    · exact (hxb hEq).elim
    · exact hmem
  rw [side, side, connectedComponentIn_eq hcomp]

/-- First-hit thresholds characterize survival near the attachment. -/
private theorem survivesNear_iff_lt_of_firstHit {c w : X} {t : ℝ}
    (ht : FirstHit f u p (S w c \ {c}) t) :
    ∀ s : ℝ, SurvivesNear f u p c w s ↔ s < t := by
  intro s
  have hnon : (S w c \ {c} ∩ K s).Nonempty ↔ t ≤ s := ht.2 s
  rw [SurvivesNear, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  rw [not_congr hnon]
  exact not_le

/-- The deterministic branchpoint-to-cutpoint theorem: every branchpoint has a unique common
first-cut location for all distinct positive-label pairs meeting there. -/
private theorem branchpoint_cutpoint_unique (h : BridgeData f u p) (ha : ArcGood f u p)
    (hposdist : ∀ i j : ℕ, i ≠ j → L (i + 1) ≠ L (j + 1))
    {b : Y} (hb : IsBranchpoint b) :
    ∃! c : X, ∀ i j : ℕ, L (i + 1) ≠ L (j + 1) →
      meet r (L (i + 1)) (L (j + 1)) = b →
      IsFirstCut f u p (U (i + 1)) (U (j + 1)) c := by
  obtain ⟨i0, j0, hij0, hmeet0⟩ :=
    CutTreeGeometry.exists_meet_eq_of_isBranchpoint h.tree r h.dense hb
  have hLne0 : L (i0 + 1) ≠ L (j0 + 1) := hposdist i0 j0 hij0
  have hUne0 := u_ne_of_meet_branchpoint h hb hij0 hmeet0
  obtain ⟨c0, hc0, hc0uniq⟩ := existsUnique_isFirstCut h ha hUne0
  have hb_nonleaf := branchpoint_not_isLeaf h hb
  have hstrict_of_meet : ∀ {i j : ℕ}, meet r (L (i + 1)) (L (j + 1)) = b →
      IsStrictAncestor r b (L (i + 1)) ∧ IsStrictAncestor r b (L (j + 1)) := by
    intro i j hm
    have hbi : IsAncestor r b (L (i + 1)) := by
      rw [← hm]; exact meet_le_left h.tree r (L (i + 1)) (L (j + 1))
    have hbj : IsAncestor r b (L (j + 1)) := by
      rw [← hm]; exact meet_le_right h.tree r (L (i + 1)) (L (j + 1))
    have hine : L (i + 1) ≠ b := fun hEq =>
      hb_nonleaf (hEq ▸ isLeaf_positive_label h ha i)
    have hjne : L (j + 1) ≠ b := fun hEq =>
      hb_nonleaf (hEq ▸ isLeaf_positive_label h ha j)
    exact ⟨⟨hbi, hine.symm⟩, ⟨hbj, hjne.symm⟩⟩
  have hstrict0 := hstrict_of_meet hmeet0
  have hc0' : ∀ i j : ℕ, L (i + 1) ≠ L (j + 1) →
      meet r (L (i + 1)) (L (j + 1)) = b →
      IsFirstCut f u p (U (i + 1)) (U (j + 1)) c0 := by
    intro i j hLne hmeet
    have hij : i ≠ j := by
      intro hEq
      exact hLne (by simp [hEq])
    have hstrict := hstrict_of_meet hmeet
    have hUne := u_ne_of_meet_branchpoint h hb hij hmeet
    obtain ⟨cij, hcij, hcijuniq⟩ := existsUnique_isFirstCut h ha hUne
    have hcij_eq_c0 : cij = c0 := by
      -- One of `L (i0+1)` and `L (j0+1)` lies in the side of `L (i+1)` or `L (j+1)`.
      have hdesc_union := descendants_eq_side_union_of_meet h.tree h.binary
        (branchpoint_ne_root h hb) hb hstrict.1 hstrict.2 hmeet
      have hi0_desc : L (i0 + 1) ∈ descendants r b := by
        rw [← hmeet0]; exact meet_le_left h.tree r (L (i0 + 1)) (L (j0 + 1))
      have hj0_desc : L (j0 + 1) ∈ descendants r b := by
        rw [← hmeet0]; exact meet_le_right h.tree r (L (i0 + 1)) (L (j0 + 1))
      have hj0_not_side_i : L (j + 1) ∉ side b (L (i + 1)) :=
        not_mem_side_of_meet_eq_branchpoint h hstrict.1 hstrict.2 hmeet
      have hi_not_side_j : L (i + 1) ∉ side b (L (j + 1)) := by
        rw [meet_comm h.tree] at hmeet
        exact not_mem_side_of_meet_eq_branchpoint h hstrict.2 hstrict.1 hmeet
      have hli_mem : L (i + 1) ∈ side b (L (i + 1)) \ {b} := by
        refine ⟨?_, by simpa using (show L (i + 1) ≠ b from hstrict.1.2.symm)⟩
        exact Or.inr (mem_connectedComponentIn (by
          simpa using hstrict.1.2.symm))
      have hlj_mem : L (j + 1) ∈ side b (L (j + 1)) \ {b} := by
        refine ⟨?_, by simpa using (show L (j + 1) ≠ b from hstrict.2.2.symm)⟩
        exact Or.inr (mem_connectedComponentIn (by
          simpa using hstrict.2.2.symm))
      have hi0_union : L (i0 + 1) ∈ side b (L (i + 1)) ∪ side b (L (j + 1)) := by
        rw [← hdesc_union.1]; exact hi0_desc
      rcases hi0_union with hi0_side_i | hi0_side_j
      · -- Align on the side of `L (i+1)`.
        have hA : GenuineSide f u p b (side b (L (i + 1))) :=
          genuineSide_side_of_strict h hb hstrict.1
        have hcross_ij : Crosses f u p b (side b (L (i + 1))) i j :=
          ⟨hli_mem, ⟨hstrict.2.1, hj0_not_side_i⟩⟩
        have hi0_ne_b : L (i0 + 1) ≠ b := hstrict0.1.2.symm
        have hj0_not_side_i : L (j0 + 1) ∉ side b (L (i + 1)) := by
          intro hmem
          have hside_eq : side b (L (i0 + 1)) = side b (L (i + 1)) :=
            side_eq_of_mem_side h hi0_ne_b hi0_side_i
          apply not_mem_side_of_meet_eq_branchpoint h hstrict0.1 hstrict0.2 hmeet0
          rw [hside_eq]
          exact hmem
        have hcross_i0j0 : Crosses f u p b (side b (L (i + 1))) i0 j0 :=
          ⟨⟨hi0_side_i, hi0_ne_b⟩, ⟨hj0_desc, hj0_not_side_i⟩⟩
        exact firstCut_independent h ha hA hcross_ij hcij hcross_i0j0 hc0
      · -- Align on the side of `L (j+1)`, reversing the first pair.
        have hA : GenuineSide f u p b (side b (L (j + 1))) :=
          genuineSide_side_of_strict h hb hstrict.2
        have hcross_ji : Crosses f u p b (side b (L (j + 1))) j i :=
          ⟨hlj_mem, ⟨hstrict.1.1, hi_not_side_j⟩⟩
        have hc_ji : IsFirstCut f u p (U (j + 1)) (U (i + 1)) cij :=
          isFirstCut_comm hcij
        have hi0_ne_b : L (i0 + 1) ≠ b := hstrict0.1.2.symm
        have hside_i0 : side b (L (i0 + 1)) = side b (L (j + 1)) :=
          side_eq_of_mem_side h hi0_ne_b hi0_side_j
        have hj0_not_side_j : L (j0 + 1) ∉ side b (L (j + 1)) := by
          intro hmem
          apply not_mem_side_of_meet_eq_branchpoint h hstrict0.1 hstrict0.2 hmeet0
          rw [hside_i0]
          exact hmem
        have hcross_i0j0 : Crosses f u p b (side b (L (j + 1))) i0 j0 :=
          ⟨⟨hi0_side_j, hi0_ne_b⟩, ⟨hj0_desc, hj0_not_side_j⟩⟩
        exact firstCut_independent h ha hA hcross_ji hc_ji hcross_i0j0 hc0
    rw [← hcij_eq_c0]
    exact hcij
  refine ⟨c0, hc0', ?_⟩
  intro c hc
  apply hc0uniq c
  exact hc i0 j0 hLne0 hmeet0

/-- Deterministic B6 specification of the side image, including the meet clause. -/
private theorem cutSideImage_spec_det (h : BridgeData f u p) (ha : ArcGood f u p)
    {b y : Y} (hb : IsBranchpoint b) (hy : IsStrictAncestor r b y)
    (A : Set Y) (hAy : A = side b y ∨ A = oppSide r b y) :
    let ℓ := cutSideImage f u p A
    (∃! z, IsSideImage f u p A z) ∧
    IsSideImage f u p A ℓ ∧
    RealTree.IsLeaf ℓ ∧
    ℓ ∈ A \ {b} ∧
    ∀ (i j : ℕ) (c : X),
      L (i + 1) ∈ A \ {b} →
      L (j + 1) ∈ descendants r b \ A →
      IsFirstCut f u p (U (i + 1)) (U (j + 1)) c →
      (∀ n : ℕ, ∃ k : ℕ,
        L (k + 1) ∈ A \ {b} ∧
        SurvivesNear f u p c (U (k + 1)) n) ∧
      (∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ k : ℕ,
        L (k + 1) ∈ A \ {b} →
        SurvivesNear f u p c (U (k + 1)) n →
        dist (L (k + 1)) (cutSideImage f u p A) < ε) ∧
      ∀ k : ℕ, L (k + 1) ∈ A \ {b} →
        ∃ t : ℝ,
          (T).τ b < ENNReal.ofReal t ∧
          (T).τ (meet r (L (k + 1)) (cutSideImage f u p A)) =
            ENNReal.ofReal t ∧
          ∀ s : ℝ, SurvivesNear f u p c (U (k + 1)) s ↔ s < t := by
  have hA : GenuineSide f u p b A := ⟨hb, y, hy, hAy⟩
  obtain ⟨z, hzImg, hzuniq⟩ := existsUnique_isSideImage h ha hA
  have hcut : cutSideImage f u p A = z := cutSideImage_eq_of_unique' hzImg hzuniq
  have hImgℓ : IsSideImage f u p A (cutSideImage f u p A) := by
    rw [hcut]
    exact hzImg
  obtain ⟨i0, j0, hij0⟩ := exists_crosses h ha hA
  have hUne0 := u_ne_of_crossing h hA hij0
  obtain ⟨c0, hc0, -⟩ := existsUnique_isFirstCut h ha hUne0
  have hSurvLimℓ : SurvivorLimit f u p b A c0 (cutSideImage f u p A) :=
    (isSideImage_iff_survivorLimit h ha hA hij0 hc0 (cutSideImage f u p A)).mp hImgℓ
  have hleaf := survivorLimit_leaf_mem h ha hA hij0 hc0 hSurvLimℓ
  refine ⟨⟨z, hzImg, hzuniq⟩, hImgℓ, hleaf.1, hleaf.2, ?_⟩
  intro i j c hxi hxj hc
  have hij : Crosses f u p b A i j := ⟨hxi, hxj⟩
  have hSurvLim : SurvivorLimit f u p b A c (cutSideImage f u p A) :=
    (isSideImage_iff_survivorLimit h ha hA hij hc (cutSideImage f u p A)).mp hImgℓ
  refine ⟨?_, ?_, ?_⟩
  · intro n
    obtain ⟨k, hk⟩ := exists_survivor h ha hA hij hc n
    exact ⟨k, hk.1, hk.2⟩
  · intro ε hε
    obtain ⟨n, hn⟩ := hSurvLim ε hε
    refine ⟨n, fun k hk1 hk2 => hn k ⟨hk1, hk2⟩⟩
  · intro k hk
    obtain ⟨t, hτb, hτmeet, hfirst⟩ := survivorLimit_meet h ha hA hij hc hSurvLim hk
    exact ⟨t, hτb, hτmeet, survivesNear_iff_lt_of_firstHit hfirst⟩

/-- The side image never equals a positive label of the strict side. -/
theorem cutSideImage_ne_label (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} {A : Set Y} (hA : GenuineSide f u p b A)
    {k : ℕ} (hk : L (k + 1) ∈ A \ {b}) :
    cutSideImage f u p A ≠ L (k + 1) := by
  obtain ⟨i, j, hij⟩ := exists_crosses h ha hA
  have hUne := u_ne_of_crossing h hA hij
  obtain ⟨c, hc, -⟩ := existsUnique_isFirstCut h ha hUne
  obtain ⟨z, hzImg, hzuniq⟩ := existsUnique_isSideImage h ha hA
  have hcut : cutSideImage f u p A = z := cutSideImage_eq_of_unique' hzImg hzuniq
  have hImgℓ : IsSideImage f u p A (cutSideImage f u p A) := by
    rw [hcut]
    exact hzImg
  have hSurvLim := (isSideImage_iff_survivorLimit h ha hA hij hc
    (cutSideImage f u p A)).mp hImgℓ
  obtain ⟨t, -, hτmeet, -⟩ := survivorLimit_meet h ha hA hij hc hSurvLim hk
  intro hEq
  have htop : (T).τ (L (k + 1)) = ⊤ := clock_positive_label_eq_top h ha k
  have hmeet_eq : meet r (L (k + 1)) (cutSideImage f u p A) = L (k + 1) := by
    rw [hEq, meet_self h.tree]
  rw [hmeet_eq, htop] at hτmeet
  exact ENNReal.ofReal_ne_top hτmeet.symm

end Deterministic

/-! ## Almost-sure B6 exports -/

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- B6 almost surely: every genuine side has a unique side image, and `cutSideImage` returns it;
the image is a leaf strictly inside the side, and all crossing witnesses satisfy the survivor,
convergence and meet clauses. -/
theorem ae_cutSideImage_spec
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let f := e ω
      let u := v ω
      let p := points ω
      let T := routedCutTree f u p
      let L := cutLabel f u p
      let U := crtMark f u
      ∀ (b y : CutTreeCarrier f u p),
        IsBranchpoint b →
        IsStrictAncestor T.root b y →
        ∀ A : Set (CutTreeCarrier f u p),
          (A = side b y ∨ A = oppSide T.root b y) →
          let ℓ := cutSideImage f u p A
          (∃! z, IsSideImage f u p A z) ∧
          IsSideImage f u p A ℓ ∧
          RealTree.IsLeaf ℓ ∧
          ℓ ∈ A \ {b} ∧
          ∀ (i j : ℕ) (c : CRT f),
            L (i+1) ∈ A \ {b} →
            L (j+1) ∈ descendants T.root b \ A →
            IsFirstCut f u p (U (i+1)) (U (j+1)) c →
            (∀ n : ℕ, ∃ k : ℕ,
              L (k+1) ∈ A \ {b} ∧
              SurvivesNear f u p c (U (k+1)) n) ∧
            (∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ k : ℕ,
              L (k+1) ∈ A \ {b} →
              SurvivesNear f u p c (U (k+1)) n →
              dist (L (k+1)) ℓ < ε) ∧
            ∀ k : ℕ, L (k+1) ∈ A \ {b} →
              ∃ t : ℝ,
                T.τ b < ENNReal.ofReal t ∧
                T.τ (meet T.root (L (k+1)) ℓ) =
                  ENNReal.ofReal t ∧
                ∀ s : ℝ, SurvivesNear f u p c (U (k+1)) s ↔ s < t := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω hg
  dsimp only
  intro b y hb hy A hAy
  exact cutSideImage_spec_det hω hg hb hy A hAy

/-- B6 almost surely: the side image differs from every positive label of the strict side. -/
theorem ae_cutSideImage_ne_label
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let f := e ω
      let u := v ω
      let p := points ω
      let T := routedCutTree f u p
      let L := cutLabel f u p
      ∀ (b y : CutTreeCarrier f u p),
        IsBranchpoint b →
        IsStrictAncestor T.root b y →
        ∀ A : Set (CutTreeCarrier f u p),
          (A = side b y ∨ A = oppSide T.root b y) →
          ∀ k : ℕ, L (k + 1) ∈ A \ {b} →
            cutSideImage f u p A ≠ L (k + 1) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω hg
  dsimp only
  intro b y hb hy A hAy k hk
  exact cutSideImage_ne_label hω hg ⟨hb, y, hy, hAy⟩ hk

/-- B6 almost surely: every branchpoint has a unique common first-cut location for all distinct
positive-label pairs meeting there. -/
theorem ae_branchpoint_cutpoint
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let f := e ω
      let u := v ω
      let p := points ω
      let T := routedCutTree f u p
      let L := cutLabel f u p
      let U := crtMark f u
      ∀ b, IsBranchpoint b →
        ∃! c : CRT f,
          ∀ i j : ℕ,
            L (i+1) ≠ L (j+1) →
            meet T.root (L (i+1)) (L (j+1)) = b →
            IsFirstCut f u p (U (i+1)) (U (j+1)) c := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP,
    CutTreeClock.ae_cutTree_positive_labels_distinct hP] with ω hω hg hposdist
  dsimp only
  intro b hb
  exact branchpoint_cutpoint_unique hω hg hposdist hb

end AlmostSurely

end AdditiveCoalescentCoupling
