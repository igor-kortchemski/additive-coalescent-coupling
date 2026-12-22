module

public import AdditiveCoalescentCoupling.Nodes.CutSideImage
public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.CutTails
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Basic

/-!
# Records before termination and finite records at every non-leaf (Node B7a)

Deterministic record-sequence geometry (R1--R5) on the cut-tree under `BridgeData` and
`ArcGood`, and the almost-sure statement that every non-leaf has finite record length.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutRecords

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "S" => RealTree.segment

/-! ## Elementary geometry helpers under `BridgeData` -/

private theorem nontrivial_cutTree (h : BridgeData f u p) : Nontrivial Y :=
  ⟨⟨L 0, r, h.root_label.2⟩⟩

private theorem isLeaf_root (h : BridgeData f u p) : RealTree.IsLeaf r := by
  have : Nontrivial Y := nontrivial_cutTree h
  exact (isLeaf_iff_degree_eq_one h.tree r).mpr h.root_degree

private theorem branchpoint_not_isLeaf (h : BridgeData f u p) {b : Y} (hb : IsBranchpoint b) :
    ¬ RealTree.IsLeaf b := by
  have : Nontrivial Y := nontrivial_cutTree h
  intro hleaf
  have h1 : RealTree.degree b = 1 := (isLeaf_iff_degree_eq_one h.tree b).mp hleaf
  have h3 : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [h1] at h3
  norm_num at h3

private theorem root_not_isBranchpoint (h : BridgeData f u p) : ¬ IsBranchpoint r := by
  intro hb
  have h3 : (3 : ℕ∞) ≤ RealTree.degree r := hb
  rw [h.root_degree] at h3
  norm_num at h3

private theorem branchpoint_ne_root (h : BridgeData f u p) {b : Y} (hb : IsBranchpoint b) :
    b ≠ r := fun hbr => root_not_isBranchpoint h (hbr ▸ hb)

private theorem isLeaf_not_isBranchpoint (h : BridgeData f u p) {b : Y}
    (hb : RealTree.IsLeaf b) : ¬ IsBranchpoint b := by
  intro hbr
  exact branchpoint_not_isLeaf h hbr hb

private theorem meet_ne_root_of_degree_one (h : BridgeData f u p) {x y : Y}
    (hx : x ≠ r) (hy : y ≠ r) : meet r x y ≠ r := by
  intro hmeet
  have hmem : r ∈ RealTree.segment x y := by
    rw [← hmeet]
    exact meet_mem_segment_xy h.tree r x y
  rcases isLeaf_root h x y hmem with h' | h'
  · exact hx h'.symm
  · exact hy h'.symm

private theorem not_mem_side_of_meet_branchpoint (h : BridgeData f u p) {b x y : Y}
    (hx : IsStrictAncestor r b x) (hy : IsStrictAncestor r b y)
    (hmeet : meet r x y = b) : y ∉ side b x := by
  intro hmem
  have hstrict := (same_side_iff h.tree hx hy).mp hmem
  rw [hmeet] at hstrict
  exact isStrictAncestor_irrefl r b hstrict

/-- If `x` lies on `⟦r, l⟧` and `z` lies on `⟦x, l⟧`, then `x` lies on `⟦r, z⟧`. -/
private theorem mem_segment_of_mem_segment_right_of_mem_segment (_h : BridgeData f u p)
    {q x l z : Y} (hxl : x ∈ RealTree.segment q l) (hzl : z ∈ RealTree.segment x l) :
    x ∈ RealTree.segment q z := by
  rw [RealTree.mem_segment_iff] at hxl hzl ⊢
  have h1 : dist q l ≤ dist q z + dist z l := dist_triangle q z l
  have h2 : dist q z ≤ dist q x + dist x z := dist_triangle q x z
  have h3 : dist x z = dist z x := dist_comm x z
  have h4 : dist z l = dist l z := dist_comm z l
  have h5 : dist x l = dist l x := dist_comm x l
  linarith

/-- The meet of an ancestor `x` of a descendant `l` with `y` equals the meet of `l` and `y`,
provided the first meet is not `x`. -/
private theorem meet_eq_meet_of_ancestor_of_meet_ne (h : BridgeData f u p) {x l y : Y}
    (hxl : IsAncestor r x l) (hne : meet r x y ≠ x) : meet r l y = meet r x y := by
  have hsplit : RealTree.segment r l = RealTree.segment r x ∪ RealTree.segment x l :=
    segment_split h.tree hxl
  have hmx : IsAncestor r (meet r x y) x := meet_le_left h.tree r x y
  have hmy : IsAncestor r (meet r x y) y := meet_le_right h.tree r x y
  have hsub : RealTree.segment r (meet r x y) ⊆
      RealTree.segment r l ∩ RealTree.segment r y := by
    intro z hz
    refine ⟨?_, segment_prefix h.tree hmy hz⟩
    rw [hsplit]
    exact Or.inl (segment_prefix h.tree hmx hz)
  have hsup : RealTree.segment r l ∩ RealTree.segment r y ⊆
      RealTree.segment r (meet r x y) := by
    intro z ⟨hzl, hzy⟩
    rw [hsplit] at hzl
    rcases hzl with hzx | hzx
    · rw [← meet_spec h.tree r x y]
      exact ⟨hzx, hzy⟩
    · exfalso
      have hxz : x ∈ RealTree.segment r z :=
        mem_segment_of_mem_segment_right_of_mem_segment h hxl hzx
      have hxy : x ∈ RealTree.segment r y := segment_prefix h.tree hzy hxz
      have hxmeet : x ∈ RealTree.segment r (meet r x y) := by
        rw [← meet_spec h.tree r x y]
        exact ⟨RealTree.right_mem_segment r x, hxy⟩
      exact hne (isAncestor_antisymm h.tree hmx hxmeet)
  exact (meet_unique h.tree (Subset.antisymm hsup hsub)).symm

/-! ## Side images of branchpoint sides -/

/-- The side image of a genuine side is a leaf strictly inside the side. -/
theorem sideImage_leaf_mem (h : BridgeData f u p) (ha : ArcGood f u p)
    {b y : Y} (hb : IsBranchpoint b) (hy : IsStrictAncestor r b y)
    (A : Set Y) (hAy : A = side b y ∨ A = oppSide r b y) :
    RealTree.IsLeaf (cutSideImage f u p A) ∧ cutSideImage f u p A ∈ A \ {b} := by
  have hA : GenuineSide f u p b A := ⟨hb, y, hy, hAy⟩
  obtain ⟨z, hzImg, hzuniq⟩ := existsUnique_isSideImage h ha hA
  have hcut : cutSideImage f u p A = z := cutSideImage_eq_of_unique' hzImg hzuniq
  have hImg : IsSideImage f u p A (cutSideImage f u p A) := by
    rw [hcut]
    exact hzImg
  obtain ⟨x, hxA, hAdesc, i, j, c, hxi, hxj, hc, -, hconv⟩ := hImg
  have hxb : x = b := (genuineSide_base h hA).2.2 x hxA hAdesc
  subst x
  have hij : Crosses f u p b A i j := ⟨hxi, hxj⟩
  have hz : SurvivorLimit f u p b A c (cutSideImage f u p A) := by
    intro ε hε
    obtain ⟨n, hn⟩ := hconv ε hε
    exact ⟨n, fun k hk => hn k hk.1 hk.2⟩
  exact survivorLimit_leaf_mem h ha hA hij hc hz

/-! ## First-cut comparison and the branchpoint cut location -/

/-- First-cut witnesses are symmetric in their two endpoints. -/
private theorem isFirstCut_comm {a b c : X}
    (hc : IsFirstCut f u p a b c) : IsFirstCut f u p b a c := by
  refine ⟨by rw [RealTree.segment_comm b a]; exact hc.1, ?_⟩
  intro s hne
  apply hc.2 s
  obtain ⟨x, hxS, hxK⟩ := hne
  refine ⟨x, ?_, hxK⟩
  rwa [RealTree.segment_comm b a] at hxS

/-- At a branchpoint, the positive sample marks of a pair of distinct positive labels meeting
there are distinct. -/
private theorem u_ne_of_meet_branchpoint (h : BridgeData f u p) {b : Y}
    (hb : IsBranchpoint b) {i j : ℕ} (hne : L (i + 1) ≠ L (j + 1))
    (hm : meet r (L (i + 1)) (L (j + 1)) = b) : U (i + 1) ≠ U (j + 1) := by
  have hij : i ≠ j := by
    intro hEq
    exact hne (by simp [hEq])
  intro hU
  have hsep : separation f u p (i + 1) (j + 1) = ⊤ := by
    unfold separation firstSeparation separationTimes
    rw [hU]
    simp
  have hτ : (T).τ (meet r (L (i + 1)) (L (j + 1))) = ⊤ := by
    rw [h.pair_clock i j hij]
    exact hsep
  rw [hm] at hτ
  exact h.finite_clock b (branchpoint_not_isLeaf h hb) hτ

/-- Members of the same strict side lie in the same component of the complement of the base. -/
private theorem mem_side_self {b y : Y} (hy : y ≠ b) : y ∈ side b y :=
  Or.inr (mem_connectedComponentIn (by simpa using hy))

/-- Two strict descendants of `b` that are both in the same strict side of `b` cannot have
meet `b`. -/
private theorem not_both_mem_side_of_meet_eq (h : BridgeData f u p) {b x z w : Y}
    (hx : IsStrictAncestor r b z) (hy : IsStrictAncestor r b w)
    (hmeet : meet r z w = b) : ¬ (z ∈ side b x ∧ w ∈ side b x) := by
  rintro ⟨hz, hw⟩
  have hz_ne : z ≠ b := hx.2.symm
  have hw_ne : w ≠ b := hy.2.symm
  have h1 : z ∈ connectedComponentIn ({b}ᶜ) x := by
    rcases hz with h | h
    · exact (hz_ne h).elim
    · exact h
  have h2 : w ∈ connectedComponentIn ({b}ᶜ) x := by
    rcases hw with h | h
    · exact (hw_ne h).elim
    · exact h
  have hcomp : w ∈ connectedComponentIn ({b}ᶜ) z := by
    have heq := connectedComponentIn_eq h1
    rw [← heq]
    exact h2
  have hst := (same_side_iff h.tree hx hy).mp (Or.inr hcomp)
  rw [hmeet] at hst
  exact isStrictAncestor_irrefl r b hst

/-- The first-cut location at a branchpoint is independent of the pair of positive labels
meeting there. -/
private theorem isFirstCut_eq_of_meet_branchpoint (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} (hb : IsBranchpoint b)
    {i j i' j' : ℕ} {c c' : X}
    (_hne : L (i + 1) ≠ L (j + 1)) (hm : meet r (L (i + 1)) (L (j + 1)) = b)
    (hc : IsFirstCut f u p (U (i + 1)) (U (j + 1)) c)
    (_hne' : L (i' + 1) ≠ L (j' + 1)) (hm' : meet r (L (i' + 1)) (L (j' + 1)) = b)
    (hc' : IsFirstCut f u p (U (i' + 1)) (U (j' + 1)) c') : c = c' := by
  have hb_ne_root : b ≠ r := branchpoint_ne_root h hb
  have hstrict_of_meet : ∀ {a a' : ℕ}, meet r (L (a + 1)) (L (a' + 1)) = b →
      IsStrictAncestor r b (L (a + 1)) ∧ IsStrictAncestor r b (L (a' + 1)) := by
    intro a a' hmm
    have h1 : IsAncestor r b (L (a + 1)) := by
      rw [← hmm]; exact meet_le_left h.tree r _ _
    have h2 : IsAncestor r b (L (a' + 1)) := by
      rw [← hmm]; exact meet_le_right h.tree r _ _
    have h3 : L (a + 1) ≠ b := fun hEq =>
      isLeaf_not_isBranchpoint h (hEq ▸ isLeaf_positive_label h ha a) hb
    have h4 : L (a' + 1) ≠ b := fun hEq =>
      isLeaf_not_isBranchpoint h (hEq ▸ isLeaf_positive_label h ha a') hb
    exact ⟨⟨h1, h3.symm⟩, ⟨h2, h4.symm⟩⟩
  obtain ⟨hxi_strict, hxj_strict⟩ := hstrict_of_meet hm
  obtain ⟨hxi'_strict, hxj'_strict⟩ := hstrict_of_meet hm'
  have hxi_ne_b : L (i + 1) ≠ b := hxi_strict.2.symm
  have hxj_ne_b : L (j + 1) ≠ b := hxj_strict.2.symm
  have hxi'_ne_b : L (i' + 1) ≠ b := hxi'_strict.2.symm
  have hxj'_ne_b : L (j' + 1) ≠ b := hxj'_strict.2.symm
  let A : Set Y := side b (L (i + 1))
  let Bs : Set Y := side b (L (j + 1))
  have hnot_sp : L (j + 1) ∉ A :=
    not_mem_side_of_meet_branchpoint h hxi_strict hxj_strict hm
  have hA : GenuineSide f u p b A := ⟨hb, L (i + 1), hxi_strict, Or.inl rfl⟩
  have hij : Crosses f u p b A i j :=
    ⟨⟨mem_side_self hxi_ne_b, hxi_ne_b⟩, ⟨hxj_strict.1, hnot_sp⟩⟩
  have hdecomp := descendants_eq_side_union_of_meet h.tree h.binary hb_ne_root hb
    hxi_strict hxj_strict hm
  have hmem_union : ∀ {a : ℕ}, L (a + 1) ∈ descendants r b → L (a + 1) ∈ A ∨ L (a + 1) ∈ Bs := by
    intro a ha'
    rw [hdecomp.1] at ha'
    exact ha'
  have hA_not_Bs : ∀ {z : Y}, z ∈ A → z ∈ Bs → z = b := by
    intro z hzA hzB
    have hz : z ∈ A ∩ Bs := ⟨hzA, hzB⟩
    rw [hdecomp.2.1] at hz
    simpa using hz
  have hBs_not_A : ∀ {z : Y}, z ∈ Bs → z ≠ b → z ∉ A := by
    intro z hzB hzb hzA
    exact hzb (hA_not_Bs hzA hzB)
  have hA_not_Bs' : ∀ {z : Y}, z ∈ A → z ≠ b → z ∉ Bs := by
    intro z hzA hzb hzB
    exact hzb (hA_not_Bs hzA hzB)
  have hnot_both_A : ¬ (L (i' + 1) ∈ A ∧ L (j' + 1) ∈ A) :=
    not_both_mem_side_of_meet_eq h hxi'_strict hxj'_strict hm'
  have hnot_both_Bs : ¬ (L (i' + 1) ∈ Bs ∧ L (j' + 1) ∈ Bs) :=
    not_both_mem_side_of_meet_eq h hxi'_strict hxj'_strict hm'
  rcases hmem_union hxi'_strict.1 with hi'A | hi'Bs <;>
    rcases hmem_union hxj'_strict.1 with hj'A | hj'Bs
  · exact (hnot_both_A ⟨hi'A, hj'A⟩).elim
  · have hcross' : Crosses f u p b A i' j' :=
      ⟨⟨hi'A, hxi'_ne_b⟩, ⟨hxj'_strict.1, hBs_not_A hj'Bs hxj'_ne_b⟩⟩
    exact firstCut_independent h ha hA hij hc hcross' hc'
  · have hcross' : Crosses f u p b A j' i' :=
      ⟨⟨hj'A, hxj'_ne_b⟩, ⟨hxi'_strict.1, hBs_not_A hi'Bs hxi'_ne_b⟩⟩
    exact firstCut_independent h ha hA hij hc hcross' (isFirstCut_comm hc')
  · exact (hnot_both_Bs ⟨hi'Bs, hj'Bs⟩).elim

/-- Strict descendants at a branchpoint given by the meet of two positive labels. -/
private theorem strict_of_meet_branchpoint (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} (hb : IsBranchpoint b) {i j : ℕ}
    (hm : meet r (L (i + 1)) (L (j + 1)) = b) :
    IsStrictAncestor r b (L (i + 1)) ∧ IsStrictAncestor r b (L (j + 1)) := by
  have h1 : IsAncestor r b (L (i + 1)) := by
    rw [← hm]; exact meet_le_left h.tree r _ _
  have h2 : IsAncestor r b (L (j + 1)) := by
    rw [← hm]; exact meet_le_right h.tree r _ _
  have h3 : L (i + 1) ≠ b := fun hEq =>
    isLeaf_not_isBranchpoint h (hEq ▸ isLeaf_positive_label h ha i) hb
  have h4 : L (j + 1) ≠ b := fun hEq =>
    isLeaf_not_isBranchpoint h (hEq ▸ isLeaf_positive_label h ha j) hb
  exact ⟨⟨h1, h3.symm⟩, ⟨h2, h4.symm⟩⟩

/-- A side above a branchpoint at a strict descendant is a genuine side. -/
private theorem genuineSide_side (_h : BridgeData f u p) {b y : Y}
    (hb : IsBranchpoint b) (hy : IsStrictAncestor r b y) :
    GenuineSide f u p b (side b y) :=
  ⟨hb, y, hy, Or.inl rfl⟩

/-- The side of a crossing pair meeting at a branchpoint is genuine and crossed by the pair. -/
private theorem genuineSide_and_crosses_of_meet_branchpoint (h : BridgeData f u p)
    (ha : ArcGood f u p) {b : Y} (hb : IsBranchpoint b) {i j : ℕ}
    (hm : meet r (L (i + 1)) (L (j + 1)) = b) :
    GenuineSide f u p b (side b (L (i + 1))) ∧
      Crosses f u p b (side b (L (i + 1))) i j := by
  obtain ⟨hxi, hxj⟩ := strict_of_meet_branchpoint h ha hb hm
  have hne_i : L (i + 1) ≠ b := hxi.2.symm
  have hnot : L (j + 1) ∉ side b (L (i + 1)) :=
    not_mem_side_of_meet_branchpoint h hxi hxj hm
  exact ⟨genuineSide_side h hb hxi,
    ⟨⟨mem_side_self hne_i, hne_i⟩, ⟨hxj.1, hnot⟩⟩⟩

/-! ## The branchpoint cut location -/

/-- The cut location on the cut-tree associated with a branchpoint: a common first-cut location
for all positive-label pairs meeting there, with fallback `U 0` where the choice is unavailable. -/
noncomputable def branchCut (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (b : CutTreeCarrier f u p) : CRT f := by
  classical
  exact if h : ∃ z : ℕ × ℕ × CRT f,
      IsBranchpoint b ∧
      cutLabel f u p (z.1 + 1) ≠ cutLabel f u p (z.2.1 + 1) ∧
      meet (cutTreeRoot f u p) (cutLabel f u p (z.1 + 1))
        (cutLabel f u p (z.2.1 + 1)) = b ∧
      IsFirstCut f u p (crtMark f u (z.1 + 1)) (crtMark f u (z.2.1 + 1)) z.2.2
    then h.choose.2.2
    else crtMark f u 0

/-- At a branchpoint, `branchCut` is the first cut location of every positive-label pair meeting
there. -/
theorem branchCut_spec (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} (hb : IsBranchpoint b)
    {i j : ℕ} (hne : L (i + 1) ≠ L (j + 1))
    (hm : meet r (L (i + 1)) (L (j + 1)) = b) :
    IsFirstCut f u p (U (i + 1)) (U (j + 1)) (branchCut f u p b) := by
  classical
  obtain ⟨i0, j0, hij0, hm0⟩ :=
    CutTreeGeometry.exists_meet_eq_of_isBranchpoint h.tree r h.dense hb
  have hne0 : L (i0 + 1) ≠ L (j0 + 1) := by
    intro hEq
    have hleaf : RealTree.IsLeaf (meet r (L (i0 + 1)) (L (j0 + 1))) := by
      rw [hEq, meet_self h.tree]
      exact isLeaf_positive_label h ha j0
    rw [hm0] at hleaf
    exact isLeaf_not_isBranchpoint h hleaf hb
  have hUne0 := u_ne_of_meet_branchpoint h hb hne0 hm0
  obtain ⟨c0, hc0, -⟩ := existsUnique_isFirstCut h ha hUne0
  have hEx : ∃ z : ℕ × ℕ × CRT f,
      IsBranchpoint b ∧
      L (z.1 + 1) ≠ L (z.2.1 + 1) ∧
      meet r (L (z.1 + 1)) (L (z.2.1 + 1)) = b ∧
      IsFirstCut f u p (U (z.1 + 1)) (U (z.2.1 + 1)) z.2.2 :=
    ⟨(i0, j0, c0), hb, hne0, hm0, hc0⟩
  have hbc_eq : branchCut f u p b = hEx.choose.2.2 := by
    unfold branchCut
    exact dite_eq_left hEx
  rcases hEx.choose_spec with ⟨-, hnez, hmz, hcz⟩
  have hUne := u_ne_of_meet_branchpoint h hb hne hm
  obtain ⟨c, hc, -⟩ := existsUnique_isFirstCut h ha hUne
  have hz_c0 : hEx.choose.2.2 = c0 :=
    isFirstCut_eq_of_meet_branchpoint h ha hb hnez hmz hcz hne0 hm0 hc0
  have hc0_c : c0 = c :=
    isFirstCut_eq_of_meet_branchpoint h ha hb hne0 hm0 hc0 hne hm hc
  have hbc_eq_c : branchCut f u p b = c := by
    rw [hbc_eq, hz_c0, hc0_c]
  rw [hbc_eq_c]
  exact hc

/-- At a branchpoint, `branchCut` is cut at the branchpoint clock. -/
theorem branchCut_mem_cutSet (h : BridgeData f u p) (ha : ArcGood f u p)
    {b : Y} (hb : IsBranchpoint b) :
    branchCut f u p b ∈ K ((T).τ b).toReal := by
  obtain ⟨i0, j0, -, hm0⟩ :=
    CutTreeGeometry.exists_meet_eq_of_isBranchpoint h.tree r h.dense hb
  obtain ⟨hA, hij⟩ := genuineSide_and_crosses_of_meet_branchpoint h ha hb hm0
  have hne0 : L (i0 + 1) ≠ L (j0 + 1) := by
    intro hEq
    have hx := hij.1.1
    have hnot := hij.2.2
    exact hnot (hEq ▸ hx)
  have hc := branchCut_spec h ha hb hne0 hm0
  have hfirst := (crossing_firstHit h ha hA hij hc).1
  exact hc.2 _ ((hfirst.2 _).mpr le_rfl)


/-! ## R1: record geometry before termination -/

private theorem recordState_stopped_false_of_succ (x : Y) {n : ℕ}
    (hn : ((T).recordState x (n + 1)).stopped = false) :
    ((T).recordState x n).stopped = false := by
  cases h : ((T).recordState x n).stopped with
  | false => rfl
  | true =>
      exfalso
      have htrue := PacManRecord.recordState_succ_stopped_of_stopped T x h
      rw [hn] at htrue
      exact Bool.noConfusion htrue

/-- R1: geometry of an active record state before termination. -/
theorem record_invariant (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {n : ℕ}
    (hn : ((T).recordState x n).stopped = false) :
    IsAncestor r ((T).recordState x n).B x ∧
      RealTree.IsLeaf ((T).recordState x n).L ∧
      IsStrictAncestor r ((T).recordState x n).B ((T).recordState x n).L ∧
      (n = 0 ∨
        (IsBranchpoint ((T).recordState x n).B ∧
          IsStrictAncestor r ((T).recordState x n).B x ∧
          x ∈ side ((T).recordState x n).B ((T).recordState x n).L)) := by
  have _ := hx
  revert hn
  induction n with
  | zero =>
      intro _
      exact ⟨RealTree.left_mem_segment r x, h.root_label.1,
        ⟨RealTree.left_mem_segment r (L 0), h.root_label.2.symm⟩, Or.inl rfl⟩
  | succ n ih =>
      intro hn
      have hprev : ((T).recordState x n).stopped = false :=
        recordState_stopped_false_of_succ x hn
      rcases ih hprev with ⟨hBx, hQleaf, hBQ, hrest⟩
      set B := ((T).recordState x n).B
      set Q := ((T).recordState x n).L
      set B' := meet B x Q
      have hB'eq : ((T).recordState x (n + 1)).B = B' :=
        PacManRecord.recordState_succ_B_of_not_stopped T x hprev
      have hB'ne_x : B' ≠ x := by
        intro hEq
        have htrue : ((T).recordState x (n + 1)).stopped = true :=
          (PacManRecord.recordState_succ_stopped_iff T x hprev).mpr hEq
        rw [hn] at htrue
        exact Bool.noConfusion htrue
      have hB'x_seg : B' ∈ RealTree.segment B x := meet_mem_left h.tree B x Q
      have hB'Q_seg : B' ∈ RealTree.segment B Q := meet_mem_right h.tree B x Q
      have hB'xQ_seg : B' ∈ RealTree.segment x Q := meet_mem_segment_xy h.tree B x Q
      have hB'_anc_x : IsAncestor r B' x :=
        PacManCrossing.mem_segment_of_mem_segment_right hBx hB'x_seg
      have hB'_anc_Q : IsAncestor r B' Q :=
        PacManCrossing.mem_segment_of_mem_segment_right hBQ.1 hB'Q_seg
      have hB_anc_B' : IsAncestor r B B' :=
        PacManCrossing.mem_segment_of_mem_segment_left_of_mid hBx hB'x_seg
      have hQ_ne_root : Q ≠ r := by
        by_cases hn0 : n = 0
        · subst hn0
          exact h.root_label.2
        · intro hQr
          have hBbranch : IsBranchpoint B := by
            rcases hrest with h0 | ⟨hb, -, -⟩
            · exact (hn0 h0).elim
            · exact hb
          have hBanc : IsAncestor r B r := hQr ▸ hBQ.1
          have hBeq : B = r :=
            isAncestor_antisymm h.tree hBanc (RealTree.left_mem_segment r B)
          exact root_not_isBranchpoint h (hBeq ▸ hBbranch)
      have hB'ne_B : B' ≠ B := by
        by_cases hn0 : n = 0
        · subst hn0
          have hBroot : B = r := rfl
          have hxroot : x ≠ r := by
            intro hxroot
            apply hB'ne_x
            show meet B x Q = x
            rw [hBroot, hxroot]
            exact (meet_eq_left_iff h.tree r r Q).mpr (RealTree.left_mem_segment r Q)
          show meet B x Q ≠ B
          rw [hBroot]
          exact meet_ne_root_of_degree_one h hxroot hQ_ne_root
        · intro hEq
          have hBmem : B ∈ RealTree.segment x Q := hEq ▸ hB'xQ_seg
          have hxside : x ∈ side B Q := by
            rcases hrest with h0 | ⟨-, -, hxs⟩
            · exact (hn0 h0).elim
            · exact hxs
          rw [mem_side_iff h.tree B Q x] at hxside
          rcases hxside with hxB | hnot
          · have hBne_x : B ≠ x := by
              intro hBxeq
              rcases hrest with h0 | ⟨-, hbs, -⟩
              · exact (hn0 h0).elim
              · exact hbs.2 hBxeq
            exact hBne_x hxB.symm
          · exact hnot hBmem
      have hB'ne_Q : B' ≠ Q := by
        intro hEq
        have hQanc : IsAncestor r Q x := hEq ▸ hB'_anc_x
        have hxQ : x = Q :=
          PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hQleaf hQ_ne_root hQanc
        exact hB'ne_x (hEq.trans hxQ.symm)
      have hB'_branch : IsBranchpoint B' := by
        have hmb : IsBranchpoint (meet B x Q) :=
          meet_branch h.tree (x := x) (y := Q)
            ⟨hB'x_seg, hB'ne_x⟩ ⟨hB'Q_seg, hB'ne_Q⟩ hB'ne_B
        simpa [B'] using hmb
      have hB'ne_root : B' ≠ r := branchpoint_ne_root h hB'_branch
      have hQ_strict : IsStrictAncestor r B' Q := ⟨hB'_anc_Q, hB'ne_Q⟩
      have hL_succ : ((T).recordState x (n + 1)).L =
          cutSideImage f u p (oppSide r B' Q) := by
        have hb' : IsBranchpoint (meet ((T).recordState x n).B x ((T).recordState x n).L) := by
          simpa [B, Q, B'] using hB'_branch
        exact PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hprev hb'
      have hL_opp := sideImage_leaf_mem h ha hB'_branch hQ_strict
        (oppSide r B' Q) (Or.inr rfl)
      have hL_leaf : RealTree.IsLeaf ((T).recordState x (n + 1)).L := by
        rw [hL_succ]
        exact hL_opp.1
      have hL_anc : IsAncestor r B' ((T).recordState x (n + 1)).L := by
        rw [hL_succ]
        exact oppSide_subset_descendants r B' Q hL_opp.2.1
      have hL_ne_B' : ((T).recordState x (n + 1)).L ≠ B' := by
        rw [hL_succ]
        intro hEq
        exact hL_opp.2.2 hEq
      have hL_not_side : ((T).recordState x (n + 1)).L ∉ side B' Q := by
        rw [hL_succ]
        have hmem := hL_opp.2.1
        rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
        rcases hmem with hEq | ⟨-, hnot⟩
        · exact (hL_opp.2.2 hEq).elim
        · exact hnot
      have hL_succ_strict : IsStrictAncestor r B' ((T).recordState x (n + 1)).L :=
        ⟨hL_anc, fun hEq => hL_ne_B' hEq.symm⟩
      have hside_eq : oppSide r B' Q = side B' ((T).recordState x (n + 1)).L :=
        oppSide_eq_side h.tree h.binary hB'ne_root hB'_branch hQ_strict hL_succ_strict
          hL_not_side
      have hx_opp : x ∈ oppSide r B' Q := by
        rw [oppSide, mem_insert_iff, Set.mem_sdiff]
        right
        refine ⟨hB'_anc_x, ?_⟩
        intro hmem
        rcases (mem_side_iff h.tree B' Q x).mp hmem with hxB' | hnot
        · exact hB'ne_x hxB'.symm
        · exact hnot hB'xQ_seg
      have hxside_succ : x ∈ side ((T).recordState x (n + 1)).B
          ((T).recordState x (n + 1)).L := by
        rw [hB'eq, ← hside_eq]
        exact hx_opp
      refine ⟨?_, ?_, ?_, Or.inr ⟨?_, ?_, hxside_succ⟩⟩
      · rw [hB'eq]
        exact hB'_anc_x
      · exact hL_leaf
      · rw [hB'eq]
        exact hL_succ_strict
      · rw [hB'eq]
        exact hB'_branch
      · rw [hB'eq]
        exact ⟨hB'_anc_x, hB'ne_x⟩


/-! ## R2: comparison with a fixed descendant label -/

/-- R2: a nonterminal record step equals the meet of the current target with any fixed strict
descendant label of `x`. -/
theorem record_next_eq_label_meet (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {i n : ℕ}
    (hi : IsStrictAncestor r x (L (i + 1)))
    (hn : ((T).recordState x (n + 1)).stopped = false) :
    ((T).recordState x (n + 1)).B = meet r (L (i + 1)) ((T).recordState x n).L := by
  have hprev : ((T).recordState x n).stopped = false :=
    recordState_stopped_false_of_succ x hn
  have hR1 := record_invariant h ha hx hprev
  have hBx : IsAncestor r ((T).recordState x n).B x := hR1.1
  have hBQ : IsAncestor r ((T).recordState x n).B ((T).recordState x n).L := hR1.2.2.1.1
  have hstep : ((T).recordState x (n + 1)).B =
      meet ((T).recordState x n).B x ((T).recordState x n).L :=
    PacManRecord.recordState_succ_B_of_not_stopped T x hprev
  have hne_x : meet ((T).recordState x n).B x ((T).recordState x n).L ≠ x := by
    intro hEq
    have htrue := (PacManRecord.recordState_succ_stopped_iff T x hprev).mpr hEq
    rw [hn] at htrue
    exact Bool.noConfusion htrue
  have hrebase : meet ((T).recordState x n).B x ((T).recordState x n).L =
      meet r x ((T).recordState x n).L :=
    meet_rebase h.tree (x := x) (y := ((T).recordState x n).L) hBx hBQ
  have hne_global : meet r x ((T).recordState x n).L ≠ x := by
    rw [← hrebase]
    exact hne_x
  rw [hstep, hrebase]
  exact (meet_eq_meet_of_ancestor_of_meet_ne h hi.1 hne_global).symm


/-! ## R3: the first record corresponds to the first cut on the root-to-label arc -/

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

/-- A clean shared-endpoint proxy transfers the first-hit time to the positive-positive arc. -/
private theorem firstHit_of_disjoint_shared_endpoint {a b w : X} {t : ℝ} {N : ℕ}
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
    have hx_union : x ∈ S w a ∪ S a b := segment_subset_union htX w b a hxS
    rw [RealTree.segment_comm w a] at hx_union
    rcases hx_union with hx1 | hx2
    · have hsN : s < (N : ℝ) := lt_trans hst htN
      have hxKN : x ∈ K N := cutSet_mono f u p (le_of_lt hsN) hxK
      exact Set.disjoint_left.mp hclean hx1 hxKN
    · exact hnot ((hfirst.2 s).mp ⟨x, hx2, hxK⟩)
  · intro hts
    obtain ⟨x, hxS, hxK⟩ := hcut
    exact ⟨x, hxS, cutSet_mono f u p hts hxK⟩

/-- R3: the first record position is a branchpoint whose cut location is the first cut on the
root-to-label arc, at the branchpoint clock. -/
theorem record_first_cut (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {i : ℕ}
    (hi : IsStrictAncestor r x (L (i + 1)))
    (hn : ((T).recordState x 1).stopped = false) :
    IsFirstCut f u p (U 0) (U (i + 1)) (branchCut f u p ((T).recordState x 1).B) ∧
      FirstHit f u p (S (U 0) (U (i + 1)))
        ((T).τ ((T).recordState x 1).B).toReal := by
  have hR1 := record_invariant h ha hx hn
  have hmeet : ((T).recordState x 1).B = meet r (L (i + 1)) (L 0) := by
    have h := record_next_eq_label_meet h ha hx hi (n := 0) hn
    simpa using h
  have h0ne : L 0 ≠ L (i + 1) := by
    intro hEq
    have hB1 : ((T).recordState x 1).B = L 0 := by
      rw [hmeet, ← hEq, meet_self h.tree]
    have hanc1 : IsAncestor r (L 0) x := hB1 ▸ hR1.1
    have hanc2 : IsAncestor r x (L 0) := by
      rw [hEq]
      exact hi.1
    have hxeq : x = L 0 := (isAncestor_antisymm h.tree hanc1 hanc2).symm
    have hxleaf : RealTree.IsLeaf x := by
      rw [hxeq]
      exact h.root_label.1
    exact hx hxleaf
  have hb : IsBranchpoint ((T).recordState x 1).B := by
    rcases hR1.2.2.2 with h0 | hD
    · omega
    · exact hD.1
  have hU : U 0 ≠ U (i + 1) := by
    intro hUeq
    apply h0ne
    have hdist0 : dist (L 0) (L (i + 1)) = 0 := by
      rw [dist_cutLabel_eq_integral h 0 (i + 1)]
      have hsep : separation f u p 0 (i + 1) = ⊤ := by
        show firstSeparation (cutSet f u p) (U 0) (U (i + 1)) = ⊤
        rw [hUeq]
        simp [firstSeparation, separationTimes]
      have hempty : {s : ℝ | 0 ≤ s ∧ separation f u p 0 (i + 1) ≤ ENNReal.ofReal s} = ∅ := by
        ext s
        simp [hsep]
      rw [hempty]
      simp
    exact dist_eq_zero.mp hdist0
  have hhit : ∃ s : ℝ, (S (U 0) (U (i + 1)) ∩ K s).Nonempty := by
    obtain ⟨n, y, hyopen, hyK⟩ :=
      ha.hit 0 (i + 1) (U 0) (U (i + 1))
        (RealTree.left_mem_segment _ _) (RealTree.right_mem_segment _ _) hU
    exact ⟨n, y, (RealTree.mem_openSegment_iff.mp hyopen).1, hyK⟩
  obtain ⟨a, hfirstPQ, c0, hc0S, hc0K⟩ :=
    exists_firstHit_of_subset f u p 0 (i + 1) (ha.finite 0 (i + 1)) (subset_refl _) hhit
  have hc0_first : IsFirstCut f u p (U 0) (U (i + 1)) c0 :=
    ⟨hc0S, fun s hs => cutSet_mono f u p ((hfirstPQ.2 s).mp hs) hc0K⟩
  have hbL0 : IsStrictAncestor r ((T).recordState x 1).B (L 0) := by
    refine ⟨?_, ?_⟩
    · rw [hmeet]
      exact meet_le_right h.tree r (L (i + 1)) (L 0)
    · intro hEq
      exact isLeaf_not_isBranchpoint h (hEq ▸ h.root_label.1) hb
  have hbLi : IsStrictAncestor r ((T).recordState x 1).B (L (i + 1)) := by
    refine ⟨?_, ?_⟩
    · rw [hmeet]
      exact meet_le_left h.tree r (L (i + 1)) (L 0)
    · intro hEq
      exact isLeaf_not_isBranchpoint h (hEq ▸ isLeaf_positive_label h ha i) hb
  have hLi_not_side : L (i + 1) ∉ side ((T).recordState x 1).B (L 0) := by
    have hmeet' : meet r (L 0) (L (i + 1)) = ((T).recordState x 1).B := by
      rw [meet_comm h.tree]
      exact hmeet.symm
    exact not_mem_side_of_meet_branchpoint h hbL0 hbLi hmeet'
  have hopen : IsOpen (side ((T).recordState x 1).B (L 0) \ {((T).recordState x 1).B}) :=
    strict_side_open h.tree hbL0
  have hL0_mem : L 0 ∈ side ((T).recordState x 1).B (L 0) \ {((T).recordState x 1).B} :=
    ⟨mem_side_self hbL0.2.symm, hbL0.2.symm⟩
  obtain ⟨ε0, hε0pos, hball⟩ := Metric.isOpen_iff.mp hopen (L 0) hL0_mem
  obtain ⟨N, hNa⟩ := exists_nat_gt a
  obtain ⟨k, hkdisj, hkdist⟩ := exists_positive_proxy h ha 0 N hε0pos
  have hLk_ball : L (k + 1) ∈ Metric.ball (L 0) ε0 := by
    simpa [Metric.mem_ball, dist_comm] using hkdist
  have hLk_side : L (k + 1) ∈
      side ((T).recordState x 1).B (L 0) \ {((T).recordState x 1).B} :=
    hball hLk_ball
  have hA : GenuineSide f u p ((T).recordState x 1).B
      (side ((T).recordState x 1).B (L 0)) :=
    genuineSide_side h hb hbL0
  have hcross : Crosses f u p ((T).recordState x 1).B
      (side ((T).recordState x 1).B (L 0)) k i :=
    ⟨hLk_side, ⟨hbLi.1, hLi_not_side⟩⟩
  have hmeet_ki : meet r (L (k + 1)) (L (i + 1)) = ((T).recordState x 1).B :=
    (crosses_meet h hA hcross).1
  have hk_i_ne : L (k + 1) ≠ L (i + 1) := by
    intro hEq
    exact hLi_not_side (hEq ▸ hLk_side.1)
  have hc_branch : IsFirstCut f u p (U (k + 1)) (U (i + 1))
      (branchCut f u p ((T).recordState x 1).B) :=
    branchCut_spec h ha hb hk_i_ne hmeet_ki
  have hmem_WQ : ∀ z ∈ S (U 0) (U (i + 1)) ∩ K a, z ∈ S (U (k + 1)) (U (i + 1)) := by
    intro z ⟨hzS, hzKa⟩
    have hzKN : z ∈ K (N : ℝ) := cutSet_mono f u p (le_of_lt hNa) hzKa
    rcases segment_subset_union (Coding.isRealTree (codedExcursion f))
      (U 0) (U (i + 1)) (U (k + 1)) hzS with h | h
    · exact (Set.disjoint_left.mp hkdisj h hzKN).elim
    · exact h
  have hc0_WQ : c0 ∈ S (U (k + 1)) (U (i + 1)) :=
    hmem_WQ c0 ⟨hc0S, hc0K⟩
  have hfirstWQ : FirstHit f u p (S (U (k + 1)) (U (i + 1))) a :=
    firstHit_of_disjoint_shared_endpoint (a := U 0) (b := U (i + 1)) (w := U (k + 1))
      (t := a) (N := N) hfirstPQ hNa hkdisj ⟨c0, hc0_WQ, hc0K⟩
  have hc_WQ : branchCut f u p ((T).recordState x 1).B ∈
      S (U (k + 1)) (U (i + 1)) := hc_branch.1
  have hc_Ka : branchCut f u p ((T).recordState x 1).B ∈ K a :=
    hc_branch.2 a ((hfirstWQ.2 a).mpr le_rfl)
  have hsubWQ := first_locations_subsingleton h ha (i := k) (j := i) hfirstWQ
  have hc_eq_c0 : branchCut f u p ((T).recordState x 1).B = c0 :=
    hsubWQ ⟨hc_WQ, hc_Ka⟩ ⟨hc0_WQ, hc0K⟩
  have hfirst_cut : IsFirstCut f u p (U 0) (U (i + 1))
      (branchCut f u p ((T).recordState x 1).B) := by
    rw [hc_eq_c0]
    exact hc0_first
  have hsep := separation_eq_ofReal_of_firstHit h hfirstWQ
  have hk_ne_i : k ≠ i := by
    intro hEq
    exact hk_i_ne (by simp [hEq])
  have hτb : (T).τ ((T).recordState x 1).B = ENNReal.ofReal a := by
    rw [← hmeet_ki, h.pair_clock k i hk_ne_i, hsep]
  have hb_not_top : (T).τ ((T).recordState x 1).B ≠ ⊤ :=
    h.finite_clock _ (branchpoint_not_isLeaf h hb)
  have htoReal : ((T).τ ((T).recordState x 1).B).toReal = a := by
    rw [hτb, ENNReal.toReal_ofReal hfirstPQ.1]
  refine ⟨hfirst_cut, ?_⟩
  rw [htoReal]
  exact hfirstPQ


/-! ## R4: successive records move along the remaining original segment -/

/-- A side above a strict ancestor is closed under taking descendants. -/
private theorem mem_side_of_isStrictAncestor (h : BridgeData f u p) {b x Q l : Y}
    (hbx : IsStrictAncestor r b x) (hxQ : x ∈ side b Q) (hxL : IsStrictAncestor r x l) :
    l ∈ side b Q := by
  have hx_ne_b : x ≠ b := hbx.2.symm
  have hb_not_seg : b ∉ RealTree.segment x Q := by
    rw [mem_side_iff h.tree b Q x] at hxQ
    rcases hxQ with hEq | hnot
    · exact (hx_ne_b hEq).elim
    · exact hnot
  by_contra hLnot
  rw [mem_side_iff h.tree b Q l] at hLnot
  have hl_ne_b : l ≠ b := fun hEq => hLnot (Or.inl hEq)
  have hb_seg_lQ : b ∈ RealTree.segment l Q := by
    by_contra hnot
    exact hLnot (Or.inr hnot)
  have hx_seg_bl : x ∈ RealTree.segment b l :=
    PacManCrossing.mem_segment_of_isAncestor_trans hbx.1 hxL.1
  have hx_seg_lQ : x ∈ RealTree.segment l Q := by
    have h1 : x ∈ RealTree.segment l b := by rwa [RealTree.segment_comm] at hx_seg_bl
    exact segment_prefix h.tree hb_seg_lQ h1
  have hb_mem_union : b ∈ RealTree.segment l x ∪ RealTree.segment x Q := by
    rw [← segment_split h.tree hx_seg_lQ]
    exact hb_seg_lQ
  rcases hb_mem_union with hblx | hbxQ
  · have hblx' : b ∈ RealTree.segment x l := by rwa [RealTree.segment_comm] at hblx
    exact hx_ne_b (PacManCrossing.eq_of_mem_segment_swap hx_seg_bl hblx')
  · exact hb_not_seg hbxQ

/-- Two ancestors of the same positive label with the same finite clock coincide. -/
private theorem eq_of_clock_eq_of_ancestor (h : BridgeData f u p) (ha : ArcGood f u p)
    {x y : Y} {k : ℕ}
    (hx : IsAncestor r x (L (k + 1))) (hy : IsAncestor r y (L (k + 1)))
    (hτ : (T).τ x = (T).τ y) (hfin : (T).τ x ≠ ⊤) : x = y := by
  have mem_self : ∀ {q z : Y}, z ∈ RealTree.segment q q → z = q := by
    intro q z hz
    rw [RealTree.mem_segment_iff] at hz
    rw [dist_self] at hz
    have h1 : dist q z = 0 := by
      have h2 : dist q z = dist z q := dist_comm q z
      have h3 : 0 ≤ dist q z := dist_nonneg
      linarith
    exact (dist_eq_zero.mp h1).symm
  by_contra hne
  rcases isAncestor_total_of_ancestor h.tree hx hy with hxy | hyx
  · have hnotleaf : ¬ RealTree.IsLeaf y := by
      intro hleaf
      rcases hleaf r (L (k + 1)) hy with hry | hL
      · subst y
        have hxr : x = r := mem_self hxy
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
        have hyr : y = r := mem_self hyx
        exact hne hyr.symm
      · subst x
        have htop : (T).τ (L (k + 1)) = ⊤ := clock_positive_label_eq_top h ha k
        exact hfin htop
    have hlt : (T).τ y < (T).τ x := h.clock_strict y x ⟨hyx, Ne.symm hne⟩ hnotleaf
    rw [hτ] at hlt
    exact (lt_irrefl _ hlt).elim

/-- Positive samples of a crossing pair are distinct. -/
private theorem u_ne_of_crossing (h : BridgeData f u p)
    {b : Y} {A : Set Y} {i j : ℕ} (hA : GenuineSide f u p b A)
    (hij : Crosses f u p b A i j) : U (i + 1) ≠ U (j + 1) := by
  have hcm := crosses_meet h hA hij
  have hne : L (i + 1) ≠ L (j + 1) := by
    intro hEq
    exact hij.2.2 (hEq ▸ hij.1.1)
  exact u_ne_of_meet_branchpoint h hA.1 hne hcm.1

/-- R4: successive record positions and cut locations move strictly along the remaining original
segment. -/
theorem record_successive_cut (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {i n : ℕ}
    (hi : IsStrictAncestor r x (L (i + 1)))
    (hn : ((T).recordState x (n + 2)).stopped = false) :
    branchCut f u p ((T).recordState x (n + 2)).B ∈
        S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
          {branchCut f u p ((T).recordState x (n + 1)).B} ∧
      FirstHit f u p
        (S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
          {branchCut f u p ((T).recordState x (n + 1)).B})
        ((T).τ ((T).recordState x (n + 2)).B).toReal ∧
      (T).τ ((T).recordState x (n + 1)).B < (T).τ ((T).recordState x (n + 2)).B := by
  have hn1 : ((T).recordState x (n + 1)).stopped = false :=
    recordState_stopped_false_of_succ x hn
  have hn0 : ((T).recordState x n).stopped = false :=
    recordState_stopped_false_of_succ x hn1
  rcases record_invariant h ha hx hn1 with ⟨hbx, -, -, hrest⟩
  have hb_branch : IsBranchpoint ((T).recordState x (n + 1)).B := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.1
  have hbx_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B x := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.2.1
  have hx_side_n1 : x ∈ side ((T).recordState x (n + 1)).B
      ((T).recordState x (n + 1)).L := by
    rcases hrest with h0 | hD
    · omega
    · exact hD.2.2
  have hstep_n : ((T).recordState x (n + 1)).B =
      meet ((T).recordState x n).B x ((T).recordState x n).L :=
    PacManRecord.recordState_succ_B_of_not_stopped T x hn0
  have hR1n := record_invariant h ha hx hn0
  have hne_x : ((T).recordState x (n + 1)).B ≠ x := by
    intro hEq
    have hEq' : meet ((T).recordState x n).B x ((T).recordState x n).L = x := by
      rw [← hstep_n]
      exact hEq
    have htrue := (PacManRecord.recordState_succ_stopped_iff T x hn0).mpr hEq'
    rw [hn1] at htrue
    exact Bool.noConfusion htrue
  have hQ_ne_root : ((T).recordState x n).L ≠ r := by
    by_cases hn0' : n = 0
    · subst hn0'
      exact h.root_label.2
    · intro hQr
      have hBbranch : IsBranchpoint ((T).recordState x n).B := by
        rcases hR1n.2.2.2 with h0 | hD
        · exact (hn0' h0).elim
        · exact hD.1
      have hBanc : IsAncestor r ((T).recordState x n).B r := hQr ▸ hR1n.2.2.1.1
      have hBeq : ((T).recordState x n).B = r :=
        isAncestor_antisymm h.tree hBanc (RealTree.left_mem_segment r _)
      exact root_not_isBranchpoint h (hBeq ▸ hBbranch)
  have hbQn_anc : IsAncestor r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    rw [hstep_n]
    exact PacManCrossing.mem_segment_of_mem_segment_right hR1n.2.2.1.1
      (meet_mem_right h.tree _ _ _)
  have hbQn_ne : ((T).recordState x (n + 1)).B ≠ ((T).recordState x n).L := by
    intro hEq
    have hQanc : IsAncestor r ((T).recordState x n).L x := by
      rw [← hEq]
      exact hbx
    have hxQ : x = ((T).recordState x n).L :=
      PacManRecord.eq_of_isLeaf_of_isAncestor_of_ne_root hR1n.2.1 hQ_ne_root hQanc
    exact hne_x (hEq.trans hxQ.symm)
  have hbQn_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B
      ((T).recordState x n).L := ⟨hbQn_anc, hbQn_ne⟩
  have hb_ne_root : ((T).recordState x (n + 1)).B ≠ r := branchpoint_ne_root h hb_branch
  have hx_opp : x ∈ oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    rw [oppSide, mem_insert_iff, Set.mem_sdiff]
    right
    refine ⟨hbx, ?_⟩
    intro hmem
    rcases (mem_side_iff h.tree ((T).recordState x (n + 1)).B ((T).recordState x n).L x).mp
      hmem with hxb' | hnot
    · exact hne_x hxb'.symm
    · exact hnot (by
        rw [hstep_n]
        exact meet_mem_segment_xy h.tree _ _ _)
  have hQn1_eq : ((T).recordState x (n + 1)).L =
      cutSideImage f u p
        (oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L) := by
    have hb' : IsBranchpoint
        (meet ((T).recordState x n).B x ((T).recordState x n).L) :=
      hstep_n ▸ hb_branch
    have hL := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hn0 hb'
    rw [← hstep_n] at hL
    simpa [routedCutTree] using hL
  let A : Set Y := oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L
  have hA : GenuineSide f u p ((T).recordState x (n + 1)).B A :=
    ⟨hb_branch, ((T).recordState x n).L, hbQn_strict, Or.inr rfl⟩
  have hQn1_mem : ((T).recordState x (n + 1)).L ∈ A \
      {((T).recordState x (n + 1)).B} := by
    rw [hQn1_eq]
    exact (sideImage_leaf_mem h ha hb_branch hbQn_strict A (Or.inr rfl)).2
  have hQn1_strict : IsStrictAncestor r ((T).recordState x (n + 1)).B
      ((T).recordState x (n + 1)).L := by
    refine ⟨?_, ?_⟩
    · exact oppSide_subset_descendants r _ _ hQn1_mem.1
    · intro hEq
      exact hQn1_mem.2 (by rw [Set.mem_singleton_iff]; exact hEq.symm)
  have hQn1_not_side : ((T).recordState x (n + 1)).L ∉
      side ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
    have hmem : ((T).recordState x (n + 1)).L ∈
        oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L := by
      simpa [A] using hQn1_mem.1
    rw [oppSide, mem_insert_iff, Set.mem_sdiff] at hmem
    rcases hmem with hEq | ⟨-, hnot⟩
    · exfalso
      exact hQn1_mem.2 (by rw [Set.mem_singleton_iff]; exact hEq)
    · exact hnot
  have hAeq : A = side ((T).recordState x (n + 1)).B ((T).recordState x (n + 1)).L :=
    oppSide_eq_side h.tree h.binary hb_ne_root hb_branch hbQn_strict hQn1_strict
      hQn1_not_side
  have hLi_side : L (i + 1) ∈ side ((T).recordState x (n + 1)).B
      ((T).recordState x (n + 1)).L :=
    mem_side_of_isStrictAncestor h hbx_strict hx_side_n1 hi
  have hLi_A : L (i + 1) ∈ A \ {((T).recordState x (n + 1)).B} := by
    refine ⟨?_, ?_⟩
    · rw [hAeq]; exact hLi_side
    · intro hEq
      exact isLeaf_not_isBranchpoint h (hEq ▸ isLeaf_positive_label h ha i) hb_branch
  have hR2 := record_next_eq_label_meet h ha hx hi (n := n + 1) hn
  have hmeet_b' : meet r (L (i + 1)) (cutSideImage f u p A) =
      ((T).recordState x (n + 2)).B := by
    rw [← hQn1_eq]
    exact hR2.symm
  have hb'_branch : IsBranchpoint ((T).recordState x (n + 2)).B := by
    rcases record_invariant h ha hx hn with ⟨-, -, -, hrest'⟩
    rcases hrest' with h0 | hD
    · omega
    · exact hD.1
  obtain ⟨i0, j0, hij0⟩ := exists_crosses h ha hA
  have hUne0 := u_ne_of_crossing h hA hij0
  obtain ⟨c0, hc0, -⟩ := existsUnique_isFirstCut h ha hUne0
  have hImg : IsSideImage f u p A (cutSideImage f u p A) := by
    obtain ⟨z, hzImg, hzuniq⟩ := existsUnique_isSideImage h ha hA
    have hcut : cutSideImage f u p A = z := cutSideImage_eq_of_unique' hzImg hzuniq
    rw [hcut]
    exact hzImg
  have hSL : SurvivorLimit f u p ((T).recordState x (n + 1)).B A c0
      (cutSideImage f u p A) :=
    (isSideImage_iff_survivorLimit h ha hA hij0 hc0 (cutSideImage f u p A)).mp hImg
  obtain ⟨t, hb_lt_t, hτmeet, hfirst_half0⟩ :=
    survivorLimit_meet h ha hA hij0 hc0 hSL hLi_A
  have hcross_i : Crosses f u p ((T).recordState x (n + 1)).B A i j0 :=
    ⟨hLi_A, hij0.2⟩
  have hmeet_ij0 : meet r (L (i + 1)) (L (j0 + 1)) =
      ((T).recordState x (n + 1)).B := (crosses_meet h hA hcross_i).1
  have hne_ij0 : L (i + 1) ≠ L (j0 + 1) := by
    intro hEq
    exact hij0.2.2 (hEq ▸ hLi_A.1)
  have hc_i : IsFirstCut f u p (U (i + 1)) (U (j0 + 1))
      (branchCut f u p ((T).recordState x (n + 1)).B) :=
    branchCut_spec h ha hb_branch hne_ij0 hmeet_ij0
  have hc0_eq_c : c0 = branchCut f u p ((T).recordState x (n + 1)).B :=
    firstCut_independent h ha hA hij0 hc0 hcross_i hc_i
  have hfirst_half : FirstHit f u p
      (S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
        {branchCut f u p ((T).recordState x (n + 1)).B}) t := by
    rw [← hc0_eq_c]
    exact hfirst_half0
  have hτb' : (T).τ ((T).recordState x (n + 2)).B = ENNReal.ofReal t := by
    rw [← hmeet_b']
    exact hτmeet
  obtain ⟨N, hNt⟩ := exists_nat_gt t
  obtain ⟨k, hkSurv⟩ := exists_survivor h ha hA hij0 hc0 N
  have hkSurv_c : Survivor f u p ((T).recordState x (n + 1)).B A
      (branchCut f u p ((T).recordState x (n + 1)).B) N k := by
    rw [← hc0_eq_c]
    exact hkSurv
  have hMSC := meet_survivor_clock h ha hA hij0 hc0 (k := i) hLi_A (t := t) hfirst_half0
    (n := N) (l := k) (le_of_lt hNt) hkSurv
  have hfirst_pair : FirstHit f u p (S (U (i + 1)) (U (k + 1))) t := hMSC.1
  have hclock_pair : (T).τ (meet r (L (i + 1)) (L (k + 1))) = ENNReal.ofReal t := hMSC.2
  have hmeet_pair_b' : meet r (L (i + 1)) (L (k + 1)) = ((T).recordState x (n + 2)).B := by
    apply eq_of_clock_eq_of_ancestor h ha (k := i)
    · exact meet_le_left h.tree r _ _
    · rw [← hmeet_b']
      exact meet_le_left h.tree r _ _
    · rw [hclock_pair, hτb']
    · rw [hclock_pair]
      exact ENNReal.ofReal_ne_top
  have hb'_not_top : (T).τ ((T).recordState x (n + 2)).B ≠ ⊤ :=
    h.finite_clock _ (branchpoint_not_isLeaf h hb'_branch)
  have hne_ik : L (i + 1) ≠ L (k + 1) := by
    intro hEq
    have hb'_leaf : RealTree.IsLeaf ((T).recordState x (n + 2)).B := by
      rw [← hmeet_pair_b', hEq, meet_self h.tree]
      exact isLeaf_positive_label h ha k
    exact isLeaf_not_isBranchpoint h hb'_leaf hb'_branch
  have hc'_first : IsFirstCut f u p (U (i + 1)) (U (k + 1))
      (branchCut f u p ((T).recordState x (n + 2)).B) :=
    branchCut_spec h ha hb'_branch hne_ik hmeet_pair_b'
  have htoReal' : ((T).τ ((T).recordState x (n + 2)).B).toReal = t := by
    rw [hτb', ENNReal.toReal_ofReal hfirst_half.1]
  obtain ⟨z, hzE, hzKt⟩ := (hfirst_half.2 t).mpr le_rfl
  have hzS : z ∈ S (U (i + 1)) (U (k + 1)) := by
    rcases segment_subset_union (Coding.isRealTree (codedExcursion f))
      (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) (U (k + 1)) hzE.1 with h1 | h2
    · exact h1
    · exfalso
      have h2' : z ∈ S (U (k + 1))
          (branchCut f u p ((T).recordState x (n + 1)).B) \ 
            {branchCut f u p ((T).recordState x (n + 1)).B} :=
        ⟨h2, hzE.2⟩
      have hzKN : z ∈ K (N : ℝ) := cutSet_mono f u p (le_of_lt hNt) hzKt
      exact Set.disjoint_left.mp hkSurv_c.2 h2' hzKN
  have hc'_Kt : branchCut f u p ((T).recordState x (n + 2)).B ∈ K t :=
    hc'_first.2 t ((hfirst_pair.2 t).mpr le_rfl)
  have hsub_pair := first_locations_subsingleton h ha (i := i) (j := k) hfirst_pair
  have hc'_eq_z : branchCut f u p ((T).recordState x (n + 2)).B = z :=
    hsub_pair ⟨hc'_first.1, hc'_Kt⟩ ⟨hzS, hzKt⟩
  have hc'_E : branchCut f u p ((T).recordState x (n + 2)).B ∈
      S (U (i + 1)) (branchCut f u p ((T).recordState x (n + 1)).B) \
        {branchCut f u p ((T).recordState x (n + 1)).B} := by
    rw [hc'_eq_z]
    exact hzE
  refine ⟨hc'_E, ?_, ?_⟩
  · rw [htoReal']
    exact hfirst_half
  · rw [hτb']
    exact hb_lt_t


/-! ## R5: finite records at every non-leaf -/

/-- Every non-leaf point has a strict descendant positive label. -/
theorem exists_strict_descendant_label (h : BridgeData f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) :
    ∃ i : ℕ, IsStrictAncestor r x (L (i + 1)) := by
  have hx' : ∃ a b : Y, x ∈ RealTree.segment a b ∧ x ≠ a ∧ x ≠ b := by
    by_contra hno
    apply hx
    intro a b hab
    by_cases ha : x = a
    · exact Or.inl ha
    · right
      by_contra hb
      exact hno ⟨a, b, hab, ha, hb⟩
  obtain ⟨a, b, hxab, hxa, hxb⟩ := hx'
  have hm_ab : meet r a b ∈ RealTree.segment a b := meet_mem_segment_xy h.tree r a b
  have hcases : x ∈ RealTree.segment r a ∨ x ∈ RealTree.segment r b := by
    rw [segment_split h.tree hm_ab] at hxab
    rcases hxab with hseg | hseg
    · left
      have h' : x ∈ RealTree.segment (meet r a b) a := by
        rwa [RealTree.segment_comm] at hseg
      exact segment_suffix h.tree (meet_mem_left h.tree r a b) h'
    · right
      exact segment_suffix h.tree (meet_mem_right h.tree r a b) hseg
  have hystrict : ∃ y : Y, IsStrictAncestor r x y := by
    rcases hcases with hseg | hseg
    · exact ⟨a, hseg, hxa⟩
    · exact ⟨b, hseg, hxb⟩
  obtain ⟨y, hyx⟩ := hystrict
  have hopen : IsOpen (side x y \ {x}) := strict_side_open h.tree hyx
  have hy_mem : y ∈ side x y \ {x} := ⟨mem_side_self hyx.2.symm, hyx.2.symm⟩
  obtain ⟨i, hi⟩ := h.dense.exists_mem_open hopen ⟨y, hy_mem⟩
  have hdesc : L (i + 1) ∈ descendants r x :=
    side_subset_descendants h.tree hyx.1 hi.1
  exact ⟨i, ⟨hdesc, fun hEq => hi.2 (by rw [Set.mem_singleton_iff]; exact hEq.symm)⟩⟩

/-- R5: the cut location of the `(n+1)`-st record position lies on the fixed root-to-label arc
and is cut by the clock of `x`. -/
theorem record_cut_in_fixed_arc (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {i n : ℕ}
    (hi : IsStrictAncestor r x (L (i + 1)))
    (hn : ((T).recordState x (n + 1)).stopped = false) :
    branchCut f u p ((T).recordState x (n + 1)).B ∈
      S (U 0) (U (i + 1)) ∩ K ((T).τ x).toReal := by
  revert hn
  induction n with
  | zero =>
      intro hn
      have hfirst := record_first_cut h ha hx hi hn
      have hR1 := record_invariant h ha hx hn
      refine ⟨hfirst.1.1, ?_⟩
      have hmemK : branchCut f u p ((T).recordState x 1).B ∈
          K ((T).τ ((T).recordState x 1).B).toReal :=
        hfirst.1.2 _ ((hfirst.2.2 _).mpr le_rfl)
      have hle : (T).τ ((T).recordState x 1).B ≤ (T).τ x :=
        h.clock_mono _ _ hR1.1
      have hle' : ((T).τ ((T).recordState x 1).B).toReal ≤ ((T).τ x).toReal :=
        ENNReal.toReal_mono (h.finite_clock x hx) hle
      exact cutSet_mono f u p hle' hmemK
  | succ n ih =>
      intro hn
      have hn1 : ((T).recordState x (n + 1)).stopped = false :=
        recordState_stopped_false_of_succ x hn
      have hih := ih hn1
      have hR4 := record_successive_cut h ha hx hi hn
      refine ⟨?_, ?_⟩
      · have h' : branchCut f u p ((T).recordState x (n + 2)).B ∈
            S (branchCut f u p ((T).recordState x (n + 1)).B) (U (i + 1)) := by
          rw [RealTree.segment_comm]
          exact hR4.1.1
        exact segment_suffix (Coding.isRealTree (codedExcursion f))
          (x := U 0) (y := U (i + 1))
          (z := branchCut f u p ((T).recordState x (n + 1)).B) hih.1 h'
      · have hb : IsBranchpoint ((T).recordState x (n + 2)).B := by
          rcases record_invariant h ha hx hn with ⟨-, -, -, hrest⟩
          rcases hrest with h0 | hD
          · omega
          · exact hD.1
        have hmemK := branchCut_mem_cutSet h ha hb
        have hanc : IsAncestor r ((T).recordState x (n + 2)).B x :=
          (record_invariant h ha hx hn).1
        have hle : (T).τ ((T).recordState x (n + 2)).B ≤ (T).τ x :=
          h.clock_mono _ _ hanc
        have hle' : ((T).τ ((T).recordState x (n + 2)).B).toReal ≤ ((T).τ x).toReal :=
          ENNReal.toReal_mono (h.finite_clock x hx) hle
        exact cutSet_mono f u p hle' hmemK

/-- R5: every non-leaf point has finite record length. -/
theorem recordLength_lt_top_of_not_isLeaf (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) :
    (T).recordLength x < ⊤ := by
  obtain ⟨i, hi⟩ := exists_strict_descendant_label h hx
  have hstopped : ∃ N : ℕ, ((T).recordState x N).stopped = true := by
    by_contra hno
    have hfalse : ∀ n : ℕ, ((T).recordState x n).stopped = false := by
      intro n
      cases h' : ((T).recordState x n).stopped
      · rfl
      · exfalso
        exact hno ⟨n, h'⟩
    let c : ℕ → X := fun n => branchCut f u p ((T).recordState x (n + 1)).B
    have hc_mem : ∀ n : ℕ, c n ∈ S (U 0) (U (i + 1)) ∩ K ((T).τ x).toReal := by
      intro n
      exact record_cut_in_fixed_arc h ha hx hi (hfalse (n + 1))
    have hdist_lt : ∀ n : ℕ,
        dist (U (i + 1)) (c (n + 1)) < dist (U (i + 1)) (c n) := by
      intro n
      have hR4 := record_successive_cut h ha hx hi (hfalse (n + 2))
      have hmem : c (n + 1) ∈ RealTree.segment (U (i + 1)) (c n) := hR4.1.1
      have hne : c (n + 1) ≠ c n := hR4.1.2
      rw [RealTree.mem_segment_iff] at hmem
      have hpos : 0 < dist (c (n + 1)) (c n) := dist_pos.mpr hne
      have hcomm : dist (c (n + 1)) (c n) = dist (c n) (c (n + 1)) := dist_comm _ _
      linarith
    have hanti : StrictAnti (fun n => dist (U (i + 1)) (c n)) :=
      strictAnti_nat_of_succ_lt hdist_lt
    have hinj : Function.Injective c := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := hanti hlt
        simp only at h
        rw [← hab] at h
        exact (lt_irrefl _ h).elim
      · have h := hanti hgt
        simp only at h
        rw [hab] at h
        exact (lt_irrefl _ h).elim
    have hfin_clock : (T).τ x ≠ ⊤ := h.finite_clock x hx
    have hτeq : (T).τ x = ENNReal.ofReal ((T).τ x).toReal :=
      (ENNReal.ofReal_toReal hfin_clock).symm
    obtain ⟨N, hNa⟩ := exists_nat_gt ((T).τ x).toReal
    have hleN : (T).τ x ≤ ENNReal.ofReal (N : ℝ) := by
      rw [hτeq]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hNa)
    have hKsub : K ((T).τ x).toReal ⊆ K (N : ℝ) :=
      cutSet_mono f u p (le_of_lt hNa)
    have hfin_arc : (S (U 0) (U (i + 1)) ∩ K (N : ℝ)).Finite := by
      have hsub : S (U 0) (U (i + 1)) ∩ K (N : ℝ) ⊆
          Prod.snd '' (ArcAtoms f u p 0 (i + 1) N) := by
        rintro z ⟨hzS, hzK⟩
        obtain ⟨t, ht, hatom⟩ := (mem_cutSet_iff_atom f u p (N : ℝ) z).mp hzK
        refine ⟨(t, z), ?_, rfl⟩
        exact ⟨⟨by simpa using ht, hzS⟩, hatom⟩
      exact ((ha.finite 0 (i + 1) N).image Prod.snd).subset hsub
    have hfin_range : (Set.range c).Finite := by
      refine hfin_arc.subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨(hc_mem n).1, hKsub (hc_mem n).2⟩
    exact hfin_range.not_infinite (Set.infinite_range_of_injective hinj)
  unfold RoutedTree.recordLength
  rw [dite_eq_left hstopped]
  exact ENat.natCast_lt_top (Nat.find hstopped)


/-! ## Almost-sure finite record length at non-leaves -/

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Almost surely, every non-leaf of the routed cut-tree has finite record length. -/
theorem ae_recordLength_lt_top_of_not_isLeaf
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let Tω := routedCutTree (e ω) (v ω) (points ω)
      ∀ x, ¬ RealTree.IsLeaf x → Tω.recordLength x < ⊤ := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP] with ω hω ha
  dsimp only
  intro x hx
  exact recordLength_lt_top_of_not_isLeaf (f := e ω) (u := v ω) (p := points ω) hω ha hx

end AlmostSurely


/-! ## Record progression and cut-list correspondence -/

/-- The next record position is the global meet of `x` with the current target. -/
theorem record_next_meet (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {n : ℕ}
    (hn : ((T).recordState x n).stopped = false) :
    ((T).recordState x (n + 1)).B = meet r x ((T).recordState x n).L := by
  have hstep : ((T).recordState x (n + 1)).B =
      meet ((T).recordState x n).B x ((T).recordState x n).L :=
    PacManRecord.recordState_succ_B_of_not_stopped T x hn
  have hR1 := record_invariant h ha hx hn
  have hrebase : meet ((T).recordState x n).B x ((T).recordState x n).L =
      meet r x ((T).recordState x n).L :=
    meet_rebase h.tree (x := x) (y := ((T).recordState x n).L) hR1.1 hR1.2.2.1.1
  rw [hstep, hrebase]

/-- Strict progress of a nonterminal record step, with the updated target formula. -/
theorem record_progress (h : BridgeData f u p) (ha : ArcGood f u p)
    {x : Y} (hx : ¬ RealTree.IsLeaf x) {n : ℕ}
    (hn : ((T).recordState x (n + 1)).stopped = false) :
    IsStrictAncestor r ((T).recordState x n).B ((T).recordState x (n + 1)).B ∧
      IsStrictAncestor r ((T).recordState x (n + 1)).B x ∧
      IsBranchpoint ((T).recordState x (n + 1)).B ∧
      ((T).recordState x (n + 1)).L =
        cutSideImage f u p
          (oppSide r ((T).recordState x (n + 1)).B ((T).recordState x n).L) := by
  have hn0 : ((T).recordState x n).stopped = false :=
    recordState_stopped_false_of_succ x hn
  have hR1prev := record_invariant h ha hx hn0
  have hR1next := record_invariant h ha hx hn
  have hstep : ((T).recordState x (n + 1)).B =
      meet ((T).recordState x n).B x ((T).recordState x n).L :=
    PacManRecord.recordState_succ_B_of_not_stopped T x hn0
  have hB_anc_B' : IsAncestor r ((T).recordState x n).B ((T).recordState x (n + 1)).B := by
    rw [hstep]
    exact PacManCrossing.mem_segment_of_mem_segment_left_of_mid hR1prev.1
      (meet_mem_left h.tree _ _ _)
  have hB'ne_B : ((T).recordState x (n + 1)).B ≠ ((T).recordState x n).B := by
    intro hEq
    by_cases hn0' : n = 0
    · subst hn0'
      have hB0 : ((T).recordState x 0).B = r := rfl
      have hxr : x ≠ r := by
        intro hxr
        exact hx (hxr ▸ isLeaf_root h)
      have hmeet : meet r x (L 0) = r := by
        change ((T).recordState x (0 + 1)).B = r
        rw [hEq, hB0]
      exact meet_ne_root_of_degree_one h hxr h.root_label.2 hmeet
    · have hxside : x ∈ side ((T).recordState x n).B ((T).recordState x n).L := by
        rcases hR1prev.2.2.2 with h0 | hD
        · exact (hn0' h0).elim
        · exact hD.2.2
      have hbne : ((T).recordState x n).B ≠ x := by
        rcases hR1prev.2.2.2 with h0 | hD
        · exact (hn0' h0).elim
        · exact hD.2.1.2
      have hBmem : ((T).recordState x n).B ∈
          RealTree.segment x ((T).recordState x n).L := by
        rw [← hEq, hstep]
        exact meet_mem_segment_xy h.tree _ _ _
      rw [mem_side_iff h.tree] at hxside
      rcases hxside with hBx | hnot
      · exact hbne hBx.symm
      · exact hnot hBmem
  have hB'ne_x : ((T).recordState x (n + 1)).B ≠ x := by
    intro hEq
    have hEq' : meet ((T).recordState x n).B x ((T).recordState x n).L = x := by
      rw [← hstep]
      exact hEq
    have htrue := (PacManRecord.recordState_succ_stopped_iff T x hn0).mpr hEq'
    rw [hn] at htrue
    exact Bool.noConfusion htrue
  have hbranch : IsBranchpoint ((T).recordState x (n + 1)).B := by
    rcases hR1next.2.2.2 with h0 | hD
    · omega
    · exact hD.1
  have hL := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hn0 (hstep ▸ hbranch)
  refine ⟨⟨hB_anc_B', hB'ne_B.symm⟩, ⟨hR1next.1, hB'ne_x⟩, hbranch, ?_⟩
  rw [← hstep] at hL
  simpa [routedCutTree] using hL

/-- For a branchpoint given as the meet of two positive labels, every record cut location lies
on the union of the two root-to-label sample arcs and is cut by the clock of the branchpoint. -/
theorem record_cuts_of_pair (h : BridgeData f u p) (ha : ArcGood f u p)
    {i j : ℕ} (hne : L (i + 1) ≠ L (j + 1))
    {x : Y} (hx : x = meet r (L (i + 1)) (L (j + 1)))
    (hb : IsBranchpoint x) {n : ℕ}
    (hn : ((T).recordState x n).stopped = false) :
    IsBranchpoint ((T).recordState x (n + 1)).B ∧
      branchCut f u p ((T).recordState x (n + 1)).B ∈
        (S (U 0) (U (i + 1)) ∪ S (U 0) (U (j + 1))) ∩
          K ((T).τ x).toReal := by
  by_cases hstop : ((T).recordState x (n + 1)).stopped = true
  · have hB_eq_x : ((T).recordState x (n + 1)).B = x := by
      have hmeet := (PacManRecord.recordState_succ_stopped_iff T x hn).mp hstop
      rw [PacManRecord.recordState_succ_B_of_not_stopped T x hn, hmeet]
    have hb' : IsBranchpoint ((T).recordState x (n + 1)).B := hB_eq_x.symm ▸ hb
    refine ⟨hb', ?_⟩
    have hfirst := branchCut_spec h ha hb hne hx.symm
    have hmemS : branchCut f u p x ∈ S (U (i + 1)) (U (j + 1)) := hfirst.1
    have hmemK : branchCut f u p x ∈ K ((T).τ x).toReal :=
      branchCut_mem_cutSet h ha hb
    have hunion : branchCut f u p x ∈
        S (U (i + 1)) (U 0) ∪ S (U 0) (U (j + 1)) :=
      segment_subset_union (Coding.isRealTree (codedExcursion f))
        (U (i + 1)) (U (j + 1)) (U 0) hmemS
    have hunion' : branchCut f u p x ∈
        S (U 0) (U (i + 1)) ∪ S (U 0) (U (j + 1)) := by
      rcases hunion with h1 | h2
      · exact Or.inl (by rwa [RealTree.segment_comm] at h1)
      · exact Or.inr h2
    rw [hB_eq_x]
    exact ⟨hunion', hmemK⟩
  · have hn' : ((T).recordState x (n + 1)).stopped = false :=
      Bool.eq_false_of_not_eq_true hstop
    have hb' : IsBranchpoint ((T).recordState x (n + 1)).B := by
      rcases record_invariant h ha (branchpoint_not_isLeaf h hb) hn' with ⟨-, -, -, hrest⟩
      rcases hrest with h0 | hD
      · omega
      · exact hD.1
    refine ⟨hb', ?_⟩
    have hx_nonleaf : ¬ RealTree.IsLeaf x := branchpoint_not_isLeaf h hb
    obtain ⟨hi_i, hi_j⟩ := strict_of_meet_branchpoint h ha hb hx.symm
    have hmem_i := record_cut_in_fixed_arc h ha hx_nonleaf hi_i hn'
    have hmem_j := record_cut_in_fixed_arc h ha hx_nonleaf hi_j hn'
    have hmemS : branchCut f u p ((T).recordState x (n + 1)).B ∈
        S (U 0) (U (i + 1)) ∪ S (U 0) (U (j + 1)) :=
      Or.inl hmem_i.1
    exact ⟨hmemS, hmem_i.2⟩

end CutRecords
