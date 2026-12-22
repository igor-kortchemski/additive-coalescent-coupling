module

public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.CutRecords
public import AdditiveCoalescentCoupling.Nodes.CutTreeMass
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness

/-!
# The routed cut-tree is good almost surely (Node B8)

Assembly of `RoutedTree.IsGood` for the routed cut-tree of a Brownian cut-rain source from the
bridge data (Section 2.2), the simultaneous arc event (Section 4.1), atomlessness and full
support of the cut-tree measure (Section 2.2), the side-image specification (Section 2.2 and
Section 4.1), and finiteness of records at non-leaves (Section 3.2 and Section 4.1).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CutTreeGood

section Deterministic

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p

/-- A branchpoint of a nontrivial real tree is not a leaf. -/
private theorem branchpoint_not_isLeaf {X : Type*} [MetricSpace X] [Nontrivial X]
    (ht : RealTree.IsRealTree X) {b : X} (hb : IsBranchpoint b) :
    ¬ RealTree.IsLeaf b := by
  intro hleaf
  have hdeg : RealTree.degree b = 1 := (isLeaf_iff_degree_eq_one ht b).mp hleaf
  have h3 : (3 : ℕ∞) ≤ RealTree.degree b := hb
  rw [hdeg] at h3
  norm_num at h3

/-- Under the bridge data, the arc event, atomlessness and full support, the routed cut-tree is
good. -/
theorem isGood_of_bridgeData_arcGood
    (h : BridgeData f u p) (ha : ArcGood f u p)
    (hno : ∀ x : Y, ((T).ν : Measure Y) {x} = 0)
    (hfull : ∀ U : Set Y, IsOpen U → U.Nonempty → 0 < ((T).ν : Measure Y) U) :
    (T).IsGood := by
  have : Nontrivial Y := ⟨⟨cutLabel f u p 0, cutTreeRoot f u p, h.root_label.2⟩⟩
  refine
    { tree := h.tree
      compact := h.compact
      binary := h.binary
      root_degree := h.root_degree
      initialTarget_leaf := h.root_label
      leaf_mass := h.leaf_mass
      finite_clock := h.finite_clock
      clock_mono := h.clock_mono
      clock_strict := h.clock_strict
      side_image := ?_
      record_finite := ?_
      full_support := hfull
      no_atoms := hno }
  · intro b y hb hy
    obtain ⟨hleaf1, hmem1⟩ :=
      CutRecords.sideImage_leaf_mem (f := f) (u := u) (p := p) h ha hb hy (side b y)
        (Or.inl rfl)
    obtain ⟨hleaf2, hmem2⟩ :=
      CutRecords.sideImage_leaf_mem (f := f) (u := u) (p := p) h ha hb hy
        (oppSide (T).root b y) (Or.inr rfl)
    exact ⟨hmem1, hleaf1, hmem2, hleaf2⟩
  · intro b hb
    exact ne_of_lt (CutRecords.recordLength_lt_top_of_not_isLeaf
      (f := f) (u := u) (p := p) h ha (branchpoint_not_isLeaf h.tree hb))

end Deterministic

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Almost surely, the routed cut-tree of a Brownian cut-rain source is good. -/
theorem ae_routedCutTree_isGood (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), (routedCutTree (e ω) (v ω) (points ω)).IsGood := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP,
    ae_cutTree_noAtoms hP, ae_cutTree_fullSupport hP] with ω hb ha hno hfull
  exact isGood_of_bridgeData_arcGood hb ha hno hfull

end AlmostSurely

end CutTreeGood

end AdditiveCoalescentCoupling
