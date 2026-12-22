module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.RecordConvergence

/-!
# Helper module for Lemma 3.5

The statements file imports this module; `Proofs.lemma_3_5_aux` fills the frozen hole. The
almost-sure statement follows from the deterministic statement on good routed trees
(`RoutedTree.IsGood.isLeaf_and_tendsto_of_recordLength_eq_top`) and `CutTreeGood.ae_routedCutTree_isGood` (the routed cut-tree is good a.s.).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

open RoutedTree

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
  {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
  {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Lemma 3.5, almost surely, from its deterministic form on good routed trees. -/
theorem Proofs.lemma_3_5_aux (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x, T.recordLength x = ⊤ →
        RealTree.IsLeaf x ∧ Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 x) := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  exact hω.isLeaf_and_tendsto_of_recordLength_eq_top

end AdditiveCoalescentCoupling
