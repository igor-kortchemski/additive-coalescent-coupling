module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.PacPushforward

/-!
# Helper module for Lemma 3.13

The statements file imports this module; `Proofs.lemma_3_13_aux` fills the frozen hole. The
almost-sure statement follows from the deterministic statement on good routed trees
(`RoutedTree.IsGood.map_pacPoint_eq`) and `CutTreeGood.ae_routedCutTree_isGood` (the routed cut-tree is good a.s.).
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

/-- Lemma 3.13, almost surely, from its deterministic form on good routed trees. -/
theorem Proofs.lemma_3_13_aux (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      AEMeasurable T.pacPoint (volume : Measure I) ∧
        (volume : Measure I).map T.pacPoint =
          (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))) := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  exact hω.map_pacPoint_eq

end AdditiveCoalescentCoupling
