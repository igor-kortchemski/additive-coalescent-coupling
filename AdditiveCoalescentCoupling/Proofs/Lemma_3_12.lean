module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.PacDriftStrict

/-!
# Helper module for Lemma 3.12

The statements file imports this module; `Proofs.lemma_3_12_aux` fills the frozen hole. The
almost-sure statement follows from the deterministic statement on good routed trees
(`RoutedTree.IsGood.driftedPacValue_lt`) and `CutTreeGood.ae_routedCutTree_isGood` (the routed cut-tree is good a.s.).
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

/-- Lemma 3.12, almost surely, from its deterministic form on good routed trees. -/
theorem Proofs.lemma_3_12_aux (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x y, IsStrictAncestor T.root x y → ∀ h h' : I, T.pacPoint h = x → T.pacPoint h' = y →
        0 < (h' : ℝ) →
          T.driftedPacValue (T.τ x).toReal h < T.driftedPacValue (T.τ x).toReal h' := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  exact hω.driftedPacValue_lt

end AdditiveCoalescentCoupling
