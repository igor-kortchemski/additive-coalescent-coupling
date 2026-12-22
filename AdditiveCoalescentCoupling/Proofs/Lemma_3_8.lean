module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.MassClockProduct

/-!
# Helper module for Lemma 3.8

The statements file imports this module; `Proofs.lemma_3_8_aux` fills the frozen hole. The
almost-sure statement follows from the deterministic statement on good routed trees
(`RoutedTree.IsGood.tendsto_mass_mul_clock`) and `CutTreeGood.ae_routedCutTree_isGood` (the routed cut-tree is good a.s.).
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

/-- Lemma 3.8, almost surely, from its deterministic form on good routed trees. -/
theorem Proofs.lemma_3_8_aux (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ ℓ, RealTree.IsLeaf ℓ →
        Tendsto (fun x => (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
          (descendants T.root x) * T.τ x) (𝓝 ℓ) (𝓝 0) := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  exact fun ℓ hℓ => hω.tendsto_mass_mul_clock hℓ

end AdditiveCoalescentCoupling
