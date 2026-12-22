module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.PacPathLaw

/-!
# Helper module for Proposition 3.18

The statements file imports this module; `Proofs.proposition_3_18_aux` fills the frozen hole
through the measurable decoder of the sampled Pac-Man graph.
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

/-- Proposition 3.18 (`prop:loie`): the Pac-Man path of the cut-tree has the law of the standard
Brownian excursion. -/
theorem Proofs.proposition_3_18_aux (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath)
      (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) :=
  PacPathLaw.proposition_3_18_hasLaw hP

end AdditiveCoalescentCoupling
