module

public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Nodes.XiChoice
public import AdditiveCoalescentCoupling.Proofs.Proposition_3_18

/-!
# Helper module for Proposition 4.3

The statements file imports this module; `Proofs.proposition_4_3_aux` fills the frozen hole by
feeding Proposition 3.18 (`Proofs.proposition_3_18_aux`) to the conditional assembly
`proposition_4_3_of_3_18` of `Nodes.XiChoice`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

/-- Proposition 4.3 (`prop:recovering`): a choice `Ξ` of half-routed tree from
its Pac-Man path, inverting `pacPath` almost surely on both sides. -/
theorem Proofs.proposition_4_3_aux :
    ∃ Ξ : C(I, ℝ) → HalfRoutedSpace,
      (∀ f, (Ξ f).tree.IsHalfRoutedTree) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        ∀ᵐ ω ∂(P : Measure Ω),
          (cutHalfRoutedTree (e ω) (v ω) (points ω)).IsHalfRoutedTree ∧
          (Ξ (cutHalfRoutedTree (e ω) (v ω) (points ω)).pacPath).tree.IsIsomorphic
            (cutHalfRoutedTree (e ω) (v ω) (points ω))) ∧
      ∀ᵐ f ∂(excursionLaw : Measure C(I, ℝ)), (Ξ f).tree.pacPath = f :=
  XiChoice.proposition_4_3_of_3_18
    (fun _ _ _ _ _ hP => Proofs.proposition_3_18_aux hP)

end AdditiveCoalescentCoupling
