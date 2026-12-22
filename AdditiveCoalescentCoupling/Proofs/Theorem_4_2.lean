module

public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Nodes.CountRecovery

/-!
# Helper module for Theorem 4.2

The explicit measurable decoder `CountRecovery.recoverTriple` recovers the source triple code from the
routed cut code almost surely, on every Brownian cut-rain source.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

/-- Theorem 4.2 (reading R7), with the decoder `CountRecovery.recoverTriple`. -/
theorem Proofs.theorem_4_2_aux :
    ∃ Φ : (RoutedCutIndex → RoutedCutIndex → ℝ) → Observation, Measurable Φ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        ∀ᵐ ω ∂(P : Measure Ω),
          Φ (routedCutCode (e ω) (v ω) (points ω)) = sourceTripleCode (e ω) (v ω) (points ω) :=
  ⟨CountRecovery.recoverTriple, CountRecovery.measurable_recoverTriple,
    fun _ _ _ _ _ hP => CountRecovery.ae_recoverTriple_eq hP⟩

end AdditiveCoalescentCoupling
