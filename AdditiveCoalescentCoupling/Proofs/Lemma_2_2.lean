module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.CutComponents

/-!
# Helper module for Lemma 2.2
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

/-- Lemma 2.2, specialized to a fixed horizon from the simultaneous correspondence. -/
theorem Proofs.lemma_2_2_aux (hP : IsBrownianCutRainSource P e v points ξ) (t : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∃ Φ : {C : Set (CRT (e ω)) //
          C ∈ componentsOf (cutSet (e ω) (v ω) (points ω) t)ᶜ ∧ 0 < crtMass (e ω) C} ≃
        {S : Set (CutTreeCarrier (e ω) (v ω) (points ω)) //
          ∃ x y, T.τ x = ENNReal.ofReal t ∧ IsStrictAncestor T.root x y ∧ S = side x y},
        ∀ C, (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))) (Φ C : Set _) =
          crtMass (e ω) (C : Set (CRT (e ω))) := by
  exact CutComponents.ae_lemma_2_2_body hP t ht

end AdditiveCoalescentCoupling
