module

public import AdditiveCoalescentCoupling.Nodes.HalfAgreement
public import AdditiveCoalescentCoupling.Nodes.PacContinuity
public import AdditiveCoalescentCoupling.Nodes.PacDriftStrict
public import AdditiveCoalescentCoupling.Nodes.PacPushforward

/-!
# Good routed trees with the deterministic recovery data

This module packages the properties of a good routed tree needed by the recovery argument.  For
Brownian cut-trees, all the properties, the half-routed membership, and the agreement of the two
Pac-Man paths hold on one almost-sure event.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

open RoutedTree

/-- A good routed tree equipped with the deterministic facts used to recover its routing. -/
structure RoutedTree.RecoveryGood {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (T : RoutedTree X) : Prop where
  isGood : T.IsGood
  pacValue_finite : ∀ h, T.pacValueENN h ≠ ⊤
  pacValue_continuous : Continuous T.pacValue
  drift_strict : ∀ x y, IsStrictAncestor T.root x y → ∀ h h' : I,
    T.pacPoint h = x → T.pacPoint h' = y → 0 < (h' : ℝ) →
      T.driftedPacValue (T.τ x).toReal h < T.driftedPacValue (T.τ x).toReal h'
  aemeasurable_pacPoint : AEMeasurable T.pacPoint (volume : Measure I)
  map_pacPoint : (volume : Measure I).map T.pacPoint = (T.ν : Measure X)

/-- Every good routed tree has the deterministic recovery data, by Proposition 3.4 and
Lemmas 3.12 and 3.13. -/
theorem RoutedTree.IsGood.recoveryGood {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : RoutedTree X} (hT : T.IsGood) : T.RecoveryGood := by
  obtain ⟨hfinite, hcontinuous⟩ := hT.pacValue_continuous
  obtain ⟨hmeasurable, hmap⟩ := hT.map_pacPoint_eq
  exact
    { isGood := hT
      pacValue_finite := hfinite
      pacValue_continuous := hcontinuous
      drift_strict := hT.driftedPacValue_lt
      aemeasurable_pacPoint := hmeasurable
      map_pacPoint := hmap }

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
  {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
  {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Almost surely, a Brownian routed cut-tree has the recovery data, its half-routed version is
half-routed, and both versions have the same Pac-Man path. -/
theorem ae_routedCutTree_recoveryGood (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (routedCutTree (e ω) (v ω) (points ω)).RecoveryGood ∧
        (cutHalfRoutedTree (e ω) (v ω) (points ω)).IsHalfRoutedTree ∧
        (cutHalfRoutedTree (e ω) (v ω) (points ω)).pacPath =
          (routedCutTree (e ω) (v ω) (points ω)).pacPath := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  refine ⟨hω.recoveryGood, ?_, ?_⟩
  · rw [HalfAgreement.cutHalfRoutedTree_eq_half]
    exact HalfAgreement.half_isHalfRoutedTree hω
  · rw [HalfAgreement.cutHalfRoutedTree_eq_half]
    exact HalfAgreement.half_pacPath_eq hω

end AdditiveCoalescentCoupling
