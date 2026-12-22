module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.PacTarget

/-!
# Helper module for Lemma 3.7

The statements file imports this module; `Proofs.lemma_3_7_aux` fills the frozen hole. The
almost-sure statement follows from the deterministic statement on good routed trees
(`RoutedTree.IsGood.pacPoint_target`) and `CutTreeGood.ae_routedCutTree_isGood` (the routed cut-tree is good a.s.).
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

/-- Lemma 3.7, almost surely, from its deterministic form on good routed trees. -/
theorem Proofs.lemma_3_7_aux (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x, (x ∈ paperSkeleton _ →
          (∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) → T.pacPoint h ∈ descendants T.root x) ∧
          ∀ y ∈ descendants T.root x \ T.targetLeaves,
            ∃ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) ∧ T.pacPoint h = y) ∧
        (IsBranchpoint x →
          (∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) →
            T.pacPoint h ∈ side x (T.incomingTarget x)) ∧
          (∀ h : I, (h : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x) →
            T.pacPoint h ∈ side x (T.outgoingTarget x)) ∧
          (∀ y ∈ side x (T.incomingTarget x) \ T.targetLeaves,
            ∃ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) ∧ T.pacPoint h = y) ∧
          ∀ y ∈ side x (T.outgoingTarget x) \ T.targetLeaves,
            ∃ h : I, (h : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x) ∧ T.pacPoint h = y) := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP] with ω hω
  exact hω.pacPoint_target

end AdditiveCoalescentCoupling
