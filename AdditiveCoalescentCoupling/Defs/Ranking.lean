module

public import BGW.Probability.MassPartition
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Ranked masses of components and ranked excursion lengths

The two sides of the coupling compare *nonincreasing rearrangements*: of the masses of the
connected components of a cut tree (Aldous–Pitman), and of the lengths of the excursions of a
drifted path above its running infimum (Bertoin). Both are ranked by
`BGW.Probability.rankedMasses`, which is defined for any family of masses; families with zero
entries and families indexed by uncountable types are allowed (zeros do not affect the
positive ranks).
-/

@[expose] public section

open MeasureTheory Set unitInterval
open scoped NNReal

namespace AdditiveCoalescentCoupling

/-- The connected components of a set `S`, as a set of subsets. -/
def componentsOf {X : Type*} [TopologicalSpace X] (S : Set X) : Set (Set X) :=
  {C | ∃ x ∈ S, C = connectedComponentIn S x}

/-- The nonincreasing rearrangement (zero-based) of the `μ`-masses of the connected components
of `S`. -/
noncomputable def rankedComponentMassesOf {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (S : Set X) : ℕ → ℝ≥0 :=
  BGW.Probability.rankedMasses (fun C : componentsOf S => (μ C).toNNReal)

/-- The drifted path `s ↦ f s - t s` on `[0,1]`. -/
def drift (f : C(I, ℝ)) (t : ℝ) : I → ℝ := fun s => f s - t * (s : ℝ)

/-- The running infimum `inf_{r ≤ s} g r` on `[0,1]`. -/
noncomputable def runningInf (g : I → ℝ) (s : I) : ℝ := ⨅ r : Iic s, g r

/-- The times at which `g` is strictly above its running infimum: the union of the excursion
intervals of `g` above its running infimum. -/
def aboveRunningInf (g : I → ℝ) : Set I := {s | runningInf g s < g s}

/-- The nonincreasing rearrangement (zero-based) of the lengths of the excursions of
`s ↦ f s - t s` above its running infimum. -/
noncomputable def excursionLengths (f : C(I, ℝ)) (t : ℝ) : ℕ → ℝ≥0 :=
  rankedComponentMassesOf (volume : Measure I) (aboveRunningInf (drift f t))

/-- The nonincreasing rearrangement (zero-based) of the `μ`-masses of the connected components
of `X \ cuts`. -/
noncomputable def componentMasses {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (cuts : Set X) : ℕ → ℝ≥0 :=
  rankedComponentMassesOf μ cutsᶜ

end AdditiveCoalescentCoupling
