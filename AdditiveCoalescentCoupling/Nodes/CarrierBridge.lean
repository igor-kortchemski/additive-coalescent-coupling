module

public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# The concrete routed cut-tree as a representative of the library cut-tree

The library `brownianCutTree` is a rooted measured Gromov--Hausdorff class, whereas
`routedCutTree` uses the concrete completed-arc carrier.  On the reconstruction-good event,
the latter, lifted by `ULift`, is an explicit representative of the former.  The root and the
sample labels remain available on this concrete representative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

section CarrierBridge

variable (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)

namespace CarrierBridge

theorem compactSpaceOfEq {A B : RootedFourPointArray} (hAB : A = B)
    (hB : CompactSpace (RootedArcCompletion B)) : CompactSpace (RootedArcCompletion A) := by
  cases hAB
  exact hB

private theorem exists_empiricalLimit_of_eq {A B : RootedFourPointArray} (hAB : A = B)
    (hB : ∃ ν : ProbabilityMeasure (RootedArcCompletion B),
      Tendsto (rootedEmpiricalPrefix B) atTop (𝓝 ν)) :
    ∃ ν : ProbabilityMeasure (RootedArcCompletion A),
      Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν) := by
  cases hAB
  exact hB

private theorem reconstruction_of_good_of_eq {D : RootedDistanceArray}
    (h : RootedReconstructionGood D) {A : RootedFourPointArray}
    (hD : IsRootedFourPointArray D) (hA : A = ⟨D, hD⟩)
    [nodeCompactSpace : CompactSpace (RootedArcCompletion A)]
    (ν : ProbabilityMeasure (RootedArcCompletion A))
    (hν : Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν)) :
    letI _nodeNonempty : Nonempty (RootedArcCompletion A) :=
      RootedArcCompletion.nonempty_rootedArcCompletion A
    rootedSampledReconstruction D =
      toRootedMeasuredGHSpace
        ⟨CompactMeasuredSpace.of (ULift.{0} (RootedArcCompletion A)) (ν.map ULift.up),
          ULift.up (rootedArcRoot A)⟩ := by
  cases hA
  exact rootedSampledReconstruction_of_good h hD ν hν

end CarrierBridge

/-- Distances between arbitrary root/sample labels on the concrete carrier are the input cut
distances. -/
theorem dist_rootedLabelPoint_cutArray
    (hD : IsRootedFourPointArray (brownianCutDistanceArray e v points))
    (i j : RootedSampleLabel) :
    dist (rootedLabelPoint (cutArray e v points) i)
      (rootedLabelPoint (cutArray e v points) j) = brownianCutDistanceArray e v points i j := by
  rw [dist_rootedLabelPoint, cutArray_distance_of_isRootedFourPointArray e v points hD]

/-- The root-to-label distances of the routed cut-tree are the Brownian cut distances. -/
@[simp] theorem dist_cutTreeRoot_cutLabel
    (hD : IsRootedFourPointArray (brownianCutDistanceArray e v points)) (i : ℕ) :
    dist (cutTreeRoot e v points) (cutLabel e v points i) =
      brownianCutDistanceArray e v points none (some i) := by
  exact dist_rootedLabelPoint_cutArray e v points hD none (some i)

/-- The label-to-label distances of the routed cut-tree are the Brownian cut distances. -/
@[simp] theorem dist_cutLabel
    (hD : IsRootedFourPointArray (brownianCutDistanceArray e v points)) (i j : ℕ) :
    dist (cutLabel e v points i) (cutLabel e v points j) =
      brownianCutDistanceArray e v points (some i) (some j) := by
  exact dist_rootedLabelPoint_cutArray e v points hD (some i) (some j)

/-- On the reconstruction-good event, the frozen measure is the limit of the positive-label
empirical probabilities. -/
theorem tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good
    (h : RootedReconstructionGood (brownianCutDistanceArray e v points)) :
    Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop
      (𝓝 (cutTreeMeasure e v points)) := by
  apply tendsto_rootedEmpiricalPrefix_cutTreeMeasure
  obtain ⟨hD, ν, hν⟩ := h.2.2
  exact CarrierBridge.exists_empiricalLimit_of_eq
    (cutArray_of_isRootedFourPointArray e v points hD) ⟨ν, hν⟩

/-- On the good event, the `ULift` of the concrete carrier of `routedCutTree`, equipped with its
own root and mass measure, represents `brownianCutTree` in the rooted measured GH quotient.
This is an equality of rooted measured metric-space classes, not merely an isometry of carriers.
-/
theorem routedCutTree_carrier_eq_brownianCutTree
    (h : RootedReconstructionGood (brownianCutDistanceArray e v points)) :
    letI _nodeCompactSpace : CompactSpace (CutTreeCarrier e v points) :=
      CarrierBridge.compactSpaceOfEq
        (cutArray_of_isRootedFourPointArray e v points h.1.choose) h.1.choose_spec
    letI _nodeNonempty : Nonempty (CutTreeCarrier e v points) :=
      RootedArcCompletion.nonempty_rootedArcCompletion _
    brownianCutTree e v points =
      toRootedMeasuredGHSpace
        ⟨CompactMeasuredSpace.of (ULift.{0} (CutTreeCarrier e v points))
            ((routedCutTree e v points).ν.map ULift.up),
          ULift.up (routedCutTree e v points).root⟩ := by
  let _nodeCompactSpace : CompactSpace (CutTreeCarrier e v points) :=
    CarrierBridge.compactSpaceOfEq
      (cutArray_of_isRootedFourPointArray e v points h.1.choose) h.1.choose_spec
  let hD := h.1.choose
  have hA : cutArray e v points = ⟨brownianCutDistanceArray e v points, hD⟩ :=
    cutArray_of_isRootedFourPointArray e v points hD
  have hlim := tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good e v points h
  exact CarrierBridge.reconstruction_of_good_of_eq h hD hA (cutTreeMeasure e v points) hlim

/-- Almost surely under a Brownian cut-rain source, the concrete routed cut-tree supplies the
rooted measured representative of the library Brownian cut-tree. -/
theorem ae_routedCutTree_carrier_eq_brownianCutTree
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∃ h : RootedReconstructionGood (brownianCutDistanceArray (e ω) (v ω) (points ω)),
        letI _nodeCompactSpace : CompactSpace (CutTreeCarrier (e ω) (v ω) (points ω)) :=
          CarrierBridge.compactSpaceOfEq
            (cutArray_of_isRootedFourPointArray (e ω) (v ω) (points ω) h.1.choose)
            h.1.choose_spec
        letI _nodeNonempty : Nonempty (CutTreeCarrier (e ω) (v ω) (points ω)) :=
          RootedArcCompletion.nonempty_rootedArcCompletion _
        brownianCutTree (e ω) (v ω) (points ω) =
          toRootedMeasuredGHSpace
            ⟨CompactMeasuredSpace.of (ULift.{0} (CutTreeCarrier (e ω) (v ω) (points ω)))
                ((routedCutTree (e ω) (v ω) (points ω)).ν.map ULift.up),
              ULift.up (routedCutTree (e ω) (v ω) (points ω)).root⟩ := by
  filter_upwards [ae_brownianCutTree_reconstructionGood hP] with ω hω
  exact ⟨hω, routedCutTree_carrier_eq_brownianCutTree (e ω) (v ω) (points ω) hω⟩

end CarrierBridge

end AdditiveCoalescentCoupling
