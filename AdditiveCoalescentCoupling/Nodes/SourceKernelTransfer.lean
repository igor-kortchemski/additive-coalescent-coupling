module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawConditional
public import BGW.Fragmentation.BrownianMarkedCutsAux

/-!
# Transfer from the conditional source kernel to the Brownian cut-rain source

The conditional kernel `sourceKernel P e v` of an excursion–mark source concentrates each fibre
on the excursion and retained coding times of its base point.  We record this fibre identity and
the resulting transfer principle: a measurable event that holds almost surely on every fibre
holds almost surely on the source.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal ENNReal
open BGW.ContinuumTrees BGW.Fragmentation

namespace AdditiveCoalescentCoupling

open BGW.Fragmentation.BrownianCutDistanceLaw

/-- Each fibre of the conditional source kernel retains the excursion and the retained coding
times of its base point. -/
theorem ae_sourceKernel_eq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω,
      (e ω', v ω') = (e ω, v ω) :=
  BGW.Fragmentation.MarkedPoissonCuts.ae_condExpKernel_comap_eq (P : Measure Ω)
    (Z := fun ω => (e ω, v ω))
    (hP.measurable_excursion.prodMk hP.measurable_times)

/-- A measurable event that holds almost surely on almost every fibre of the conditional source
kernel holds almost surely on the source. -/
theorem ae_of_sourceKernel_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) {p : Ω → Prop}
    (hp : MeasurableSet {ω | p ω})
    (h : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, p ω') :
    ∀ᵐ ω ∂(P : Measure Ω), p ω := by
  let μ : Measure Ω := P
  let m := excursionMarkMeasurableSpace e v
  let : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := (hP.measurable_excursion.prodMk hP.measurable_times).comap_le
  have hz : (fun ω => sourceKernel P e v ω {ω' | ¬ p ω'}) =ᵐ[μ] 0 :=
    h.mono fun _ hω => ae_iff.mp hω
  have hzt := ae_eq_trim_of_measurable hm ((sourceKernel P e v).measurable_coe hp.compl)
    measurable_const hz
  have ht : ∀ᵐ ω ∂μ.trim hm, ∀ᵐ ω' ∂sourceKernel P e v ω, p ω' :=
    hzt.mono fun _ hω => ae_iff.mpr hω
  have hcomp := Measure.ae_comp_of_ae_ae hp ht
  rwa [condExpKernel_comp_trim (μ := μ) hm] at hcomp

end AdditiveCoalescentCoupling
