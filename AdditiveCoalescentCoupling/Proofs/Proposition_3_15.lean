module

public import AdditiveCoalescentCoupling.Nodes.CharacterizationContraction
public import AdditiveCoalescentCoupling.Nodes.CharacterizationIdentification

public section

open MeasureTheory ProbabilityTheory unitInterval
open AdditiveCoalescentCoupling.ContactRegularity AdditiveCoalescentCoupling.Characterization

namespace AdditiveCoalescentCoupling

/-- Proposition 3.15 (`prop:charaterization`). The contact and ranked-piece laws
characterize the standard Brownian excursion. -/
theorem proposition_3_15_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → C(I, ℝ)) (hf : Measurable f)
    (_hnonneg : ∀ᵐ ω ∂P, ∀ s, 0 ≤ f ω s) (hchar : CharacterizationHypotheses P f) :
    HasLaw f (excursionLaw : Measure C(I, ℝ)) P := by
  let μ : Measure Path := P.map f
  let ν : Measure Path := excursionLaw
  let ρ := P.map (contactCode ∘ f)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (excursionLaw : Measure Path))
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_contactCode.comp hf).aemeasurable).2 inferInstance
  have hρ : ρ = ν.map (contactCode ∘ id) :=
    contactCode_map_eq hf measurable_id hchar lemma_3_16_proof
  have hμ : ∀ᵐ g ∂μ, g 0 = 0 ∧ g 1 = 0 := by
    have hm : MeasurableSet {g : Path | g 0 = 0 ∧ g 1 = 0} :=
      ((ContinuousMap.measurable_eval 0).eq_const 0 |>.and
        ((ContinuousMap.measurable_eval 1).eq_const 0)).setOf
    rw [ae_map_iff hf.aemeasurable hm]
    exact (ae_isRegularContact hf hchar).mono fun _ h => ⟨h.zero_at_zero, h.zero_at_one⟩
  have hν : ∀ᵐ g ∂ν, g 0 = 0 ∧ g 1 = 0 :=
    ExcursionContacts.ae_isRegularContact_excursionLaw.mono fun _ h =>
      ⟨h.zero_at_zero, h.zero_at_one⟩
  refine ⟨hf.aemeasurable, eq_of_discrepancy_eq_zero hμ hν fun L => ?_⟩
  apply discrepancy_eq_zero (ρ := ρ)
  · exact testMean_eq_integral_conditionalTest hf hchar
  · intro K n x φ
    rw [hρ]
    simpa only [Measure.map_id] using
      testMean_eq_integral_conditionalTest measurable_id lemma_3_16_proof x φ
  · exact ae_reconstruction_weights hf hchar

end AdditiveCoalescentCoupling
