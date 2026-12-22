module

public import AdditiveCoalescentCoupling.Proofs.Lemma_3_16

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped NNReal Topology
open AdditiveCoalescentCoupling.ContactRegularity AdditiveCoalescentCoupling.ExcursionContacts

namespace AdditiveCoalescentCoupling.Characterization

abbrev Path := C(I, ℝ)
abbrev Family := ℕ → Path

theorem positiveContact_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω → Path} {g : Ω' → Path}
    (hf : CharacterizationHypotheses P f) (hg : CharacterizationHypotheses Q g) :
    P.map (positiveContactProcess ∘ f) = Q.map (positiveContactProcess ∘ g) := by
  obtain ⟨_, _, _, _, _, hS, hSf⟩ := hf.contact_law
  obtain ⟨_, _, _, _, _, hT, hTg⟩ := hg.contact_law
  exact hSf.map_eq.trans
    ((halfStable_positive_process_map_eq hS).trans
      ((halfStable_positive_process_map_eq hT).symm.trans hTg.map_eq.symm))

theorem contactCode_eq (f : Path) :
    contactCode f = positivePathCode (positiveContactProcess f) := rfl

theorem measurable_contactCode : Measurable contactCode := by
  simpa only [Function.comp_def, ← contactCode_eq] using
    measurable_positivePathCode.comp measurable_positiveContactProcess_fun

theorem contactCode_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω → Path} {g : Ω' → Path}
    (hf : Measurable f) (hg : Measurable g)
    (hcf : CharacterizationHypotheses P f) (hcg : CharacterizationHypotheses Q g) :
    P.map (contactCode ∘ f) = Q.map (contactCode ∘ g) := by
  have h := congrArg (Measure.map positivePathCode) (positiveContact_map_eq hcf hcg)
  rw [Measure.map_map measurable_positivePathCode (measurable_positiveContactProcess_fun.comp hf),
    Measure.map_map measurable_positivePathCode (measurable_positiveContactProcess_fun.comp hg)] at h
  exact h

private noncomputable def rationalValues (z : ContactCode) (q : ℚ) : ℝ :=
  if h : 0 < q then z ⟨q, h⟩ else 1

private theorem measurable_rationalValues (q : ℚ) :
    Measurable (fun z => rationalValues z q) := by
  by_cases h : 0 < q
  · simpa only [rationalValues, dite_eq_left h] using measurable_pi_apply (⟨q, h⟩ : QPos)
  · simpa only [rationalValues, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : ContactCode => (1 : ℝ)))

private theorem rationalValues_contactCode (f : Path) {q : ℚ} (hq : 0 < q) :
    rationalValues (contactCode f) q = contactTime f (q : ℝ) := by
  rw [rationalValues, dite_eq_left hq]
  rfl

private def RegularCode (z : ContactCode) : Prop :=
  (∀ q, z q ∈ Ioo (0 : ℝ) 1) ∧ Tendsto (rationalValues z) (𝓝[>] (0 : ℚ)) (𝓝 1)

private theorem measurableSet_regularCode : MeasurableSet {z | RegularCode z} := by
  apply Measurable.setOf
  apply Measurable.and
  · exact Measurable.forall fun q => (measurableSet_Ioo.preimage (measurable_pi_apply q)).mem
  · exact (measurableSet_tendsto (l := 𝓝[>] (0 : ℚ)) (𝓝 (1 : ℝ))
      measurable_rationalValues).mem

private theorem regularCode_of_regular {f : Path} (hf : IsRegularContact f) :
    RegularCode (contactCode f) := by
  refine ⟨fun q => ⟨hf.contactTime_pos_of_pos (Rat.cast_pos.mpr q.2),
    hf.contactTime_lt_one_of_pos (Rat.cast_pos.mpr q.2)⟩, ?_⟩
  have hcast : Tendsto (fun q : ℚ => Real.toNNReal (q : ℝ))
      (𝓝[>] (0 : ℚ)) (𝓝[>] (0 : ℝ≥0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun q : ℚ => Real.toNNReal (q : ℝ)) :=
        continuous_real_toNNReal.comp Rat.continuous_coe_real
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact Real.toNNReal_pos.mpr (Rat.cast_pos.mpr hq)
  have hright : Tendsto (contactProcess f) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
    rw [← hf.contact_zero]
    exact hf.cadlag.1 0
  refine (hright.comp hcast).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Function.comp_apply, contactProcess, Real.coe_toNNReal _ (Rat.cast_pos.mpr hq).le,
    rationalValues_contactCode f hq]

theorem ae_isRegularContact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Path} (hf : Measurable f) (hcf : CharacterizationHypotheses P f) :
    ∀ᵐ ω ∂P, IsRegularContact (f ω) := by
  have hc : ∀ᵐ z ∂P.map (contactCode ∘ f), RegularCode z := by
    rw [contactCode_map_eq hf measurable_id hcf lemma_3_16_proof,
      ae_map_iff (measurable_contactCode.comp measurable_id).aemeasurable
        measurableSet_regularCode]
    exact ae_isRegularContact_excursionLaw.mono fun _ hr => regularCode_of_regular hr
  rw [ae_map_iff (measurable_contactCode.comp hf).aemeasurable measurableSet_regularCode] at hc
  filter_upwards [hcf.zero_at_zero, hc] with ω h0 hc
  apply isRegularContact_of_rational_bounds (f ω) h0
  · exact fun q hq => (hc.1 ⟨q, hq⟩).1
  · exact fun q hq => (hc.1 ⟨q, hq⟩).2
  · refine hc.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact rationalValues_contactCode (f ω) hq

/-- The value reconstructed at one query point from the code and the family of children. -/
noncomputable def reconstruct (z : ContactCode) (g : Family) (x : I) : ℝ :=
  reconA z x + reconW z x * g (reconJ z x) (reconU z x)

theorem measurable_reconstruct (x : I) :
    Measurable (fun zg : ContactCode × Family => reconstruct zg.1 zg.2 x) := by
  have h : Measurable (fun zg : ContactCode × Family => (zg.1, (x : ℝ))) :=
    measurable_fst.prodMk measurable_const
  have hu := measurable_reconU.comp h
  have hj := measurable_reconJ.comp h
  have hg (i : ℕ) : Measurable (fun zg : ContactCode × Family => zg.2 i (reconU zg.1 x)) :=
    (continuous_eval : Continuous fun p : Path × I => p.1 p.2).measurable.comp
      (((measurable_pi_apply i).comp measurable_snd).prodMk hu)
  have hselect : Measurable (fun p : (ContactCode × Family) × ℕ =>
      p.1.2 p.2 (reconU p.1.1 x)) := measurable_from_prod_countable_left hg
  exact (measurable_reconA.comp h).add
    ((measurable_reconW.comp h).mul (hselect.comp (measurable_id.prodMk hj)))

/-- The joint law of the rational contact code and the ranked pieces. -/
theorem code_pieces_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Path}
    (hf : Measurable f) (hcf : CharacterizationHypotheses P f) :
    HasLaw (fun ω => (contactCode (f ω), jumpPiece (f ω)))
      ((P.map (contactCode ∘ f)).prod (Measure.infinitePi fun _ : ℕ => P.map f)) P := by
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let Φ : (PosTime → ℝ) × Family → ContactCode × Family := Prod.map positivePathCode id
  have hΦ : Measurable Φ := measurable_positivePathCode.prodMap measurable_id
  have h := (show HasLaw Φ (Measure.map Φ _) _ from ⟨hΦ.aemeasurable, rfl⟩).comp hcf.pieces_law
  change HasLaw _ (Measure.map (Prod.map positivePathCode id) _) _ at h
  rw [← Measure.map_prod_map _ _ measurable_positivePathCode measurable_id, Measure.map_id,
    Measure.map_map measurable_positivePathCode (f := fun ω => positiveContactProcess (f ω))
      (measurable_positiveContactProcess_fun.comp hf)] at h
  exact h

/-- U1. The finite evaluation law is reconstructed from the code and independent children. -/
theorem evaluation_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Path}
    (hf : Measurable f) (hcf : CharacterizationHypotheses P f) (x : ι → I) :
    HasLaw (fun ω i => f ω (x i))
      (((P.map (contactCode ∘ f)).prod (Measure.infinitePi fun _ : ℕ => P.map f)).map
        (fun zg i => reconstruct zg.1 zg.2 (x i))) P := by
  let R : ContactCode × Family → ι → ℝ := fun zg i => reconstruct zg.1 zg.2 (x i)
  have hR : Measurable R := measurable_pi_iff.mpr fun i => measurable_reconstruct (x i)
  refine ((show HasLaw R (Measure.map R _) _ from ⟨hR.aemeasurable, rfl⟩).comp
    (code_pieces_hasLaw hf hcf)).congr ?_
  filter_upwards [ae_isRegularContact hf hcf] with ω hω
  exact funext fun i => singlePoint_reconstruction hω (x i)

/-- An almost sure strict upper bound for all the reconstruction weights at a code. -/
noncomputable def shrinkBound (z : ContactCode) : ℝ :=
  Real.sqrt (max (z ⟨1, by norm_num⟩) (1 - z ⟨1, by norm_num⟩))

theorem measurable_shrinkBound : Measurable shrinkBound :=
  ((measurable_pi_apply _).max (measurable_const.sub (measurable_pi_apply _))).sqrt

theorem ae_reconstruction_weights {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {f : Ω → Path} (hf : Measurable f)
    (hcf : CharacterizationHypotheses P f) (x : ι → I) :
    ∀ᵐ z ∂P.map (contactCode ∘ f), 0 ≤ shrinkBound z ∧ shrinkBound z < 1 ∧
      ∀ i, 0 ≤ reconW z (x i) ∧ reconW z (x i) ≤ shrinkBound z := by
  have hW (i : ι) : Measurable (fun z => reconW z (x i)) :=
    measurable_reconW.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun z : ContactCode => 0 ≤ shrinkBound z ∧ shrinkBound z < 1 ∧
      ∀ i, 0 ≤ reconW z (x i) ∧ reconW z (x i) ≤ shrinkBound z) := (measurableSet_le measurable_const measurable_shrinkBound).mem.and
    ((measurableSet_lt measurable_shrinkBound measurable_const).mem.and
      (Measurable.forall fun i => (measurableSet_le measurable_const (hW i)).mem.and
        (measurableSet_le (hW i) measurable_shrinkBound).mem))
  rw [ae_map_iff (measurable_contactCode.comp hf).aemeasurable hm.setOf]
  filter_upwards [ae_isRegularContact hf hcf] with ω hω
  have h₁ : 0 < contactProcess (f ω) 1 := hω.contactProcess_pos zero_lt_one
  have h₂ : contactProcess (f ω) 1 < 1 := hω.contactProcess_lt_one zero_lt_one
  have he : (contactCode (f ω)) ⟨1, by norm_num⟩ = contactProcess (f ω) 1 := by
    unfold contactCode pathCode
    congr 1
    apply Subtype.ext
    change ((1 : ℚ) : ℝ) = (1 : ℝ)
    norm_num
  refine ⟨Real.sqrt_nonneg _, ?_, fun i => ⟨reconW_nonneg hω _, ?_⟩⟩
  · change shrinkBound (contactCode (f ω)) < 1
    rw [shrinkBound, he]
    calc
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (h₁.le.trans (le_max_left _ _))
        (max_lt h₂ (by linarith))
      _ = 1 := Real.sqrt_one
  · simpa only [Function.comp_apply, shrinkBound, he] using reconW_le hω (x i)

end AdditiveCoalescentCoupling.Characterization
