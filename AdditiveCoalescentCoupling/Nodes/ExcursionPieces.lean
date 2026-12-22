module

public import AdditiveCoalescentCoupling.Nodes.ExcursionChildren
public import AdditiveCoalescentCoupling.Nodes.ExcursionMarkingCond

/-!
# Joint law of the positive contact process and jump pieces

The normalized passage marks are independent of the positive contact process. Its rational
coordinates determine the child parameters, and the corresponding transforms preserve the
excursion law. This yields the pieces field of Lemma 3.16.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal Topology unitInterval

open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees
open AdditiveCoalescentCoupling.Pitman
open AdditiveCoalescentCoupling.ContactRegularity

namespace AdditiveCoalescentCoupling.ExcursionContacts

/-- The levels used to extract the child intervals and the normalized marks agree in every rank
on a common event of full measure. -/
theorem ae_rankedLevel_eq_rankedPassageLevel :
    ∀ᵐ w ∂Pitman.Q, ∀ i : ℕ, rankedLevel w i = rankedPassageLevel w i := by
  have hground : ∀ᵐ w ∂Pitman.Q, GoodGroundPath w := by
    simpa [Pitman.Q] using ae_goodGroundPath
  filter_upwards [hground, ae_goodPassagePath_and_timeInversion, ae_pitmanExcursion_zero]
    with w hw hinv hf0 i
  rw [rankedLevel, groundedRankTime_eq_jumpTime_canonicalZ hw hinv.2 hf0 i]
  rfl

/-- Each frozen jump piece uses the normalized mark of the same rank. -/
theorem ae_jumpPiece_eq_childTransform_rankedNormalizedMarks :
    ∀ᵐ w ∂Pitman.Q, ∀ i : ℕ,
      jumpPiece (pitmanExcursion w) i =
        childTransform (childA w i) (childB w i) (rankedNormalizedMarks w i) := by
  filter_upwards [ae_rankedLevel_eq_rankedPassageLevel, ae_jumpPiece_eq_childTransform]
    with w hlevel hpiece i
  simpa only [rankedExcursion, rankedNormalizedMarks, hlevel i] using hpiece i

/-- The rational contact code obtained by sampling a path indexed by positive times. -/
noncomputable def positivePathCode (z : {t : ℝ≥0 // 0 < t} → ℝ) : ContactCode :=
  fun q => z ⟨ratToNNReal q, Rat.cast_pos.mpr q.2⟩

theorem measurable_positivePathCode : Measurable positivePathCode :=
  Measurable.of_eval fun q =>
    measurable_pi_apply (⟨ratToNNReal q, Rat.cast_pos.mpr q.2⟩ : {t : ℝ≥0 // 0 < t})

private theorem map_positiveContactProcess_pitmanExcursion :
    Pitman.Q.map (positiveContactProcess ∘ pitmanExcursion) =
      (excursionLaw : Measure C(I, ℝ)).map positiveContactProcess := by
  rw [← Measure.map_map measurable_positiveContactProcess_fun measurable_pitmanExcursion,
    hasLaw_pitmanExcursion.map_eq]

/-- The positive contact process in the Pitman realization has product law with the
ranked normalized passage marks. -/
theorem positiveContactProcess_rankedNormalizedMarks_hasLaw :
    HasLaw (fun w => (positiveContactProcess (pitmanExcursion w), rankedNormalizedMarks w))
      (((excursionLaw : Measure C(I, ℝ)).map positiveContactProcess).prod
        (Measure.infinitePi fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))) Pitman.Q := by
  have hground : (fun w (t : {t : ℝ≥0 // 0 < t}) => canonicalZ w t.1) =ᵐ[Pitman.Q]
      (positiveContactProcess ∘ pitmanExcursion) := by
    filter_upwards [ae_positiveContactProcess_pitmanExcursion_eq] with w hw
    exact hw.symm
  have hlaw := positiveCanonicalZ_rankedNormalizedMarks_hasLaw
  change HasLaw _ ((Pitman.Q.map _).prod _) Pitman.Q at hlaw
  rw [Measure.map_congr hground, map_positiveContactProcess_pitmanExcursion] at hlaw
  apply hlaw.congr
  filter_upwards [hground] with w hw
  exact congrArg (fun z => (z, rankedNormalizedMarks w)) hw.symm

/-- On the Pitman realization the child parameters can be read from the rational
coordinates of the positive contact process. -/
theorem ae_positivePathCode_pitmanExcursion_eq_groundContactCode :
    ∀ᵐ w ∂Pitman.Q,
      positivePathCode (positiveContactProcess (pitmanExcursion w)) = groundContactCode w := by
  filter_upwards [ae_positiveContactProcess_pitmanExcursion_eq] with w hw
  funext q
  exact congrFun hw ⟨ratToNNReal q, Rat.cast_pos.mpr q.2⟩

/-- The child transform parameters decoded from the positive contact process lie in
the valid region for every rank, almost surely under the contact marginal. -/
theorem ae_positivePathCode_childValid :
    ∀ᵐ z ∂((excursionLaw : Measure C(I, ℝ)).map positiveContactProcess), ∀ i : ℕ,
      childValid (childAOfCode (positivePathCode z) i) (childBOfCode (positivePathCode z) i) := by
  have hmeas : Measurable fun z => ∀ i : ℕ,
      childValid (childAOfCode (positivePathCode z) i) (childBOfCode (positivePathCode z) i) := by
    apply Measurable.forall
    intro i
    have ha := (measurable_childAOfCode i).comp measurable_positivePathCode
    have hb := (measurable_childBOfCode i).comp measurable_positivePathCode
    exact (measurableSet_lt measurable_const ha).mem.and
      ((measurableSet_lt ha hb).mem.and (measurableSet_le hb measurable_const).mem)
  rw [← map_positiveContactProcess_pitmanExcursion,
    ae_map_iff (measurable_positiveContactProcess_fun.comp measurable_pitmanExcursion).aemeasurable
      hmeas.setOf]
  filter_upwards [ae_positivePathCode_pitmanExcursion_eq_groundContactCode,
    ae_childA_bounds_and_diff] with w hcode hbounds i
  rw [Function.comp_apply, hcode]
  exact ⟨(hbounds i).1, (hbounds i).2.1, (hbounds i).2.2.1⟩

private noncomputable def transformPositiveMark (i : ℕ) (z : {t : ℝ≥0 // 0 < t} → ℝ)
    (e : C(I, ℝ)) : C(I, ℝ) :=
  childTransform (childAOfCode (positivePathCode z) i) (childBOfCode (positivePathCode z) i) e

private theorem measurable_transformPositiveMark :
    Measurable (fun p : ℕ × ({t : ℝ≥0 // 0 < t} → ℝ) × C(I, ℝ) =>
      transformPositiveMark p.1 p.2.1 p.2.2) := by
  apply measurable_from_prod_countable_right
  intro i
  change Measurable (fun p : ({t : ℝ≥0 // 0 < t} → ℝ) × C(I, ℝ) =>
    childTransform (childAOfCode (positivePathCode p.1) i)
      (childBOfCode (positivePathCode p.1) i) p.2)
  exact measurable_childTransform_comp
    ((measurable_childAOfCode i).comp measurable_positivePathCode)
    ((measurable_childBOfCode i).comp measurable_positivePathCode)

private theorem ae_map_transformPositiveMark :
    ∀ᵐ z ∂((excursionLaw : Measure C(I, ℝ)).map positiveContactProcess),
      ∀ i : ℕ, (excursionLaw : Measure C(I, ℝ)).map (transformPositiveMark i z) = excursionLaw := by
  filter_upwards [ae_positivePathCode_childValid] with z hz i
  exact map_childTransform_excursionLaw (hz i).1 (hz i).2.1 (hz i).2.2

private theorem transformedMarks_hasLaw :
    HasLaw (fun w => (positiveContactProcess (pitmanExcursion w),
      fun i => transformPositiveMark i (positiveContactProcess (pitmanExcursion w))
        (rankedNormalizedMarks w i)))
      (((excursionLaw : Measure C(I, ℝ)).map positiveContactProcess).prod
        (Measure.infinitePi fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))) Pitman.Q := by
  let piecesContactProbability :
      IsProbabilityMeasure ((excursionLaw : Measure C(I, ℝ)).map positiveContactProcess) :=
    (Measure.isProbabilityMeasure_map_iff
      measurable_positiveContactProcess_fun.aemeasurable).mpr inferInstance
  exact law_prod_map_child_of_hasLaw_prod (W := transformPositiveMark)
    positiveContactProcess_rankedNormalizedMarks_hasLaw measurable_transformPositiveMark
    ae_map_transformPositiveMark

/-- The pieces field on the Pitman realization, before transferring to the excursion law. -/
theorem pieces_law_pitmanExcursion :
    HasLaw (fun w => (positiveContactProcess (pitmanExcursion w),
                       fun i => jumpPiece (pitmanExcursion w) i))
      (((excursionLaw : Measure C(I, ℝ)).map positiveContactProcess).prod
        (Measure.infinitePi fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))) Pitman.Q := by
  refine transformedMarks_hasLaw.congr ?_
  filter_upwards [ae_positivePathCode_pitmanExcursion_eq_groundContactCode,
    ae_jumpPiece_eq_childTransform_rankedNormalizedMarks] with w hcode hpiece
  refine Prod.ext rfl (funext fun i => ?_)
  change jumpPiece (pitmanExcursion w) i =
    transformPositiveMark i (positiveContactProcess (pitmanExcursion w)) (rankedNormalizedMarks w i)
  unfold transformPositiveMark
  rw [hcode]
  exact hpiece i

private theorem tendsto_contactTime_rat_zero_of_regular {f : C(I, ℝ)}
    (hf : IsRegularContact f) :
    Tendsto (fun q : ℚ => contactTime f (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 1) := by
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
  change contactProcess f (Real.toNNReal (q : ℝ)) = contactTime f (q : ℝ)
  rw [contactProcess, Real.coe_toNNReal _ (Rat.cast_pos.mpr hq).le]

/-- Regularity is a measurable condition because it is equivalent to the endpoint condition
and the positive rational contact-time tests. -/
theorem measurableSet_isRegularContact :
    MeasurableSet {f : C(I, ℝ) | IsRegularContact f} := by
  have hset : {f : C(I, ℝ) | IsRegularContact f} =
      {f | f 0 = 0 ∧ (∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ) ∧ contactTime f (q : ℝ) < 1) ∧
        Tendsto (fun q : ℚ => contactTime f (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 1)} := by
    ext f
    constructor
    · intro hf
      exact ⟨hf.zero_at_zero, fun q hq =>
        ⟨hf.contactTime_pos_of_pos (Rat.cast_pos.mpr hq),
          hf.contactTime_lt_one_of_pos (Rat.cast_pos.mpr hq)⟩,
        tendsto_contactTime_rat_zero_of_regular hf⟩
    · rintro ⟨hf0, hb, hlim⟩
      exact isRegularContact_of_rational_bounds f hf0 (fun q hq => (hb q hq).1)
        (fun q hq => (hb q hq).2) hlim
  rw [hset]
  have hzero : Measurable (fun f : C(I, ℝ) => f 0 = 0) :=
    (ContinuousMap.measurable_eval 0).eq_const 0
  have hbounds : Measurable (fun f : C(I, ℝ) =>
      ∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ) ∧ contactTime f (q : ℝ) < 1) := by
    apply Measurable.forall
    intro q
    have hq := measurable_contactTime_apply (q : ℝ)
    exact measurable_const.imp
      ((measurableSet_lt measurable_const hq).mem.and (measurableSet_lt hq measurable_const).mem)
  have hlim := measurableSet_tendsto (l := 𝓝[>] (0 : ℚ)) (𝓝 (1 : ℝ))
    (fun q : ℚ => measurable_contactTime_apply (q : ℝ))
  exact (hzero.and (hbounds.and hlim.mem)).setOf

/-- Excursion paths have regular contact processes almost surely. -/
theorem ae_isRegularContact_excursionLaw :
    ∀ᵐ f ∂(excursionLaw : Measure C(I, ℝ)), IsRegularContact f := by
  rw [← hasLaw_pitmanExcursion.map_eq,
    ae_map_iff measurable_pitmanExcursion.aemeasurable measurableSet_isRegularContact]
  filter_upwards [ae_goodPassagePath_and_timeInversion, ae_pitmanExcursion_zero] with w hw hf0
  exact isRegularContact_pitmanExcursion hw.1 hw.2 hf0

/-- The pieces field of Lemma 3.16, with the excursion law as the sample measure. -/
theorem pieces_law_excursionLaw :
    HasLaw (fun f => (positiveContactProcess f, fun i => jumpPiece f i))
      (((excursionLaw : Measure C(I, ℝ)).map positiveContactProcess).prod
        (Measure.infinitePi fun _ : ℕ => (excursionLaw : Measure C(I, ℝ))))
      (excursionLaw : Measure C(I, ℝ)) := by
  have hmeas : AEMeasurable (fun f : C(I, ℝ) =>
      (positiveContactProcess f, fun i => jumpPiece f i)) (excursionLaw : Measure C(I, ℝ)) := by
    refine (measurable_positiveContactProcess_fun.prodMk measurable_piecesCode_pi).aemeasurable.congr ?_
    filter_upwards [ae_isRegularContact_excursionLaw] with f hf
    exact congrArg (Prod.mk (positiveContactProcess f))
      (funext fun i => piecesCode_eq_jumpPiece hf i)
  exact HasLaw.comp_of_hasLaw_comp hmeas hasLaw_pitmanExcursion HasLaw.id pieces_law_pitmanExcursion

end AdditiveCoalescentCoupling.ExcursionContacts
