module

public import AdditiveCoalescentCoupling.Nodes.PitmanExcursion
public import AdditiveCoalescentCoupling.Nodes.Subordinator
public import AdditiveCoalescentCoupling.Nodes.ContactRegularity
public import BGW.ContinuumTrees.StandardBrownianExcursionAuxIdentification
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Order.ProjIcc

/-!
# Lemma 3.16, parts L1, L3, L4

This node proves the `zero_at_zero` and `contact_law` fields of
`CharacterizationHypotheses (excursionLaw : Measure C(I, ℝ)) id` (Lemma 3.16), together with
the deterministic identity (L), the child bridge invariance (L3), and the generic product-law
tool (L4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal Topology unitInterval

open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees
open BGW.ContinuumTrees.BrownianBridge
open BGW.ContinuumTrees.StandardBrownianExcursion

namespace AdditiveCoalescentCoupling.ExcursionContacts

open AdditiveCoalescentCoupling
open AdditiveCoalescentCoupling.Pitman

/-! ## The `zero_at_zero` field -/

/-- The standard Brownian excursion starts at zero almost surely. -/
theorem zero_at_zero_excursionLaw :
    ∀ᵐ e ∂(excursionLaw : Measure C(I, ℝ)), e 0 = 0 := by
  filter_upwards [BGW.ContinuumTrees.StandardBrownianExcursion.ae_endpoints_nonneg] with e he
  exact he.1

/-- The standard Brownian excursion ends at zero almost surely. -/
theorem zero_at_one_excursionLaw :
    ∀ᵐ e ∂(excursionLaw : Measure C(I, ℝ)), e 1 = 0 := by
  filter_upwards [BGW.ContinuumTrees.StandardBrownianExcursion.ae_endpoints_nonneg] with e he
  exact he.2.1

/-- The `zero_at_zero` field of Lemma 3.16 for `excursionLaw` and `id`. -/
theorem zero_at_zero_id_excursionLaw :
    ∀ᵐ ω ∂(excursionLaw : Measure C(I, ℝ)), (id ω : C(I, ℝ)) 0 = 0 :=
  zero_at_zero_excursionLaw

/-! ## L1 — contacts as last passages -/

/-- Almost surely under the index-two local stable law `Q`, the passage-time process has the
simultaneous regularity properties of `GoodPassagePath`. -/
theorem ae_goodPassagePath_Q :
    ∀ᵐ w ∂Q, GoodPassagePath w := by
  simpa [Q] using ae_goodPassagePath

/-- The common almost-sure event for the time inversion and the passage-time regularity. -/
theorem ae_goodPassagePath_and_timeInversion :
    ∀ᵐ w ∂Q, GoodPassagePath w ∧
      ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w := by
  filter_upwards [ae_goodPassagePath_Q, Pitman.ae_pitmanExcursion_eq_R] with w hgood hinv
  exact ⟨hgood, hinv⟩

/-- **L1, deterministic identity.** On the common good event, for every `t ≥ 0`,
`P_t(pitmanExcursion w) = 1 / (1 + T_{√2 t}(w)) = 1 / (1 + canonicalS w t)`. -/
theorem contactTime_pitmanExcursion_eq {w : DLoc} (hgood : GoodPassagePath w)
    (hinv : ∀ s : ℝ≥0,
      (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (t : ℝ≥0) :
    contactTime (pitmanExcursion w) (t : ℝ) = 1 / (1 + canonicalS w t) := by
  let x : ℝ≥0 := NNReal.sqrt 2 * t
  let T : ℝ≥0 := passageTime x w
  have hT_canon : (T : ℝ) = canonicalS w t := rfl
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hx : (x : ℝ) = Real.sqrt 2 * (t : ℝ) := by
    dsimp [x]
    simp [Real.coe_sqrt]
  -- The Pitman transform at the passage time equals `t`.
  have hRT : R T w = (t : ℝ) := by
    rw [R_eq_add_localTime]
    have hloc : localTime w T = (x : ℝ) := (hgood.localTime_passageTime x).1
    have hw : w.1 T = -(x : ℝ) := hgood.creeping x
    rw [hw, hloc, hx]
    field_simp [hsqrt2_pos.ne']
    ring
  -- For times strictly after `T`, the Pitman transform is strictly above `t`.
  have hR_gt : ∀ s : ℝ≥0, T < s → (t : ℝ) < R s w := by
    intro s hs
    have hpass : firstPassageBelow x w < (s : WithTop ℝ≥0) := by
      rw [hgood.passage_finite x]
      exact_mod_cast hs
    obtain ⟨u, hus, hu⟩ := exists_eval_lt_of_firstPassageBelow_lt hpass
    have hL_gt : (x : ℝ) < localTime w s := by
      have hinf : runningInfLoc w s ≤ w.1 u := runningInfLoc_le_eval w s ⟨u, hus.le⟩
      have hLdef : localTime w s = -runningInfLoc w s := rfl
      rw [hLdef]
      linarith
    have hw_ge : -(localTime w s) ≤ w.1 s := by
      have hle : runningInfLoc w s ≤ w.1 s := runningInfLoc_le_eval w s ⟨s, le_rfl⟩
      have hLdef : localTime w s = -runningInfLoc w s := rfl
      rw [hLdef]
      linarith
    rw [R_eq_add_localTime]
    rw [lt_div_iff₀ hsqrt2_pos]
    nlinarith [hL_gt, hw_ge, hx]
  -- The contact time is the infimum of the inverted times of the level set `{R_s = t}`.
  have hmem_inv : ∀ s : ℝ≥0, R s w = (t : ℝ) → inverseTime s ∈ ContactRegularity.contactSet (pitmanExcursion w) t := by
    intro s hs
    refine ⟨by rw [inverseTime_coe]; positivity, ?_⟩
    rw [inverseTime_coe]
    have h1s : (0 : ℝ) < 1 + (s : ℝ) := by positivity
    have h := hinv s
    rw [hs] at h
    field_simp [h1s.ne']
    linarith
  have hcontact_eq : contactTime (pitmanExcursion w) (t : ℝ) =
      sInf ((fun s : ℝ≥0 => 1 / (1 + (s : ℝ))) '' {s : ℝ≥0 | R s w = (t : ℝ)}) := by
    unfold contactTime
    congr 1
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu0 : (0 : ℝ) < (u : ℝ) := hu.1
      have hu1 : (u : ℝ) ≤ 1 := u.2.2
      let s : ℝ≥0 := ⟨1 / (u : ℝ) - 1, by
        have hge : (1 : ℝ) ≤ 1 / (u : ℝ) := by
          rw [le_div_iff₀ hu0]
          simpa using hu1
        linarith⟩
      have hs_coe : (s : ℝ) = 1 / (u : ℝ) - 1 := rfl
      have h1s : (1 : ℝ) + (s : ℝ) = 1 / (u : ℝ) := by
        rw [hs_coe]
        ring
      have hs_inv : (inverseTime s : ℝ) = (u : ℝ) := by
        rw [inverseTime_coe, h1s, one_div_one_div]
      have hu_eq : inverseTime s = u := Subtype.ext hs_inv
      have hR : R s w = (t : ℝ) := by
        have h := hinv s
        rw [hu_eq] at h
        have heq : pitmanExcursion w u = (t : ℝ) * (u : ℝ) := by
          have := hu.2
          linarith
        have hu_mul : ((1 : ℝ) + (s : ℝ)) * (u : ℝ) = 1 := by
          rw [h1s, one_div_mul_cancel hu0.ne']
        rw [← h, heq]
        calc
          (1 + (s : ℝ)) * ((t : ℝ) * (u : ℝ)) = (t : ℝ) * (((1 : ℝ) + (s : ℝ)) * (u : ℝ)) := by
            ring
          _ = (t : ℝ) := by rw [hu_mul, mul_one]
      refine ⟨s, hR, ?_⟩
      show (1 : ℝ) / (1 + (s : ℝ)) = (u : ℝ)
      rw [← hs_inv, inverseTime_coe]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨inverseTime s, hmem_inv s hs, inverseTime_coe s⟩
  rw [hcontact_eq, ← hT_canon]
  -- Evaluate the infimum: `T` belongs to the level set and is an upper bound.
  have hT_mem : R T w = (t : ℝ) := hRT
  have hle_T : ∀ s : ℝ≥0, R s w = (t : ℝ) → s ≤ T := by
    intro s hs
    by_contra hnot
    have hTs : T < s := lt_of_not_ge hnot
    have hgt := hR_gt s hTs
    linarith
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0, by rintro y ⟨s, hs, rfl⟩; change (0 : ℝ) ≤ 1 / (1 + (s : ℝ)); positivity⟩
    · exact ⟨T, hT_mem, rfl⟩
  · apply le_csInf
    · exact ⟨1 / (1 + (T : ℝ)), T, hT_mem, rfl⟩
    · rintro y ⟨s, hs, rfl⟩
      have hsT : s ≤ T := hle_T s hs
      have hsT_real : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
      have hsT' : (1 : ℝ) + (s : ℝ) ≤ 1 + (T : ℝ) := by linarith
      exact one_div_le_one_div_of_le (by positivity) hsT'

/-- **L1, almost-sure form.** Under `Q`, for every `t ≥ 0`,
`P_t(pitmanExcursion w) = 1 / (1 + canonicalS w t)`. -/
theorem ae_contactTime_pitmanExcursion_eq :
    ∀ᵐ w ∂Q, ∀ t : ℝ≥0,
      contactTime (pitmanExcursion w) (t : ℝ) = 1 / (1 + canonicalS w t) := by
  filter_upwards [ae_goodPassagePath_and_timeInversion] with w hw t
  exact contactTime_pitmanExcursion_eq hw.1 hw.2 t

/-- **L1, positive-time form.** Under `Q`, the positive contact process of `pitmanExcursion w`
is `t ↦ 1 / (1 + canonicalS w t)`. -/
theorem ae_positiveContactProcess_pitmanExcursion_eq :
    ∀ᵐ w ∂Q, (fun t : {t : ℝ≥0 // 0 < t} => positiveContactProcess (pitmanExcursion w) t) =
      fun t : {t : ℝ≥0 // 0 < t} => 1 / (1 + canonicalS w t) := by
  filter_upwards [ae_contactTime_pitmanExcursion_eq] with w hw
  funext t
  exact hw (t : ℝ≥0)

/-! ## The `contact_law` field -/

/-- Joint measurability of `positiveContactProcess` as a map `C(I, ℝ) → ({t : ℝ≥0 // 0 < t} → ℝ)`. -/
theorem measurable_positiveContactProcess_fun :
    Measurable (f := fun f : C(I, ℝ) => fun t : {t : ℝ≥0 // 0 < t} => positiveContactProcess f t) := by
  apply Measurable.of_eval
  intro t
  exact ContactRegularity.measurable_contactTime_apply (t : ℝ)

/-- **The `contact_law` field of Lemma 3.16.** Under the excursion law, the positive contact
process has the law of `t ↦ 1 / (1 + canonicalS t)` under `Q`. -/
theorem contact_law_excursionLaw :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q' : Measure Ω')
        (_ : IsProbabilityMeasure Q') (S : Ω' → ℝ≥0 → ℝ),
      IsHalfStableSubordinator S Q' ∧
        HasLaw (fun e : C(I, ℝ) => positiveContactProcess e)
          (Q'.map fun ω' (t : {t : ℝ≥0 // 0 < t}) => 1 / (1 + S ω' t))
          (excursionLaw : Measure C(I, ℝ)) := by
  refine ⟨DLoc, inferInstance, Q, inferInstance, canonicalS, ?_, ?_⟩
  · simpa [Q] using canonicalS_isHalfStable
  · -- The composite `positiveContactProcess ∘ pitmanExcursion` has the target law under `Q`.
    have hX_meas : Measurable (fun w : DLoc => fun t : {t : ℝ≥0 // 0 < t} =>
        positiveContactProcess (pitmanExcursion w) t) :=
      measurable_positiveContactProcess_fun.comp measurable_pitmanExcursion
    have hX_law : HasLaw (fun w : DLoc => fun t : {t : ℝ≥0 // 0 < t} =>
        positiveContactProcess (pitmanExcursion w) t)
        (Q.map fun w (t : {t : ℝ≥0 // 0 < t}) => 1 / (1 + canonicalS w t)) Q := by
      refine ⟨hX_meas.aemeasurable, ?_⟩
      rw [Measure.map_congr (ae_positiveContactProcess_pitmanExcursion_eq)]
    exact HasLaw.comp_of_hasLaw_comp
      measurable_positiveContactProcess_fun.aemeasurable
      hasLaw_pitmanExcursion HasLaw.id hX_law

/-! ## L3 — invariance of the child bridge transformation -/

/-- The valid parameter region `0 < a < b ≤ 1` for the child transform. -/
def childValid (a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ b ≤ 1

/-- The affine map `v(u) = a + (b - a) u`. -/
noncomputable def childV (a b u : ℝ) : ℝ :=
  a + (b - a) * u

/-- The reparametrization `θ(u) = a (1 - u) / v(u)`, clamped to `[0, 1]`. -/
noncomputable def childTheta (a b : ℝ) (u : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (a * (1 - (u : ℝ)) / childV a b (u : ℝ))

/-- The scaling factor `v(u) / √(a b)`. -/
noncomputable def childScale (a b u : ℝ) : ℝ :=
  childV a b u / Real.sqrt (a * b)

private lemma childV_pos_of_bounds {a b u : ℝ} (ha : 0 < a) (hab : a < b) (hu : 0 ≤ u) :
    0 < childV a b u := by
  unfold childV
  nlinarith

/-- The child bridge transform `W_{a,b}` on `[0, 1]`, with the identity fallback outside
`0 < a < b ≤ 1`. -/
noncomputable def childTransform (a b : ℝ) (f : C(I, ℝ)) : C(I, ℝ) := by
  classical
  exact if h : childValid a b then
    { toFun := fun u => childScale a b (u : ℝ) * f (childTheta a b u)
      continuous_toFun := by
        have ha : 0 < a := h.1
        have hab : a < b := h.2.1
        have hv_ne : ∀ u : I, a + (b - a) * (u : ℝ) ≠ 0 := by
          intro u
          exact (childV_pos_of_bounds ha hab u.2.1).ne'
        have hcont_theta : Continuous (fun u : I => childTheta a b u) := by
          unfold childTheta
          change Continuous (fun u : I => Set.projIcc (0 : ℝ) 1 zero_le_one
            (a * (1 - (u : ℝ)) / (a + (b - a) * (u : ℝ))))
          exact continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop) hv_ne)
        have hcont_scale : Continuous (fun u : I => childScale a b (u : ℝ)) := by
          unfold childScale
          exact (by unfold childV; fun_prop : Continuous (fun u : I => childV a b (u : ℝ))).div_const _
        exact hcont_scale.mul (f.continuous.comp hcont_theta) }
  else f

/-- The value of the child transform on the valid parameter region. -/
theorem childTransform_apply_of_valid {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (f : C(I, ℝ)) (u : I) :
    childTransform a b f u = childScale a b (u : ℝ) * f (childTheta a b u) := by
  simp [childTransform, childValid, ha, hab, hb]

/-- Outside the valid parameter region the child transform is the identity. -/
theorem childTransform_eq_self_of_not_valid {a b : ℝ} (h : ¬ childValid a b) (f : C(I, ℝ)) :
    childTransform a b f = f := by
  simp [childTransform, h]

/-- The reparametrization takes values in `[0, 1]` and equals `a (1 - u) / v(u)` on the valid
parameter region. -/
theorem childTheta_coe {a b : ℝ} (ha : 0 < a) (hab : a < b) (_hb : b ≤ 1) (u : I) :
    (childTheta a b u : ℝ) = a * (1 - (u : ℝ)) / childV a b (u : ℝ) := by
  have hv := childV_pos_of_bounds ha hab u.2.1
  have hb0 : 0 < b := lt_trans ha hab
  have hmem : a * (1 - (u : ℝ)) / childV a b (u : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (mul_nonneg ha.le (by linarith [u.2.2])) hv.le
    · rw [div_le_one hv]
      unfold childV
      nlinarith [mul_nonneg hb0.le u.2.1]
  unfold childTheta
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)

/-- At `u = 0`, the reparametrization takes the value `1`. -/
theorem childTheta_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    childTheta a b 0 = 1 := by
  apply Subtype.ext
  rw [childTheta_coe ha hab hb]
  simp [childV, ha.ne']

/-- At `u = 1`, the reparametrization takes the value `0`. -/
theorem childTheta_one {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    childTheta a b 1 = 0 := by
  apply Subtype.ext
  rw [childTheta_coe ha hab hb]
  simp [childV]

/-- The scaling factor is strictly positive on the valid parameter region. -/
theorem childScale_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : I) :
    0 < childScale a b (u : ℝ) := by
  have hv := childV_pos_of_bounds ha hab u.2.1
  have hb0 : 0 < b := lt_trans ha hab
  unfold childScale
  exact div_pos hv (Real.sqrt_pos.mpr (mul_pos ha hb0))

/-- The reparametrization is antitone on the unit interval. -/
theorem childTheta_antitone {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    Antitone (fun u : I => (childTheta a b u : ℝ)) := by
  intro u w huw
  change (childTheta a b w : ℝ) ≤ (childTheta a b u : ℝ)
  rw [childTheta_coe ha hab hb u, childTheta_coe ha hab hb w]
  have hv_u := childV_pos_of_bounds ha hab u.2.1
  have hv_w := childV_pos_of_bounds ha hab w.2.1
  rw [div_le_div_iff₀ hv_w hv_u]
  have hbpos : 0 < b := lt_trans ha hab
  have hdiff : 0 ≤ a * b * ((w : ℝ) - (u : ℝ)) :=
    mul_nonneg (mul_nonneg ha.le hbpos.le) (sub_nonneg.mpr huw)
  unfold childV
  nlinarith [hdiff]

/-- Algebra for the covariance of the child transform. -/
private lemma child_covariance_le {a b u w : ℝ} (ha : 0 < a) (hab : a < b)
    (hu0 : 0 ≤ u) (hw0 : 0 ≤ w) :
    childScale a b u * (childScale a b w *
      (a * (1 - w) / childV a b w * (1 - a * (1 - u) / childV a b u))) = u * (1 - w) := by
  have hb0 : 0 < b := lt_trans ha hab
  have hprod : 0 < a * b := mul_pos ha hb0
  have hv_u : 0 < childV a b u := childV_pos_of_bounds ha hab hu0
  have hv_w : 0 < childV a b w := childV_pos_of_bounds ha hab hw0
  have hsqrt : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  have hsq : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b :=
    Real.mul_self_sqrt hprod.le
  have h1u : 1 - a * (1 - u) / childV a b u = b * u / childV a b u := by
    field_simp [hv_u.ne']
    unfold childV
    ring
  have hsq' : Real.sqrt (a * b) ^ 2 = a * b := by
    rw [sq, hsq]
  rw [h1u]
  unfold childScale
  field_simp [hsqrt, hv_u.ne', hv_w.ne']
  rw [hsq']

/-- The reparametrized covariance of a scalar Brownian bridge. -/
theorem covariance_childTransform_bridge {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (u w : I) :
    cov[fun f : C(I, ℝ) => childTransform a b f u,
      fun f : C(I, ℝ) => childTransform a b f w;
      (BrownianBridge.law : Measure C(I, ℝ))] =
      min (u : ℝ) (w : ℝ) - (u : ℝ) * (w : ℝ) := by
  simp only [childTransform_apply_of_valid ha hab hb]
  rw [covariance_const_mul_left, covariance_const_mul_right, BrownianBridge.covariance_eval]
  rcases le_total (u : ℝ) (w : ℝ) with huw | hwu
  · have huwI : u ≤ w := huw
    have hθ : (childTheta a b w : ℝ) ≤ (childTheta a b u : ℝ) :=
      childTheta_antitone ha hab hb huwI
    rw [min_eq_right hθ, min_eq_left huw]
    rw [childTheta_coe ha hab hb u, childTheta_coe ha hab hb w]
    have hcov := child_covariance_le ha hab u.2.1 w.2.1
    calc
      childScale a b (u : ℝ) * (childScale a b (w : ℝ) *
          (a * (1 - (w : ℝ)) / childV a b (w : ℝ) -
            a * (1 - (u : ℝ)) / childV a b (u : ℝ) *
              (a * (1 - (w : ℝ)) / childV a b (w : ℝ)))) =
          childScale a b (u : ℝ) * (childScale a b (w : ℝ) *
            (a * (1 - (w : ℝ)) / childV a b (w : ℝ) *
              (1 - a * (1 - (u : ℝ)) / childV a b (u : ℝ)))) := by ring
      _ = (u : ℝ) * (1 - (w : ℝ)) := hcov
      _ = (u : ℝ) - (u : ℝ) * (w : ℝ) := by ring
  · have hwuI : w ≤ u := hwu
    have hθ : (childTheta a b u : ℝ) ≤ (childTheta a b w : ℝ) :=
      childTheta_antitone ha hab hb hwuI
    rw [min_eq_left hθ, min_eq_right hwu]
    rw [childTheta_coe ha hab hb u, childTheta_coe ha hab hb w]
    have hcov := child_covariance_le ha hab w.2.1 u.2.1
    calc
      childScale a b (u : ℝ) * (childScale a b (w : ℝ) *
          (a * (1 - (u : ℝ)) / childV a b (u : ℝ) -
            a * (1 - (u : ℝ)) / childV a b (u : ℝ) *
              (a * (1 - (w : ℝ)) / childV a b (w : ℝ)))) =
          childScale a b (w : ℝ) * (childScale a b (u : ℝ) *
            (a * (1 - (u : ℝ)) / childV a b (u : ℝ) *
              (1 - a * (1 - (w : ℝ)) / childV a b (w : ℝ)))) := by ring
      _ = (w : ℝ) * (1 - (u : ℝ)) := hcov
      _ = (w : ℝ) - (u : ℝ) * (w : ℝ) := by ring

/-- The child transform is a Gaussian process under the scalar Brownian bridge law. -/
theorem isGaussianProcess_childTransform_bridge {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) :
    IsGaussianProcess (fun u (f : C(I, ℝ)) => childTransform a b f u)
      (BrownianBridge.law : Measure C(I, ℝ)) := by
  have h0 : IsGaussianProcess (fun u (f : C(I, ℝ)) => f (childTheta a b u))
      (BrownianBridge.law : Measure C(I, ℝ)) :=
    BrownianBridge.isGaussianProcess_eval.comp_right (childTheta a b)
  have h1 := h0.smul (fun u : I => childScale a b (u : ℝ))
  refine h1.congr ?_
  intro u
  filter_upwards with f
  simp only [childTransform_apply_of_valid ha hab hb, smul_eq_mul]

/-- The mean of the child-transformed bridge is zero. -/
theorem integral_childTransform_bridge {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (u : I) :
    ∫ f : C(I, ℝ), childTransform a b f u ∂(BrownianBridge.law : Measure C(I, ℝ)) = 0 := by
  simp only [childTransform_apply_of_valid ha hab hb]
  rw [integral_const_mul, BrownianBridge.integral_eval, mul_zero]

/-- Joint measurability of `childTransform` in `(a, b, f)`. -/
theorem measurable_childTransform :
    Measurable (f := fun p : ℝ × ℝ × C(I, ℝ) => childTransform p.1 p.2.1 p.2.2) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have hS : MeasurableSet {p : ℝ × ℝ × C(I, ℝ) | childValid p.1 p.2.1} := by
    change MeasurableSet {p : ℝ × ℝ × C(I, ℝ) | 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 ≤ 1}
    measurability
  have hscale : Measurable (fun p : ℝ × ℝ × C(I, ℝ) => childScale p.1 p.2.1 (u : ℝ)) := by
    unfold childScale childV
    fun_prop
  have htheta : Measurable (fun p : ℝ × ℝ × C(I, ℝ) => childTheta p.1 p.2.1 u) := by
    unfold childTheta childV
    exact continuous_projIcc.measurable.comp (by fun_prop)
  have heval : Measurable (fun p : ℝ × ℝ × C(I, ℝ) => p.2.2 (childTheta p.1 p.2.1 u)) := by
    have hpair : Measurable (fun p : ℝ × ℝ × C(I, ℝ) =>
        (p.2.2, childTheta p.1 p.2.1 u)) :=
      (measurable_snd.comp measurable_snd).prodMk htheta
    exact (continuous_eval : Continuous fun q : C(I, ℝ) × I => q.1 q.2).measurable.comp hpair
  have hbranch : Measurable (fun p : ℝ × ℝ × C(I, ℝ) =>
      childScale p.1 p.2.1 (u : ℝ) * p.2.2 (childTheta p.1 p.2.1 u)) :=
    hscale.mul heval
  have hself : Measurable (fun p : ℝ × ℝ × C(I, ℝ) => p.2.2 u) :=
    (ContinuousMap.measurable_eval u).comp (measurable_snd.comp measurable_snd)
  let : DecidablePred (fun p : ℝ × ℝ × C(I, ℝ) => childValid p.1 p.2.1) :=
    fun _ => Classical.propDecidable _
  have hite : Measurable (fun p : ℝ × ℝ × C(I, ℝ) =>
      if childValid p.1 p.2.1 then
        childScale p.1 p.2.1 (u : ℝ) * p.2.2 (childTheta p.1 p.2.1 u)
      else p.2.2 u) :=
    Measurable.ite hS hbranch hself
  have heq : (fun p : ℝ × ℝ × C(I, ℝ) => childTransform p.1 p.2.1 p.2.2 u) =
      fun p : ℝ × ℝ × C(I, ℝ) =>
        if childValid p.1 p.2.1 then
          childScale p.1 p.2.1 (u : ℝ) * p.2.2 (childTheta p.1 p.2.1 u)
        else p.2.2 u := by
    funext p
    by_cases hp : childValid p.1 p.2.1
    · rw [ite_eq_left hp]
      exact childTransform_apply_of_valid hp.1 hp.2.1 hp.2.2 p.2.2 u
    · rw [ite_eq_right hp]
      unfold childTransform
      rw [dite_eq_right hp]
  rw [heq]
  exact hite

/-- Measurability of `childTransform a b` for fixed valid parameters. -/
theorem measurable_childTransform_fixed (a b : ℝ) :
    Measurable (f := fun f : C(I, ℝ) => childTransform a b f) :=
  measurable_childTransform.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Finite-dimensional laws of two Gaussian processes with the same means and covariances agree
on any finite grid. -/
private theorem map_fin_eq_of_isGaussianProcess
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q' : Measure Ω'} {ι : Type*}
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q')
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hmean : ∀ i, ∫ ω, X i ω ∂P = ∫ ω', Y i ω' ∂Q')
    (hcov : ∀ i j, cov[X i, X j; P] = cov[Y i, Y j; Q'])
    {n : ℕ} (t : Fin n → ι) :
    P.map (fun ω (i : Fin n) => X (t i) ω) =
      Q'.map (fun ω' (i : Fin n) => Y (t i) ω') := by
  let X' : Fin n → Ω → ℝ := X ∘ t
  let Y' : Fin n → Ω' → ℝ := Y ∘ t
  have hX' : IsGaussianProcess X' P := hX.comp_right t
  have hY' : IsGaussianProcess Y' Q' := hY.comp_right t
  have hmap := map_finset_eq_of_isGaussianProcess (P := P) (Q' := Q')
    (X := X') (Y := Y') (ι := Fin n) hX' hY'
    (fun i => hmean (t i)) (fun i j => hcov (t i) (t j))
    (Finset.univ : Finset (Fin n))
  let e : (↑(Finset.univ : Finset (Fin n)) : Type) ≃ Fin n :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hmeas1 : Measurable (fun ω : Ω =>
      fun i : (↑Finset.univ : Finset (Fin n)) => X' i ω) :=
    Measurable.of_eval fun i => hXm (t i.1)
  have hmeas2 : Measurable (fun ω' : Ω' =>
      fun i : (↑Finset.univ : Finset (Fin n)) => Y' i ω') :=
    Measurable.of_eval fun i => hYm (t i.1)
  have hE := congrArg (fun μ : Measure ((↑(Finset.univ : Finset (Fin n)) : Type) → ℝ) =>
    μ.map E) hmap
  simp only [Measure.map_map E.measurable hmeas1, Measure.map_map E.measurable hmeas2,
    Function.comp_def] at hE
  have hE_apply (x : (↑(Finset.univ : Finset (Fin n)) : Type) → ℝ) (i : Fin n) :
      E x i = x (e.symm i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e x (e.symm i)
    simpa [E] using h
  have hsymm (i : Fin n) : (e.symm i).1 = i := by simp [e]
  have hcomp1 : (fun ω : Ω =>
      E (fun i : (↑Finset.univ : Finset (Fin n)) => X' i ω)) =
      fun (ω : Ω) (i : Fin n) => X (t i) ω := by
    funext ω i
    rw [hE_apply]
    simp [hsymm i, X']
  have hcomp2 : (fun ω' : Ω' =>
      E (fun i : (↑Finset.univ : Finset (Fin n)) => Y' i ω')) =
      fun (ω' : Ω') (i : Fin n) => Y (t i) ω' := by
    funext ω' i
    rw [hE_apply]
    simp [hsymm i, Y']
  rw [hcomp1, hcomp2] at hE
  exact hE

/-- Finite-dimensional law invariance of the scalar Brownian bridge under the child transform. -/
private theorem map_childTransform_bridge_grid {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) {n : ℕ} (t : Fin n → I) :
    (BrownianBridge.law : Measure C(I, ℝ)).map
        (fun f (i : Fin n) => childTransform a b f (t i)) =
      (BrownianBridge.law : Measure C(I, ℝ)).map
        (fun f (i : Fin n) => f (t i)) := by
  apply map_fin_eq_of_isGaussianProcess
    (X := fun u (f : C(I, ℝ)) => childTransform a b f u)
    (Y := fun u (f : C(I, ℝ)) => f u)
    (isGaussianProcess_childTransform_bridge ha hab hb)
    (BrownianBridge.isGaussianProcess_eval)
    (fun u => (ContinuousMap.measurable_eval u).comp (measurable_childTransform_fixed a b))
    (fun u => ContinuousMap.measurable_eval u)
    (fun u => by
      rw [integral_childTransform_bridge ha hab hb u, BrownianBridge.integral_eval u])
    (fun u w => by
      rw [covariance_childTransform_bridge ha hab hb u w, BrownianBridge.covariance_eval u w])
    t

/-- **L3, scalar bridge invariance.** The child transform preserves the law of the standard
Brownian bridge for `0 < a < b ≤ 1`. -/
theorem map_childTransform_bridge {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    (BrownianBridge.law : Measure C(I, ℝ)).map (childTransform a b) = BrownianBridge.law := by
  let μ₁ : Measure C(I, ℝ) := (BrownianBridge.law : Measure C(I, ℝ)).map (childTransform a b)
  let μ₂ : Measure C(I, ℝ) := BrownianBridge.law
  change μ₁ = μ₂
  have h₁ : ∀ᵐ f ∂μ₁, f 0 = 0 ∧ f 1 = 0 := by
    have hclosed : MeasurableSet {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 0} := by
      exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
        (isClosed_eq (continuous_eval_const 1) continuous_const) |>.measurableSet
    refine (ae_map_iff (measurable_childTransform_fixed a b).aemeasurable hclosed).mpr ?_
    filter_upwards [BrownianBridge.ae_endpoints] with f hf
    refine ⟨?_, ?_⟩
    · simp only [childTransform_apply_of_valid ha hab hb]
      rw [childTheta_zero ha hab hb]
      simp [hf.2]
    · simp only [childTransform_apply_of_valid ha hab hb]
      rw [childTheta_one ha hab hb]
      simp [hf.1]
  have h₂ : ∀ᵐ f ∂μ₂, f 0 = 0 ∧ f 1 = 0 := BrownianBridge.ae_endpoints
  have hgrid : ∀ (n : ℕ) (t : Fin (n + 1) → I), StrictMono t →
      (∀ i, 0 < t i ∧ t i < 1) →
      μ₁.map (fun f i => f (t i)) = μ₂.map (fun f i => f (t i)) := by
    intro n t _ _
    have hmeas_eval : Measurable (fun f : C(I, ℝ) => fun i : Fin (n + 1) => f (t i)) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i)
    rw [Measure.map_map hmeas_eval (measurable_childTransform_fixed a b)]
    exact map_childTransform_bridge_grid ha hab hb t
  exact BGW.ContinuumTrees.StandardBrownianExcursion.Rotation.eq_of_map_grid μ₁ μ₂ h₁ h₂ hgrid

/-- The child transform commutes with the radial construction from three scalar bridges. -/
private lemma childTransform_radialPath {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (q : Fin 3 → C(I, ℝ)) :
    childTransform a b (radialPath q) =
      radialPath (fun c => childTransform a b (q c)) := by
  apply ContinuousMap.ext
  intro u
  have hc : 0 ≤ childScale a b (u : ℝ) := (childScale_pos ha hab u).le
  simp only [childTransform_apply_of_valid ha hab hb, radialPath_apply]
  have hsq : (childScale a b (u : ℝ) *
        Real.sqrt (q 0 (childTheta a b u) ^ 2 + q 1 (childTheta a b u) ^ 2 +
          q 2 (childTheta a b u) ^ 2)) ^ 2 =
      (childScale a b (u : ℝ) * q 0 (childTheta a b u)) ^ 2 +
        (childScale a b (u : ℝ) * q 1 (childTheta a b u)) ^ 2 +
        (childScale a b (u : ℝ) * q 2 (childTheta a b u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnonneg : 0 ≤ childScale a b (u : ℝ) *
      Real.sqrt (q 0 (childTheta a b u) ^ 2 + q 1 (childTheta a b u) ^ 2 +
        q 2 (childTheta a b u) ^ 2) :=
    mul_nonneg hc (Real.sqrt_nonneg _)
  calc
    childScale a b (u : ℝ) *
        Real.sqrt (q 0 (childTheta a b u) ^ 2 + q 1 (childTheta a b u) ^ 2 +
          q 2 (childTheta a b u) ^ 2)
        = |childScale a b (u : ℝ) *
            Real.sqrt (q 0 (childTheta a b u) ^ 2 + q 1 (childTheta a b u) ^ 2 +
              q 2 (childTheta a b u) ^ 2)| := (abs_of_nonneg hnonneg).symm
    _ = Real.sqrt ((childScale a b (u : ℝ) *
            Real.sqrt (q 0 (childTheta a b u) ^ 2 + q 1 (childTheta a b u) ^ 2 +
              q 2 (childTheta a b u) ^ 2)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ = Real.sqrt ((childScale a b (u : ℝ) * q 0 (childTheta a b u)) ^ 2 +
          (childScale a b (u : ℝ) * q 1 (childTheta a b u)) ^ 2 +
          (childScale a b (u : ℝ) * q 2 (childTheta a b u)) ^ 2) := by rw [hsq]

/-- **L3, excursion invariance.** For `0 < a < b ≤ 1`, the child transform preserves the law of
the standard Brownian excursion. -/
theorem map_childTransform_excursionLaw {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    (excursionLaw : Measure C(I, ℝ)).map (childTransform a b) = excursionLaw := by
  have hbridge := map_childTransform_bridge ha hab hb
  have hmeas := measurable_childTransform_fixed a b
  have hpi : (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
        (fun q (c : Fin 3) => childTransform a b (q c)) =
      Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))) := by
    rw [Measure.pi_map_pi (μ := fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ)))
      (f := fun _ => childTransform a b) (fun _ => hmeas.aemeasurable)]
    congr 1
    funext c
    exact hbridge
  have hrad : (fun q : Fin 3 → C(I, ℝ) => childTransform a b (radialPath q)) =
      fun q => radialPath (fun c => childTransform a b (q c)) := by
    funext q
    exact childTransform_radialPath ha hab hb q
  have hmap_rad : Measurable (fun q : Fin 3 → C(I, ℝ) =>
      fun c : Fin 3 => childTransform a b (q c)) :=
    Measurable.of_eval fun c => hmeas.comp (measurable_pi_apply c)
  have hE : (excursionLaw : Measure C(I, ℝ)) =
      (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map radialPath := rfl
  calc
    (excursionLaw : Measure C(I, ℝ)).map (childTransform a b)
        = ((Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
            radialPath).map (childTransform a b) := by rw [hE]
    _ = (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
          (fun q => childTransform a b (radialPath q)) := by
          rw [Measure.map_map hmeas measurable_radialPath]
          simp only [Function.comp_def]
    _ = (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
          (fun q => radialPath (fun c => childTransform a b (q c))) := by rw [hrad]
    _ = ((Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
          (fun q (c : Fin 3) => childTransform a b (q c))).map radialPath := by
          rw [Measure.map_map measurable_radialPath hmap_rad]
          simp only [Function.comp_def]
    _ = ((Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
          radialPath) := by rw [hpi]
    _ = excursionLaw := by rw [hE]

/-! ## L4 — generic product-law lemma -/

/-- **L4, core product-law lemma.** If `(Z, (E_i))` has law `ν ⊗ E^{⊗ℕ}` and for `ν`-a.e. `z`
each `W_i(z, ·)` preserves `E`, then `(Z, (W_i(Z, E_i))_i)` has law `ν ⊗ E^{⊗ℕ}`. -/
theorem law_prod_map_child_of_hasLaw_prod
    {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ζ} [IsProbabilityMeasure ν]
    {E : Measure β} [IsProbabilityMeasure E]
    {Z : Ω → ζ} {Eseq : Ω → ℕ → β}
    (hZE : HasLaw (fun ω => (Z ω, Eseq ω))
      (ν.prod (Measure.infinitePi fun _ : ℕ => E)) μ)
    {W : ℕ → ζ → β → β}
    (hW : Measurable (f := fun p : ℕ × ζ × β => W p.1 p.2.1 p.2.2))
    (hWlaw : ∀ᵐ z ∂ν, ∀ i : ℕ, E.map (W i z) = E) :
    HasLaw (fun ω => (Z ω, fun i => W i (Z ω) (Eseq ω i)))
      (ν.prod (Measure.infinitePi fun _ : ℕ => E)) μ := by
  let P := Measure.infinitePi fun _ : ℕ => E
  let Φ : ζ × (ℕ → β) → ζ × (ℕ → β) := fun p => (p.1, fun i => W i p.1 (p.2 i))
  have hWi_joint (i : ℕ) : Measurable (fun p : ζ × β => W i p.1 p.2) :=
    hW.comp (f := fun p : ζ × β => (i, p.1, p.2))
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hΦ_meas : Measurable Φ := by
    apply Measurable.prodMk measurable_fst
    apply Measurable.of_eval
    intro i
    exact (hWi_joint i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hΦ_fixed (i : ℕ) (z : ζ) : Measurable (W i z) :=
    (hWi_joint i).comp (measurable_const.prodMk measurable_id)
  have hΦz_meas (z : ζ) :
      Measurable (fun x : ℕ → β => fun i => W i z (x i)) :=
    Measurable.of_eval fun i => (hΦ_fixed i z).comp (measurable_pi_apply i)
  have hΦ_map : ∀ᵐ z ∂ν, P.map (fun x : ℕ → β => fun i => W i z (x i)) = P := by
    filter_upwards [hWlaw] with z hz
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => E)
      (f := fun i (x : β) => W i z x) (fun i => hΦ_fixed i z)
    simpa [P, hz] using h
  have hΦ_pre : ∀ {t : Set (ℕ → β)}, MeasurableSet t → ∀ᵐ z ∂ν,
      P ((fun x : ℕ → β => fun i => W i z (x i)) ⁻¹' t) = P t := by
    intro t ht
    filter_upwards [hΦ_map] with z hz
    rw [← Measure.map_apply (hΦz_meas z) ht, hz]
  have hmap_eq : (ν.prod P).map Φ = ν.prod P := by
    apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply (hΦ_meas (hs.prod ht)),
      Measure.prod_apply (hs.prod ht)]
    have hfib : ∀ᵐ z ∂ν,
        P (Prod.mk z ⁻¹' (Φ ⁻¹' (s ×ˢ t))) = P (Prod.mk z ⁻¹' (s ×ˢ t)) := by
      filter_upwards [hΦ_pre (t := t) ht] with z hz
      by_cases hzs : z ∈ s
      · have h1 : Prod.mk z ⁻¹' (Φ ⁻¹' (s ×ˢ t)) =
            (fun x : ℕ → β => fun i => W i z (x i)) ⁻¹' t := by
          ext x
          simp only [Set.mem_preimage, Set.mem_prod, Φ]
          constructor
          · rintro ⟨_, hxt⟩; exact hxt
          · intro hxt; exact ⟨hzs, hxt⟩
        have h2 : Prod.mk z ⁻¹' (s ×ˢ t) = t := by
          ext x; simp [hzs]
        rw [h1, h2, hz]
      · have h1 : Prod.mk z ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by
          ext x; simp [Φ, hzs]
        have h2 : Prod.mk z ⁻¹' (s ×ˢ t) = ∅ := by
          ext x; simp [hzs]
        rw [h1, h2]
    exact lintegral_congr_ae hfib
  have hΦ_law : HasLaw Φ (ν.prod P) (ν.prod P) :=
    ⟨hΦ_meas.aemeasurable, hmap_eq⟩
  have hcomp := hΦ_law.comp hZE
  simpa [P, Φ, Function.comp_def] using hcomp

/-- **L4, product-law lemma with independent variables.** If `Z` has law `ν`, `Eseq` is an
independent `ℕ`-indexed sequence with law `E^{⊗ℕ}`, independent of `Z`, and each `W_i(z, ·)`
preserves `E` for `ν`-a.e. `z`, then `(Z, (W_i(Z, Eseq_i))_i)` has law `ν ⊗ E^{⊗ℕ}`. -/
theorem law_prod_map_child
    {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ζ} [IsProbabilityMeasure ν]
    {E : Measure β} [IsProbabilityMeasure E]
    {Z : Ω → ζ} {Eseq : Ω → ℕ → β}
    (hZ : HasLaw Z ν μ)
    (hE : HasLaw Eseq (Measure.infinitePi fun _ : ℕ => E) μ)
    (hIndep : IndepFun Z Eseq μ)
    {W : ℕ → ζ → β → β}
    (hW : Measurable (f := fun p : ℕ × ζ × β => W p.1 p.2.1 p.2.2))
    (hWlaw : ∀ᵐ z ∂ν, ∀ i : ℕ, E.map (W i z) = E) :
    HasLaw (fun ω => (Z ω, fun i => W i (Z ω) (Eseq ω i)))
      (ν.prod (Measure.infinitePi fun _ : ℕ => E)) μ :=
  law_prod_map_child_of_hasLaw_prod (IndepFun.hasLaw_prod hZ hE hIndep) hW hWlaw

/-- **L4, product-law lemma from i.i.d. coordinates.** Variant of `law_prod_map_child` taking
the individual laws and `iIndepFun` of the coordinates. -/
theorem law_prod_map_child_of_iIndepFun
    {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ζ} [IsProbabilityMeasure ν]
    {E : Measure β} [IsProbabilityMeasure E]
    {Z : Ω → ζ} {Eseq : Ω → ℕ → β}
    (hZ : HasLaw Z ν μ)
    (hE : ∀ i : ℕ, HasLaw (fun ω => Eseq ω i) E μ)
    (hIndepE : iIndepFun (fun i (ω : Ω) => Eseq ω i) μ)
    (hIndep : IndepFun Z Eseq μ)
    {W : ℕ → ζ → β → β}
    (hW : Measurable (f := fun p : ℕ × ζ × β => W p.1 p.2.1 p.2.2))
    (hWlaw : ∀ᵐ z ∂ν, ∀ i : ℕ, E.map (W i z) = E) :
    HasLaw (fun ω => (Z ω, fun i => W i (Z ω) (Eseq ω i)))
      (ν.prod (Measure.infinitePi fun _ : ℕ => E)) μ := by
  have hmeas : AEMeasurable (fun ω i => Eseq ω i) μ :=
    aemeasurable_pi_iff.mpr fun i => (hE i).aemeasurable
  have hEseq : HasLaw (fun ω i => Eseq ω i)
      (Measure.infinitePi fun _ : ℕ => E) μ :=
    iIndepFun.hasLaw_infinitePi (P := μ) (X := fun i ω => Eseq ω i)
      (μ := fun _ : ℕ => E) hE hIndepE hmeas
  exact law_prod_map_child hZ hEseq hIndep hW hWlaw

end AdditiveCoalescentCoupling.ExcursionContacts
