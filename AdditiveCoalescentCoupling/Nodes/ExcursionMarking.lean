module

public import AdditiveCoalescentCoupling.Nodes.Subordinator
public import AdditiveCoalescentCoupling.Nodes.ContactRegularity
public import AdditiveCoalescentCoupling.Nodes.ExcursionIntervals
public import AdditiveCoalescentCoupling.Defs.Source
public import BGW.StableTrees.MarkedExcursionsBasic
public import BGW.StableTrees.MarkedExcursionsMeasurable
public import BGW.StableTrees.MarkedExcursionsLifetime
public import BGW.StableTrees.MarkedExcursionsSupport
public import BGW.StableTrees.MarkedExcursionsMarkov
public import BGW.StableTrees.ExcursionMeasureBasic
public import BGW.StableTrees.ExcursionMeasureCounts
public import BGW.StableTrees.UnitExcursionLawBasic
public import BGW.StableTrees.UnitExcursionLawJoint
public import BGW.StableTrees.UnitExcursionLawLifetime
public import BGW.StableTrees.BrownianExcursion
public import BGW.StableTrees.StableLocalLaw
public import BGW.StableTrees.StableProcessBrownian
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.ContinuumTrees.BrownianD
public import BGW.Probability.NNReal
public import BGW.Probability.PoissonCharacterizationBasic
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Integration

/-!
# Normalized excursion marks, ground data and finite-window independent marking

This module proves route E2.1--E2.3 of the plan for Lemma 3.16 and Proposition 3.15:
the lifetime-normalized shape of the unit excursion measure, the ground point configuration
and its rational decoding, and the one-cell Poisson law with the law of the cell payload.
Finite-partition independence and the finite-window fresh-mark comparison are proved in a
separate module (E2b).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal NNRat Topology unitInterval

namespace AdditiveCoalescentCoupling

open BGW.Skorokhod BGW.StableTrees BGW.Probability

/-! ## E2.1 Normalized mark -/

/-- The measurable embedding `j : 𝒞 → D(1, ℝ)`, `j(e) = ofContinuous (√2 • e)`. -/
noncomputable def brownianEmbedding : C(I, ℝ) → D (1 : ℝ) ℝ :=
  fun e => ofContinuous (T := 1) (Real.sqrt 2 • e)

/-- Continuity of `brownianEmbedding`. -/
theorem continuous_brownianEmbedding : Continuous brownianEmbedding := by
  have hcont : Continuous (fun e : C(I, ℝ) =>
      ofContinuous (T := (1 : ℝ)) (Real.sqrt 2 • e)) :=
    (BGW.Skorokhod.lipschitzWith_one_ofContinuous (T := (1 : ℝ))).continuous.comp
      (continuous_id.const_smul (Real.sqrt 2))
  exact hcont

/-- The embedding `j` is injective. -/
theorem injective_brownianEmbedding : Function.Injective brownianEmbedding := by
  intro e₁ e₂ h
  ext u
  have h' := congrArg (fun g : D (1 : ℝ) ℝ => g u) h
  have hsq : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have h' : (Real.sqrt 2) * e₁ u = (Real.sqrt 2) * e₂ u := by
    simpa [brownianEmbedding, ofContinuous] using h'
  exact mul_left_cancel₀ hsq h'

/-- Measurability of `j`. -/
theorem measurable_brownianEmbedding : Measurable brownianEmbedding :=
  continuous_brownianEmbedding.measurable

/-- `j` is a measurable embedding. -/
theorem measurableEmbedding_brownianEmbedding : MeasurableEmbedding brownianEmbedding :=
  continuous_brownianEmbedding.measurableEmbedding injective_brownianEmbedding

/-- A measurable left inverse of `j`. -/
noncomputable def decodeBrownian : D (1 : ℝ) ℝ → C(I, ℝ) :=
  measurableEmbedding_brownianEmbedding.invFun

/-- `decodeBrownian` is measurable. -/
theorem measurable_decodeBrownian : Measurable decodeBrownian :=
  measurableEmbedding_brownianEmbedding.measurable_invFun

/-- `decodeBrownian` is a left inverse of `j`. -/
@[simp] theorem decodeBrownian_brownianEmbedding (e : C(I, ℝ)) :
    decodeBrownian (brownianEmbedding e) = e :=
  measurableEmbedding_brownianEmbedding.leftInverse_invFun e

/-- The normalized shape of an excursion: restrict its unit-lifetime normalization to `[0,1]`
and decode back to a continuous path. -/
noncomputable def normalizedShape (e : Excursion) : C(I, ℝ) :=
  decodeBrownian (excursionRestrict 1 (normalizeExc 2 e))

/-- Measurability of the normalized shape. -/
theorem measurable_normalizedShape : Measurable normalizedShape :=
  measurable_decodeBrownian.comp ((measurable_excursionRestrict 1).comp (measurable_normalizeExc 2))

/-- The normalized lifetime/shape map on excursions. -/
noncomputable def normalizedMark (e : Excursion) : Set.Ioi (0 : ℝ) × C(I, ℝ) :=
  (e.lifetimePos, normalizedShape e)

/-- Measurability of the normalized mark. -/
theorem measurable_normalizedMark : Measurable normalizedMark :=
  measurable_lifetimePos.prodMk measurable_normalizedShape

/-- The pushforward of the unit-excursion law by restriction to `[0,1]` is `levyExcLaw 2`. -/
theorem unitExcursionLaw_excursionRestrict :
    ((unitExcursionLaw 2 : ProbabilityMeasure Excursion) : Measure Excursion).map
        (excursionRestrict 1) =
      (levyExcLaw 2 : Measure (D (1 : ℝ) ℝ)) := rfl

/-- **E2.1 (measure form).** The joint law of the lifetime and the normalized shape under
`excursionMeasure 2` is `lifetimeLaw 2 ⊗ excursionLaw`. -/
theorem excursionMeasure_normalizedMark :
    (excursionMeasure 2).map normalizedMark =
      (lifetimeLaw 2).prod (excursionLaw : Measure C(I, ℝ)) := by
  have h2 : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  -- Step 1: factor `normalizedMark` through `shapeLifetime 2`.
  let f : Set.Ioi (0 : ℝ) × Excursion → Set.Ioi (0 : ℝ) × C(I, ℝ) :=
    fun p => (p.1, decodeBrownian (excursionRestrict 1 p.2))
  have hf : Measurable f :=
    measurable_fst.prodMk
      (measurable_decodeBrownian.comp ((measurable_excursionRestrict 1).comp measurable_snd))
  have hcomp : normalizedMark = f ∘ shapeLifetime 2 := by
    funext e
    rfl
  rw [hcomp, ← Measure.map_map hf (measurable_shapeLifetime 2),
    shapeLifetime_map_excursionMeasure h2]
  -- Step 2: push the product measure through `f = Prod.map id (decode ∘ restrict)`.
  let g : Excursion → D (1 : ℝ) ℝ := fun e => excursionRestrict 1 e
  have hg : Measurable g := measurable_excursionRestrict 1
  have hf_eq : f = Prod.map id (decodeBrownian ∘ g) := rfl
  rw [hf_eq, ← Measure.map_prod_map _ _ measurable_id (measurable_decodeBrownian.comp hg),
    Measure.map_id]
  congr 1
  -- Step 3: identify `(unitExcursionLaw 2).map (decode ∘ restrict)` with `excursionLaw`.
  rw [← Measure.map_map measurable_decodeBrownian hg]
  have hlevy : ((unitExcursionLaw 2 : ProbabilityMeasure Excursion) : Measure Excursion).map g =
      (levyExcLaw 2 : Measure (D (1 : ℝ) ℝ)) := rfl
  rw [hlevy]
  have hlevy2 : (levyExcLaw 2 : Measure (D (1 : ℝ) ℝ)) =
      (excursionLaw : Measure C(I, ℝ)).map brownianEmbedding := by
    rw [BGW.StableTrees.BrownianIdentification.levyExcLaw_two,
      ← BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge]
    rfl
  rw [hlevy2, Measure.map_map measurable_decodeBrownian measurable_brownianEmbedding]
  have hcomp' : decodeBrownian ∘ brownianEmbedding = id := by
    funext e; exact decodeBrownian_brownianEmbedding e
  rw [hcomp', Measure.map_id]

/-- Evaluation of the unit-lifetime normalization at a time `t`. -/
private lemma normalizeExc_path_apply (e : Excursion) (t : ℝ≥0) :
    (normalizeExc 2 e).path.1 t =
      ((e.lifetime : ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) * e.path.1 (t * e.lifetime) := by
  have hζ : ((e.lifetime : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr e.lifetime_pos.ne'
  change ((⟨((e.lifetime : ℝ≥0) : ℝ)⁻¹,
      inv_pos.mpr (NNReal.coe_pos.mpr e.lifetime_pos)⟩ : Set.Ioi (0 : ℝ)) : ℝ) ^ (1 / 2 : ℝ) *
        e.path.1 (t / Real.toNNReal (((e.lifetime : ℝ≥0) : ℝ)⁻¹)) =
      ((e.lifetime : ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) * e.path.1 (t * e.lifetime)
  have htoNN : Real.toNNReal (((e.lifetime : ℝ≥0) : ℝ)⁻¹) = e.lifetime⁻¹ := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (NNReal.coe_nonneg _))]
    norm_num
  rw [htoNN, div_inv_eq_mul, mul_comm t e.lifetime]
  congr 1
  rw [Real.inv_rpow (NNReal.coe_nonneg _), ← Real.rpow_neg (NNReal.coe_nonneg _)]

/-- The explicit normalized shape path `u ↦ e(ζ u)/√(2ζ)` of a continuous excursion. -/
private noncomputable def explicitNormalizedShape {e : Excursion} (hcont : Continuous e.path.1) :
    C(I, ℝ) where
  toFun u := e.path.1 (e.lifetime * ⟨(u : ℝ), u.2.1⟩) / Real.sqrt (2 * (e.lifetime : ℝ))
  continuous_toFun := by
    have hI : Continuous (fun u : I => (⟨(u : ℝ), u.2.1⟩ : ℝ≥0)) :=
      Continuous.subtype_mk continuous_subtype_val _
    have hmul : Continuous (fun u : I => e.lifetime * ⟨(u : ℝ), u.2.1⟩) :=
      continuous_const.mul hI
    exact (hcont.comp hmul).div_const _

/-- The continuous embedding `j` sends the explicit normalized shape to the restricted unit
normalization. -/
private lemma brownianEmbedding_explicitNormalizedShape {e : Excursion}
    (hcont : Continuous e.path.1) :
    brownianEmbedding (explicitNormalizedShape hcont) =
      excursionRestrict 1 (normalizeExc 2 e) := by
  have hζ : 0 < ((e.lifetime : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr e.lifetime_pos
  have hsq : Real.sqrt (2 * ((e.lifetime : ℝ≥0) : ℝ)) = Real.sqrt 2 * Real.sqrt (e.lifetime : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  ext u
  change Real.sqrt 2 * (e.path.1 (e.lifetime * ⟨(u : ℝ), u.2.1⟩) /
      Real.sqrt (2 * ((e.lifetime : ℝ≥0) : ℝ))) =
    (normalizeExc 2 e).path.1 (⟨(u : ℝ), u.2.1⟩ : ℝ≥0)
  rw [normalizeExc_path_apply e (⟨(u : ℝ), u.2.1⟩ : ℝ≥0)]
  have hfact : Real.sqrt 2 / Real.sqrt (2 * ((e.lifetime : ℝ≥0) : ℝ)) =
      ((e.lifetime : ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hsq, div_eq_mul_inv, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_mul]
    rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, Real.inv_rpow (NNReal.coe_nonneg _),
      ← Real.rpow_neg (NNReal.coe_nonneg _)]
  calc
    Real.sqrt 2 * (e.path.1 (e.lifetime * ⟨(u : ℝ), u.2.1⟩) /
        Real.sqrt (2 * ((e.lifetime : ℝ≥0) : ℝ)))
        = (Real.sqrt 2 / Real.sqrt (2 * ((e.lifetime : ℝ≥0) : ℝ))) *
            e.path.1 (e.lifetime * ⟨(u : ℝ), u.2.1⟩) := by ring
    _ = ((e.lifetime : ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) *
          e.path.1 (e.lifetime * ⟨(u : ℝ), u.2.1⟩) := by rw [hfact]
    _ = ((e.lifetime : ℝ≥0) : ℝ) ^ (-(1 / 2 : ℝ)) *
          e.path.1 (⟨(u : ℝ), u.2.1⟩ * e.lifetime) := by
      congr 1
      exact congrArg e.path.1 (mul_comm _ _)

/-- The normalized shape of a continuous excursion agrees with its explicit formula. -/
private lemma normalizedShape_eq_explicit {e : Excursion} (hcont : Continuous e.path.1) :
    normalizedShape e = explicitNormalizedShape hcont := by
  unfold normalizedShape
  rw [← brownianEmbedding_explicitNormalizedShape hcont, decodeBrownian_brownianEmbedding]

/-- The path of the jump excursion is continuous when the underlying path is continuous. -/
private lemma continuous_jumpExcursion_path {f : DLoc} (hcont : Continuous f.1) (x : ℝ≥0) :
    Continuous (jumpExcursion x f).path.1 := by
  unfold jumpExcursion
  by_cases h : cutValid (passageTimeMinus x f) (passageTime x f) f
  · have heq : (excursionCut (passageTimeMinus x f) (passageTime x f) f).path.1 =
        fun t : ℝ≥0 => f.1 (min (passageTimeMinus x f + t) (passageTime x f)) -
          f.1 (passageTimeMinus x f) := by
      funext t
      exact excursionCut_eval h t
    rw [heq]
    exact (hcont.comp (by fun_prop : Continuous fun t : ℝ≥0 =>
      min (passageTimeMinus x f + t) (passageTime x f))).sub continuous_const
  · rw [excursionCut_of_not_cutValid h]
    have hz : junkExcursion.path.1 = fun _ : ℝ≥0 => (0 : ℝ) := by
      funext t
      rfl
    rw [hz]
    exact continuous_const

/-- Evaluation of a valid jump excursion. -/
private lemma jumpExcursion_eval_eq {f : DLoc} {x : ℝ≥0}
    (hvalid : cutValid (passageTimeMinus x f) (passageTime x f) f)
    (hlife : (jumpExcursion x f).lifetime = passageTime x f - passageTimeMinus x f)
    (hcreep : f.1 (passageTime x f) = -(x : ℝ))
    (t : ℝ≥0) (ht : t ≤ (jumpExcursion x f).lifetime) :
    (jumpExcursion x f).path.1 t = f.1 (passageTimeMinus x f + t) + (x : ℝ) := by
  unfold jumpExcursion
  rw [excursionCut_eval hvalid]
  have hg : f.1 (passageTimeMinus x f) = -(x : ℝ) := by
    rw [← hvalid.2.1, hcreep]
  have hmin : min (passageTimeMinus x f + t) (passageTime x f) = passageTimeMinus x f + t := by
    apply min_eq_left
    calc passageTimeMinus x f + t ≤ passageTimeMinus x f + (jumpExcursion x f).lifetime := by
          gcongr
      _ = passageTime x f := by rw [hlife, add_tsub_cancel_of_le hvalid.1.le]
  rw [hmin, hg]
  ring

/-- **E2.1 (explicit passage-jump mark).** On a continuous path, at a valid passage jump `x`,
the normalized shape is the explicit rescaled excursion
`u ↦ (w(T_{x-} + ζ u) + x) / √(2 ζ)`. -/
theorem normalizedShape_jumpExcursion_eq {f : DLoc} (hcont : Continuous f.1) {x : ℝ≥0}
    (hvalid : cutValid (passageTimeMinus x f) (passageTime x f) f)
    (hlife : (jumpExcursion x f).lifetime = passageTime x f - passageTimeMinus x f)
    (hcreep : f.1 (passageTime x f) = -(x : ℝ)) (u : I) :
    normalizedShape (jumpExcursion x f) u =
      (f.1 (passageTimeMinus x f +
          (jumpExcursion x f).lifetime * ⟨(u : ℝ), u.2.1⟩) + (x : ℝ)) /
        Real.sqrt (2 * ((jumpExcursion x f).lifetime : ℝ)) := by
  have hcont_e : Continuous (jumpExcursion x f).path.1 := continuous_jumpExcursion_path hcont x
  rw [normalizedShape_eq_explicit hcont_e]
  change (jumpExcursion x f).path.1 ((jumpExcursion x f).lifetime * ⟨(u : ℝ), u.2.1⟩) /
      Real.sqrt (2 * ((jumpExcursion x f).lifetime : ℝ)) =
    (f.1 (passageTimeMinus x f + (jumpExcursion x f).lifetime * ⟨(u : ℝ), u.2.1⟩) + (x : ℝ)) /
      Real.sqrt (2 * ((jumpExcursion x f).lifetime : ℝ))
  have hu : (jumpExcursion x f).lifetime * ⟨(u : ℝ), u.2.1⟩ ≤ (jumpExcursion x f).lifetime := by
    calc (jumpExcursion x f).lifetime * ⟨(u : ℝ), u.2.1⟩
        ≤ (jumpExcursion x f).lifetime * 1 :=
          mul_le_mul_right (by exact_mod_cast u.2.2 : (⟨(u : ℝ), u.2.1⟩ : ℝ≥0) ≤ 1) _
      _ = (jumpExcursion x f).lifetime := mul_one _
  rw [jumpExcursion_eval_eq hvalid hlife hcreep _ hu]


/-! ## E2.2 Ground data, enumeration and finite windows -/

theorem theta_two : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num

/-- The measurable modification of the marked excursion point measure used throughout the
count and independence arguments. -/
noncomputable def measurableExcursionPointMeasure : DLoc → Measure (ℝ≥0 × Excursion) :=
  (aemeasurable_excursionPointMeasure (θ := 2) theta_two).mk

theorem measurable_measurableExcursionPointMeasure :
    Measurable measurableExcursionPointMeasure :=
  (aemeasurable_excursionPointMeasure (θ := 2) theta_two).measurable_mk

/-- **E2.2 (a.s. identification).** The measurable modification agrees almost surely with the
original marked excursion point measure. -/
theorem ae_measurableExcursionPointMeasure :
    measurableExcursionPointMeasure =ᵐ[(stableLocalLaw 2 : Measure DLoc)]
      excursionPointMeasure :=
  (aemeasurable_excursionPointMeasure (θ := 2) theta_two).ae_eq_mk.symm

/-- The ground point configuration `η f = ∑_{x ∈ J f} δ_{(x, ζ_x)}` on levels and lifetimes. -/
noncomputable def groundConfiguration (f : DLoc) : Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) :=
  (excursionPointMeasure f).map (fun p : ℝ≥0 × Excursion => (p.1, p.2.lifetimePos))

/-- The measurable modification of the ground point configuration. -/
noncomputable def groundConfigurationMod (f : DLoc) : Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) :=
  (measurableExcursionPointMeasure f).map (fun p : ℝ≥0 × Excursion => (p.1, p.2.lifetimePos))

private theorem measurable_groundMap :
    Measurable (fun p : ℝ≥0 × Excursion => (p.1, p.2.lifetimePos)) :=
  measurable_fst.prodMk (measurable_lifetimePos.comp measurable_snd)

theorem measurable_groundConfigurationMod : Measurable groundConfigurationMod :=
  (Measure.measurable_map _ measurable_groundMap).comp
    measurable_measurableExcursionPointMeasure

/-- **E2.2 (a.s. identification of the ground measure).** The measurable modification of the
ground configuration agrees almost surely with `groundConfiguration`. -/
theorem ae_groundConfigurationMod :
    groundConfigurationMod =ᵐ[(stableLocalLaw 2 : Measure DLoc)] groundConfiguration := by
  filter_upwards [ae_measurableExcursionPointMeasure] with f hf
  simp [groundConfigurationMod, groundConfiguration, hf]

/-- Counting-measure form of the ground configuration. -/
theorem groundConfiguration_apply {f : DLoc} (hf : (passageJumpSet f).Countable)
    {s : Set (ℝ≥0 × Set.Ioi (0 : ℝ))} (hs : MeasurableSet s) :
    groundConfiguration f s =
      ((({x ∈ passageJumpSet f | (x, (jumpExcursion x f).lifetimePos) ∈ s}).encard : ℕ∞) :
        ℝ≥0∞) := by
  rw [groundConfiguration, Measure.map_apply measurable_groundMap hs,
    excursionPointMeasure_apply hf (hs.preimage measurable_groundMap)]
  congr 1

/-- The lifetime-threshold subset of `Set.Ioi (0 : ℝ)`. -/
def lifetimeAbove (δ : ℝ≥0) : Set (Set.Ioi (0 : ℝ)) :=
  {u | (δ : ℝ) < (u : ℝ)}

theorem measurableSet_lifetimeAbove (δ : ℝ≥0) : MeasurableSet (lifetimeAbove δ) :=
  measurableSet_lt measurable_const measurable_subtype_coe

/-- The lifetime-threshold subset of `Excursion`. -/
def retainedExcursion (δ : ℝ≥0) : Set Excursion :=
  {e : Excursion | δ < e.lifetime}

theorem measurableSet_retainedExcursion (δ : ℝ≥0) :
    MeasurableSet (retainedExcursion δ) :=
  measurableSet_lt (α := ℝ≥0) measurable_const measurable_excursion_lifetime

theorem groundConfiguration_preimage_retained (f : DLoc) (K δ : ℝ≥0) :
    groundConfiguration f (Ioc 0 K ×ˢ lifetimeAbove δ) =
      excursionPointMeasure f (Ioc 0 K ×ˢ retainedExcursion δ) := by
  rw [groundConfiguration, Measure.map_apply measurable_groundMap
    (measurableSet_Ioc.prod (measurableSet_lifetimeAbove δ))]
  congr 1

/-- Deterministic finiteness of retained points in a bounded level window on a good passage
path. -/
theorem excursionPointMeasure_window_lt_top {f : DLoc} (hf : GoodPassagePath f)
    {K δ : ℝ≥0} (hδ : 0 < δ) :
    excursionPointMeasure f (Ioc 0 K ×ˢ retainedExcursion δ) < ⊤ := by
  classical
  by_cases hK : K = 0
  · subst K; simp
  · have hsumm : Summable (fun x : {x ∈ passageJumpSet f | x ≤ K} =>
        (jumpExcursion x f).lifetime) := by
      by_contra hns
      have hzero := tsum_eq_zero_of_not_summable hns
      have hpos : 0 < passageTime K f := by
        rw [← hf.passage_zero]
        exact hf.strictMono (pos_iff_ne_zero.mpr hK)
      rw [hf.lifetime_sum K, hzero] at hpos
      exact lt_irrefl 0 hpos
    have hsumENN : (passageTime K f : ℝ≥0∞) =
        ∑' x : {x ∈ passageJumpSet f | x ≤ K}, ((jumpExcursion x f).lifetime : ℝ≥0∞) := by
      rw [← ENNReal.coe_tsum hsumm, hf.lifetime_sum K]
    let S : Set ℝ≥0 := {x ∈ passageJumpSet f |
      (x, jumpExcursion x f) ∈ Ioc 0 K ×ˢ retainedExcursion δ}
    have hm : MeasurableSet (Ioc 0 K ×ˢ retainedExcursion δ) :=
      measurableSet_Ioc.prod (measurableSet_retainedExcursion δ)
    have hbound : (δ : ℝ≥0∞) * excursionPointMeasure f
        (Ioc 0 K ×ˢ retainedExcursion δ) ≤ (passageTime K f : ℝ≥0∞) := by
      rw [excursionPointMeasure_apply hf.jumpSet_countable hm, mul_comm,
        ← ENNReal.tsum_set_const S (δ : ℝ≥0∞), hsumENN]
      rw [tsum_subtype S (fun _ => (δ : ℝ≥0∞)),
        tsum_subtype {x ∈ passageJumpSet f | x ≤ K}
          (fun x => ((jumpExcursion x f).lifetime : ℝ≥0∞))]
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : x ∈ S
      · have hmem : x ∈ passageJumpSet f ∧ (0 < x ∧ x ≤ K) ∧
            δ < (jumpExcursion x f).lifetime := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem
          (show x ∈ {x ∈ passageJumpSet f | x ≤ K} from ⟨hmem.1, hmem.2.1.2⟩)]
        exact_mod_cast hmem.2.2.le
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    refine lt_top_iff_ne_top.mpr ?_
    intro hinf
    have hδ0 : (δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hδ.ne'
    rw [hinf, ENNReal.mul_top hδ0] at hbound
    exact (not_le_of_gt ENNReal.coe_lt_top) hbound

/-- **E2.2 (1).** Every bounded level window with lifetime threshold `δ > 0` contains
finitely many retained ground points. -/
theorem finite_ground_window {f : DLoc} (hf : GoodPassagePath f) {K δ : ℝ≥0} (hδ : 0 < δ) :
    groundConfiguration f (Ioc 0 K ×ˢ lifetimeAbove δ) < ⊤ := by
  rw [groundConfiguration_preimage_retained]
  exact excursionPointMeasure_window_lt_top hf hδ

/-- For a finite set `S` of levels and a point `x` of `S`, there is a positive distance
separating `x` from the other points of `S`. -/
private lemma exists_pos_le_dist_finite {x : ℝ≥0} {S : Set ℝ≥0} (hS : S.Finite) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ y ∈ S, y ≠ x → (ε : ℝ) ≤ |(y : ℝ) - (x : ℝ)| := by
  classical
  let F : Finset ℝ := (hS.toFinset.erase x).image (fun y : ℝ≥0 => |(y : ℝ) - (x : ℝ)|)
  by_cases hF : F = ∅
  · refine ⟨1, by positivity, ?_⟩
    intro y hy hyx
    exfalso
    apply Finset.notMem_empty (|(y : ℝ) - (x : ℝ)|)
    rw [← hF]
    exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hS.mem_toFinset.mpr hy⟩, rfl⟩
  · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
    let d : ℝ := F.min' hne
    have hdmem : d ∈ F := Finset.min'_mem F hne
    obtain ⟨a, ha, hda⟩ := Finset.mem_image.mp hdmem
    have hane : a ≠ x := (Finset.mem_erase.mp ha).1
    have hposR : 0 < |(a : ℝ) - (x : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hane))
    have hdpos : 0 < d := by rw [← hda]; exact hposR
    refine ⟨d.toNNReal, Real.toNNReal_pos.mpr hdpos, ?_⟩
    intro y hy hyx
    have hmemF : |(y : ℝ) - (x : ℝ)| ∈ F := Finset.mem_image.mpr
      ⟨y, Finset.mem_erase.mpr ⟨hyx, hS.mem_toFinset.mpr hy⟩, rfl⟩
    have hle : d ≤ |(y : ℝ) - (x : ℝ)| := Finset.min'_le F _ hmemF
    rw [Real.coe_toNNReal _ hdpos.le]
    exact hle

/-- Separation of a point of a finite set by a rational window: if `0 < x < K`, there are
nonnegative rationals `a, b` with `a < x ≤ b < K` and `(a, b] ∩ S = {x}`. -/
private lemma exists_rat_separating_window {x K : ℝ≥0} (hx0 : 0 < x) (hxK : x < K)
    {S : Set ℝ≥0} (hS : S.Finite) :
    ∃ a b : ℚ≥0, (a : ℝ≥0) < x ∧ x ≤ (b : ℝ≥0) ∧ (b : ℝ≥0) < K ∧
      ∀ y ∈ S, (a : ℝ≥0) < y → y ≤ (b : ℝ≥0) → y = x := by
  obtain ⟨ε, hεpos, hε⟩ := exists_pos_le_dist_finite (x := x) hS
  let ε' : ℝ≥0 := min ε (min (x / 2) ((K - x) / 2))
  have hxK' : 0 < K - x := tsub_pos_of_lt hxK
  have hε'pos : 0 < ε' := lt_min hεpos (lt_min (half_pos hx0) (half_pos hxK'))
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'x : ε' ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'K : ε' ≤ (K - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε'x_le : ε' ≤ x := hε'x.trans (NNReal.half_le_self x)
  have hxsub : 0 < x - ε' := by
    have hge : x / 2 ≤ x - ε' := by
      have h1 : x - x / 2 ≤ x - ε' := tsub_le_tsub_left hε'x x
      have h2 : x - x / 2 = x / 2 := by
        apply NNReal.eq
        rw [NNReal.coe_sub (NNReal.half_le_self x)]
        push_cast
        ring
      exact h2 ▸ h1
    exact lt_of_lt_of_le (half_pos hx0) hge
  obtain ⟨a, ha1, ha2⟩ := BGW.Probability.exists_nnrat_btwn (show x - ε' < x from
    tsub_lt_self hx0 hε'pos)
  obtain ⟨b, hb1, hb2⟩ := BGW.Probability.exists_nnrat_btwn (lt_add_of_pos_right x hε'pos)
  refine ⟨a, b, ha2, le_of_lt hb1, ?_, ?_⟩
  · have hxKb : x + ε' < K := by
      have h1 : x + ε' ≤ x + (K - x) / 2 := by
        calc x + ε' = ε' + x := add_comm _ _
          _ ≤ (K - x) / 2 + x := add_le_add_left hε'K x
          _ = x + (K - x) / 2 := add_comm _ _
      have h2 : x + (K - x) / 2 < K := by
        calc x + (K - x) / 2 = (K - x) / 2 + x := add_comm _ _
          _ < (K - x) + x := add_lt_add_left (half_lt_self hxK') x
          _ = x + (K - x) := add_comm _ _
          _ = K := add_tsub_cancel_of_le hxK.le
      exact lt_of_le_of_lt h1 h2
    exact lt_of_lt_of_le hb2 hxKb.le
  · intro y hy hy1 hy2
    by_contra hyx
    have hdist : (ε : ℝ) ≤ |(y : ℝ) - (x : ℝ)| := hε y hy hyx
    have ha1R : (x : ℝ) - (ε' : ℝ) < (a : ℝ) := by
      rw [← NNReal.coe_sub hε'x_le]
      exact_mod_cast ha1
    have hb2R : (b : ℝ) < (x : ℝ) + (ε' : ℝ) := by
      rw [← NNReal.coe_add]
      exact_mod_cast hb2
    have hax : (a : ℝ) < (x : ℝ) := by exact_mod_cast ha2
    have hxb : (x : ℝ) ≤ (b : ℝ) := le_of_lt (by exact_mod_cast hb1)
    have hy1R : (a : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hy2R : (y : ℝ) ≤ (b : ℝ) := by exact_mod_cast hy2
    have hle : (ε' : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε'le
    have hlt : |(y : ℝ) - (x : ℝ)| < (ε : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith
    exact not_lt_of_ge hdist hlt

/-- **E2.2 (2).** Every passage jump can be isolated by a rational level window and a rational
lifetime threshold. -/
theorem exists_isolating_window {f : DLoc} (hf : GoodPassagePath f) {x : ℝ≥0}
    (hx : x ∈ passageJumpSet f) :
    ∃ (a b δ : ℚ≥0), 0 < δ ∧ (a : ℝ≥0) < x ∧ x ≤ (b : ℝ≥0) ∧
      (δ : ℝ≥0) < (jumpExcursion x f).lifetime ∧
      ∀ y ∈ passageJumpSet f, (a : ℝ≥0) < y → y ≤ (b : ℝ≥0) →
        (δ : ℝ≥0) < (jumpExcursion y f).lifetime → y = x := by
  classical
  have hx0 : 0 < x := hx.1
  obtain ⟨δ, hδ0, hδlt⟩ := BGW.Probability.exists_nnrat_btwn
    (show (0 : ℝ≥0) < (jumpExcursion x f).lifetime from (jumpExcursion x f).lifetime_pos)
  have hδ0q : (0 : ℚ≥0) < δ := by exact_mod_cast hδ0
  let K : ℝ≥0 := x + 1
  have hxK : x < K := by simp [K]
  have hfin := excursionPointMeasure_window_lt_top hf (K := K) (δ := (δ : ℝ≥0))
    (by exact_mod_cast hδ0q)
  let S : Set ℝ≥0 := {y ∈ passageJumpSet f |
    (y, jumpExcursion y f) ∈ Ioc 0 K ×ˢ retainedExcursion (δ : ℝ≥0)}
  have hSfin : S.Finite := by
    apply Set.encard_lt_top_iff.mp
    have hmeas := hfin
    rw [excursionPointMeasure_apply hf.jumpSet_countable
      (measurableSet_Ioc.prod (measurableSet_retainedExcursion (δ : ℝ≥0)))] at hmeas
    by_contra hlt
    have htop : S.encard = ⊤ := eq_top_iff.mpr (not_lt.mp hlt)
    rw [htop, ENat.toENNReal_top] at hmeas
    exact (lt_irrefl ⊤) hmeas
  have hxS : x ∈ S := by
    simp only [S, mem_ofPred_eq, mem_prod, mem_Ioc, retainedExcursion]
    exact ⟨hx, ⟨hx0, hxK.le⟩, hδlt⟩
  obtain ⟨a, b, hax, hxb, hbK, hsep⟩ := exists_rat_separating_window hx0 hxK hSfin
  refine ⟨a, b, δ, hδ0q, hax, hxb, hδlt, ?_⟩
  intro y hyJ hay hyb hylt
  have hyS : y ∈ S := by
    simp only [S, mem_ofPred_eq, mem_prod, mem_Ioc, retainedExcursion]
    exact ⟨hyJ, ⟨hyJ.1, hyb.trans hbK.le⟩, hylt⟩
  exact hsep y hyS hay hyb

/-! ### Continuity of the index-two path and the good ground event -/

private theorem continuousAt_of_restrict_aux {f : DLoc} {t T : ℝ≥0} (htT : t < T)
    (h : ContinuousAt (DLoc.restrict T f)
      ⟨t, t.2, (show (t : ℝ) ≤ (T : ℝ) from htT.le)⟩) :
    ContinuousAt f.1 t := by
  let t' : Set.Icc (0 : ℝ) (T : ℝ) := ⟨t, t.2, htT.le⟩
  rw [Metric.continuousAt_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := h ε hε
  refine ⟨min δ ((T : ℝ) - (t : ℝ)), lt_min hδ (sub_pos.mpr htT), ?_⟩
  intro u hu
  have huδ : dist u t < δ := hu.trans_le (min_le_left _ _)
  have huTdist : dist u t < (T : ℝ) - (t : ℝ) := hu.trans_le (min_le_right _ _)
  have huT : u < T := by
    have hu_abs : |(u : ℝ) - (t : ℝ)| < (T : ℝ) - (t : ℝ) := by
      simpa only [NNReal.dist_eq, Real.dist_eq] using huTdist
    have huT' : (u : ℝ) < (T : ℝ) := by
      have hh := (abs_lt.mp hu_abs).2
      linarith
    exact_mod_cast huT'
  let u' : Set.Icc (0 : ℝ) (T : ℝ) := ⟨u, u.2, huT.le⟩
  have hu' : dist u' t' < δ := by
    simpa [u', t', Subtype.dist_eq, NNReal.dist_eq, Real.dist_eq] using huδ
  exact hδf hu'

/-- Almost surely, the index-two stable local path is continuous. -/
theorem ae_continuous_stableLocalLaw_two :
    ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), Continuous f.1 := by
  have hrestrict : ∀ n : ℕ, ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc),
      Continuous (DLoc.restrict ((n : ℝ≥0) + 1) f) := by
    intro n
    have hT : 0 < ((n : ℝ≥0) + 1 : ℝ≥0) := by positivity
    have h := ae_mem_range_ofContinuous_stableProcessLaw_two
      (show (0 : ℝ) < (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) from by exact_mod_cast hT)
    rw [← map_restrict_stableLocalLaw theta_two (by exact_mod_cast hT)] at h
    have h' := ae_of_ae_map (DLoc.measurable_restrict _).aemeasurable h
    filter_upwards [h'] with f hf
    obtain ⟨g, hg⟩ := hf
    rw [← hg]
    exact g.continuous
  filter_upwards [ae_all_iff.mpr hrestrict] with f hf
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  have ht : t < (n : ℝ≥0) + 1 := by
    have hnt : t < (n : ℝ≥0) := by exact_mod_cast hn
    exact hnt.trans_le (le_add_right le_rfl)
  exact continuousAt_of_restrict_aux ht (hf n).continuousAt

/-- The simultaneous good event for the ground passage process: a good passage path, a
continuous path, and valid jump excursions with lifetime `T_x - T_{x-}` and explicit pulled-back
path. -/
structure GoodGroundPath (f : DLoc) : Prop extends GoodPassagePath f where
  continuous : Continuous f.1
  jump_cutValid : ∀ x ∈ passageJumpSet f,
    cutValid (passageTimeMinus x f) (passageTime x f) f
  jump_lifetime : ∀ x ∈ passageJumpSet f,
    (jumpExcursion x f).lifetime = passageTime x f - passageTimeMinus x f
  jump_eval : ∀ x ∈ passageJumpSet f, ∀ t : ℝ≥0,
    (jumpExcursion x f).path.1 t =
      (reflectedFrom 0 f).1 (min (passageTimeMinus x f + t) (passageTime x f))

/-- The good ground event holds almost surely under `stableLocalLaw 2`. -/
theorem ae_goodGroundPath :
    ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), GoodGroundPath f := by
  filter_upwards [ae_goodPassagePath, ae_continuous_stableLocalLaw_two,
    ae_jumpExcursion_spec theta_two] with f hf hcont hspec
  exact
    { toGoodPassagePath := hf
      continuous := hcont
      jump_cutValid := fun x hx => (hspec x hx).1
      jump_lifetime := fun x hx => (hspec x hx).2.1
      jump_eval := fun x hx => (hspec x hx).2.2 }

/-! ### Rational reconstruction of the passage skeleton -/

/-- The rational passage skeleton: passage times at nonnegative rational levels. -/
noncomputable def rationalPassageSkeleton (f : DLoc) : ℚ≥0 → ℝ≥0 :=
  fun q => passageTime (q : ℝ≥0) f

/-- Passage times of a good path are determined by their values at rational levels. -/
theorem passageTime_eq_iInf_rat {f : DLoc} (hf : GoodPassagePath f) (x : ℝ≥0) :
    (passageTime x f : ℝ) =
      ⨅ q : {q : ℚ≥0 // x < (q : ℝ≥0)}, (passageTime (q : ℝ≥0) f : ℝ) := by
  have hne : Nonempty {q : ℚ≥0 // x < (q : ℝ≥0)} := by
    obtain ⟨q, hxq, _⟩ := BGW.Probability.exists_nnrat_btwn
      (show x < x + 1 from lt_add_of_pos_right x one_pos)
    exact ⟨⟨q, hxq⟩⟩
  have := hne
  apply le_antisymm
  · refine le_ciInf fun q => ?_
    exact_mod_cast hf.strictMono.monotone q.2.le
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδpos, hδball⟩ :=
      Metric.continuousWithinAt_iff.mp (hf.cadlag.isRightContinuous x) ε hε
    let δnn : ℝ≥0 := Real.toNNReal δ
    have hδnnpos : 0 < δnn := Real.toNNReal_pos.mpr hδpos
    have hδnn_coe : (δnn : ℝ) = δ := Real.coe_toNNReal _ hδpos.le
    have hright : ∀ y : ℝ≥0, x < y → y < x + δnn →
        (passageTime y f : ℝ) < (passageTime x f : ℝ) + ε := by
      intro y hxy hyδ
      have hmem : y ∈ Set.Ioi x := hxy
      have hdist : dist y x < δ := by
        rw [NNReal.dist_eq]
        have h' : (y : ℝ) < (x : ℝ) + (δnn : ℝ) := by exact_mod_cast hyδ
        rw [hδnn_coe] at h'
        rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hxy))]
        linarith
      have hdy := hδball hmem hdist
      have hmono : passageTime x f ≤ passageTime y f := hf.strictMono.monotone hxy.le
      have hsub : (passageTime y f : ℝ) - (passageTime x f : ℝ) < ε := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmono))] at hdy
        exact hdy
      linarith
    obtain ⟨q, hxq, hqδ⟩ := BGW.Probability.exists_nnrat_btwn
      (show x < x + δnn from lt_add_of_pos_right x hδnnpos)
    have hbdd : BddBelow (Set.range (fun q : {q : ℚ≥0 // x < (q : ℝ≥0)} =>
        (passageTime (q : ℝ≥0) f : ℝ))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact_mod_cast (bot_le : (0 : ℝ≥0) ≤ passageTime (q : ℝ≥0) f)
    have hle : (⨅ q : {q : ℚ≥0 // x < (q : ℝ≥0)}, (passageTime (q : ℝ≥0) f : ℝ)) ≤
        (passageTime (q : ℝ≥0) f : ℝ) := ciInf_le hbdd ⟨q, hxq⟩
    have hright' := hright q hxq hqδ
    linarith

/-- Left limits of passage times on a good path are determined by rational passage levels. -/
theorem passageTimeMinus_eq_iSup_rat {f : DLoc} (hf : GoodPassagePath f) {x : ℝ≥0} (hx : 0 < x) :
    (passageTimeMinus x f : ℝ) =
      ⨆ q : {q : ℚ≥0 // (q : ℝ≥0) < x}, (passageTime (q : ℝ≥0) f : ℝ) := by
  have hne : Nonempty {q : ℚ≥0 // (q : ℝ≥0) < x} := by
    obtain ⟨q, _, hqx⟩ := BGW.Probability.exists_nnrat_btwn hx
    exact ⟨⟨q, hqx⟩⟩
  have := hne
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
  have hlim : Tendsto (fun t : ℝ≥0 => (passageTime t f : ℝ)) (𝓝[<] x)
      (𝓝 ((passageTimeMinus x f : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp (hf.tendsto_left x hx)
  have hle (q : {q : ℚ≥0 // (q : ℝ≥0) < x}) :
      (passageTime (q : ℝ≥0) f : ℝ) ≤ (passageTimeMinus x f : ℝ) := by
    apply ge_of_tendsto hlim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds q.2)] with t ht
    exact_mod_cast hf.strictMono.monotone ht.le
  have hbdd : BddAbove (Set.range (fun q : {q : ℚ≥0 // (q : ℝ≥0) < x} =>
      (passageTime (q : ℝ≥0) f : ℝ))) :=
    ⟨(passageTimeMinus x f : ℝ), by rintro _ ⟨q, rfl⟩; exact hle q⟩
  apply le_antisymm
  · apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨q, htq, hqx⟩ := BGW.Probability.exists_nnrat_btwn ht
    have hle' : (passageTime t f : ℝ) ≤ (passageTime (q : ℝ≥0) f : ℝ) := by
      exact_mod_cast hf.strictMono.monotone htq.le
    exact hle'.trans (le_ciSup hbdd (⟨q, hqx⟩ : {q : ℚ≥0 // (q : ℝ≥0) < x}))
  · exact ciSup_le hle

/-- The contact score attached to a passage jump level `x`: `ζ_x / ((1 + T_{x-})(1 + T_x))`. -/
noncomputable def passageScore (f : DLoc) (x : ℝ≥0) : ℝ :=
  ((passageTime x f : ℝ) - (passageTimeMinus x f : ℝ)) /
    ((1 + (passageTimeMinus x f : ℝ)) * (1 + (passageTime x f : ℝ)))

/-- **E2.2 (3).** The rational passage skeleton determines the full passage process, its left
limits, the passage jump set, the lifetimes of the jumps, and the contact scores and complete
tie-broken ranking. -/
theorem rationalPassageSkeleton_determines {f g : DLoc} (hf : GoodGroundPath f)
    (hg : GoodGroundPath g)
    (hT : ∀ q : ℚ≥0, passageTime (q : ℝ≥0) f = passageTime (q : ℝ≥0) g) :
    (∀ x : ℝ≥0, passageTime x f = passageTime x g) ∧
    (∀ x : ℝ≥0, 0 < x → passageTimeMinus x f = passageTimeMinus x g) ∧
    passageJumpSet f = passageJumpSet g ∧
    (∀ x ∈ passageJumpSet f,
      (jumpExcursion x f).lifetime = (jumpExcursion x g).lifetime) ∧
    (∀ x : ℝ≥0, passageScore f x = passageScore g x) ∧
    canonicalZ f = canonicalZ g ∧
    (∀ t : ℝ≥0, jumpSize (canonicalZ f) t = jumpSize (canonicalZ g) t) ∧
    (∀ i : ℕ, jumpTime (canonicalZ f) i = jumpTime (canonicalZ g) i) := by
  have hTreal : ∀ x : ℝ≥0, (passageTime x f : ℝ) = (passageTime x g : ℝ) := by
    intro x
    rw [passageTime_eq_iInf_rat hf.toGoodPassagePath x,
      passageTime_eq_iInf_rat hg.toGoodPassagePath x]
    congr 1
    funext q
    simp only [hT q]
  have hTminus : ∀ x : ℝ≥0, 0 < x → passageTimeMinus x f = passageTimeMinus x g := by
    intro x hx
    apply NNReal.coe_injective
    rw [passageTimeMinus_eq_iSup_rat hf.toGoodPassagePath hx,
      passageTimeMinus_eq_iSup_rat hg.toGoodPassagePath hx]
    congr 1
    funext q
    simp only [hT q]
  have hTeq : ∀ x : ℝ≥0, passageTime x f = passageTime x g := by
    intro x
    exact NNReal.coe_injective (hTreal x)
  have hJ : passageJumpSet f = passageJumpSet g := by
    ext x
    simp only [passageJumpSet, mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, hlt⟩
      refine ⟨hx0, ?_⟩
      rw [← hTminus x hx0, ← hTeq x]
      exact hlt
    · rintro ⟨hx0, hlt⟩
      refine ⟨hx0, ?_⟩
      rw [hTminus x hx0, hTeq x]
      exact hlt
  have hlife : ∀ x ∈ passageJumpSet f,
      (jumpExcursion x f).lifetime = (jumpExcursion x g).lifetime := by
    intro x hx
    rw [hf.jump_lifetime x hx, hg.jump_lifetime x (hJ ▸ hx), hTeq x, hTminus x hx.1]
  have hTminus_all : ∀ x : ℝ≥0, passageTimeMinus x f = passageTimeMinus x g := by
    intro x
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ x) with hx | hx
    · rw [← hx]; simp [passageTimeMinus]
    · exact hTminus x hx
  have hscore : ∀ x : ℝ≥0, passageScore f x = passageScore g x := by
    intro x
    unfold passageScore
    rw [hTreal x, hTminus_all x]
  have hZ : canonicalZ f = canonicalZ g := by
    funext t
    simp only [canonicalZ, canonicalS]
    rw [hTeq]
  refine ⟨hTeq, hTminus, hJ, hlife, hscore, hZ, ?_, ?_⟩
  · intro t
    rw [hZ]
  · intro i
    rw [hZ]

/-! ### Ground hit events and the passage-time decoder -/

/-- The ground hit event `H(a,b,δ)`: there is a passage jump in `(a,b]` of lifetime `> δ`. -/
def groundHit (f : DLoc) (a b δ : ℚ≥0) : Prop :=
  ∃ x ∈ passageJumpSet f, (a : ℝ≥0) < x ∧ x ≤ (b : ℝ≥0) ∧
    (δ : ℝ≥0) < (jumpExcursion x f).lifetime

/-- The measurable ground hit event attached to the measurable modification. -/
def groundHitMod (a b δ : ℚ≥0) (f : DLoc) : Prop :=
  0 < groundConfigurationMod f (Ioc (a : ℝ≥0) (b : ℝ≥0) ×ˢ lifetimeAbove (δ : ℝ≥0))

theorem measurableSet_groundHitMod (a b δ : ℚ≥0) :
    MeasurableSet {f : DLoc | groundHitMod a b δ f} := by
  unfold groundHitMod
  exact measurableSet_lt measurable_const
    ((Measure.measurable_coe (measurableSet_Ioc.prod
      (measurableSet_lifetimeAbove (δ : ℝ≥0)))).comp measurable_groundConfigurationMod)

/-- The ground hit event is equivalent to nonvanishing of the ground configuration. -/
theorem groundHit_iff_groundConfiguration_ne_zero {f : DLoc} (hf : GoodPassagePath f)
    (a b δ : ℚ≥0) :
    groundHit f a b δ ↔
      groundConfiguration f (Ioc (a : ℝ≥0) (b : ℝ≥0) ×ˢ lifetimeAbove (δ : ℝ≥0)) ≠ 0 := by
  rw [groundConfiguration_apply hf.jumpSet_countable
    (measurableSet_Ioc.prod (measurableSet_lifetimeAbove (δ : ℝ≥0)))]
  let S : Set ℝ≥0 := {x | x ∈ passageJumpSet f ∧
    (x, (jumpExcursion x f).lifetimePos) ∈
      Ioc (a : ℝ≥0) (b : ℝ≥0) ×ˢ lifetimeAbove (δ : ℝ≥0)}
  have hS : S =
      {x | x ∈ passageJumpSet f ∧ (a : ℝ≥0) < x ∧ x ≤ (b : ℝ≥0) ∧
        (δ : ℝ≥0) < (jumpExcursion x f).lifetime} := by
    ext x
    simp only [S, mem_ofPred_eq, mem_prod, mem_Ioc, lifetimeAbove, Excursion.lifetimePos]
    constructor
    · rintro ⟨hx, ⟨hax, hxb⟩, hδlt⟩
      exact ⟨hx, hax, hxb, by exact_mod_cast hδlt⟩
    · rintro ⟨hx, hax, hxb, hδlt⟩
      exact ⟨hx, ⟨hax, hxb⟩, by exact_mod_cast hδlt⟩
  have hmass : (((S.encard : ℕ∞) : ℝ≥0∞) ≠ 0) ↔ S.Nonempty := by
    rw [ne_eq, ENat.toENNReal_eq_zero, Set.encard_eq_zero]
    exact Set.nonempty_iff_ne_empty.symm
  rw [hmass, hS]
  constructor
  · rintro ⟨x, hx, hax, hxb, hδlt⟩
    exact ⟨x, ⟨hx, hax, hxb, hδlt⟩⟩
  · rintro ⟨x, hx, hax, hxb, hδlt⟩
    exact ⟨x, hx, hax, hxb, hδlt⟩

/-- Pointwise form of the ground hit event used by the measurable version. -/
theorem ae_groundHit_iff_groundHitMod {f : DLoc} (hf : GoodPassagePath f)
    (hmod : groundConfigurationMod f = groundConfiguration f) (a b δ : ℚ≥0) :
    groundHit f a b δ ↔ groundHitMod a b δ f := by
  rw [groundHit_iff_groundConfiguration_ne_zero hf a b δ, groundHitMod, hmod]
  exact (pos_iff_ne_zero).symm

/-- The ground code: the family of true hit events at nonnegative rationals. -/
def groundCode (f : DLoc) : ℚ≥0 × ℚ≥0 × ℚ≥0 → Prop :=
  fun q => groundHit f q.1 q.2.1 q.2.2

/-- The measurable ground code attached to the measurable modification. -/
def groundCodeMod (f : DLoc) : ℚ≥0 × ℚ≥0 × ℚ≥0 → Prop :=
  fun q => groundHitMod q.1 q.2.1 q.2.2 f

theorem measurable_groundCodeMod : Measurable groundCodeMod := by
  rw [measurable_pi_iff]
  intro q
  apply measurable_to_prop
  simpa [groundCodeMod] using measurableSet_groundHitMod q.1 q.2.1 q.2.2

/-- Rational window around a point of a finite set, with the right endpoint bounded by a
prescribed rational `K`. -/
private lemma exists_rat_window_at_endpoint {x : ℝ≥0} {K : ℚ≥0} (hx0 : 0 < x)
    (hxK : x ≤ (K : ℝ≥0)) {S : Set ℝ≥0} (hS : S.Finite) :
    ∃ a b : ℚ≥0, (a : ℝ≥0) < x ∧ x ≤ (b : ℝ≥0) ∧ (b : ℝ≥0) ≤ (K : ℝ≥0) ∧
      ∀ y ∈ S, (a : ℝ≥0) < y → y ≤ (b : ℝ≥0) → y = x := by
  by_cases hxK' : x < (K : ℝ≥0)
  · obtain ⟨a, b, hax, hxb, hbK, hsep⟩ :=
      exists_rat_separating_window hx0 hxK' hS
    exact ⟨a, b, hax, hxb, hbK.le, hsep⟩
  · have hxKeq : x = (K : ℝ≥0) := le_antisymm hxK (le_of_not_gt hxK')
    obtain ⟨ε, hεpos, hε⟩ := exists_pos_le_dist_finite (x := x) hS
    let ε' : ℝ≥0 := min ε (x / 2)
    have hε'pos : 0 < ε' := lt_min hεpos (half_pos hx0)
    have hε'le : ε' ≤ ε := min_le_left _ _
    have hε'x : ε' ≤ x / 2 := min_le_right _ _
    have hε'x_le : ε' ≤ x := hε'x.trans (NNReal.half_le_self x)
    obtain ⟨a, ha1, ha2⟩ := BGW.Probability.exists_nnrat_btwn
      (show x - ε' < x from tsub_lt_self hx0 hε'pos)
    refine ⟨a, K, ha2, ?_, le_rfl, ?_⟩
    · rw [hxKeq]
    · intro y hy hay hyb
      by_contra hyx
      have hdist : (ε : ℝ) ≤ |(y : ℝ) - (x : ℝ)| := hε y hy hyx
      have ha1R : (x : ℝ) - (ε' : ℝ) < (a : ℝ) := by
        rw [← NNReal.coe_sub hε'x_le]
        exact_mod_cast ha1
      have hax : (a : ℝ) < (x : ℝ) := by exact_mod_cast ha2
      have hy1R : (a : ℝ) < (y : ℝ) := by exact_mod_cast hay
      have hy2R : (y : ℝ) ≤ (x : ℝ) := by
        have h' : (y : ℝ) ≤ (K : ℝ≥0) := by exact_mod_cast hyb
        rwa [← hxKeq] at h'
      have hle : (ε' : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε'le
      have hlt : |(y : ℝ) - (x : ℝ)| < (ε : ℝ) := by
        rw [abs_lt]
        constructor <;> linarith
      exact not_lt_of_ge hdist hlt

/-- Isolation of a passage jump at a prescribed rational lifetime threshold and inside a
prescribed rational level bound. -/
theorem exists_isolating_window_at {f : DLoc} (hf : GoodPassagePath f) {x : ℝ≥0}
    (hx : x ∈ passageJumpSet f) (K : ℚ≥0) (hxK : x ≤ (K : ℝ≥0))
    {δ : ℚ≥0} (hδ : 0 < δ) (hδlt : (δ : ℝ≥0) < (jumpExcursion x f).lifetime) :
    ∃ (a b : ℚ≥0), (a : ℝ≥0) < x ∧ x ≤ (b : ℝ≥0) ∧ (b : ℝ≥0) ≤ (K : ℝ≥0) ∧
      ∀ y ∈ passageJumpSet f, (a : ℝ≥0) < y → y ≤ (b : ℝ≥0) →
        (δ : ℝ≥0) < (jumpExcursion y f).lifetime → y = x := by
  classical
  have hfin := excursionPointMeasure_window_lt_top hf (K := (K : ℝ≥0)) (δ := (δ : ℝ≥0))
    (by exact_mod_cast hδ)
  let S : Set ℝ≥0 := {y ∈ passageJumpSet f |
    (y, jumpExcursion y f) ∈ Ioc 0 (K : ℝ≥0) ×ˢ retainedExcursion (δ : ℝ≥0)}
  have hSfin : S.Finite := by
    apply Set.encard_lt_top_iff.mp
    have hmeas := hfin
    rw [excursionPointMeasure_apply hf.jumpSet_countable
      (measurableSet_Ioc.prod (measurableSet_retainedExcursion (δ : ℝ≥0)))] at hmeas
    by_contra hlt
    have htop : S.encard = ⊤ := eq_top_iff.mpr (not_lt.mp hlt)
    rw [htop, ENat.toENNReal_top] at hmeas
    exact (lt_irrefl ⊤) hmeas
  have hxS : x ∈ S := by
    simp only [S, mem_ofPred_eq, mem_prod, mem_Ioc, retainedExcursion]
    exact ⟨hx, ⟨hx.1, hxK⟩, hδlt⟩
  obtain ⟨a, b, hax, hxb, hbK, hsep⟩ :=
    exists_rat_window_at_endpoint hx.1 hxK hSfin
  refine ⟨a, b, hax, hxb, hbK, ?_⟩
  intro y hyJ hay hyb hylt
  apply hsep y _ hay hyb
  simp only [S, mem_ofPred_eq, mem_prod, mem_Ioc, retainedExcursion]
  exact ⟨hyJ, ⟨hyJ.1, hyb.trans hbK⟩, hylt⟩

private lemma exists_disjoint_rat_windows {S : Finset ℝ≥0} {K : ℚ≥0}
    (hS : ∀ x ∈ S, 0 < x ∧ x ≤ (K : ℝ≥0)) :
    ∃ a b : ℝ≥0 → ℚ≥0,
      (∀ x ∈ S, (a x : ℝ≥0) < x ∧ x ≤ (b x : ℝ≥0) ∧ (b x : ℝ≥0) ≤ (K : ℝ≥0)) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        Disjoint (Ioc (a x : ℝ≥0) (b x : ℝ≥0)) (Ioc (a y : ℝ≥0) (b y : ℝ≥0))) := by
  classical
  let ε : ℝ≥0 → ℝ≥0 := fun x =>
    if hx : x ∈ S then (exists_pos_le_dist_finite (x := x) S.finite_toSet).choose else 1
  have hε : ∀ x ∈ S, 0 < ε x ∧ ∀ y ∈ S, y ≠ x →
      (ε x : ℝ) ≤ |(y : ℝ) - (x : ℝ)| := by
    intro x hx
    dsimp [ε]
    rw [ite_eq_left hx]
    exact (exists_pos_le_dist_finite (x := x) S.finite_toSet).choose_spec
  let r : ℝ≥0 → ℝ≥0 := fun x =>
    if hx : x ∈ S then
      min (min (ε x / 4) (x / 2))
        (if x < (K : ℝ≥0) then ((K : ℝ≥0) - x) / 2 else x / 2)
    else 1
  have hr_pos : ∀ x ∈ S, 0 < r x := by
    intro x hx
    dsimp [r]
    rw [ite_eq_left hx]
    have hx0 := (hS x hx).1
    have hε0 := (hε x hx).1
    have h3 : 0 < (if x < (K : ℝ≥0) then ((K : ℝ≥0) - x) / 2 else x / 2) := by
      by_cases hxK : x < (K : ℝ≥0)
      · rw [ite_eq_left hxK]; exact half_pos (tsub_pos_of_lt hxK)
      · rw [ite_eq_right hxK]; exact half_pos hx0
    refine lt_min (lt_min (by positivity) (half_pos hx0)) h3
  have hr_le_ε : ∀ x ∈ S, r x ≤ ε x / 4 := by
    intro x hx
    dsimp [r]
    rw [ite_eq_left hx]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_x : ∀ x ∈ S, r x ≤ x / 2 := by
    intro x hx
    dsimp [r]
    rw [ite_eq_left hx]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_K : ∀ x ∈ S, x < (K : ℝ≥0) → r x ≤ ((K : ℝ≥0) - x) / 2 := by
    intro x hx hxK
    dsimp [r]
    rw [ite_eq_left hx]
    have h3 := min_le_right (min (ε x / 4) (x / 2))
      (if x < (K : ℝ≥0) then ((K : ℝ≥0) - x) / 2 else x / 2)
    simp [ite_eq_left hxK]
  -- pick rationals for each x in S
  have hchoice : ∀ x : ℝ≥0, x ∈ S → ∃ qa : ℚ≥0, ∃ qb : ℚ≥0,
      (x : ℝ) - (r x : ℝ) < (qa : ℝ) ∧ (qa : ℝ) < (x : ℝ) ∧
      (if x < (K : ℝ≥0) then (x : ℝ) ≤ (qb : ℝ) ∧ (qb : ℝ) < (x : ℝ) + (r x : ℝ)
        else (qb : ℚ≥0) = K) := by
    intro x hx
    have hx0 := (hS x hx).1
    have hrx := hr_pos x hx
    have hxa : (x : ℝ) - (r x : ℝ) < (x : ℝ) := by
      have : (0 : ℝ) < (r x : ℝ) := by exact_mod_cast hrx
      linarith
    obtain ⟨qa, hqa1, hqa2⟩ := exists_rat_btwn hxa
    have hqa_pos : (0 : ℝ) < (qa : ℝ) := by
      have hrle : (r x : ℝ) ≤ (x : ℝ) / 2 := by exact_mod_cast hr_le_x x hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
      linarith
    let qa' : ℚ≥0 := ⟨qa, by exact_mod_cast hqa_pos.le⟩
    by_cases hxK : x < (K : ℝ≥0)
    · have hxb : (x : ℝ) < (x : ℝ) + (r x : ℝ) := by
        have : (0 : ℝ) < (r x : ℝ) := by exact_mod_cast hrx
        linarith
      obtain ⟨qb, hqb1, hqb2⟩ := exists_rat_btwn hxb
      have hqb_pos : (0 : ℝ) < (qb : ℝ) := by
        have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
        linarith
      let qb' : ℚ≥0 := ⟨qb, by exact_mod_cast hqb_pos.le⟩
      refine ⟨qa', qb', ?_⟩
      have hqa1' : (x : ℝ) - (r x : ℝ) < (qa' : ℝ) := by simpa [qa'] using hqa1
      have hqa2' : (qa' : ℝ) < (x : ℝ) := by simpa [qa'] using hqa2
      refine ⟨hqa1', hqa2', ?_⟩
      rw [ite_eq_left hxK]
      exact ⟨by simpa [qb'] using le_of_lt hqb1, by simpa [qb'] using hqb2⟩
    · refine ⟨qa', K, ?_⟩
      have hqa1' : (x : ℝ) - (r x : ℝ) < (qa' : ℝ) := by simpa [qa'] using hqa1
      have hqa2' : (qa' : ℝ) < (x : ℝ) := by simpa [qa'] using hqa2
      refine ⟨hqa1', hqa2', ?_⟩
      rw [ite_eq_right hxK]
  let a : ℝ≥0 → ℚ≥0 := fun x => if hx : x ∈ S then (hchoice x hx).choose else 0
  let b : ℝ≥0 → ℚ≥0 := fun x => if hx : x ∈ S then (hchoice x hx).choose_spec.choose else 0
  have hab : ∀ x (hx : x ∈ S),
      (x : ℝ) - (r x : ℝ) < (a x : ℝ) ∧ (a x : ℝ) < (x : ℝ) ∧
      (if x < (K : ℝ≥0) then (x : ℝ) ≤ (b x : ℝ) ∧ (b x : ℝ) < (x : ℝ) + (r x : ℝ)
        else b x = K) := by
    intro x hx
    simp only [a, b, dite_eq_left hx]
    exact (hchoice x hx).choose_spec.choose_spec
  refine ⟨a, b, ?_, ?_⟩
  · intro x hx
    have h := hab x hx
    refine ⟨?_, ?_, ?_⟩
    · exact h.2.1
    · by_cases hxK : x < (K : ℝ≥0)
      · rw [ite_eq_left hxK] at h
        exact h.2.2.1
      · rw [ite_eq_right hxK] at h
        rw [h.2.2]
        exact (hS x hx).2
    · by_cases hxK : x < (K : ℝ≥0)
      · rw [ite_eq_left hxK] at h
        have hxb : (x : ℝ) + (r x : ℝ) ≤ (K : ℝ) := by
          have hrK := hr_le_K x hx hxK
          have hxle : (x : ℝ) ≤ (K : ℝ≥0) := by exact_mod_cast (hS x hx).2
          have hsub : (((K : ℝ≥0) - x : ℝ≥0) : ℝ) = (K : ℝ≥0) - (x : ℝ) :=
            NNReal.coe_sub (hS x hx).2
          have hrK' : (r x : ℝ) ≤ ((K : ℝ) - (x : ℝ)) / 2 := by
            have h := hrK
            have h' : ((r x : ℝ≥0) : ℝ) ≤ (((K : ℝ≥0) - x) / 2 : ℝ≥0) := by exact_mod_cast h
            rw [NNReal.coe_div, hsub] at h'
            exact h'
          linarith
        have hqb : (b x : ℝ) < (K : ℝ) := lt_of_lt_of_le h.2.2.2 hxb
        exact_mod_cast hqb.le
      · rw [ite_eq_right hxK] at h
        rw [h.2.2]
  · have hmain : ∀ u v, u ∈ S → v ∈ S → u < v →
        Disjoint (Ioc (a u : ℝ≥0) (b u : ℝ≥0)) (Ioc (a v : ℝ≥0) (b v : ℝ≥0)) := by
      intro u v hu hv huv
      rw [Set.disjoint_left]
      intro z hzu hzv
      have hu' := hab u hu
      have hv' := hab v hv
      have hzu1 : ((a u : ℚ≥0) : ℝ) < (z : ℝ) := by exact_mod_cast hzu.1
      have hzu2 : (z : ℝ) ≤ ((b u : ℚ≥0) : ℝ) := by exact_mod_cast hzu.2
      have hzv1 : ((a v : ℚ≥0) : ℝ) < (z : ℝ) := by exact_mod_cast hzv.1
      have hbu_le : ((b u : ℚ≥0) : ℝ) < (u : ℝ) + (r u : ℝ) := by
        by_cases huK : u < (K : ℝ≥0)
        · rw [ite_eq_left huK] at hu'
          exact hu'.2.2.2
        · exfalso
          have hueq : u = (K : ℝ≥0) := le_antisymm (hS u hu).2 (le_of_not_gt huK)
          have hvK : v ≤ (K : ℝ≥0) := (hS v hv).2
          have : v ≤ u := by rwa [hueq]
          exact not_lt_of_ge this huv
      have hav_gt : (v : ℝ) - (r v : ℝ) < ((a v : ℚ≥0) : ℝ) := hv'.1
      have hdist : (r u : ℝ) + (r v : ℝ) ≤ (v : ℝ) - (u : ℝ) := by
        have hru : (r u : ℝ) ≤ (ε u : ℝ) / 4 := by
          have := hr_le_ε u hu
          have : ((r u : ℝ≥0) : ℝ) ≤ ((ε u / 4 : ℝ≥0) : ℝ) := by exact_mod_cast this
          simpa using this
        have hrv : (r v : ℝ) ≤ (ε v : ℝ) / 4 := by
          have := hr_le_ε v hv
          have : ((r v : ℝ≥0) : ℝ) ≤ ((ε v / 4 : ℝ≥0) : ℝ) := by exact_mod_cast this
          simpa using this
        have hεu := (hε u hu).2 v hv (ne_of_lt huv).symm
        have hεv := (hε v hv).2 u hu (ne_of_lt huv)
        have hvsub : |(v : ℝ) - (u : ℝ)| = (v : ℝ) - (u : ℝ) :=
          abs_of_pos (sub_pos.mpr (by exact_mod_cast huv))
        have huvabs : |(u : ℝ) - (v : ℝ)| = (v : ℝ) - (u : ℝ) := by
          rw [abs_sub_comm]; exact hvsub
        rw [huvabs] at hεv
        rw [hvsub] at hεu
        linarith
      linarith
    intro x hx y hy hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hmain x y hx hy hlt
    · exact (hmain y x hy hx hgt).symm


/-- The finite sums over disjoint rational windows in `(0,K]` whose hit events are true. -/
def groundWindowSums (f : DLoc) (K : ℚ≥0) : Set ℝ :=
  {s : ℝ | ∃ (n : ℕ) (a b δ : Fin n → ℚ≥0),
      (∀ i, 0 < δ i ∧ (a i : ℝ≥0) < (b i : ℝ≥0) ∧ (b i : ℝ≥0) ≤ (K : ℝ≥0)) ∧
      (∀ i j, i ≠ j →
        Disjoint (Ioc (a i : ℝ≥0) (b i : ℝ≥0)) (Ioc (a j : ℝ≥0) (b j : ℝ≥0))) ∧
      (∀ i, groundHit f (a i) (b i) (δ i)) ∧
      s = ∑ i : Fin n, (δ i : ℝ)}

/-- **E2.2 (4), supremum formula.** For a good passage path and a rational level `K`,
`T_K` is the supremum of finite sums of rational lifetimes over disjoint rational windows in
`(0,K]` with true hit events. -/
theorem passageTime_eq_sSup_groundWindowSums {f : DLoc} (hf : GoodPassagePath f) (K : ℚ≥0) :
    (passageTime (K : ℝ≥0) f : ℝ) = sSup (groundWindowSums f K) := by
  classical
  have hsumm : Summable (fun x : {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)} =>
      (jumpExcursion x f).lifetime) := by
    by_cases hK : (K : ℝ≥0) = 0
    · have hsub : Subsingleton {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)} := by
        refine ⟨fun x y => Subtype.ext ?_⟩
        have hxle : x.1 ≤ (0 : ℝ≥0) := by simpa [hK] using x.2.2
        have hyle : y.1 ≤ (0 : ℝ≥0) := by simpa [hK] using y.2.2
        exact (le_antisymm hxle (le_of_lt x.2.1.1)).trans
          (le_antisymm hyle (le_of_lt y.2.1.1)).symm
      have : Finite {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)} := Finite.of_subsingleton
      exact Summable.of_finite
    · by_contra hns
      have hzero := tsum_eq_zero_of_not_summable hns
      have hpos : 0 < passageTime (K : ℝ≥0) f := by
        rw [← hf.passage_zero]
        exact hf.strictMono (pos_iff_ne_zero.mpr hK)
      rw [hf.lifetime_sum (K : ℝ≥0), hzero] at hpos
      exact lt_irrefl 0 hpos
  have hsumENN : (passageTime (K : ℝ≥0) f : ℝ≥0∞) =
      ∑' x : {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)},
        ((jumpExcursion x f).lifetime : ℝ≥0∞) := by
    rw [← ENNReal.coe_tsum hsumm, hf.lifetime_sum (K : ℝ≥0)]
  have hzero_mem : (0 : ℝ) ∈ groundWindowSums f K := by
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_, ?_, ?_⟩
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · simp
  have hupper : ∀ s ∈ groundWindowSums f K, s ≤ (passageTime (K : ℝ≥0) f : ℝ) := by
    rintro s ⟨n, a, b, δ, hF, hdisj, hhit, rfl⟩
    have hw : ∀ i : Fin n, ∃ x ∈ passageJumpSet f, (a i : ℝ≥0) < x ∧
        x ≤ (b i : ℝ≥0) ∧ (δ i : ℝ≥0) < (jumpExcursion x f).lifetime :=
      fun i => hhit i
    let xp : Fin n → ℝ≥0 := fun i => (hw i).choose
    have hxp_spec : ∀ i, xp i ∈ passageJumpSet f ∧ (a i : ℝ≥0) < xp i ∧
        xp i ≤ (b i : ℝ≥0) ∧ (δ i : ℝ≥0) < (jumpExcursion (xp i) f).lifetime :=
      fun i => (hw i).choose_spec
    have hxp_inj : Function.Injective xp := by
      intro i j hij
      by_contra hne
      have hdis := hdisj i j hne
      have hxi : xp i ∈ Ioc (a i : ℝ≥0) (b i : ℝ≥0) :=
        ⟨(hxp_spec i).2.1, (hxp_spec i).2.2.1⟩
      have hxj : xp j ∈ Ioc (a j : ℝ≥0) (b j : ℝ≥0) :=
        ⟨(hxp_spec j).2.1, (hxp_spec j).2.2.1⟩
      apply Set.disjoint_left.mp hdis
      · exact hxi
      · rw [hij]; exact hxj
    let αK := {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)}
    let F : Finset αK := Finset.univ.image (fun i : Fin n =>
      (⟨xp i, (hxp_spec i).1, ((hxp_spec i).2.2.1).trans (hF i).2.2⟩ : αK))
    have hsum_le : (∑ i : Fin n, (δ i : ℝ)) ≤
        (∑ x ∈ F, ((jumpExcursion x f).lifetime : ℝ)) := by
      have hinjF : Function.Injective (fun i : Fin n =>
          (⟨xp i, (hxp_spec i).1, ((hxp_spec i).2.2.1).trans (hF i).2.2⟩ : αK)) := by
        intro i j hij
        exact hxp_inj (congrArg Subtype.val hij)
      rw [Finset.sum_image (fun i _ j _ h => hinjF h)]
      apply Finset.sum_le_sum
      intro i _
      have hlt := (hxp_spec i).2.2.2
      exact_mod_cast hlt.le
    have hle_tsum : (∑ x ∈ F, ((jumpExcursion x f).lifetime : ℝ)) ≤
        (passageTime (K : ℝ≥0) f : ℝ) := by
      have h1 : (∑ x ∈ F, ((jumpExcursion x f).lifetime : ℝ)) =
          ((∑ x ∈ F, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ) := by
        push_cast
        rfl
      rw [h1]
      have h2 : (∑ x ∈ F, (jumpExcursion x f).lifetime) ≤
          ∑' x : αK, (jumpExcursion x f).lifetime :=
        hsumm.sum_le_tsum F (fun _ _ => bot_le)
      have h3 : ((∑' x : αK, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ) =
          (passageTime (K : ℝ≥0) f : ℝ) := by
        rw [← hf.lifetime_sum (K : ℝ≥0)]
      have h2R : ((∑ x ∈ F, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ) ≤
          ((∑' x : αK, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ) := by
        exact_mod_cast h2
      exact h2R.trans_eq h3
    linarith
  have hlower : ∀ y : ℝ, y < (passageTime (K : ℝ≥0) f : ℝ) →
      ∃ s ∈ groundWindowSums f K, y < s := by
    intro y hy
    by_cases hneg : y < 0
    · exact ⟨0, hzero_mem, hneg⟩
    · have hy_nonneg : 0 ≤ y := le_of_not_gt hneg
      let y' : ℝ≥0 := Real.toNNReal y
      have hy' : y' < passageTime (K : ℝ≥0) f := by
        have : (y' : ℝ) = y := Real.coe_toNNReal y hy_nonneg
        rw [← this] at hy
        exact_mod_cast hy
      have hfin : ∃ s : Finset {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)},
          y' < ∑ x ∈ s, (jumpExcursion x f).lifetime := by
        have hyENN : (y' : ℝ≥0∞) < ∑' x : {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)},
            ((jumpExcursion x f).lifetime : ℝ≥0∞) := by
          rw [← hsumENN]
          exact_mod_cast hy'
        rw [ENNReal.tsum_eq_iSup_sum] at hyENN
        obtain ⟨s, hs⟩ := lt_iSup_iff.mp hyENN
        refine ⟨s, ?_⟩
        have hcoecast : ((∑ x ∈ s, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ≥0∞) =
            ∑ x ∈ s, ((jumpExcursion x f).lifetime : ℝ≥0∞) := by
          push_cast
          ring
        have hs' : (y' : ℝ≥0∞) < ((∑ x ∈ s, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ≥0∞) := by
          rw [hcoecast]
          exact hs
        exact_mod_cast hs'
      obtain ⟨s, hs⟩ := hfin
      have hsne : s.Nonempty := by
        by_contra hse
        rw [Finset.not_nonempty_iff_eq_empty] at hse
        simp [hse] at hs
      -- disjoint rational windows around the points of s
      let S : Finset ℝ≥0 := s.image Subtype.val
      have hS : ∀ x ∈ S, 0 < x ∧ x ≤ (K : ℝ≥0) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨y.2.1.1, y.2.2⟩
      obtain ⟨a, b, hab, hdisj_ab⟩ := exists_disjoint_rat_windows hS
      let n : ℕ := s.card
      have hnpos : 0 < n := Finset.card_pos.mpr hsne
      let ε : ℝ := (∑ x ∈ s, ((jumpExcursion x f).lifetime : ℝ)) - y
      have hεpos : 0 < ε := by
        have hsum_eq : (∑ x ∈ s, ((jumpExcursion x f).lifetime : ℝ)) =
            ((∑ x ∈ s, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ) := by
          push_cast; rfl
        have hyR : (y : ℝ) < ((∑ x ∈ s, (jumpExcursion x f).lifetime : ℝ≥0) : ℝ) := by
          have hy'R : (y' : ℝ) = y := Real.coe_toNNReal y hy_nonneg
          rw [← hy'R]
          exact_mod_cast hs
        linarith
      have hδx : ∀ x : {x ∈ passageJumpSet f | x ≤ (K : ℝ≥0)},
          ∃ r : ℚ≥0, 0 < r ∧ (r : ℝ≥0) < (jumpExcursion x f).lifetime ∧
            (jumpExcursion x f).lifetime < (r : ℝ≥0) + (ε / n) := by
        intro x
        have hζpos : (0 : ℝ) < ((jumpExcursion x f).lifetime : ℝ) := by
          exact_mod_cast (jumpExcursion x f).lifetime_pos
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show
          max 0 (((jumpExcursion x f).lifetime : ℝ) - ε / n) <
            ((jumpExcursion x f).lifetime : ℝ) by
          apply max_lt hζpos
          linarith [show (0 : ℝ) < ε / n from div_pos hεpos (by exact_mod_cast hnpos)])
        have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
        refine ⟨⟨q, by exact_mod_cast hqpos.le⟩, by exact_mod_cast hqpos, ?_, ?_⟩
        · exact hq2
        · have hqmax := hq1
          rw [max_lt_iff] at hqmax
          have h2 : ((jumpExcursion x f).lifetime : ℝ) < (q : ℝ) + ε / n := by
            linarith [hqmax.2]
          exact_mod_cast h2
      choose δx hδxpos hδxlt hδxnear using hδx
      let e := s.equivFin
      let aF : Fin n → ℚ≥0 := fun i => a (e.symm i).1.1
      let bF : Fin n → ℚ≥0 := fun i => b (e.symm i).1.1
      let δF : Fin n → ℚ≥0 := fun i => δx (e.symm i).1
      have hsum_eq : (∑ i : Fin n, (δF i : ℝ)) = ∑ x ∈ s, (δx x : ℝ) := by
        change (∑ i : Fin n, ((δx (e.symm i).1 : ℚ≥0) : ℝ)) = _
        rw [Equiv.sum_comp e.symm (fun x : s => ((δx x.1 : ℚ≥0) : ℝ))]
        exact Finset.sum_coe_sort s (fun x => ((δx x : ℚ≥0) : ℝ))
      have hsum_gt : y < ∑ i : Fin n, (δF i : ℝ) := by
        rw [hsum_eq]
        have hsum_lt : (∑ x ∈ s, ((jumpExcursion x f).lifetime : ℝ)) - ε <
            ∑ x ∈ s, (δx x : ℝ) := by
          have hlt_each : ∀ x ∈ s, ((jumpExcursion x f).lifetime : ℝ) - ε / n < (δx x : ℝ) := by
            intro x _
            have h := hδxnear x
            have h' : ((jumpExcursion x f).lifetime : ℝ) < (δx x : ℝ) + ε / n := by
              exact_mod_cast h
            linarith
          have hsum_lt' := Finset.sum_lt_sum_of_nonempty hsne (fun x hx => hlt_each x hx)
          have hconst : (∑ x ∈ s, (((jumpExcursion x f).lifetime : ℝ) - ε / n)) =
              (∑ x ∈ s, ((jumpExcursion x f).lifetime : ℝ)) - n * (ε / n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          have hnε : n * (ε / n) = ε := by
            field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hnpos.ne']
          rw [hconst, hnε] at hsum_lt'
          exact hsum_lt'
        dsimp [ε] at hsum_lt
        linarith
      refine ⟨∑ i : Fin n, (δF i : ℝ), ?_, hsum_gt⟩
      refine ⟨n, aF, bF, δF, ?_, ?_, ?_, rfl⟩
      · intro i
        have hSx : ((e.symm i).1).1 ∈ S :=
          Finset.mem_image.mpr ⟨(e.symm i).1, (e.symm i).2, rfl⟩
        refine ⟨hδxpos (e.symm i).1,
          (hab ((e.symm i).1).1 hSx).1.trans_le (hab ((e.symm i).1).1 hSx).2.1,
          (hab ((e.symm i).1).1 hSx).2.2⟩
      · intro i j hij
        have hne : (e.symm i).1 ≠ (e.symm j).1 := by
          intro h
          apply hij
          apply e.symm.injective
          exact Subtype.ext h
        have hneval : (e.symm i).1.1 ≠ (e.symm j).1.1 := fun h => hne (Subtype.ext h)
        have hSi : (e.symm i).1.1 ∈ S := Finset.mem_image.mpr ⟨(e.symm i).1, (e.symm i).2, rfl⟩
        have hSj : (e.symm j).1.1 ∈ S := Finset.mem_image.mpr ⟨(e.symm j).1, (e.symm j).2, rfl⟩
        exact hdisj_ab (e.symm i).1.1 hSi (e.symm j).1.1 hSj hneval
      · intro i
        have hSx : ((e.symm i).1).1 ∈ S :=
          Finset.mem_image.mpr ⟨(e.symm i).1, (e.symm i).2, rfl⟩
        refine ⟨((e.symm i).1).1, ((e.symm i).1).2.1, ?_, ?_, ?_⟩
        · exact (hab ((e.symm i).1).1 hSx).1
        · exact (hab ((e.symm i).1).1 hSx).2.1
        · exact hδxlt (e.symm i).1
  exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, hzero_mem⟩ hupper hlower).symm

/-- **E2.2 (4).** The ground hit code determines every rational passage coordinate. -/
theorem groundCode_determines_passageTime {f g : DLoc} (hf : GoodGroundPath f)
    (hg : GoodGroundPath g)
    (hH : ∀ a b δ : ℚ≥0, groundHit f a b δ ↔ groundHit g a b δ) :
    ∀ q : ℚ≥0, passageTime (q : ℝ≥0) f = passageTime (q : ℝ≥0) g := by
  intro q
  apply NNReal.coe_injective
  rw [passageTime_eq_sSup_groundWindowSums hf.toGoodPassagePath q,
    passageTime_eq_sSup_groundWindowSums hg.toGoodPassagePath q]
  congr 1
  ext s
  simp only [groundWindowSums]
  constructor
  · rintro ⟨n, a, b, δ, h1, h2, h3, h4⟩
    exact ⟨n, a, b, δ, h1, h2, fun i => (hH (a i) (b i) (δ i)).mp (h3 i), h4⟩
  · rintro ⟨n, a, b, δ, h1, h2, h3, h4⟩
    exact ⟨n, a, b, δ, h1, h2, fun i => (hH (a i) (b i) (δ i)).mpr (h3 i), h4⟩

/-! ## E2.3 Independent marking on finite windows -/

/-- The mark set in `Excursion` with lifetime in `A` and normalized shape in `B`. -/
def cellMark (A : Set (Set.Ioi (0 : ℝ))) (B : Set C(I, ℝ)) : Set Excursion :=
  {e : Excursion | e.lifetimePos ∈ A ∧ normalizedShape e ∈ B}

/-- The complementary retained set `{ζ > δ} \ cellMark A B`. -/
def cellRest (δ : ℝ≥0) (A : Set (Set.Ioi (0 : ℝ))) (B : Set C(I, ℝ)) : Set Excursion :=
  retainedExcursion δ \ cellMark A B

theorem measurableSet_cellMark {A : Set (Set.Ioi (0 : ℝ))} (hA : MeasurableSet A)
    {B : Set C(I, ℝ)} (hB : MeasurableSet B) : MeasurableSet (cellMark A B) :=
  (hA.preimage measurable_lifetimePos).inter (hB.preimage measurable_normalizedShape)

theorem measurableSet_cellRest (δ : ℝ≥0) {A : Set (Set.Ioi (0 : ℝ))} (hA : MeasurableSet A)
    {B : Set C(I, ℝ)} (hB : MeasurableSet B) : MeasurableSet (cellRest δ A B) :=
  (measurableSet_retainedExcursion δ).diff (measurableSet_cellMark hA hB)

theorem cellMark_subset_retained {δ : ℝ≥0} {A : Set (Set.Ioi (0 : ℝ))}
    (hAδ : ∀ u ∈ A, (δ : ℝ) < (u : ℝ)) {B : Set C(I, ℝ)} :
    cellMark A B ⊆ retainedExcursion δ := by
  intro e he
  exact_mod_cast hAδ e.lifetimePos he.1

theorem cellRest_subset_retained (δ : ℝ≥0) (A : Set (Set.Ioi (0 : ℝ))) (B : Set C(I, ℝ)) :
    cellRest δ A B ⊆ retainedExcursion δ := Set.sdiff_subset

theorem disjoint_cellMark_cellRest (δ : ℝ≥0) (A : Set (Set.Ioi (0 : ℝ))) (B : Set C(I, ℝ)) :
    Disjoint (cellMark A B) (cellRest δ A B) := by
  rw [Set.disjoint_left]
  intro e h1 h2
  exact h2.2 h1

theorem union_cellMark_cellRest {δ : ℝ≥0} {A : Set (Set.Ioi (0 : ℝ))}
    (hAδ : ∀ u ∈ A, (δ : ℝ) < (u : ℝ)) {B : Set C(I, ℝ)} :
    cellMark A B ∪ cellRest δ A B = retainedExcursion δ :=
  Set.union_sdiff_cancel (cellMark_subset_retained hAδ)

/-- The Poisson rate of the retained box `(a,b] × {ζ > δ}`. -/
noncomputable def cellRate (a b δ : ℝ≥0) : ℝ≥0 :=
  (b - a) * (excursionMeasure 2 (retainedExcursion δ)).toNNReal

/-- **E2.1 for cell rectangles.** The excursion measure of `cellMark A B` is the product of the
lifetime law on `A` and the standard excursion law on `B`. -/
theorem excursionMeasure_cellMark {A : Set (Set.Ioi (0 : ℝ))} (hA : MeasurableSet A)
    {B : Set C(I, ℝ)} (hB : MeasurableSet B) :
    excursionMeasure 2 (cellMark A B) =
      lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B := by
  have hpre : cellMark A B = normalizedMark ⁻¹' (A ×ˢ B) := rfl
  rw [hpre, ← Measure.map_apply measurable_normalizedMark (hA.prod hB),
    excursionMeasure_normalizedMark, Measure.prod_prod]

/-- The excursion measure of the retained lifetime set is the lifetime law. -/
theorem excursionMeasure_retainedExcursion (δ : ℝ≥0) :
    excursionMeasure 2 (retainedExcursion δ) = lifetimeLaw 2 (lifetimeAbove δ) := by
  rw [← map_lifetimePos_excursionMeasure theta_two,
    Measure.map_apply measurable_lifetimePos (measurableSet_lifetimeAbove δ)]
  congr 1

/-- The measure of the complementary retained set. -/
theorem excursionMeasure_cellRest {δ : ℝ≥0} (hδ : 0 < δ) {A : Set (Set.Ioi (0 : ℝ))}
    (hA : MeasurableSet A) (hAδ : ∀ u ∈ A, (δ : ℝ) < (u : ℝ))
    {B : Set C(I, ℝ)} (hB : MeasurableSet B) :
    excursionMeasure 2 (cellRest δ A B) =
      excursionMeasure 2 (retainedExcursion δ) - excursionMeasure 2 (cellMark A B) := by
  unfold cellRest
  rw [measure_sdiff (cellMark_subset_retained hAδ)
    (measurableSet_cellMark hA hB).nullMeasurableSet
    (lt_of_le_of_lt (measure_mono (cellMark_subset_retained hAδ))
      (excursionMeasure_lifetime_slab_lt_top theta_two hδ)).ne]

/-- **E2.3, one-cell law (formula (C)).** For a level interval `(a,b]`, a lifetime threshold
`δ > 0`, measurable `A ⊆ (δ,∞)` and measurable `B`, the probability that the cell contains
exactly one retained point and that its lifetime lies in `A` and its shape in `B` is
`e^{-λ} (b-a) lifetimeLaw(2)(A) E(B)`. -/
theorem oneCell_law {a b : ℝ≥0} (hab : a ≤ b) {δ : ℝ≥0} (hδ : 0 < δ)
    {A : Set (Set.Ioi (0 : ℝ))} (hA : MeasurableSet A)
    (hAδ : ∀ u ∈ A, (δ : ℝ) < (u : ℝ))
    {B : Set C(I, ℝ)} (hB : MeasurableSet B) :
    (stableLocalLaw 2 : Measure DLoc)
        {f | natCount (measurableExcursionPointMeasure f)
              (Ioc a b ×ˢ cellMark A B) = 1 ∧
             natCount (measurableExcursionPointMeasure f)
              (Ioc a b ×ˢ cellRest δ A B) = 0}
      = ENNReal.ofReal (Real.exp (-(cellRate a b δ : ℝ))) * (b - a : ℝ≥0∞) *
          lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B := by
  classical
  let ξ := measurableExcursionPointMeasure
  let S₁ : Set Excursion := cellMark A B
  let S₂ : Set Excursion := cellRest δ A B
  let A₂ : Fin 2 → Set Excursion := fun i => if i = 0 then S₁ else S₂
  have hξ : Measurable ξ := measurable_measurableExcursionPointMeasure
  have hae : ξ =ᵐ[(stableLocalLaw 2 : Measure DLoc)] excursionPointMeasure :=
    ae_measurableExcursionPointMeasure
  have hA₁ : MeasurableSet S₁ := measurableSet_cellMark hA hB
  have hA₂' : MeasurableSet S₂ := measurableSet_cellRest δ hA hB
  have hA₂ : ∀ i : Fin 2, MeasurableSet (A₂ i) := by
    intro i
    fin_cases i <;> simp [A₂, S₁, S₂, hA₁, hA₂']
  have hfin_slab : excursionMeasure 2 (retainedExcursion δ) < ⊤ :=
    excursionMeasure_lifetime_slab_lt_top theta_two hδ
  have hfin₂ : ∀ i : Fin 2, excursionMeasure 2 (A₂ i) < ⊤ := by
    intro i
    fin_cases i
    · simpa [A₂] using lt_of_le_of_lt (measure_mono (cellMark_subset_retained hAδ)) hfin_slab
    · simpa [A₂, S₂, cellRest] using lt_of_le_of_lt (measure_mono (Set.sdiff_subset)) hfin_slab
  have hdisj_S : Disjoint S₁ S₂ := disjoint_cellMark_cellRest δ A B
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin 2 =>
      Ioc a b ×ˢ A₂ i) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [A₂, Set.disjoint_prod] using (Or.inr hdisj_S :
        Disjoint (Ioc a b) (Ioc a b) ∨ Disjoint S₁ S₂)
    · simpa [A₂, Set.disjoint_prod] using (Or.inr hdisj_S.symm :
        Disjoint (Ioc a b) (Ioc a b) ∨ Disjoint S₂ S₁)
    · exact absurd rfl hij
  have hpois := excursionCounts_poisson_independent theta_two hξ hae A₂ hA₂ hfin₂
    (fun _ : Fin 2 => a) (fun _ : Fin 2 => b) (fun _ => hab) hdisj
  let F : DLoc → Fin 2 → ℕ := fun f i => natCount (ξ f) (Ioc a b ×ˢ A₂ i)
  have hF : Measurable F := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_natCount hξ (measurableSet_Ioc.prod (hA₂ i))
  let E : Set (Fin 2 → ℕ) := {x | x 0 = 1 ∧ x 1 = 0}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
  have hpre' : {f : DLoc | natCount (measurableExcursionPointMeasure f)
        (Ioc a b ×ˢ cellMark A B) = 1 ∧
      natCount (measurableExcursionPointMeasure f)
        (Ioc a b ×ˢ cellRest δ A B) = 0} = F ⁻¹' E := by
    ext f
    simp [F, E, S₁, S₂, A₂, ξ]
  -- evaluate the Poisson product on `{1} × {0}`
  have hpi : (Measure.pi (fun i : Fin 2 =>
      poissonMeasure ((b - a) * (excursionMeasure 2 (A₂ i)).toNNReal))) E =
      poissonMeasure ((b - a) * (excursionMeasure 2 (A₂ 0)).toNNReal) {1} *
        poissonMeasure ((b - a) * (excursionMeasure 2 (A₂ 1)).toNNReal) {0} := by
    have hEeq : E = Set.univ.pi (fun i : Fin 2 =>
        if i = 0 then ({1} : Set ℕ) else {0}) := by
      ext x
      simp only [E, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two]
      simp
    rw [hEeq, Measure.pi_pi, Fin.prod_univ_two]
    simp
  -- rates
  let r0 : ℝ≥0 := (b - a) * (excursionMeasure 2 (A₂ 0)).toNNReal
  let r1 : ℝ≥0 := (b - a) * (excursionMeasure 2 (A₂ 1)).toNNReal
  have hA₂0 : A₂ 0 = S₁ := by simp [A₂]
  have hA₂1 : A₂ 1 = S₂ := by simp [A₂]
  have hN0 : excursionMeasure 2 S₁ =
      lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B :=
    excursionMeasure_cellMark hA hB
  have hN1 : excursionMeasure 2 S₂ =
      excursionMeasure 2 (retainedExcursion δ) - excursionMeasure 2 S₁ :=
    excursionMeasure_cellRest hδ hA hAδ hB
  have hN1_eq : excursionMeasure 2 S₂ =
      excursionMeasure 2 (retainedExcursion δ) - lifetimeLaw 2 A *
        (excursionLaw : Measure C(I, ℝ)) B := by
    rw [hN1, hN0]
  have hr_sum : r0 + r1 = cellRate a b δ := by
    dsimp [r0, r1, cellRate]
    rw [hA₂0, hA₂1, hN1_eq, hN0]
    have hle : lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B ≤
        excursionMeasure 2 (retainedExcursion δ) := by
      rw [← hN0]
      exact measure_mono (cellMark_subset_retained hAδ)
    have hfin0 : lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B ≠ ⊤ :=
      (lt_of_le_of_lt hle hfin_slab).ne
    have htoNN : (excursionMeasure 2 (retainedExcursion δ) -
          lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B).toNNReal =
        (excursionMeasure 2 (retainedExcursion δ)).toNNReal -
          (lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B).toNNReal := by
      rw [ENNReal.toNNReal_sub]
      exact hfin0
    rw [htoNN]
    have hsub : (b - a) * ((excursionMeasure 2 (retainedExcursion δ)).toNNReal -
          (lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B).toNNReal) =
        (b - a) * (excursionMeasure 2 (retainedExcursion δ)).toNNReal -
          (b - a) * (lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B).toNNReal :=
      mul_tsub _ _ _
    have hmul_le : (b - a) * (lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B).toNNReal ≤
        (b - a) * (excursionMeasure 2 (retainedExcursion δ)).toNNReal :=
      mul_le_mul_right (ENNReal.toNNReal_mono hfin_slab.ne hle) _
    rw [hsub, add_comm, tsub_add_cancel_of_le hmul_le]
  -- final algebra
  have hpois_eq : (Measure.pi (fun i : Fin 2 =>
      poissonMeasure ((b - a) * (excursionMeasure 2 (A₂ i)).toNNReal))) E =
      poissonMeasure r0 {1} * poissonMeasure r1 {0} := by
    simpa [r0, r1] using hpi
  rw [hpre', ← Measure.map_apply hF hE, hpois, hpois_eq]
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  simp only [pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-(r0 : ℝ)) * (r0 : ℝ))]
  have hsum_exp : Real.exp (-(r0 : ℝ)) * (r0 : ℝ) * Real.exp (-(r1 : ℝ)) =
      Real.exp (-(cellRate a b δ : ℝ)) * (r0 : ℝ) := by
    have h1 : Real.exp (-(r0 : ℝ)) * Real.exp (-(r1 : ℝ)) =
        Real.exp (-(cellRate a b δ : ℝ)) := by
      rw [← Real.exp_add, ← hr_sum, NNReal.coe_add]
      congr 1
      ring
    calc Real.exp (-(r0 : ℝ)) * (r0 : ℝ) * Real.exp (-(r1 : ℝ))
        = (Real.exp (-(r0 : ℝ)) * Real.exp (-(r1 : ℝ))) * (r0 : ℝ) := by ring
      _ = _ := by rw [h1]
  rw [hsum_exp]
  have hr0_eq : (r0 : ℝ≥0∞) = (b - a : ℝ≥0∞) * lifetimeLaw 2 A *
      (excursionLaw : Measure C(I, ℝ)) B := by
    dsimp [r0]
    rw [hA₂0, hN0]
    have hfinL : lifetimeLaw 2 A ≠ ⊤ := by
      have hle : lifetimeLaw 2 A ≤ lifetimeLaw 2 (lifetimeAbove δ) := by
        apply measure_mono
        intro u hu
        exact hAδ u hu
      have hfin : lifetimeLaw 2 (lifetimeAbove δ) < ⊤ := by
        rw [← excursionMeasure_retainedExcursion δ]
        exact hfin_slab
      exact (lt_of_le_of_lt hle hfin).ne
    have hfinE : (excursionLaw : Measure C(I, ℝ)) B ≠ ⊤ := measure_ne_top _ _
    have htoNN : (lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B).toNNReal =
        (lifetimeLaw 2 A).toNNReal * ((excursionLaw : Measure C(I, ℝ)) B).toNNReal :=
      ENNReal.toNNReal_mul
    rw [htoNN, ENNReal.coe_mul, ENNReal.coe_toNNReal hfinL, ENNReal.coe_toNNReal hfinE,
      ENNReal.coe_sub]
    rw [BGW.ContinuumTrees.StandardBrownianExcursion.coe_law, mul_assoc]; rfl
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-(cellRate a b δ : ℝ)))]
  rw [ENNReal.ofReal_coe_nnreal, hr0_eq]
  ring

/-! ### The measurable cell payload -/

/-- A surjective enumeration of nonnegative rationals. -/
noncomputable def ratTimeEnum : ℕ → ℚ≥0 :=
  Classical.choose (exists_surjective_nat ℚ≥0)

private theorem ratTimeEnum_surjective : Function.Surjective ratTimeEnum :=
  Classical.choose_spec (exists_surjective_nat ℚ≥0)

/-- The local-time label of the `n`-th rational time. -/
noncomputable def ratLabel (n : ℕ) (f : DLoc) : ℝ≥0 :=
  localTimeNN f (ratTimeEnum n)

private theorem measurable_ratLabel (n : ℕ) : Measurable (fun f : DLoc => ratLabel n f) :=
  (measurable_localTime_uncurry.comp (measurable_const.prodMk measurable_id)).real_toNNReal

private theorem measurable_ratMark (n : ℕ) :
    Measurable (fun f : DLoc => (ratLabel n f, jumpExcursion (ratLabel n f) f)) := by
  have hx : Measurable (fun f : DLoc => ratLabel n f) := measurable_ratLabel n
  have hpair : Measurable (fun f : DLoc => (ratLabel n f, f)) := hx.prodMk measurable_id
  have hT : Measurable (fun f : DLoc => passageTime (ratLabel n f) f) := by
    have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTime p.1 p.2)
      measurable_passageTime_uncurry hpair
    exact h
  have hS : Measurable (fun f : DLoc => passageTimeMinus (ratLabel n f) f) := by
    have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTimeMinus p.1 p.2)
      measurable_passageTimeMinus_uncurry hpair
    exact h
  exact hx.prodMk (measurable_excursionCut.comp (hS.prodMk (hT.prodMk measurable_id)))

private theorem goodGroundPath_ratLabel_covers {f : DLoc} (hf : GoodGroundPath f) :
    ∀ x ∈ passageJumpSet f, ∃ n, ratLabel n f = x := by
  intro x hx
  obtain ⟨q, hqg, hqd⟩ := exists_rat_btwn
    (show (passageTimeMinus x f : ℝ) < passageTime x f by exact_mod_cast hx.2)
  have hq0 : 0 ≤ q := by
    exact_mod_cast (show (0 : ℝ) ≤ q from (passageTimeMinus x f).coe_nonneg.trans hqg.le)
  let r : ℚ≥0 := ⟨q, hq0⟩
  obtain ⟨n, hn⟩ := ratTimeEnum_surjective r
  refine ⟨n, ?_⟩
  have hgt : passageTimeMinus x f ≤ (r : ℝ≥0) := by exact_mod_cast hqg.le
  have htd : (r : ℝ≥0) ≤ passageTime x f := by exact_mod_cast hqd.le
  have hL := hf.localTime_passageTime x
  have hlo := runningInfLoc_antitone f htd
  have hup := runningInfLoc_antitone f hgt
  have heq : localTime f (r : ℝ≥0) = (x : ℝ) := by
    dsimp [localTime] at hL ⊢
    linarith
  simp only [ratLabel, hn, localTimeNN, heq, Real.toNNReal_coe]

/-- The `n`-th candidate point is a passage jump in the retained level window. -/
def cellCandidate (a b δ : ℝ≥0) (n : ℕ) (f : DLoc) : Prop :=
  a < ratLabel n f ∧ ratLabel n f ≤ b ∧ ratLabel n f ∈ passageJumpSet f ∧
    δ < (jumpExcursion (ratLabel n f) f).lifetime

private theorem measurableSet_cellCandidate (a b δ : ℝ≥0) (n : ℕ) :
    MeasurableSet {f : DLoc | cellCandidate a b δ n f} := by
  have hx : Measurable (fun f : DLoc => ratLabel n f) := measurable_ratLabel n
  have hmem : MeasurableSet {f : DLoc | ratLabel n f ∈ passageJumpSet f} := by
    have h0 : MeasurableSet {f : DLoc | (0 : ℝ≥0) < ratLabel n f} :=
      measurableSet_lt measurable_const hx
    have hpair : Measurable (fun f : DLoc => (ratLabel n f, f)) := hx.prodMk measurable_id
    have hT : Measurable (fun f : DLoc => passageTime (ratLabel n f) f) := by
      have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTime p.1 p.2)
        measurable_passageTime_uncurry hpair
      exact h
    have hS : Measurable (fun f : DLoc => passageTimeMinus (ratLabel n f) f) := by
      have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTimeMinus p.1 p.2)
        measurable_passageTimeMinus_uncurry hpair
      exact h
    have hlt : MeasurableSet {f : DLoc |
        passageTimeMinus (ratLabel n f) f < passageTime (ratLabel n f) f} :=
      measurableSet_lt (α := ℝ≥0) hS hT
    have hmem_eq : {f : DLoc | ratLabel n f ∈ passageJumpSet f} =
        {f : DLoc | (0 : ℝ≥0) < ratLabel n f ∧
          passageTimeMinus (ratLabel n f) f < passageTime (ratLabel n f) f} := by
      ext f
      rfl
    rw [hmem_eq]
    exact h0.inter hlt
  have hlife : Measurable (fun f : DLoc =>
      (jumpExcursion (ratLabel n f) f).lifetime) :=
    measurable_excursion_lifetime.comp (measurable_snd.comp (measurable_ratMark n))
  have h1 : MeasurableSet {f : DLoc | a < ratLabel n f} :=
    measurableSet_lt measurable_const hx
  have h2 : MeasurableSet {f : DLoc | ratLabel n f ≤ b} :=
    measurableSet_le hx measurable_const
  have h3 : MeasurableSet {f : DLoc | δ < (jumpExcursion (ratLabel n f) f).lifetime} :=
    measurableSet_lt measurable_const hlife
  have h12 : MeasurableSet ({f : DLoc | a < ratLabel n f} ∩ {f : DLoc | ratLabel n f ≤ b} ∩
      ({f : DLoc | ratLabel n f ∈ passageJumpSet f} ∩
        {f : DLoc | δ < (jumpExcursion (ratLabel n f) f).lifetime})) :=
    (h1.inter h2).inter (hmem.inter h3)
  convert h12 using 1
  ext f
  simp only [mem_inter_iff, mem_ofPred_eq, cellCandidate]
  tauto

/-- The least index whose rational local-time label is a retained jump in the cell, as a sum
`Unit ⊕ ℕ` (the `inl ()` value means that there is no such index). -/
noncomputable def firstCellIndexSum (a b δ : ℝ≥0) (f : DLoc) : Unit ⊕ ℕ := by
  classical
  exact if h : ∃ n, cellCandidate a b δ n f then Sum.inr (Nat.find h) else Sum.inl ()

private theorem measurable_firstCellIndexSum (a b δ : ℝ≥0) :
    Measurable (firstCellIndexSum a b δ) := by
  classical
  apply measurable_to_countable'
  rintro (_ | n)
  · have hpre : firstCellIndexSum a b δ ⁻¹' {Sum.inl ()} =
        {f : DLoc | ¬ ∃ k, cellCandidate a b δ k f} := by
      ext f
      by_cases h : ∃ k, cellCandidate a b δ k f
      · have hval : firstCellIndexSum a b δ f = Sum.inr (Nat.find h) := by
          unfold firstCellIndexSum
          exact dite_eq_left h
        simp [hval, h]
      · have hval : firstCellIndexSum a b δ f = Sum.inl () := by
          unfold firstCellIndexSum
          exact dite_eq_right h
        simp only [mem_preimage, mem_singleton_iff, hval, true_iff]
        exact h
    rw [hpre]
    have hset : {f : DLoc | ¬ ∃ k, cellCandidate a b δ k f} =
        ⋂ k : ℕ, {f : DLoc | ¬ cellCandidate a b δ k f} := by
      ext f
      simp only [mem_iInter, mem_ofPred_eq, not_exists]
    rw [hset]
    exact MeasurableSet.iInter fun k => (measurableSet_cellCandidate a b δ k).compl
  · have hpre : firstCellIndexSum a b δ ⁻¹' {Sum.inr n} =
        {f : DLoc | cellCandidate a b δ n f ∧ ∀ m < n, ¬ cellCandidate a b δ m f} := by
      ext f
      by_cases h : ∃ k, cellCandidate a b δ k f
      · have hval : firstCellIndexSum a b δ f = Sum.inr (Nat.find h) := by
          unfold firstCellIndexSum
          exact dite_eq_left h
        rw [mem_preimage, mem_singleton_iff, hval, Sum.inr.injEq]
        constructor
        · intro hfind
          subst hfind
          exact ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩
        · rintro ⟨hn, hmin⟩
          apply le_antisymm
          · exact Nat.find_min' h hn
          · by_contra hlt
            exact hmin (Nat.find h) (lt_of_not_ge hlt) (Nat.find_spec h)
      · have hval : firstCellIndexSum a b δ f = Sum.inl () := by
          unfold firstCellIndexSum
          exact dite_eq_right h
        have hn : ¬ cellCandidate a b δ n f := fun hn => h ⟨n, hn⟩
        simp [hval, hn]
    rw [hpre]
    have hset : {f : DLoc | cellCandidate a b δ n f ∧ ∀ m < n, ¬ cellCandidate a b δ m f} =
        {f : DLoc | cellCandidate a b δ n f} ∩
          ⋂ m : ℕ, ⋂ (_ : m < n), {f : DLoc | ¬ cellCandidate a b δ m f} := by
      ext f
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [hset]
    exact (measurableSet_cellCandidate a b δ n).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        (measurableSet_cellCandidate a b δ m).compl)

/-- The carrier of the cell payload: `Sum.inl ()` means the cell does not contain exactly one
retained point; `Sum.inr (ζ, E)` is the retained lifetime and normalized shape. -/
abbrev CellPayload := Unit ⊕ (Set.Ioi (0 : ℝ) × C(I, ℝ))

/-- The payload attached to the `n`-th rational local-time label. -/
noncomputable def payloadOfIndex (n : ℕ) (f : DLoc) : Set.Ioi (0 : ℝ) × C(I, ℝ) :=
  ((jumpExcursion (ratLabel n f) f).lifetimePos,
    normalizedShape (jumpExcursion (ratLabel n f) f))

private theorem measurable_payloadOfIndex (n : ℕ) : Measurable (payloadOfIndex n) := by
  unfold payloadOfIndex
  have hmark : Measurable (fun f : DLoc => jumpExcursion (ratLabel n f) f) :=
    measurable_snd.comp (measurable_ratMark n)
  exact (measurable_lifetimePos.comp hmark).prodMk (measurable_normalizedShape.comp hmark)

private lemma measurable_sum_bind {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    (g : Ω → Unit ⊕ ℕ) (hg : Measurable g) (h : ℕ → Ω → M) (hh : ∀ n, Measurable (h n)) :
    Measurable (fun ω => match g ω with
      | Sum.inl _ => (Sum.inl () : Unit ⊕ M)
      | Sum.inr n => Sum.inr (h n ω)) := by
  classical
  let F : Ω → Unit ⊕ M := fun ω => match g ω with
      | Sum.inl _ => Sum.inl ()
      | Sum.inr n => Sum.inr (h n ω)
  have hF : ∀ S : Set (Unit ⊕ M), MeasurableSet S → MeasurableSet (F ⁻¹' S) := by
    intro S hS
    have hS_eq : S = (S ∩ Set.range (Sum.inl : Unit → Unit ⊕ M)) ∪
        (S ∩ Set.range (Sum.inr : M → Unit ⊕ M)) := by
      ext x; cases x <;> simp
    have hpre_inl : F ⁻¹' (S ∩ Set.range (Sum.inl : Unit → Unit ⊕ M)) =
        if (Sum.inl () : Unit ⊕ M) ∈ S then
          g ⁻¹' Set.range (Sum.inl : Unit → Unit ⊕ ℕ) else ∅ := by
      ext ω
      cases hgω : g ω with
      | inl u =>
        have hu : u = () := Subsingleton.elim _ _
        subst hu
        simp [F, hgω]
      | inr n => simp [F, hgω]
    have hpre_inr : F ⁻¹' (S ∩ Set.range (Sum.inr : M → Unit ⊕ M)) =
        ⋃ n : ℕ, (g ⁻¹' {Sum.inr n} ∩
          h n ⁻¹' ((Sum.inr : M → Unit ⊕ M) ⁻¹' S)) := by
      ext ω
      cases hgω : g ω with
      | inl u =>
        have hu : u = () := Subsingleton.elim _ _
        subst hu
        simp [F, hgω]
      | inr n => simp [F, hgω]
    rw [hS_eq, preimage_union, hpre_inl, hpre_inr]
    apply MeasurableSet.union
    · by_cases h0 : (Sum.inl () : Unit ⊕ M) ∈ S
      · simp [h0, hg measurableSet_range_inl]
      · simp [h0]
    · refine MeasurableSet.iUnion fun n => ?_
      have hsing : MeasurableSet ({Sum.inr n} : Set (Unit ⊕ ℕ)) := by
        rw [← Set.image_singleton]
        exact (measurableSet_singleton n).inr_image
      exact (hg hsing).inter (hh n (measurable_inr hS))
  exact hF

/-- The measurable cell payload: `Sum.inr (ζ, E)` if the cell contains exactly one retained
point, and `Sum.inl ()` otherwise. -/
noncomputable def cellPayload (a b δ : ℝ≥0) (f : DLoc) : CellPayload :=
  if natCount (measurableExcursionPointMeasure f)
      (Ioc a b ×ˢ retainedExcursion δ) = 1 then
    match firstCellIndexSum a b δ f with
    | Sum.inl _ => Sum.inl ()
    | Sum.inr n => Sum.inr (payloadOfIndex n f)
  else Sum.inl ()

theorem measurable_cellPayload (a b δ : ℝ≥0) : Measurable (cellPayload a b δ) := by
  unfold cellPayload
  have hcond : MeasurableSet {f : DLoc | natCount (measurableExcursionPointMeasure f)
      (Ioc a b ×ˢ retainedExcursion δ) = 1} :=
    measurable_natCount measurable_measurableExcursionPointMeasure
      (measurableSet_Ioc.prod (measurableSet_retainedExcursion δ))
      (measurableSet_singleton 1)
  exact Measurable.ite hcond
    (measurable_sum_bind (firstCellIndexSum a b δ)
      (measurable_firstCellIndexSum a b δ) (fun n f => payloadOfIndex n f)
      (fun n => measurable_payloadOfIndex n))
    measurable_const

/-- The cell count in `ℕ` is one iff there is a unique retained passage jump in the cell. -/
theorem natCount_cell_eq_one_iff {f : DLoc} (hf : GoodGroundPath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {a b δ : ℝ≥0} (hδ : 0 < δ) :
    natCount (measurableExcursionPointMeasure f) (Ioc a b ×ˢ retainedExcursion δ) = 1 ↔
      ∃ x ∈ passageJumpSet f, a < x ∧ x ≤ b ∧ δ < (jumpExcursion x f).lifetime ∧
        ∀ y ∈ passageJumpSet f, a < y → y ≤ b →
          δ < (jumpExcursion y f).lifetime → y = x := by
  rw [hξ]
  let S : Set ℝ≥0 := {x | x ∈ passageJumpSet f ∧ a < x ∧ x ≤ b ∧
    δ < (jumpExcursion x f).lifetime}
  have hμ : excursionPointMeasure f (Ioc a b ×ˢ retainedExcursion δ) =
      ((S.encard : ℕ∞) : ℝ≥0∞) := by
    rw [excursionPointMeasure_apply hf.jumpSet_countable
      (measurableSet_Ioc.prod (measurableSet_retainedExcursion δ))]
    apply congrArg (fun t : Set ℝ≥0 => ((t.encard : ℕ∞) : ℝ≥0∞))
    ext x
    simp only [S, mem_ofPred_eq, mem_prod, mem_Ioc, retainedExcursion]
    constructor
    · rintro ⟨hx, ⟨hax, hxb⟩, hδlt⟩
      exact ⟨hx, hax, hxb, hδlt⟩
    · rintro ⟨hx, hax, hxb, hδlt⟩
      exact ⟨hx, ⟨hax, hxb⟩, hδlt⟩
  have hfin : excursionPointMeasure f (Ioc a b ×ˢ retainedExcursion δ) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_)
      (excursionPointMeasure_window_lt_top hf.toGoodPassagePath (K := b) hδ)
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    exact ⟨⟨lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ a) hp1.1, hp1.2⟩, hp2⟩
  rw [hμ] at hfin
  have hSfin : S.Finite := by
    apply Set.encard_lt_top_iff.mp
    by_contra hlt
    have htop : S.encard = ⊤ := eq_top_iff.mpr (not_lt.mp hlt)
    rw [htop, ENat.toENNReal_top] at hfin
    exact (lt_irrefl ⊤) hfin
  have hnat : natCount (excursionPointMeasure f) (Ioc a b ×ˢ retainedExcursion δ) =
      hSfin.toFinset.card := by
    unfold natCount
    rw [hμ, hSfin.encard_eq_coe_toFinset_card]
    simp [ENNReal.toNNReal_natCast]
  rw [hnat]
  have hcard : hSfin.toFinset.card = 1 ↔ S.encard = 1 := by
    rw [hSfin.encard_eq_coe_toFinset_card]
    simp
  rw [hcard, Set.encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hxS : x ∈ S := by rw [hx]; simp
    simp only [S, mem_ofPred_eq] at hxS
    refine ⟨x, hxS.1, hxS.2.1, hxS.2.2.1, hxS.2.2.2, ?_⟩
    intro y hyJ hay hyb hylt
    have hyS : y ∈ S := by
      simp only [S, mem_ofPred_eq]
      exact ⟨hyJ, hay, hyb, hylt⟩
    rw [hx] at hyS
    exact hyS
  · rintro ⟨x, hxJ, hax, hxb, hδx, huniq⟩
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_singleton_iff, S, mem_ofPred_eq]
    constructor
    · rintro ⟨hyJ, hay, hyb, hylt⟩
      exact huniq y hyJ hay hyb hylt
    · intro hy
      subst hy
      exact ⟨hxJ, hax, hxb, hδx⟩

/-- On a good ground path, if `x` is the unique retained jump in the cell, the measurable cell
payload is `Sum.inr` of the mark at `x`. -/
theorem cellPayload_eq_sum_inr {f : DLoc} (hf : GoodGroundPath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {a b δ : ℝ≥0} (hδ : 0 < δ) {x : ℝ≥0}
    (hx : x ∈ passageJumpSet f) (hax : a < x) (hxb : x ≤ b)
    (hδx : δ < (jumpExcursion x f).lifetime)
    (huniq : ∀ y ∈ passageJumpSet f, a < y → y ≤ b →
      δ < (jumpExcursion y f).lifetime → y = x) :
    ∃ n : ℕ, cellPayload a b δ f = Sum.inr (payloadOfIndex n f) ∧
      payloadOfIndex n f =
        ((jumpExcursion x f).lifetimePos, normalizedShape (jumpExcursion x f)) := by
  classical
  have hcount : natCount (measurableExcursionPointMeasure f)
      (Ioc a b ×ˢ retainedExcursion δ) = 1 :=
    (natCount_cell_eq_one_iff hf hξ hδ).mpr ⟨x, hx, hax, hxb, hδx, huniq⟩
  obtain ⟨m, hm⟩ := goodGroundPath_ratLabel_covers hf x hx
  have hcand : cellCandidate a b δ m f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm]; exact hax
    · rw [hm]; exact hxb
    · rw [hm]; exact hx
    · rw [hm]; exact hδx
  have hex : ∃ n, cellCandidate a b δ n f := ⟨m, hcand⟩
  let n := Nat.find hex
  have hn : cellCandidate a b δ n f := Nat.find_spec hex
  have hrat : ratLabel n f = x :=
    huniq (ratLabel n f) hn.2.2.1 hn.1 hn.2.1 hn.2.2.2
  refine ⟨n, ?_, ?_⟩
  · unfold cellPayload
    rw [ite_eq_left hcount]
    unfold firstCellIndexSum
    rw [dite_eq_left hex]
  · unfold payloadOfIndex
    rw [hrat]

/-- If the cell count is not one, the measurable payload is the empty value. -/
theorem cellPayload_eq_inl_of_natCount_ne_one {a b δ : ℝ≥0} {f : DLoc}
    (h : natCount (measurableExcursionPointMeasure f)
      (Ioc a b ×ˢ retainedExcursion δ) ≠ 1) :
    cellPayload a b δ f = Sum.inl () := by
  unfold cellPayload
  rw [ite_eq_right h]


/-- The natural count of a measurable box is the `toNat` of the `encard` of the corresponding
jump set. -/
private lemma natCount_eq_encard_toNat {f : DLoc} (hf : GoodPassagePath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {B : Set (ℝ≥0 × Excursion)} (hB : MeasurableSet B) :
    natCount (measurableExcursionPointMeasure f) B =
      (Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B}).toNat := by
  unfold natCount
  rw [hξ, excursionPointMeasure_apply hf.jumpSet_countable hB]
  cases h : (Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B}) with
  | top =>
    simp [ENat.toENNReal_top]
  | coe n =>
    simp [ENat.toENNReal_coe, ENNReal.toNNReal_natCast]

private lemma natCount_eq_one_iff_encard_eq_one {f : DLoc} (hf : GoodPassagePath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {B : Set (ℝ≥0 × Excursion)} (hB : MeasurableSet B) :
    natCount (measurableExcursionPointMeasure f) B = 1 ↔
      Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B} = 1 := by
  rw [natCount_eq_encard_toNat hf hξ hB]
  cases h : (Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B}) with
  | top => simp
  | coe n => simp

private lemma natCount_eq_zero_iff_encard_eq_zero {f : DLoc} (hf : GoodPassagePath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {B : Set (ℝ≥0 × Excursion)} (hB : MeasurableSet B)
    (hfin : excursionPointMeasure f B < ⊤) :
    natCount (measurableExcursionPointMeasure f) B = 0 ↔
      {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B} = ∅ := by
  have hne_top : Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B} ≠ ⊤ := by
    intro htop
    have h := hfin
    rw [excursionPointMeasure_apply hf.jumpSet_countable hB, htop,
      ENat.toENNReal_top] at h
    exact (lt_irrefl ⊤) h
  rw [natCount_eq_encard_toNat hf hξ hB]
  cases h : (Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B}) with
  | top => exact absurd h hne_top
  | coe n =>
    have hStar : {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B} = ∅ ↔ n = 0 := by
      have h' : ({x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B}).encard = 0 ↔ n = 0 := by
        rw [h]
        simp
      simpa [Set.encard_eq_zero] using h'
    rw [ENat.toNat_natCast]
    exact hStar.symm

private lemma encard_jumpSet_union {f : DLoc} {B₁ B₂ : Set (ℝ≥0 × Excursion)} :
    {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B₁ ∪ B₂} =
      {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B₁} ∪
        {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B₂} := by
  ext x
  simp only [mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hx, h⟩
    rcases h with h1 | h2
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h2⟩
  · rintro (⟨hx, h1⟩ | ⟨hx, h2⟩)
    · exact ⟨hx, Or.inl h1⟩
    · exact ⟨hx, Or.inr h2⟩

private lemma disjoint_jumpSet_of_disjoint {f : DLoc} {B₁ B₂ : Set (ℝ≥0 × Excursion)}
    (hdisj : Disjoint B₁ B₂) :
    Disjoint {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B₁}
      {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B₂} := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact Set.disjoint_left.mp hdisj h1.2 h2.2

/-- On a good ground path, the cell payload lies in `Sum.inr '' (A ×ˢ B)` iff the cell has
exactly one retained point, its lifetime in `A` and its shape in `B`. -/
theorem cellPayload_mem_sum_inr_iff {f : DLoc} (hf : GoodGroundPath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {a b δ : ℝ≥0} (hδ : 0 < δ)
    {A : Set (Set.Ioi (0 : ℝ))} (hA : MeasurableSet A)
    (hAδ : ∀ u ∈ A, (δ : ℝ) < (u : ℝ))
    {B : Set C(I, ℝ)} (hB : MeasurableSet B) :
    cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ B) ↔
      natCount (measurableExcursionPointMeasure f) (Ioc a b ×ˢ cellMark A B) = 1 ∧
      natCount (measurableExcursionPointMeasure f) (Ioc a b ×ˢ cellRest δ A B) = 0 := by
  classical
  let B₁ : Set (ℝ≥0 × Excursion) := Ioc a b ×ˢ cellMark A B
  let B₂ : Set (ℝ≥0 × Excursion) := Ioc a b ×ˢ cellRest δ A B
  let B₀ : Set (ℝ≥0 × Excursion) := Ioc a b ×ˢ retainedExcursion δ
  have hB₁ : MeasurableSet B₁ := measurableSet_Ioc.prod (measurableSet_cellMark hA hB)
  have hB₂ : MeasurableSet B₂ := measurableSet_Ioc.prod (measurableSet_cellRest δ hA hB)
  have hB₀ : MeasurableSet B₀ := measurableSet_Ioc.prod (measurableSet_retainedExcursion δ)
  have hdisj : Disjoint B₁ B₂ :=
    Set.disjoint_prod.mpr (Or.inr (disjoint_cellMark_cellRest δ A B))
  have hunion : B₁ ∪ B₂ = B₀ := by
    rw [← Set.prod_union, union_cellMark_cellRest hAδ]
  have hfin₀ : excursionPointMeasure f B₀ < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_)
      (excursionPointMeasure_window_lt_top hf.toGoodPassagePath (K := b) hδ)
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    exact ⟨⟨lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ a) hp1.1, hp1.2⟩, hp2⟩
  have hfin₁ : excursionPointMeasure f B₁ < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.subset_union_left)) (by rwa [hunion])
  have hfin₂ : excursionPointMeasure f B₂ < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.subset_union_right)) (by rwa [hunion])
  have hne₁ : Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B₁} ≠ ⊤ := by
    intro htop
    have h := hfin₁
    rw [excursionPointMeasure_apply hf.toGoodPassagePath.jumpSet_countable hB₁, htop,
      ENat.toENNReal_top] at h
    exact (lt_irrefl ⊤) h
  have hne₂ : Set.encard {x ∈ passageJumpSet f | (x, jumpExcursion x f) ∈ B₂} ≠ ⊤ := by
    intro htop
    have h := hfin₂
    rw [excursionPointMeasure_apply hf.toGoodPassagePath.jumpSet_countable hB₂, htop,
      ENat.toENNReal_top] at h
    exact (lt_irrefl ⊤) h
  have hcount_union : natCount (measurableExcursionPointMeasure f) B₀ =
      natCount (measurableExcursionPointMeasure f) B₁ +
        natCount (measurableExcursionPointMeasure f) B₂ := by
    rw [← hunion]
    rw [natCount_eq_encard_toNat hf.toGoodPassagePath hξ (hB₁.union hB₂),
      natCount_eq_encard_toNat hf.toGoodPassagePath hξ hB₁,
      natCount_eq_encard_toNat hf.toGoodPassagePath hξ hB₂, encard_jumpSet_union,
      Set.encard_union_eq (disjoint_jumpSet_of_disjoint hdisj), ENat.toNat_add hne₁ hne₂]
  constructor
  · rintro ⟨p, hp, hp_eq⟩
    obtain ⟨hpA, hpB⟩ := hp
    -- p is the mark of a candidate index
    have hcp : cellPayload a b δ f = Sum.inr p := hp_eq.symm
    -- read off the index
    have hcount : natCount (measurableExcursionPointMeasure f) B₀ = 1 := by
      by_contra hne
      rw [cellPayload_eq_inl_of_natCount_ne_one hne] at hcp
      exact Sum.inl_ne_inr hcp
    -- get the unique retained jump x
    have h_exists := (natCount_cell_eq_one_iff hf hξ hδ).mp hcount
    obtain ⟨x, hxJ, hax, hxb, hδx, huniq⟩ := h_exists
    -- show the mark of x is p, hence in cellMark
    obtain ⟨n, hn_eq, hn_payload⟩ := cellPayload_eq_sum_inr hf hξ hδ hxJ hax hxb hδx huniq
    have hxmark : ((jumpExcursion x f).lifetimePos, normalizedShape (jumpExcursion x f)) = p := by
      rw [← hn_payload]
      have hsum : (Sum.inr (payloadOfIndex n f) : CellPayload) = (Sum.inr p : CellPayload) := by
        rw [← hn_eq, hcp]
      exact Sum.inr.inj hsum
    have hxcellMark : jumpExcursion x f ∈ cellMark A B := by
      change (jumpExcursion x f).lifetimePos ∈ A ∧
        normalizedShape (jumpExcursion x f) ∈ B
      have h1 : (jumpExcursion x f).lifetimePos = p.1 := congrArg Prod.fst hxmark
      have h2 : normalizedShape (jumpExcursion x f) = p.2 := congrArg Prod.snd hxmark
      exact ⟨h1.symm ▸ hpA, h2.symm ▸ hpB⟩
    have hxcellRest : jumpExcursion x f ∉ cellRest δ A B := by
      intro hmem
      exact (Set.disjoint_left.mp (disjoint_cellMark_cellRest δ A B)) hxcellMark hmem
    have hT₁ : {y ∈ passageJumpSet f | (y, jumpExcursion y f) ∈ B₁} = {x} := by
      ext y
      simp only [B₁, mem_ofPred_eq, mem_prod, mem_Ioc, mem_singleton_iff]
      constructor
      · rintro ⟨hyJ, ⟨hay, hyb⟩, hymark⟩
        have hret : jumpExcursion y f ∈ retainedExcursion δ :=
          cellMark_subset_retained hAδ hymark
        exact huniq y hyJ hay hyb hret
      · intro hy
        subst hy
        exact ⟨hxJ, ⟨hax, hxb⟩, hxcellMark⟩
    have hT₂ : {y ∈ passageJumpSet f | (y, jumpExcursion y f) ∈ B₂} = ∅ := by
      ext y
      simp only [B₂, mem_ofPred_eq, mem_empty_iff_false, iff_false, mem_prod, mem_Ioc]
      rintro ⟨hyJ, ⟨hay, hyb⟩, hymark⟩
      have hret : jumpExcursion y f ∈ retainedExcursion δ :=
        cellRest_subset_retained δ A B hymark
      have hyx : y = x := huniq y hyJ hay hyb hret
      subst hyx
      exact hxcellRest hymark
    have hn1 : natCount (measurableExcursionPointMeasure f) B₁ = 1 := by
      rw [natCount_eq_one_iff_encard_eq_one hf.toGoodPassagePath hξ hB₁, hT₁]
      simp
    have hn2 : natCount (measurableExcursionPointMeasure f) B₂ = 0 := by
      rw [natCount_eq_zero_iff_encard_eq_zero hf.toGoodPassagePath hξ hB₂ hfin₂, hT₂]
    exact ⟨hn1, hn2⟩
  · rintro ⟨hn1, hn2⟩
    have hcount : natCount (measurableExcursionPointMeasure f) B₀ = 1 := by
      rw [hcount_union, hn1, hn2, add_zero]
    obtain ⟨x, hxJ, hax, hxb, hδx, huniq⟩ := (natCount_cell_eq_one_iff hf hξ hδ).mp hcount
    -- since B₁ has one point, it is the mark of x
    have hT₁_ne : ({y ∈ passageJumpSet f | (y, jumpExcursion y f) ∈ B₁}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [natCount_eq_one_iff_encard_eq_one hf.toGoodPassagePath hξ hB₁, hempty] at hn1
      simp at hn1
    obtain ⟨y, hy⟩ := hT₁_ne
    have hyJ : y ∈ passageJumpSet f := hy.1
    have hyB₁ : (y, jumpExcursion y f) ∈ B₁ := hy.2
    have hyret : jumpExcursion y f ∈ retainedExcursion δ :=
      cellMark_subset_retained hAδ hyB₁.2
    have hyx : y = x := huniq y hyJ hyB₁.1.1 hyB₁.1.2 hyret
    have hxcellMark : jumpExcursion x f ∈ cellMark A B := by
      rw [← hyx]
      exact hyB₁.2
    obtain ⟨n, hn_eq, hn_payload⟩ := cellPayload_eq_sum_inr hf hξ hδ hxJ hax hxb hδx huniq
    refine ⟨((jumpExcursion x f).lifetimePos, normalizedShape (jumpExcursion x f)), ?_, ?_⟩
    · exact ⟨hxcellMark.1, hxcellMark.2⟩
    · rw [← hn_payload]
      exact hn_eq.symm

/-- **E2.3 (cell payload rectangle law).** The law of `cellPayload a b δ` on `Sum.inr` rectangles
`A ×ˢ B` is the formula (C) of the one-cell law. -/
theorem cellPayload_rect_law {a b : ℝ≥0} (hab : a ≤ b) {δ : ℝ≥0} (hδ : 0 < δ)
    {A : Set (Set.Ioi (0 : ℝ))} (hA : MeasurableSet A)
    (hAδ : ∀ u ∈ A, (δ : ℝ) < (u : ℝ))
    {B : Set C(I, ℝ)} (hB : MeasurableSet B) :
    (stableLocalLaw 2 : Measure DLoc) {f | cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ B)}
      = ENNReal.ofReal (Real.exp (-(cellRate a b δ : ℝ))) * (b - a : ℝ≥0∞) *
          lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B := by
  have hae : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc),
      GoodGroundPath f ∧ measurableExcursionPointMeasure f = excursionPointMeasure f :=
    ae_goodGroundPath.and ae_measurableExcursionPointMeasure
  have hset : {f : DLoc | cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ B)} =ᵐ[
      (stableLocalLaw 2 : Measure DLoc)]
      {f : DLoc | natCount (measurableExcursionPointMeasure f) (Ioc a b ×ˢ cellMark A B) = 1 ∧
        natCount (measurableExcursionPointMeasure f) (Ioc a b ×ˢ cellRest δ A B) = 0} := by
    filter_upwards [hae] with f ⟨hf, hξ⟩
    exact propext (cellPayload_mem_sum_inr_iff hf hξ hδ hA hAδ hB)
  rw [measure_congr hset]
  exact oneCell_law hab hδ hA hAδ hB

private lemma cellCandidate_of_firstCellIndexSum {a b δ : ℝ≥0} {f : DLoc} {n : ℕ}
    (h : firstCellIndexSum a b δ f = Sum.inr n) : cellCandidate a b δ n f := by
  classical
  unfold firstCellIndexSum at h
  by_cases hex : ∃ k, cellCandidate a b δ k f
  · rw [dite_eq_left hex] at h
    have hn : Nat.find hex = n := Sum.inr.inj h
    rw [← hn]
    exact Nat.find_spec hex
  · rw [dite_eq_right hex] at h
    simp at h

private lemma payload_mem_lifetimeAbove {a b δ : ℝ≥0} {f : DLoc}
    {p : Set.Ioi (0 : ℝ) × C(I, ℝ)} (hc : cellPayload a b δ f = Sum.inr p) :
    p.1 ∈ lifetimeAbove δ := by
  classical
  unfold cellPayload at hc
  by_cases hnat : natCount (measurableExcursionPointMeasure f)
      (Ioc a b ×ˢ retainedExcursion δ) = 1
  · rw [ite_eq_left hnat] at hc
    cases hfirst : firstCellIndexSum a b δ f with
    | inl u =>
      rw [hfirst] at hc
      simp at hc
    | inr n =>
      rw [hfirst] at hc
      have hp : payloadOfIndex n f = p := Sum.inr.inj hc
      have hcand := cellCandidate_of_firstCellIndexSum hfirst
      simp only [lifetimeAbove, mem_ofPred_eq]
      rw [← hp]
      exact_mod_cast hcand.2.2.2
  · rw [ite_eq_right hnat] at hc
    simp at hc

/-- **E2.3 (empty-cell law).** The probability that the cell does not contain exactly one
retained point is `1 - e^{-λ} λ` with `λ` the cell rate. -/
theorem cellPayload_inl_law {a b : ℝ≥0} (hab : a ≤ b) {δ : ℝ≥0} (hδ : 0 < δ) :
    (stableLocalLaw 2 : Measure DLoc) {f | cellPayload a b δ f = Sum.inl ()}
      = 1 - ENNReal.ofReal (Real.exp (-(cellRate a b δ : ℝ))) * (cellRate a b δ : ℝ≥0∞) := by
  let A : Set (Set.Ioi (0 : ℝ)) := lifetimeAbove δ
  let B : Set C(I, ℝ) := Set.univ
  have hA : MeasurableSet A := measurableSet_lifetimeAbove δ
  have hAδ : ∀ u ∈ A, (δ : ℝ) < (u : ℝ) := fun u hu => hu
  have hB : MeasurableSet B := MeasurableSet.univ
  have hmeas : MeasurableSet
      ((Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload) '' (A ×ˢ B)) :=
    (hA.prod hB).inr_image
  let S : Set DLoc := {f | cellPayload a b δ f ∈
    (Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload) '' (A ×ˢ B)}
  have hmeasS : MeasurableSet S := measurable_cellPayload a b δ hmeas
  have hae : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc),
      GoodGroundPath f ∧ measurableExcursionPointMeasure f = excursionPointMeasure f :=
    ae_goodGroundPath.and ae_measurableExcursionPointMeasure
  have hcompl : {f : DLoc | cellPayload a b δ f = Sum.inl ()} =ᵐ[
      (stableLocalLaw 2 : Measure DLoc)] Sᶜ := by
    filter_upwards [hae] with f _hf
    apply propext
    change (cellPayload a b δ f = Sum.inl ()) ↔
      ¬ (cellPayload a b δ f ∈
        (Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload) '' (A ×ˢ B))
    constructor
    · intro h hmem
      rcases hmem with ⟨p, hp_mem, hp_eq⟩
      rw [h] at hp_eq
      exact Sum.inr_ne_inl hp_eq
    · intro hnot
      cases hc : cellPayload a b δ f with
      | inl u =>
        have hu : u = () := Subsingleton.elim _ _
        subst hu
        rfl
      | inr p =>
        exfalso
        apply hnot
        refine ⟨p, ?_, hc.symm⟩
        exact ⟨payload_mem_lifetimeAbove hc, Set.mem_univ _⟩
  rw [measure_congr hcompl, measure_compl hmeasS (measure_ne_top _ _), measure_univ]
  have hrect : (stableLocalLaw 2 : Measure DLoc) S =
      ENNReal.ofReal (Real.exp (-(cellRate a b δ : ℝ))) * (b - a : ℝ≥0∞) *
        lifetimeLaw 2 A * (excursionLaw : Measure C(I, ℝ)) B :=
    cellPayload_rect_law hab hδ hA hAδ hB
  rw [hrect]
  have hrate : ((b : ℝ≥0∞) - (a : ℝ≥0∞)) * (excursionMeasure 2 (retainedExcursion δ)) =
      (cellRate a b δ : ℝ≥0∞) := by
    rw [← ENNReal.coe_sub]
    unfold cellRate
    have hfin : excursionMeasure 2 (retainedExcursion δ) ≠ ⊤ :=
      ne_of_lt (excursionMeasure_lifetime_slab_lt_top theta_two hδ)
    calc ((b - a : ℝ≥0) : ℝ≥0∞) * (excursionMeasure 2 (retainedExcursion δ))
        = ((b - a : ℝ≥0) : ℝ≥0∞) *
            (((excursionMeasure 2 (retainedExcursion δ)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_toNNReal hfin]
      _ = (((b - a) * (excursionMeasure 2 (retainedExcursion δ)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_mul]
  have hE : (excursionLaw : Measure C(I, ℝ)) univ = 1 := measure_univ
  have hL : lifetimeLaw 2 (lifetimeAbove δ) = excursionMeasure 2 (retainedExcursion δ) :=
    (excursionMeasure_retainedExcursion δ).symm
  rw [hE, mul_one, hL, mul_assoc, hrate]
