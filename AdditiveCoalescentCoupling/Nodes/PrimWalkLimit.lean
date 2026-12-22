/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.PrimDiscoveryLaw
public import AdditiveCoalescentCoupling.Defs.Source
public import BGW.StableTrees.Scalar.FiniteVariance
public import BGW.StableTrees.VervaatIto
public import BGW.StableTrees.BrownianExcursion
public import BGW.StableTrees.DiscreteBridgeBasic
public import BGW.StableTrees.OffspringMean
public import BGW.Spine.SizeLocalLimit
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.ContinuumTrees.VervaatBridge
public import BGW.Skorokhod.ScalingMultiplication
public import BGW.Skorokhod.MeasurableMaps

/-!
# Weak limit of the rescaled Prim pre-visit walk

For the Prim child-count vector `K : Fin (n + 1) → ℕ` with the Poisson(1) excursion law, the
pre-visit walk is `W_N(k) = ∑_{j < k} (K_j - 1)` and its rescaled path is
`X_N(u) = N^{-1/2} W_N(⌊N u⌋)` with `N = n + 1`. This module identifies `X_N` with the
BGW Łukasiewicz walk path normalized by `√N / √2`, rescaled by `1 / √2`, and deduces from the
finite-variance invariance principle for Poisson(1) that its law converges to the standard
Brownian excursion law pushed to Skorokhod space by `ofContinuous`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal unitInterval

namespace AdditiveCoalescentCoupling
namespace PrimWalkLimit

open AdditiveCoalescentCoupling.Prim
open AdditiveCoalescentCoupling.PrimDiscovery
open AdditiveCoalescentCoupling.PrimDiscoveryLaw
open BGW
open BGW.Skorokhod
open BGW.StableTrees
open BGW.StableTrees.DiscreteBridge
open BGW.StableTrees.VervaatIto

noncomputable section

/-! ### The Poisson(1) offspring law and its moments -/

/-- The Poisson(1) probability mass function. -/
noncomputable def poissonOne : PMF ℕ := (poissonMeasure 1).toPMF

@[local simp] theorem poissonOne_toMeasure : poissonOne.toMeasure = poissonMeasure 1 :=
  Measure.toPMF_toMeasure _

theorem poissonOne_ne_one : poissonOne 1 ≠ 1 := by
  change poissonMeasure 1 {1} ≠ 1
  rw [poissonMeasure_singleton]
  simp

/-- Criticality, finite second moment and unit variance of the Poisson(1) increment law. -/
theorem poissonOne_moments :
    IsCritical poissonOne ∧
      MemLp (fun n : ℕ => (n : ℝ)) 2 poissonOne.toMeasure ∧
      ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw poissonOne = 1 := by
  let w (n : ℕ) : ℝ := Real.exp (-1) * (1 : ℝ) ^ n / n.factorial
  have hsum : HasSum w 1 := hasSum_one_poissonMeasure 1
  have hrec (n : ℕ) : w (n + 1) * (n + 1 : ℕ) = w n := by
    simp only [w, Nat.factorial_succ, Nat.cast_mul, one_pow, Nat.cast_succ]
    field_simp
  have hfirst : HasSum (fun n => w n * (n : ℝ)) 1 := by
    have ht : HasSum (fun n : ℕ => w (n + 1) * ((n + 1 : ℕ) : ℝ)) 1 := by
      simpa only [hrec] using hsum
    simpa only [Nat.cast_zero, mul_zero, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ)) ht
  have hfalling : HasSum (fun n => w n * (n : ℝ) * ((n : ℝ) - 1)) 1 := by
    have heq (n : ℕ) :
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) =
          w n * (n : ℝ) := by
      rw [hrec, Nat.cast_succ, add_sub_cancel_right]
    have ht : HasSum (fun n : ℕ =>
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) 1 := by
      simpa only [heq] using hfirst
    simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ) * ((n : ℝ) - 1)) ht
  have hcenter : HasSum (fun n => w n * ((n : ℝ) - 1) ^ 2) 1 := by
    convert (hfalling.sub hfirst).add hsum using 1
    · ext n
      ring
    · ring
  have hsquare : HasSum (fun n => w n * (n : ℝ) ^ 2) (1 + 1) := by
    convert hfalling.add hfirst using 1
    ext n
    ring
  have hsq : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), w, NNReal.coe_one]
      using hsquare.summable
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure 1) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hsq
  have hmean : (∫ n : ℕ, (n : ℝ) ∂poissonMeasure 1) = 1 := by
    rw [integral_poissonMeasure]
    simpa only [smul_eq_mul, w, NNReal.coe_one] using hfirst.tsum_eq
  have hc : IsCritical poissonOne := by
    rw [BGW.StableTrees.isCritical_iff_offspringMean_eq_one, poissonOne_toMeasure,
      BGW.LocallyFinite.offspringMean]
    simp only [← ENNReal.ofReal_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal (hmem.integrable (by norm_num))
      (Eventually.of_forall fun _ => Nat.cast_nonneg _), hmean, ENNReal.ofReal_one]
  refine ⟨hc, ?_, ?_⟩
  · simpa only [poissonOne_toMeasure] using hmem
  · rw [stepLaw, poissonOne_toMeasure, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, integral_poissonMeasure]
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, smul_eq_mul, w, NNReal.coe_one]
      using hcenter.tsum_eq

/-- Every positive size is admissible for the Poisson(1) offspring law. -/
theorem poissonOne_admissible (n : ℕ) : Admissible poissonOne (n + 1) := by
  have hpos : 0 < BGW.LocallyFinite.bienaymeLaw (poissonMeasure 1)
      (BGW.LocallyFinite.sizeEvent (n + 1)) :=
    BGW.Spine.bienaymeLaw_poisson_one_sizeEvent_pos (by omega)
  rw [Admissible]
  simpa only [poissonOne_toMeasure] using ne_of_gt hpos

/-! ### The BGW norming and the exact-size walk limit -/

/-- The finite-variance BGW norming `B_m = √m / √2` for the Poisson(1) offspring law. -/
noncomputable def walkNorm (m : ℕ) : ℝ := Real.sqrt (m : ℝ) / Real.sqrt 2

theorem stableDomain_poissonOne : StableDomain poissonOne 2 walkNorm := by
  obtain ⟨hc, hmem, hvar⟩ := poissonOne_moments
  have h := BGW.StableTrees.Scalar.stableDomain_of_finiteVariance hc poissonOne_ne_one hmem
  have hB : (fun n : ℕ => (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw poissonOne) /
      Real.sqrt 2) * Real.sqrt n) = walkNorm := by
    funext m
    rw [hvar, Real.sqrt_one]
    simp only [walkNorm, one_div]
    ring
  rwa [hB] at h

/-- The exact-size Łukasiewicz walk laws for the Poisson(1) offspring law converge to the
normalized Itô excursion law of index two. -/
theorem tendsto_exactWalkLaw_poissonOne :
    Tendsto (fun n => exactWalkLaw poissonOne walkNorm (n + 1) (poissonOne_admissible n))
      atTop (𝓝 (levyExcLaw 2)) := by
  let w : DiscreteWitness 2 :=
    { μ := poissonOne
      B := walkNorm
      h := stableDomain_poissonOne
      q := fun k => k + 1
      hqtop := by simpa using tendsto_add_atTop_nat 1
      hq := poissonOne_admissible }
  have h := BGW.StableTrees.VervaatIto.tendsto_exactWalkLaw_vervaatImage
    (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2) w
  rw [BGW.StableTrees.VervaatIto.vervaatImage_eq_levyExcLaw (by norm_num)] at h
  exact h

/-! ### The pre-visit walk and its rescaled path -/

/-- The pre-visit walk `W_N(k) = ∑_{j < k} (K_j - 1)` of an offspring vector on `N = n + 1`
coordinates. -/
noncomputable def preVisitWalk (n : ℕ) (K : Fin (n + 1) → ℕ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, if h : j < n + 1 then ((K ⟨j, h⟩ : ℤ) - 1) else 0

theorem sum_take_stepWord (n : ℕ) (K : Fin (n + 1) → ℕ) (k : ℕ) (hk : k ≤ n + 1) :
    ((stepWord K).take k).sum = preVisitWalk n K k := by
  induction k with
  | zero => simp [preVisitWalk]
  | succ i ih =>
    rw [List.take_add_one, List.sum_append, ih (by omega)]
    unfold preVisitWalk
    rw [Finset.sum_range_succ]
    have hi' : i < (stepWord K).length := by
      rw [stepWord, List.length_ofFn]; omega
    rw [List.getElem?_eq_getElem hi']
    simp only [Option.toList_some, List.sum_singleton]
    have hlt : i < n + 1 := by omega
    have hget : (stepWord K)[i]'hi' = (K ⟨i, hlt⟩ : ℤ) - 1 := by
      have h := List.getElem_ofFn (f := fun j : Fin (n + 1) => (K j : ℤ) - 1)
        (i := i) (by rw [List.length_ofFn]; exact hlt)
      simpa [stepWord] using h
    rw [hget]
    simp [hlt]

/-- The rescaled pre-visit walk path `X_N(u) = N^{-1/2} W_N(⌊N u⌋)` with `N = n + 1`. -/
noncomputable def primWalkPath (n : ℕ) (K : Fin (n + 1) → ℕ) : D 1 ℝ :=
  stepPath (stepWord K) (Real.sqrt (n + 1 : ℕ))

theorem primWalkPath_apply (n : ℕ) (K : Fin (n + 1) → ℕ) (u : Set.Icc (0 : ℝ) 1) :
    primWalkPath n K u =
      (preVisitWalk n K ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ : ℝ) / Real.sqrt (n + 1 : ℕ) := by
  unfold primWalkPath stepPath
  simp only [coe_mk]
  have hk : ⌊((stepWord K).length : ℝ) * (u : ℝ)⌋₊ ≤ n + 1 := by
    simp only [stepWord, List.length_ofFn]
    exact Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) u.2.2)
  rw [sum_take_stepWord n K _ hk]
  simp only [stepWord, List.length_ofFn]

/-- The law of the rescaled pre-visit walk path under the Poisson(1) excursion law. -/
noncomputable def primWalkLaw (n : ℕ) : ProbabilityMeasure (D 1 ℝ) :=
  (poissonExcursionLaw n).toProbabilityMeasure.map (primWalkPath n)

theorem primWalkPath_eq_mulPath (n : ℕ) (K : Fin (n + 1) → ℕ) :
    primWalkPath n K =
      mulPath (1 / Real.sqrt 2) (vecPath walkNorm (n + 1) K) := by
  ext u
  change ((stepWord K).take ⌊((stepWord K).length : ℝ) * (u : ℝ)⌋₊).sum /
      Real.sqrt (n + 1 : ℕ) =
    (1 / Real.sqrt 2) *
      (((stepWord K).take ⌊((stepWord K).length : ℝ) * (u : ℝ)⌋₊).sum /
        walkNorm (n + 1))
  simp only [stepWord, List.length_ofFn]
  unfold walkNorm
  have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqrtN : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

/-! ### Continuity of path scaling -/

theorem continuous_mulPath_const (c : ℝ) :
    Continuous (fun f : D 1 ℝ => mulPath (T := 1) c f) := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  obtain ⟨tau, hdisp, hpath⟩ := (tendsto_iff_exists_timeChange.mp
    (continuous_id.continuousAt (x := f)))
  rw [ContinuousAt, tendsto_iff_exists_timeChange]
  refine ⟨tau, hdisp, ?_⟩
  have hlim : Tendsto (fun g : D 1 ℝ => |c| * (⨆ t, dist (g (tau g t)) (f t)))
      (𝓝 f) (𝓝 0) := by
    simpa using hpath.const_mul |c|
  refine squeeze_zero (fun g => ?_) (fun g => ?_) hlim
  · exact le_ciSup_of_le
      (bddAbove_comp_dist (by norm_num : (0 : ℝ) ≤ 1) (mulPath (T := 1) c g)
        (mulPath (T := 1) c f) (tau g))
      ⟨0, le_rfl, by norm_num⟩ dist_nonneg
  · refine ciSup_le fun t => ?_
    change dist (c * g (tau g t)) (c * f t) ≤ |c| * _
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_comp_dist (by norm_num) g f (tau g)) t) (abs_nonneg c)

/-! ### Identification of the Poisson excursion law with the BGW exact walk law -/

theorem map_vecPath_poissonExcursionLaw (n : ℕ) :
    (poissonExcursionLaw n).map (vecPath walkNorm (n + 1)) =
      (exactWalkLaw poissonOne walkNorm (n + 1) (poissonOne_admissible n) :
        Measure (D 1 ℝ)) := by
  simp only [exactWalkLaw, ProbabilityMeasure.toMeasure_map]
  congr 1
  rw [coe_conditionedVecOrJunk poissonOne (n + 1) (countExcursions (n + 1))
    (offspringVec_countExcursions_ne_zero (poissonOne_admissible n))]
  unfold poissonExcursionLaw offspringVec
  simp only [poissonOne_toMeasure]

theorem primWalkLaw_eq (n : ℕ) :
    primWalkLaw n =
      (exactWalkLaw poissonOne walkNorm (n + 1) (poissonOne_admissible n)).map
        (mulPath (1 / Real.sqrt 2)) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [primWalkLaw, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  have hpath : primWalkPath n = mulPath (1 / Real.sqrt 2) ∘ vecPath walkNorm (n + 1) := by
    funext K
    exact primWalkPath_eq_mulPath n K
  rw [hpath, ← Measure.map_map (continuous_mulPath_const _).measurable
    (DiscreteBridge.measurable_vecPath walkNorm (n + 1)), map_vecPath_poissonExcursionLaw]

theorem levyExcLaw_two_map_mulPath :
    (levyExcLaw 2).map (mulPath (1 / Real.sqrt 2)) =
      (excursionLaw : ProbabilityMeasure C(I, ℝ)).map (ofContinuous (T := 1) (E := ℝ)) := by
  have hlevy : (levyExcLaw 2 : ProbabilityMeasure (D 1 ℝ)) =
      BGW.ContinuumTrees.VervaatBridge.law.map
        (fun e : C(I, ℝ) => ofContinuous (T := 1) (E := ℝ) (Real.sqrt 2 • e)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact BGW.StableTrees.BrownianIdentification.levyExcLaw_two
  rw [hlevy]
  change (BGW.ContinuumTrees.VervaatBridge.law.map
        (fun e : C(I, ℝ) => ofContinuous (T := 1) (E := ℝ) (Real.sqrt 2 • e))).map
        (mulPath (1 / Real.sqrt 2)) =
      (BGW.ContinuumTrees.StandardBrownianExcursion.law :
        ProbabilityMeasure C(I, ℝ)).map (ofContinuous (T := 1) (E := ℝ))
  rw [BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change Measure.map (mulPath (T := 1) (1 / Real.sqrt 2))
      (Measure.map (ofContinuous (T := 1) (E := ℝ) ∘
        fun e : C(I, ℝ) => Real.sqrt 2 • e)
        (BGW.ContinuumTrees.VervaatBridge.law : Measure C(I, ℝ))) =
    Measure.map (ofContinuous (T := 1) (E := ℝ))
      (BGW.ContinuumTrees.VervaatBridge.law : Measure C(I, ℝ))
  rw [Measure.map_map (continuous_mulPath_const _).measurable
    (BGW.Skorokhod.measurable_ofContinuous.comp (continuous_const_smul _).measurable)]
  apply Measure.map_congr
  filter_upwards with e
  ext t
  change (1 / Real.sqrt 2) *
      (ofContinuous (T := 1) (E := ℝ) (Real.sqrt 2 • e)) t =
    (ofContinuous (T := 1) (E := ℝ) e) t
  change (1 / Real.sqrt 2) * (Real.sqrt 2 * e t) = e t
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp

/-- The pre-visit walk of the Prim child-count vector is the Prim walk of the rooted tree. -/
theorem preVisitWalk_primCounts {n : ℕ} (R : RootedTreeClock (V n)) (k : ℕ) (hk : k ≤ n + 1) :
    preVisitWalk n (primCounts R) k = R.primWalk k :=
  (primWalk_eq_sum_range R k hk).symm

/-- The rescaled pre-visit walk of the Prim child counts is the rescaled Prim walk. -/
theorem primWalkPath_primCounts {n : ℕ} (R : RootedTreeClock (V n)) (u : I) :
    primWalkPath n (primCounts R) u =
      (R.primWalk ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ : ℝ) / Real.sqrt (n + 1 : ℕ) := by
  rw [primWalkPath_apply]
  have hk : ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ ≤ n + 1 :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) u.2.2)
  rw [preVisitWalk_primCounts R _ hk]

theorem map_primWalkPath_primDiscoveryLaw (n : ℕ) :
    (primDiscoveryLaw n).map
        (fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => primWalkPath n x.1) =
      (poissonExcursionLaw n).map (primWalkPath n) := by
  change Measure.map (primWalkPath n ∘ Prod.fst) (primDiscoveryLaw n) =
    Measure.map (primWalkPath n) (poissonExcursionLaw n)
  rw [← Measure.map_map (measurable_of_countable _) measurable_fst, primCounts_law n]

/-! ### Main theorem -/

/-- **Weak limit of the rescaled pre-visit walk.** Under the Poisson(1) excursion law on
`Fin (n + 1) → ℕ`, the law of `u ↦ (n + 1)^{-1/2} W_{n+1}(⌊(n + 1) u⌋)` converges in
Skorokhod space `D[0,1]` to the law of the standard Brownian excursion pushed forward by
`ofContinuous`. -/
theorem tendsto_primWalk_law :
    Tendsto primWalkLaw atTop
      (𝓝 ((excursionLaw : ProbabilityMeasure C(I, ℝ)).map (ofContinuous (T := 1) (E := ℝ)))) := by
  have hcont : Continuous (fun x : D 1 ℝ => mulPath (T := 1) (1 / Real.sqrt 2) x) :=
    continuous_mulPath_const _
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => exactWalkLaw poissonOne walkNorm (n + 1) (poissonOne_admissible n))
    (levyExcLaw 2) tendsto_exactWalkLaw_poissonOne hcont
  rw [levyExcLaw_two_map_mulPath] at hmap
  refine hmap.congr' (Eventually.of_forall fun n => ?_)
  exact (primWalkLaw_eq n).symm

/-- The same limit for the joint law of Prim child counts and discovery clocks, using the
marginal law of the child counts. -/
theorem tendsto_primWalk_law_primDiscovery :
    Tendsto (fun n => ((primDiscoveryLaw n).toProbabilityMeasure).map
      (fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => primWalkPath n x.1)) atTop
      (𝓝 ((excursionLaw : ProbabilityMeasure C(I, ℝ)).map
        (ofContinuous (T := 1) (E := ℝ)))) := by
  refine tendsto_primWalk_law.congr' (Eventually.of_forall fun n => ?_)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [primWalkLaw, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  exact (map_primWalkPath_primDiscoveryLaw n).symm

end

end PrimWalkLimit
end AdditiveCoalescentCoupling
