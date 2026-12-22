module

public import AdditiveCoalescentCoupling.Nodes.CharacterizationDiscrepancy

@[expose] public section

open MeasureTheory Filter Set unitInterval
open scoped NNReal Topology

namespace AdditiveCoalescentCoupling.Characterization

private noncomputable def lowerTest (a : ℝ) (k : ℕ) : ScalarTest (k : ℝ≥0) where
  toFun v := max 0 (min 1 (1 - (k : ℝ) * (v - a)))
  mem_Icc v := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  lipschitz := by
    apply LipschitzWith.const_max
    apply LipschitzWith.const_min
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show
      1 - (k : ℝ) * (x - a) - (1 - (k : ℝ) * (y - a)) = -(k : ℝ) * (x - y) by ring]
    simp

private theorem tendsto_lowerTest (a v : ℝ) :
    Tendsto (fun k : ℕ => (lowerTest a k).toFun v) atTop
      (𝓝 ((Iic a).indicator (fun _ => (1 : ℝ)) v)) := by
  by_cases hv : v ≤ a
  · have he (k : ℕ) : (lowerTest a k).toFun v = 1 := by
      have hm := mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sub_nonpos.mpr hv)
      change max 0 (min 1 (1 - (k : ℝ) * (v - a))) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simpa only [he, indicator_of_mem (show v ∈ Iic a from hv)] using (tendsto_const_nhds (x := (1 : ℝ)))
  · have hpos : 0 < v - a := sub_pos.mpr (lt_of_not_ge hv)
    have ht : Tendsto (fun k : ℕ => (k : ℝ) * (v - a)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hpos
    rw [indicator_of_notMem (show v ∉ Iic a from hv)]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
    have hh : 1 - (k : ℝ) * (v - a) ≤ 0 := sub_nonpos.mpr hk
    exact (max_eq_left ((min_le_right _ _).trans hh)).symm

variable {ι : Type*} [Fintype ι]

private theorem lower_rectangle_product (a v : ι → ℝ) :
    (∏ i, (Iic (a i)).indicator (fun _ => (1 : ℝ)) (v i)) =
      (pi univ (fun i => Iic (a i))).indicator (fun _ => (1 : ℝ)) v := by
  classical
  by_cases h : v ∈ pi univ (fun i => Iic (a i))
  · rw [indicator_of_mem h]
    have hp := mem_univ_pi.mp h
    simp only [indicator_of_mem (hp _), Finset.prod_const_one]
  · have h' : ∃ i, v i ∉ Iic (a i) := by
      simpa only [mem_univ_pi, not_forall] using h
    obtain ⟨i, hi⟩ := h'
    rw [indicator_of_notMem h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

private theorem tendsto_lower_rectangle (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (a : ι → ℝ) :
    Tendsto (fun k : ℕ => ∫ v, ∏ i, (lowerTest (a i) k).toFun (v i) ∂μ) atTop
      (𝓝 (μ.real (pi univ fun i => Iic (a i)))) := by
  classical
  have hm : MeasurableSet (pi univ fun i => Iic (a i)) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Iic
  have hmeas (k : ℕ) : Measurable (fun v : ι → ℝ => ∏ i, (lowerTest (a i) k).toFun (v i)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (lowerTest (a i) k).lipschitz.continuous.measurable.comp (measurable_pi_apply i)
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := (pi univ fun i => Iic (a i)).indicator (fun _ => (1 : ℝ))) (fun _ => 1)
    (fun k => (hmeas k).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun v => by
      have hb := prod_mem_Icc Finset.univ (fun i _ => (lowerTest (a i) k).mem_Icc (v i))
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2)
    (Eventually.of_forall fun v => by
      rw [← lower_rectangle_product]
      exact tendsto_finsetProd Finset.univ fun i _ => tendsto_lowerTest (a i) (v i))
  simpa only [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one] using h

/-- U4, finite-dimensional identification from bounded Lipschitz product tests. -/
theorem map_grid_eq_of_testMean_eq {μ ν : Measure Path} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x : ι → I)
    (h : ∀ (L : ℝ≥0) (φ : ι → ScalarTest L), testMean μ x φ = testMean ν x φ) :
    μ.map (fun f i => f (x i)) = ν.map (fun f i => f (x i)) := by
  classical
  let E : Path → ι → ℝ := fun f i => f (x i)
  have he : Measurable E := measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _
  have : IsProbabilityMeasure (μ.map E) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map E) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  let C : ι → Set (Set ℝ) := fun _ => range Iic
  have hspan : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) := by
    refine ⟨fun n => Iic (n : ℝ), fun n => ⟨n, rfl⟩, ?_⟩
    ext v
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge v
  apply ext_of_generate_finite (pi univ '' pi univ C)
    (generateFrom_eq_pi (fun _ => (borel_eq_generateFrom_Iic (α := ℝ)).symm) (fun _ => hspan)).symm
    (IsPiSystem.pi fun _ => isPiSystem_Iic) _ (by simp)
  rintro _ ⟨s, hs, rfl⟩
  choose a ha using mem_univ_pi.mp hs
  rw [← funext ha]
  have hseq (k : ℕ) :
      (∫ v, ∏ i, (lowerTest (a i) k).toFun (v i) ∂μ.map E) =
        ∫ v, ∏ i, (lowerTest (a i) k).toFun (v i) ∂ν.map E := by
    have hm : Measurable (fun v : ι → ℝ => ∏ i, (lowerTest (a i) k).toFun (v i)) :=
      Finset.measurable_prod _ fun i _ =>
        (lowerTest (a i) k).lipschitz.continuous.measurable.comp (measurable_pi_apply i)
    rw [integral_map he.aemeasurable hm.aestronglyMeasurable,
      integral_map he.aemeasurable hm.aestronglyMeasurable]
    exact h k fun i => lowerTest (a i) k
  have hlim := tendsto_nhds_unique (tendsto_lower_rectangle (μ.map E) a)
    ((tendsto_lower_rectangle (ν.map E) a).congr fun k => (hseq k).symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hlim

/-- U4, path-law identification on the support of paths with zero endpoints. -/
theorem eq_of_discrepancy_eq_zero {μ ν : Measure Path} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ f ∂μ, f 0 = 0 ∧ f 1 = 0)
    (hν : ∀ᵐ f ∂ν, f 0 = 0 ∧ f 1 = 0) (h : ∀ L, discrepancy μ ν L = 0) : μ = ν := by
  apply BGW.ContinuumTrees.StandardBrownianExcursion.Rotation.eq_of_map_grid μ ν hμ hν
  intro n x _ _
  apply map_grid_eq_of_testMean_eq
  intro L φ
  have hb := testGap_le (μ := μ) (ν := ν) x φ
  rw [h L, mul_zero, testGap, abs_nonpos_iff, sub_eq_zero] at hb
  exact hb

end AdditiveCoalescentCoupling.Characterization
