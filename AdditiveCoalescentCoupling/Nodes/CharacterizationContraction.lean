module

public import AdditiveCoalescentCoupling.Nodes.CharacterizationDiscrepancy
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped NNReal Topology
open AdditiveCoalescentCoupling.ContactRegularity

namespace AdditiveCoalescentCoupling.Characterization

variable {ι : Type*} [Fintype ι]

/-- Pull a scalar test back along the affine map used in the reconstruction. -/
noncomputable def ScalarTest.affine {L K : ℝ≥0} (φ : ScalarTest L) (a w : ℝ)
    (hw : |w| ≤ K) : ScalarTest (L * K) where
  toFun t := φ.toFun (a + w * t)
  mem_Icc t := φ.mem_Icc _
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (φ.lipschitz.dist_le_mul _ _).trans ?_
    have he : (a + w * x) - (a + w * y) = w * (x - y) := by ring
    simp only [Real.dist_eq, he, abs_mul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) L.coe_nonneg

noncomputable def conditionalTest {L : ℝ≥0} (μ : Measure Path) (x : ι → I)
    (φ : ι → ScalarTest L) (z : ContactCode) : ℝ :=
  ∫ g : Family, ∏ i, (φ i).toFun (reconstruct z g (x i))
    ∂(Measure.infinitePi fun _ : ℕ => μ)

private theorem measurable_reconstructedTest {L : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L) :
    Measurable (fun zg : ContactCode × Family => ∏ i, (φ i).toFun (reconstruct zg.1 zg.2 (x i))) :=
  Finset.measurable_prod _ fun i _ =>
    (φ i).lipschitz.continuous.measurable.comp (measurable_reconstruct (x i))

theorem measurable_conditionalTest {L : ℝ≥0} (μ : Measure Path) [IsProbabilityMeasure μ]
    (x : ι → I) (φ : ι → ScalarTest L) : Measurable (conditionalTest μ x φ) :=
  (measurable_reconstructedTest x φ).stronglyMeasurable.integral_prod_right'.measurable

private theorem integrable_reconstructedTest {L : ℝ≥0} (μ : Measure Path)
    [IsProbabilityMeasure μ] (ρ : Measure ContactCode) [IsFiniteMeasure ρ]
    (x : ι → I) (φ : ι → ScalarTest L) :
    Integrable (fun zg : ContactCode × Family => ∏ i, (φ i).toFun (reconstruct zg.1 zg.2 (x i)))
      (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)) :=
  integrable_of_mem_Icc (measurable_reconstructedTest x φ)
    (fun _ => prod_mem_Icc _ fun i _ => (φ i).mem_Icc _)

theorem integrable_conditionalTest {L : ℝ≥0} (μ : Measure Path)
    [IsProbabilityMeasure μ] (ρ : Measure ContactCode) [IsFiniteMeasure ρ]
    (x : ι → I) (φ : ι → ScalarTest L) : Integrable (conditionalTest μ x φ) ρ :=
  (integrable_reconstructedTest μ ρ x φ).integral_prod_left

/-- The reconstruction law in the form of iterated expectations of finite evaluation tests. -/
theorem testMean_eq_integral_conditionalTest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Path} (hf : Measurable f)
    (hcf : CharacterizationHypotheses P f) {L : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L) :
    testMean (P.map f) x φ = ∫ z, conditionalTest (P.map f) x φ z ∂P.map (contactCode ∘ f) := by
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (contactCode ∘ f)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_contactCode.comp hf).aemeasurable).2 inferInstance
  let F : (ι → ℝ) → ℝ := fun v => ∏ i, (φ i).toFun (v i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    (φ i).lipschitz.continuous.measurable.comp (measurable_pi_apply i)
  have hR : Measurable (fun zg : ContactCode × Family => fun i => reconstruct zg.1 zg.2 (x i)) :=
    measurable_pi_iff.mpr fun i => measurable_reconstruct (x i)
  unfold testMean
  rw [integral_map hf.aemeasurable (measurable_testValue x φ).aestronglyMeasurable]
  change (∫ ω, (F ∘ fun ω i => f ω (x i)) ω ∂P) = _
  rw [(evaluation_hasLaw hf hcf x).integral_comp hF.aestronglyMeasurable,
    integral_map hR.aemeasurable hF.aestronglyMeasurable]
  apply integral_prod
  exact integrable_reconstructedTest _ _ x φ

section Grouping

variable {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Finite product tests factor over the fibers of the child index map. -/
theorem integral_grouped_test {L : ℝ≥0} (μ : Measure Path) [IsProbabilityMeasure μ]
    (J : ι → ℕ) (u : ι → I) (ψ : ι → ScalarTest L) :
    (∫ g : Family, ∏ i, (ψ i).toFun (g (J i) (u i)) ∂(Measure.infinitePi fun _ : ℕ => μ)) =
      ∏ j : Finset.univ.image J, testMean μ
        (fun i : {i // J i = j} => u i) (fun i : {i // J i = j} => ψ i) := by
  classical
  let s := Finset.univ.image J
  let ξ (j : s) (g : Path) := testValue (fun i : {i // J i = j} => u i)
    (fun i : {i // J i = j} => ψ i) g
  have hgroup (g : Family) :
      (∏ i, (ψ i).toFun (g (J i) (u i))) = ∏ j : s, ξ j (g j) := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (t := s) (fun i _ => Finset.mem_image_of_mem J (Finset.mem_univ i))]
    rw [← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro j _
    unfold ξ testValue
    rw [← Finset.prod_subtype (Finset.univ.filter (fun i => J i = j)) (by simp)
      (fun i => (ψ i).toFun (g j (u i)))]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hgroup]
  have hInd : iIndepFun (fun (i : ℕ) (g : Family) => g i) (Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hmeas (j : s) : Measurable (ξ j) := measurable_testValue _ _
  rw [(hInd.precomp Subtype.val_injective).integral_fun_prod_comp
    (fun j => (measurable_pi_apply j.val).aemeasurable)
    (fun j => (hmeas j).aestronglyMeasurable)]
  congr 1
  funext j
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j.val).hasLaw.integral_comp
    (hmeas j).aestronglyMeasurable

private theorem sum_fiber_card (J : ι → ℕ) :
    (∑ j : Finset.univ.image J, (Fintype.card {i // J i = j} : ℝ)) = Fintype.card ι := by
  classical
  exact_mod_cast (show (∑ j : Finset.univ.image J, Fintype.card {i // J i = j}) =
      Fintype.card ι from by
    simp_rw [Fintype.card_subtype]
    refine (Finset.sum_coe_sort (s := Finset.univ.image J)
      (f := fun j => (Finset.univ.filter fun i => J i = j).card)).trans ?_
    simpa only [Finset.card_univ] using (Finset.card_eq_sum_card_image J Finset.univ).symm)

/-- U3, pointwise step. Grouping by child index costs at most the sum of the group sizes. -/
theorem conditionalTest_gap_le {L K : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L)
    (z : ContactCode) (hW : ∀ i, 0 ≤ reconW z (x i) ∧ reconW z (x i) ≤ K) :
    |conditionalTest μ x φ z - conditionalTest ν x φ z| ≤
      (Fintype.card ι : ℝ) * discrepancy μ ν (L * K) := by
  classical
  let J i := reconJ z (x i)
  let u i := reconU z (x i)
  let ψ i := (φ i).affine (reconA z (x i)) (reconW z (x i))
    (by simpa only [abs_of_nonneg (hW i).1] using (hW i).2)
  change |(∫ g : Family, ∏ i, (ψ i).toFun (g (J i) (u i)) ∂(Measure.infinitePi fun _ : ℕ => μ)) -
    (∫ g : Family, ∏ i, (ψ i).toFun (g (J i) (u i)) ∂(Measure.infinitePi fun _ : ℕ => ν))| ≤ _
  rw [integral_grouped_test, integral_grouped_test]
  refine (abs_prod_sub_prod_le Finset.univ
    (fun _ _ => testMean_mem_Icc μ _ _) (fun _ _ => testMean_mem_Icc ν _ _)).trans ?_
  refine (Finset.sum_le_sum (s := (Finset.univ : Finset (Finset.univ.image J)))
    (fun j _ => by
      simpa only [testGap] using testGap_le (μ := μ) (ν := ν)
        (fun i : {i // J i = j} => u i) (fun i : {i // J i = j} => ψ i))).trans_eq ?_
  rw [← Finset.sum_mul, sum_fiber_card]

end Grouping

/-- A measurable bound that is almost surely in `[0,1)` is uniformly below one with
positive probability on some event. -/
theorem exists_shrink_event {ρ : Measure ContactCode} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ z ∂ρ, 0 ≤ shrinkBound z ∧ shrinkBound z < 1) :
    ∃ α : ℝ≥0, α < 1 ∧ 0 < ρ.real {z | shrinkBound z ≤ α} := by
  by_contra! hα
  have hn (q : {q : ℚ // 0 ≤ q ∧ q < 1}) :
      ∀ᵐ z ∂ρ, (q : ℝ) < shrinkBound z := by
    let a : ℝ≥0 := ⟨(q : ℝ), Rat.cast_nonneg.mpr q.2.1⟩
    have ha : a < 1 := by
      rw [← NNReal.coe_lt_coe]
      change ((q : ℚ) : ℝ) < 1
      exact_mod_cast q.2.2
    have hzero : ρ {z | shrinkBound z ≤ a} = 0 := by
      exact ((ENNReal.toReal_eq_zero_iff (ρ {z | shrinkBound z ≤ a})).mp
        (le_antisymm (hα a ha) ENNReal.toReal_nonneg)).resolve_right (measure_ne_top _ _)
    change ∀ᵐ z ∂ρ, (a : ℝ) < shrinkBound z
    simpa only [ae_iff, not_lt] using hzero
  have hbad : ∀ᵐ z ∂ρ, False := by
    filter_upwards [h, ae_all_iff.mpr hn] with z hz hq
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hz.2
    have hq₀ : 0 ≤ q := Rat.cast_nonneg.mp (hz.1.trans hq₁.le)
    exact (hq ⟨q, hq₀, by exact_mod_cast hq₂⟩).not_gt hq₁
  simp [ae_iff] at hbad

section Contraction

variable {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {ρ : Measure ContactCode} [IsProbabilityMeasure ρ]

/-- U3, integrated step. A positive-probability strict contraction of all weights
forces the discrepancy at every scale to vanish. -/
theorem discrepancy_eq_zero
    (hμ : ∀ {L : ℝ≥0} {n : ℕ} (x : Fin (n + 1) → I) (φ : Fin (n + 1) → ScalarTest L),
      testMean μ x φ = ∫ z, conditionalTest μ x φ z ∂ρ)
    (hν : ∀ {L : ℝ≥0} {n : ℕ} (x : Fin (n + 1) → I) (φ : Fin (n + 1) → ScalarTest L),
      testMean ν x φ = ∫ z, conditionalTest ν x φ z ∂ρ)
    (hw : ∀ {n : ℕ} (x : Fin (n + 1) → I), ∀ᵐ z ∂ρ,
      0 ≤ shrinkBound z ∧ shrinkBound z < 1 ∧
        ∀ i, 0 ≤ reconW z (x i) ∧ reconW z (x i) ≤ shrinkBound z)
    (L : ℝ≥0) : discrepancy μ ν L = 0 := by
  classical
  obtain ⟨α, hα, hp⟩ := exists_shrink_event ((hw (fun _ : Fin 1 => 0)).mono fun _ h => ⟨h.1, h.2.1⟩)
  let B : Set ContactCode := {z | shrinkBound z ≤ α}
  have hB : MeasurableSet B := measurableSet_le measurable_shrinkBound measurable_const
  have hstep (K : ℝ≥0) : discrepancy μ ν K ≤ discrepancy μ ν (K * α) := by
    let d := discrepancy μ ν K
    let e := discrepancy μ ν (K * α)
    have hde : d ≤ d - ρ.real B * (d - e) := by
      apply discrepancy_le
      intro n x φ
      let m : ℝ := ↑(n + 1)
      let H : ContactCode → ℝ := fun z => conditionalTest μ x φ z - conditionalTest ν x φ z
      let G : ContactCode → ℝ := fun z => m * d - B.indicator (fun _ => m * (d - e)) z
      have hμi := integrable_conditionalTest μ ρ x φ
      have hνi := integrable_conditionalTest ν ρ x φ
      have hGi : Integrable G ρ :=
        (integrable_const _).sub ((integrable_const _).indicator hB)
      have hle : ∀ᵐ z ∂ρ, ‖H z‖ ≤ G z := by
        filter_upwards [hw x] with z hz
        rw [Real.norm_eq_abs]
        by_cases h : z ∈ B
        · have hb := conditionalTest_gap_le (μ := μ) (ν := ν) (K := α) x φ z
            (fun i => ⟨(hz.2.2 i).1, (hz.2.2 i).2.trans h⟩)
          simpa only [H, G, indicator_of_mem h, Fintype.card_fin, m, e, mul_sub, sub_sub_cancel]
            using hb
        · have hb := conditionalTest_gap_le (μ := μ) (ν := ν) (K := 1) x φ z
            (fun i => ⟨(hz.2.2 i).1, (hz.2.2 i).2.trans hz.2.1.le⟩)
          simpa only [H, G, indicator_of_notMem h, sub_zero, Fintype.card_fin, m, d, mul_one]
            using hb
      calc
        testGap μ ν x φ = ‖∫ z, H z ∂ρ‖ := by
          rw [testGap, hμ, hν, Real.norm_eq_abs, integral_sub hμi hνi]
        _ ≤ ∫ z, G z ∂ρ := (norm_integral_le_integral_norm H).trans
          (integral_mono_ae (hμi.sub hνi).norm hGi hle)
        _ = m * (d - ρ.real B * (d - e)) := by
          unfold G
          rw [integral_sub (integrable_const _)
            ((integrable_const _).indicator hB), integral_const, integral_indicator_const _ hB]
          simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
          ring
    have hprod : ρ.real B * (d - e) ≤ 0 := by linarith
    have hp' : 0 < ρ.real B := hp
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod hp')
  have hpow (n : ℕ) : discrepancy μ ν L ≤ discrepancy μ ν (L * α ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ, ← mul_assoc] using ih.trans (hstep (L * α ^ n))
  have ht : Tendsto (fun n : ℕ => L * α ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := L)).mul (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hα)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_discrepancy ht) hpow)
    (discrepancy_nonneg L)

end Contraction

end AdditiveCoalescentCoupling.Characterization
