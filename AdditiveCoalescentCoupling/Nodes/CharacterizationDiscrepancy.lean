module

public import AdditiveCoalescentCoupling.Nodes.CharacterizationReconstruction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Set unitInterval
open scoped NNReal Topology

namespace AdditiveCoalescentCoupling.Characterization

/-- Scalar factors of the finite evaluation tests. -/
structure ScalarTest (L : ℝ≥0) where
  toFun : ℝ → ℝ
  lipschitz : LipschitzWith L toFun
  mem_Icc : ∀ t, toFun t ∈ Icc 0 1

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem prod_mem_Icc (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, a i ∈ Icc 0 1) :
    (∏ i ∈ s, a i) ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg fun i hi => (ha i hi).1,
    by
      have h : (∏ i ∈ s, a i) ≤ ∏ _i ∈ s, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2)
      simpa using h⟩

omit [Fintype ι] in
theorem abs_prod_sub_prod_le (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, a i ∈ Icc 0 1) (hb : ∀ i ∈ s, b i ∈ Icc 0 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha' j (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have hb' j (hj : j ∈ s) := hb j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i s)
    have hbs := prod_mem_Icc s hb'
    calc
      _ = |(a i - b i) * (∏ j ∈ s, b j) + a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)| := by
        congr 1
        ring
      _ ≤ |(a i - b i) * (∏ j ∈ s, b j)| +
          |a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hai.1, abs_of_nonneg hbs.1]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hbs.2)
          ((mul_le_of_le_one_left (abs_nonneg _) hai.2).trans (ih ha' hb'))

theorem integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) (hb : ∀ ω, g ω ∈ Icc 0 1) :
    Integrable g μ := by
  refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
    exact (hb ω).2

theorem integral_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) (hb : ∀ ω, g ω ∈ Icc 0 1) :
    (∫ ω, g ω ∂μ) ∈ Icc 0 1 := by
  refine ⟨integral_nonneg fun ω => (hb ω).1, ?_⟩
  simpa using integral_mono (integrable_of_mem_Icc (μ := μ) hg hb) (integrable_const (1 : ℝ))
    (fun ω => (hb ω).2)

noncomputable def testValue {L : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L) (g : Path) : ℝ :=
  ∏ i, (φ i).toFun (g (x i))

theorem measurable_testValue {L : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L) :
    Measurable (testValue x φ) :=
  Finset.measurable_prod _ fun i _ =>
    (φ i).lipschitz.continuous.measurable.comp (ContinuousMap.measurable_eval _)

theorem testValue_mem_Icc {L : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L) (g : Path) :
    testValue x φ g ∈ Icc 0 1 :=
  prod_mem_Icc _ fun i _ => (φ i).mem_Icc _

noncomputable def testMean {L : ℝ≥0} (μ : Measure Path) (x : ι → I) (φ : ι → ScalarTest L) : ℝ :=
  ∫ g, testValue x φ g ∂μ

theorem testMean_mem_Icc {L : ℝ≥0} (μ : Measure Path) [IsProbabilityMeasure μ]
    (x : ι → I) (φ : ι → ScalarTest L) : testMean μ x φ ∈ Icc 0 1 :=
  integral_mem_Icc (measurable_testValue x φ) (testValue_mem_Icc x φ)

noncomputable def testGap {L : ℝ≥0} (μ ν : Measure Path) (x : ι → I)
    (φ : ι → ScalarTest L) : ℝ :=
  |testMean μ x φ - testMean ν x φ|

def gapSet (μ ν : Measure Path) (L : ℝ≥0) : Set ℝ :=
  {v | ∃ (n : ℕ) (x : Fin (n + 1) → I) (φ : Fin (n + 1) → ScalarTest L),
    v = testGap μ ν x φ / (↑(n + 1) : ℝ)}

/-- U2. Supremum of the normalized gaps over all nonempty finite grids. -/
noncomputable def discrepancy (μ ν : Measure Path) (L : ℝ≥0) : ℝ :=
  sSup (gapSet μ ν L)

variable {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem gapSet_nonempty (L : ℝ≥0) : (gapSet μ ν L).Nonempty :=
  ⟨_, 0, fun _ => 0, fun _ => ⟨fun _ => 0, LipschitzWith.const' 0, fun _ => by simp⟩, rfl⟩

private theorem abs_sub_le_one {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private theorem gapSet_bddAbove (L : ℝ≥0) : BddAbove (gapSet μ ν L) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, x, φ, rfl⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have h := abs_sub_le_one (testMean_mem_Icc μ x φ) (testMean_mem_Icc ν x φ)
  simpa [testGap] using h.trans (show (1 : ℝ) ≤ ↑(n + 1) by exact_mod_cast Nat.succ_pos n)

theorem discrepancy_nonneg (L : ℝ≥0) : 0 ≤ discrepancy μ ν L := by
  obtain ⟨v, hv⟩ := gapSet_nonempty (μ := μ) (ν := ν) L
  refine le_trans ?_ (le_csSup (gapSet_bddAbove L) hv)
  obtain ⟨n, x, φ, rfl⟩ := hv
  exact div_nonneg (abs_nonneg _) (by positivity)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem discrepancy_le {L : ℝ≥0} {b : ℝ}
    (h : ∀ (n : ℕ) (x : Fin (n + 1) → I) (φ : Fin (n + 1) → ScalarTest L),
      testGap μ ν x φ ≤ (↑(n + 1) : ℝ) * b) : discrepancy μ ν L ≤ b := by
  refine csSup_le (gapSet_nonempty (μ := μ) (ν := ν) L) ?_
  rintro _ ⟨n, x, φ, rfl⟩
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h n x φ)

theorem discrepancy_le_one (L : ℝ≥0) : discrepancy μ ν L ≤ 1 :=
  by
  apply discrepancy_le
  intro n x φ
  have h := abs_sub_le_one (testMean_mem_Icc μ x φ) (testMean_mem_Icc ν x φ)
  exact h.trans (by simp)

theorem testGap_le {L : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L) :
    testGap μ ν x φ ≤ (Fintype.card ι : ℝ) * discrepancy μ ν L := by
  classical
  cases h : Fintype.card ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp [testGap, testMean, testValue]
  | succ n =>
    let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq h
    have he (ξ : Measure Path) : testMean ξ (x ∘ e.symm) (φ ∘ e.symm) = testMean ξ x φ := by
      unfold testMean testValue
      congr 1
      funext g
      exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
    have hs : testGap μ ν (x ∘ e.symm) (φ ∘ e.symm) / (↑(n + 1) : ℝ) ∈ gapSet μ ν L :=
      ⟨n, x ∘ e.symm, φ ∘ e.symm, rfl⟩
    have hb := le_csSup (gapSet_bddAbove L) hs
    simp only [testGap, he] at hb
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hb

theorem discrepancy_mono {L K : ℝ≥0} (h : L ≤ K) :
    discrepancy μ ν L ≤ discrepancy μ ν K := by
  apply discrepancy_le
  intro n x φ
  simpa only [Fintype.card_fin, testGap, testMean, testValue] using testGap_le (μ := μ) (ν := ν) x
    (fun i => (⟨(φ i).toFun, (φ i).lipschitz.weaken h, (φ i).mem_Icc⟩ : ScalarTest K))

noncomputable def smallScale (L : ℝ≥0) (g : Path) : ℝ :=
  min 1 ((L : ℝ) * ‖g‖)

theorem smallScale_mem_Icc (L : ℝ≥0) (g : Path) : smallScale L g ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (mul_nonneg L.coe_nonneg (norm_nonneg _)), min_le_left _ _⟩

theorem measurable_smallScale (L : ℝ≥0) : Measurable (smallScale L) :=
  measurable_const.min (measurable_const.mul (continuous_norm.measurable))

private theorem abs_testMean_sub_origin_le {L : ℝ≥0} (x : ι → I) (φ : ι → ScalarTest L) :
    |testMean μ x φ - testValue x φ 0| ≤
      (Fintype.card ι : ℝ) * ∫ g, smallScale L g ∂μ := by
  have hm := integrable_of_mem_Icc (μ := μ) (measurable_testValue x φ) (testValue_mem_Icc x φ)
  have hc := integrable_const (μ := μ) (testValue x φ 0)
  have hconst : (∫ _ : Path, testValue x φ 0 ∂μ) = testValue x φ 0 := by simp
  rw [testMean, ← hconst, ← integral_sub hm hc, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hm.sub hc).norm
    ((integrable_of_mem_Icc (measurable_smallScale L) (smallScale_mem_Icc L)).const_mul _) ?_
  intro g
  dsimp only
  rw [Real.norm_eq_abs]
  refine (abs_prod_sub_prod_le Finset.univ
    (fun i _ => (φ i).mem_Icc _) (fun i _ => (φ i).mem_Icc _)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  simp only [ContinuousMap.zero_apply]
  refine le_min (abs_sub_le_one ((φ i).mem_Icc _) ((φ i).mem_Icc _)) ?_
  have hh := (φ i).lipschitz.dist_le_mul (g (x i)) 0
  rw [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (x i)) L.coe_nonneg)

theorem discrepancy_le_smallScale (L : ℝ≥0) :
    discrepancy μ ν L ≤ (∫ g, smallScale L g ∂μ) + ∫ g, smallScale L g ∂ν := by
  apply discrepancy_le
  intro n x φ
  unfold testGap
  rw [mul_add]
  simpa only [Fintype.card_fin] using
    (abs_sub_le (testMean μ x φ) (testValue x φ 0) (testMean ν x φ)).trans
      (add_le_add (abs_testMean_sub_origin_le (μ := μ) x φ)
        (by rw [abs_sub_comm]; simpa only [Fintype.card_fin] using
          abs_testMean_sub_origin_le (μ := ν) x φ))

theorem tendsto_smallScale_integral {L : ℕ → ℝ≥0} (hL : Tendsto L atTop (𝓝 0)) :
    Tendsto (fun n => ∫ g, smallScale (L n) g ∂μ) atTop (𝓝 0) := by
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => 0) (fun _ => 1)
      (fun n => (measurable_smallScale (L n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (smallScale_mem_Icc _ _).1]
        exact (smallScale_mem_Icc _ _).2)
      (Eventually.of_forall fun g => by
        have h := NNReal.continuous_coe.continuousAt.tendsto.comp hL
        simpa [smallScale] using (tendsto_const_nhds (x := (1 : ℝ))).min
          (h.mul_const ‖g‖)))

theorem tendsto_discrepancy {L : ℕ → ℝ≥0} (hL : Tendsto L atTop (𝓝 0)) :
    Tendsto (fun n => discrepancy μ ν (L n)) atTop (𝓝 0) := by
  have h := (tendsto_smallScale_integral (μ := μ) hL).add
    (tendsto_smallScale_integral (μ := ν) hL)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => discrepancy_nonneg (L n)) (fun n => discrepancy_le_smallScale (L n))

end AdditiveCoalescentCoupling.Characterization
