module

public import BGW.Fragmentation.BrownianMarkedCutsAuxCounts
public import BGW.StableTrees.ExcursionMeasureIntensity
public import Mathlib.Probability.StrongLaw

/-!
# A strong law for strips of a Poisson random measure
-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace AdditiveCoalescentCoupling

open BGW.Probability
open BGW.Fragmentation.MarkedPoissonCuts

variable {X : Type*} [MeasurableSpace X]

private def prmStrip (A : Set X) (k : ℕ) : Set (ℝ≥0 × X) :=
  Ioc (k : ℝ≥0) (k + 1 : ℝ≥0) ×ˢ A

private def prmPrefix (A : Set X) (n : ℕ) : Set (ℝ≥0 × X) :=
  Ioc 0 (n : ℝ≥0) ×ˢ A

private lemma measurable_prmStrip {A : Set X} (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet (prmStrip A k) :=
  measurableSet_Ioc.prod hA

private lemma measurable_prmPrefix {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (prmPrefix A n) :=
  measurableSet_Ioc.prod hA

private lemma intensity_prmStrip {ν : Measure X} [SigmaFinite ν]
    {A : Set X} (_hA : MeasurableSet A) (k : ℕ) :
    (lebNN.prod ν) (prmStrip A k) = ν A := by
  rw [prmStrip, Measure.prod_prod, lebNN_Ioc]
  simp

private lemma intensity_prmStrip_lt_top {ν : Measure X} [SigmaFinite ν]
    {A : Set X} (hA : MeasurableSet A) (hfin : ν A < ⊤) (k : ℕ) :
    (lebNN.prod ν) (prmStrip A k) < ⊤ := by
  rw [intensity_prmStrip hA]
  exact hfin

omit [MeasurableSpace X] in
private lemma disjoint_prmStrip {A : Set X} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (prmStrip A i) (prmStrip A j) := by
  apply Set.disjoint_left.2
  intro x hx hy
  have hd : Disjoint (Ioc (i : ℝ≥0) (i + 1 : ℝ≥0))
      (Ioc (j : ℝ≥0) (j + 1 : ℝ≥0)) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (by exact_mod_cast h)
    · exact (Ioc_disjoint_Ioc_of_le (by exact_mod_cast h)).symm
  exact Set.disjoint_left.1 hd hx.1 hy.1

omit [MeasurableSpace X] in
private lemma prmPrefix_succ (A : Set X) (n : ℕ) :
    prmPrefix A (n + 1) = prmPrefix A n ∪ prmStrip A n := by
  simp only [prmPrefix, prmStrip, Nat.cast_add, Nat.cast_one]
  rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ (n : ℝ≥0) by positivity)
      (show (n : ℝ≥0) ≤ n + 1 by simp)]

omit [MeasurableSpace X] in
private lemma disjoint_prmPrefix_prmStrip (A : Set X) (n : ℕ) :
    Disjoint (prmPrefix A n) (prmStrip A n) := by
  apply Set.disjoint_left.2
  intro x hx hy
  exact Set.disjoint_left.1 (Ioc_disjoint_Ioc_of_le (le_refl (n : ℝ≥0))) hx.1 hy.1

/-- The almost-sure strong law for the masses of initial strips of a Poisson random measure
with time--carrier product intensity. -/
theorem ae_tendsto_prm_strip
    {W X : Type*}
    [MeasurableSpace W] [MeasurableSpace X]
    (Q : Measure W) [IsProbabilityMeasure Q]
    (ζ : W → Measure (ℝ≥0 × X))
    (ν : Measure X) [SigmaFinite ν]
    (hζ : IsPoissonRandomMeasure Q ζ (lebNN.prod ν))
    (A : Set X) (hA : MeasurableSet A) (hfin : ν A < ⊤) :
    ∀ᵐ w ∂Q,
      Tendsto
        (fun n : ℕ =>
          (ζ w (Iic (n : ℝ≥0) ×ˢ A)).toReal / (n : ℝ))
        atTop (𝓝 (ν A).toReal) := by
  let N : ℕ → W → ℕ := fun k w => prmCount (ζ w) (prmStrip A k)
  let Y : ℕ → W → ℝ := fun k w => (ζ w (prmStrip A k)).toReal
  have hmeasN (k : ℕ) : Measurable (N k) :=
    Measurable.nat_floor
      ((Measure.measurable_coe (measurable_prmStrip hA k)).comp hζ.measurable).ennreal_toNNReal
  have hmeasY (k : ℕ) : Measurable (Y k) :=
    ((Measure.measurable_coe (measurable_prmStrip hA k)).comp hζ.measurable).ennreal_toReal
  have hNY (k : ℕ) : (fun w => (N k w : ℝ)) =ᵐ[Q] Y k := by
    filter_upwards [ae_natCount_cast hζ (measurable_prmStrip hA k)
      (intensity_prmStrip_lt_top hA hfin k)] with w hw
    change ((prmCount (ζ w) (prmStrip A k) : ℕ) : ℝ) = _
    dsimp [Y]
    rw [show ζ w (prmStrip A k) = (prmCount (ζ w) (prmStrip A k) : ℝ≥0∞) from hw.symm]
    simp
  have hidentN (k : ℕ) : IdentDistrib (N k) (N 0) Q Q := by
    dsimp [N, prmCount]
    refine ⟨(hmeasN k).aemeasurable, (hmeasN 0).aemeasurable, ?_⟩
    rw [hζ.poisson _ (measurable_prmStrip hA k) (intensity_prmStrip_lt_top hA hfin k),
      hζ.poisson _ (measurable_prmStrip hA 0) (intensity_prmStrip_lt_top hA hfin 0),
      intensity_prmStrip hA, intensity_prmStrip hA]
  have hmeasNR (k : ℕ) : Measurable (fun w => (N k w : ℝ)) :=
    measurable_from_nat.comp (hmeasN k)
  have hident (k : ℕ) : IdentDistrib (Y k) (Y 0) Q Q :=
    ((IdentDistrib.of_ae_eq (hmeasNR k).aemeasurable (hNY k)).symm.trans
      ((hidentN k).comp measurable_from_nat |>.trans
        (IdentDistrib.of_ae_eq (hmeasNR 0).aemeasurable (hNY 0))))
  have hindep : Pairwise (fun i j => IndepFun (Y i) (Y j) Q) := by
    intro i j hij
    let B : Fin 2 → Set (ℝ≥0 × X) := ![prmStrip A i, prmStrip A j]
    have hB (u : Fin 2) : MeasurableSet (B u) := by
      fin_cases u <;> exact measurable_prmStrip hA _
    have hBfin (u : Fin 2) : (lebNN.prod ν) (B u) < ⊤ := by
      fin_cases u <;> exact intensity_prmStrip_lt_top hA hfin _
    have hBdisj (u v : Fin 2) (huv : u ≠ v) : Disjoint (B u) (B v) := by
      fin_cases u <;> fin_cases v <;> simp_all [B]
      · exact disjoint_prmStrip hij
      · exact disjoint_prmStrip (Ne.symm hij)
    have hp := (hζ.indep 2 B hB hBfin hBdisj).indepFun (show (0 : Fin 2) ≠ 1 by decide)
    have hp' : (fun w => ((N i w : ℕ) : ℝ)) ⟂ᵢ[Q] (fun w => ((N j w : ℕ) : ℝ)) := by
      exact hp.comp measurable_from_nat measurable_from_nat
    exact hp'.congr (hNY i) (hNY j)
  have hint : Integrable (Y 0) Q := by
    apply integrable_toReal_of_lintegral_ne_top
      (((Measure.measurable_coe (measurable_prmStrip hA 0)).comp hζ.measurable).aemeasurable)
    change (∫⁻ w, ζ w (prmStrip A 0) ∂Q) ≠ ⊤
    rw [lintegral_prm_mass hζ (measurable_prmStrip hA 0)
      (intensity_prmStrip_lt_top hA hfin 0), intensity_prmStrip hA]
    exact ENNReal.coe_ne_top
  have hmass0 : Measurable (fun w : W => ζ w (prmStrip A 0)) :=
    (Measure.measurable_coe (measurable_prmStrip hA 0)).comp hζ.measurable
  have hmean : ∫ w, Y 0 w ∂Q = (ν A).toReal := by
    change (∫ w, (ζ w (prmStrip A 0)).toReal ∂Q) = _
    rw [integral_toReal hmass0.aemeasurable]
    · rw [lintegral_prm_mass hζ (measurable_prmStrip hA 0)
        (intensity_prmStrip_lt_top hA hfin 0), intensity_prmStrip hA]
      exact ENNReal.coe_toNNReal_eq_toReal _
    · filter_upwards [ae_natCount_cast hζ (measurable_prmStrip hA 0)
        (intensity_prmStrip_lt_top hA hfin 0)] with w hw
      rw [← hw]
      exact ENNReal.coe_lt_top
  have hstrong := strong_law_ae_real Y hint hindep hident
  rw [hmean] at hstrong
  have hcastS : ∀ᵐ w ∂Q, ∀ k,
      (prmCount (ζ w) (prmStrip A k) : ℝ≥0∞) = ζ w (prmStrip A k) :=
    ae_all_iff.2 fun k => ae_natCount_cast hζ (measurable_prmStrip hA k)
      (intensity_prmStrip_lt_top hA hfin k)
  have hcastP : ∀ᵐ w ∂Q, ∀ n,
      (prmCount (ζ w) (prmPrefix A n) : ℝ≥0∞) = ζ w (prmPrefix A n) := by
    apply ae_all_iff.2
    intro n
    apply ae_natCount_cast hζ (measurable_prmPrefix hA n)
    rw [prmPrefix, Measure.prod_prod, lebNN_Ioc]
    simpa only [tsub_zero, ENNReal.coe_natCast] using
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hfin)
  let zeroStrip : Set (ℝ≥0 × X) := {0} ×ˢ A
  have hZmeas : MeasurableSet zeroStrip := measurableSet_singleton 0 |>.prod hA
  have hZint : (lebNN.prod ν) zeroStrip = 0 := by
    change (lebNN.prod ν) ({0} ×ˢ A) = 0
    rw [Measure.prod_prod]
    have hz : lebNN {0} = 0 := by
      change BGW.StableTrees.lebNN {0} = 0
      exact BGW.StableTrees.lebNN_singleton_zero
    rw [hz, zero_mul]
  have hzero : ∀ᵐ w ∂Q, ζ w zeroStrip = 0 := by
    apply (lintegral_eq_zero_iff
      ((Measure.measurable_coe hZmeas).comp hζ.measurable)).1
    change (∫⁻ w, ζ w zeroStrip ∂Q) = 0
    rw [lintegral_prm_mass hζ hZmeas (by rw [hZint]; exact ENNReal.zero_lt_top), hZint]
    simp
  filter_upwards [hstrong, hcastS, hcastP, hzero] with w hw hSw hPw hZw
  have hfiniteS (k : ℕ) : ζ w (prmStrip A k) ≠ ⊤ := by
    rw [← hSw k]
    exact ENNReal.natCast_ne_top _
  have hfiniteP (n : ℕ) : ζ w (prmPrefix A n) ≠ ⊤ := by
    rw [← hPw n]
    exact ENNReal.natCast_ne_top _
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, Y k w) = (ζ w (prmPrefix A n)).toReal := by
    induction n with
    | zero => simp [prmPrefix]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, prmPrefix_succ, measure_union
        (disjoint_prmPrefix_prmStrip A n) (measurable_prmStrip hA n),
        ENNReal.toReal_add (hfiniteP n) (hfiniteS n)]
  have hIic (n : ℕ) : Iic (n : ℝ≥0) ×ˢ A = zeroStrip ∪ prmPrefix A n := by
    change Iic (n : ℝ≥0) ×ˢ A = {0} ×ˢ A ∪ prmPrefix A n
    rw [prmPrefix, ← Set.union_prod]
    have hn : Iic (0 : ℝ≥0) ∪ Ioc 0 (n : ℝ≥0) = Iic (n : ℝ≥0) :=
      Iic_union_Ioc_eq_Iic bot_le
    have hIic0 : Iic (0 : ℝ≥0) = {0} := by
      ext x
      simp
    rw [← hIic0, hn]
  have hZdisj (n : ℕ) : Disjoint zeroStrip (prmPrefix A n) := by
    apply Set.disjoint_left.2
    intro x hx hy
    exact hy.1.1.ne hx.1.symm
  have hmass (n : ℕ) : ζ w (Iic (n : ℝ≥0) ×ˢ A) = ζ w (prmPrefix A n) := by
    rw [hIic, measure_union (hZdisj n) (measurable_prmPrefix hA n), hZw, zero_add]
  convert hw using 1
  ext n
  rw [hmass, hsum]
