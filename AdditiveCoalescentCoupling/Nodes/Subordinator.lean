module

public import AdditiveCoalescentCoupling.Defs.Contact
public import BGW.StableTrees.RecordRangeDimensionAuxIncrements
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Data.Finset.Sort
public import BGW.StableTrees.StableExcursionSupport
public import BGW.StableTrees.MarkedExcursionsLifetime

/-!
# Subordinator normalization (route of Lemma 3.16 / Proposition 3.15)

The canonical half-stable subordinator is `S_t = passageTime (√2 t)` under `stableLocalLaw 2`.
Its Laplace exponent is `√(2 r)`, matching `IsHalfStableSubordinator`. We also record uniqueness
of the increment law, finite-dimensional uniqueness, and simultaneous path properties of the
passage-time process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

open BGW.Skorokhod BGW.StableTrees

/-- The canonical half-stable subordinator: `S_t(w) = passageTime (√2 * t) w`. -/
noncomputable def canonicalS (w : DLoc) (t : ℝ≥0) : ℝ :=
  (passageTime (NNReal.sqrt 2 * t) w : ℝ)

private theorem halfStable_two :
    1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by
  norm_num

/-- **E1.1.** The passage-time process at scale `√2` under `stableLocalLaw 2` is a half-stable
subordinator with Laplace exponent `√(2 r)`. -/
theorem canonicalS_isHalfStable :
    IsHalfStableSubordinator canonicalS (stableLocalLaw 2 : Measure DLoc) where
  measurable t := (measurable_passageTime (NNReal.sqrt 2 * t)).coe_nnreal_real
  zero := by
    filter_upwards [ae_isCadlag_monotone_passage (θ := 2) halfStable_two] with w hw
    simpa [canonicalS] using hw.2.2
  increment_nonneg s t hst := by
    filter_upwards [ae_isCadlag_monotone_passage (θ := 2) halfStable_two] with w hw
    have hmono : passageTime (NNReal.sqrt 2 * s) w ≤ passageTime (NNReal.sqrt 2 * t) w :=
      hw.2.1 (mul_le_mul_right hst (NNReal.sqrt 2))
    simpa [canonicalS] using (NNReal.coe_le_coe.mpr hmono)
  indep_increments n τ hτ := by
    have hgrid : Monotone (fun i : Fin (n + 2) => NNReal.sqrt 2 * τ i) :=
      fun i j hij => mul_le_mul_right (hτ hij) (NNReal.sqrt 2)
    have h := BGW.StableTrees.RecordRangeDimension.iIndepFun_passageTime_increments
      (θ := 2) halfStable_two (n + 1)
      (fun i : Fin (n + 2) => NNReal.sqrt 2 * τ i) hgrid
    simpa [canonicalS] using h
  laplace s t hst r hr := by
    let x : ℝ≥0 := NNReal.sqrt 2 * s
    let y : ℝ≥0 := NNReal.sqrt 2 * (t - s)
    have hxy : x + y = NNReal.sqrt 2 * t := by
      dsimp [x, y]
      rw [← mul_add, add_tsub_cancel_of_le hst]
    let Q : Measure DLoc := (stableLocalLaw 2 : Measure DLoc)
    have hmeas_inc : Measurable (fun w : DLoc => canonicalS w t - canonicalS w s) :=
      ((measurable_passageTime (NNReal.sqrt 2 * t)).coe_nnreal_real).sub
        ((measurable_passageTime (NNReal.sqrt 2 * s)).coe_nnreal_real)
    have hexp_meas : Measurable (fun u : ℝ => Real.exp (-r * u)) := by fun_prop
    have hinc_eq : (fun w : DLoc => canonicalS w t - canonicalS w s) =
        (fun w : DLoc =>
          ((passageTime (x + y) w : ℝ≥0) : ℝ) - ((passageTime x w : ℝ≥0) : ℝ)) := by
      funext w
      dsimp [canonicalS, x]
      rw [hxy]
    have hmap : Q.map (fun w : DLoc => canonicalS w t - canonicalS w s) = passageLaw 2 y := by
      rw [hinc_eq]
      exact map_passageIncrement halfStable_two x y
    calc
      ∫ w, Real.exp (-r * (canonicalS w t - canonicalS w s)) ∂Q
          = ∫ u, Real.exp (-r * u) ∂(Q.map (fun w => canonicalS w t - canonicalS w s)) := by
              rw [← integral_map hmeas_inc.aemeasurable hexp_meas.aestronglyMeasurable]
      _ = ∫ u, Real.exp (-r * u) ∂(passageLaw 2 y) := by rw [hmap]
      _ = Real.exp (-(y : ℝ) * r ^ (1 / 2 : ℝ)) := by
              rw [integral_exp_neg_passageLaw halfStable_two y hr]
      _ = Real.exp (-((t : ℝ) - s) * Real.sqrt (2 * r)) := by
              congr 1
              have hys : (y : ℝ) = Real.sqrt 2 * ((t : ℝ) - (s : ℝ)) := by
                dsimp [y]
                rw [NNReal.coe_sub hst, Real.coe_sqrt]
                norm_num
              rw [hys]
              have hsqrt : r ^ (1 / 2 : ℝ) = Real.sqrt r := Real.sqrt_eq_rpow r |>.symm
              rw [hsqrt, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) r]
              ring

/-- An `IsHalfStableSubordinator` law is automatically a probability measure: the Laplace
formula at `0` and `r = 0` gives total mass `1`. -/
private theorem isProbabilityMeasure_of_isHalfStableSubordinator {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → ℝ≥0 → ℝ} {P : Measure Ω} (hS : IsHalfStableSubordinator S P) :
    IsProbabilityMeasure P := by
  rw [isProbabilityMeasure_iff, ← ENNReal.toReal_eq_one_iff, ← Measure.real_def]
  have h0 := hS.laplace 0 0 le_rfl 0 le_rfl
  simpa [integral_const] using h0

/-- **E1.2.** The increment law of any half-stable subordinator is the passage law at
scale `√2`. -/
theorem increment_map_eq_passageLaw {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → ℝ≥0 → ℝ} {P : Measure Ω} (hS : IsHalfStableSubordinator S P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    P.map (fun ω => S ω t - S ω s) = passageLaw 2 (NNReal.sqrt 2 * (t - s)) := by
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_isHalfStableSubordinator hS
  let X : Ω → ℝ := fun ω => S ω t - S ω s
  have hX : Measurable X := (hS.measurable t).sub (hS.measurable s)
  refine eq_passageLaw_of_integral_exp_neg halfStable_two (NNReal.sqrt 2 * (t - s)) ?_ ?_
  · rw [Measure.map_apply hX measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hS.increment_nonneg s t hst] with ω hω
    simp only [Set.mem_preimage, Set.mem_Iio, not_lt, X]
    linarith
  · intro q hq
    have hexp_meas : Measurable (fun u : ℝ => Real.exp (-q * u)) := by fun_prop
    rw [integral_map hX.aemeasurable hexp_meas.aestronglyMeasurable]
    rw [hS.laplace s t hst q hq.le]
    congr 1
    have hys : ((NNReal.sqrt 2 * (t - s) : ℝ≥0) : ℝ) = Real.sqrt 2 * ((t : ℝ) - (s : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_sub hst, Real.coe_sqrt]
      norm_num
    rw [hys, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) q, ← Real.sqrt_eq_rpow q]
    ring

/-- Cumulative sums of a finite increment vector: the `i`-th entry is the sum of increments up
to `i`. -/
private def cumSum : (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, a => Fin.cases (a 0) (fun i : Fin k => a 0 + cumSum k (fun j : Fin k => a j.succ) i)

private theorem measurable_cumSum (k : ℕ) : Measurable (cumSum k) := by
  induction k with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ k ih =>
      rw [measurable_pi_iff]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [cumSum, Fin.cases_zero]
        exact measurable_pi_apply 0
      · simp only [cumSum, Fin.cases_succ]
        have h0 : Measurable (fun a : Fin (k + 1) → ℝ => a 0) := measurable_pi_apply 0
        have hshift : Measurable (fun a : Fin (k + 1) → ℝ => fun j : Fin k => a j.succ) :=
          measurable_pi_iff.mpr (fun j => measurable_pi_apply j.succ)
        have h2 : Measurable (fun a : Fin (k + 1) → ℝ =>
            cumSum k (fun l : Fin k => a l.succ) j) :=
          (measurable_pi_apply j).comp (ih.comp hshift)
        exact h0.add h2

private theorem cumSum_diff {k : ℕ} (f : Fin (k + 1) → ℝ) (i : Fin k) :
    cumSum k (fun j : Fin k => f j.succ - f j.castSucc) i = f i.succ - f 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [cumSum]
      · simp only [cumSum, Fin.cases_succ]
        have hstep : (fun l : Fin k => f l.succ.succ - f l.succ.castSucc) =
            (fun l : Fin k => (fun m : Fin (k + 1) => f m.succ) l.succ -
              (fun m : Fin (k + 1) => f m.succ) l.castSucc) := by
          funext l
          simp only
          rw [Fin.castSucc_succ]
        rw [hstep, ih (fun m : Fin (k + 1) => f m.succ) j]
        simp only [Fin.castSucc_zero]
        ring

/-- Joint law of the increments of a half-stable subordinator over a monotone grid. -/
private theorem halfStable_increment_map_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → ℝ≥0 → ℝ} {P : Measure Ω} (hS : IsHalfStableSubordinator S P)
    (k : ℕ) (x : Fin (k + 1) → ℝ≥0) (hx : Monotone x) :
    P.map (fun (ω : Ω) (i : Fin k) => S ω (x i.succ) - S ω (x i.castSucc)) =
      Measure.pi (fun i : Fin k =>
        passageLaw 2 (NNReal.sqrt 2 * (x i.succ - x i.castSucc))) := by
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_isHalfStableSubordinator hS
  cases k with
  | zero =>
      rw [Measure.pi_of_empty]
      have hc : (fun (ω : Ω) (i : Fin 0) =>
          S ω (x i.succ) - S ω (x i.castSucc)) =
          fun _ => (isEmptyElim : Fin 0 → ℝ) := by
        funext ω i
        exact Fin.elim0 i
      rw [hc, Measure.map_const, measure_univ, one_smul]
  | succ k =>
      have hind := hS.indep_increments k x hx
      have hmeas : ∀ i : Fin (k + 1),
          AEMeasurable (fun ω => S ω (x i.succ) - S ω (x i.castSucc)) P :=
        fun i => ((hS.measurable _).sub (hS.measurable _)).aemeasurable
      rw [hind.map_fun_eq_pi_map hmeas]
      congr 1
      funext i
      exact increment_map_eq_passageLaw hS (x i.castSucc) (x i.succ)
        (hx (Fin.castSucc_lt_succ (i := i)).le)

/-- Joint law of the values on a monotone grid starting at zero, obtained by pushing the
increment law forward by cumulative sums. -/
private theorem halfStable_grid_values_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → ℝ≥0 → ℝ} {P : Measure Ω} (hS : IsHalfStableSubordinator S P)
    (k : ℕ) (x : Fin (k + 1) → ℝ≥0) (hx0 : x 0 = 0) (hx : Monotone x) :
    P.map (fun (ω : Ω) (i : Fin k) => S ω (x i.succ)) =
      (Measure.pi (fun i : Fin k =>
        passageLaw 2 (NNReal.sqrt 2 * (x i.succ - x i.castSucc)))).map (cumSum k) := by
  let inc : Ω → Fin k → ℝ := fun ω i => S ω (x i.succ) - S ω (x i.castSucc)
  have hinc_meas : Measurable inc :=
    measurable_pi_iff.mpr (fun i => (hS.measurable _).sub (hS.measurable _))
  have hae : (fun ω : Ω => fun i : Fin k => S ω (x i.succ)) =ᵐ[P] (cumSum k) ∘ inc := by
    filter_upwards [hS.zero] with ω hω
    funext i
    simp only [Function.comp_apply, inc]
    have h := cumSum_diff (fun m : Fin (k + 1) => S ω (x m)) i
    rw [h, hx0, hω, sub_zero]
  rw [Measure.map_congr hae, ← Measure.map_map (measurable_cumSum k) hinc_meas]
  rw [halfStable_increment_map_eq_pi hS k x hx]

/-- Equality of finite-dimensional laws for an arbitrary half-stable subordinator and the
canonical passage-time subordinator, on any finite set of times. -/
private theorem halfStable_finset_restrict_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → ℝ≥0 → ℝ} {P : Measure Ω} (hS : IsHalfStableSubordinator S P)
    (I : Finset ℝ≥0) :
    P.map (fun ω : Ω => fun t : I => S ω (t : ℝ≥0)) =
      (stableLocalLaw 2 : Measure DLoc).map
        (fun w : DLoc => fun t : I => canonicalS w (t : ℝ≥0)) := by
  classical
  let k := I.card
  let e : Fin k ≃o I := I.orderIsoOfFin rfl
  let u : Fin k → ℝ≥0 := fun i => (e i : ℝ≥0)
  have hu_strict : StrictMono u := fun i j hij => e.strictMono hij
  let x : Fin (k + 1) → ℝ≥0 := Fin.cases 0 u
  have hx0 : x 0 = 0 := by simp [x]
  have hx_mono : Monotone x := by
    intro i j hij
    induction i using Fin.cases with
    | zero => exact zero_le
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact (not_le_of_gt (Fin.succ_pos i') hij).elim
      | succ j' =>
        simpa [x] using hu_strict.monotone (Fin.succ_le_succ_iff.mp hij)
  have hgridP := halfStable_grid_values_map_eq hS k x hx0 hx_mono
  have hgridQ := halfStable_grid_values_map_eq canonicalS_isHalfStable k x hx0 hx_mono
  have hgrid : P.map (fun (ω : Ω) (i : Fin k) => S ω (u i)) =
      (stableLocalLaw 2 : Measure DLoc).map
        (fun (w : DLoc) (i : Fin k) => canonicalS w (u i)) := by
    simpa [x] using hgridP.trans hgridQ.symm
  let g : (Fin k → ℝ) → (I → ℝ) := fun f t => f (e.symm t)
  have hg : Measurable g := measurable_pi_iff.mpr (fun t => measurable_pi_apply (e.symm t))
  have hP_eq : P.map (fun ω : Ω => fun t : I => S ω (t : ℝ≥0)) =
      (P.map (fun (ω : Ω) (i : Fin k) => S ω (u i))).map g := by
    have hfun : (fun ω : Ω => fun t : I => S ω (t : ℝ≥0)) =
        g ∘ (fun (ω : Ω) (i : Fin k) => S ω (u i)) := by
      funext ω t
      simp only [Function.comp_apply, g, u]
      rw [e.apply_symm_apply t]
    rw [hfun]
    exact (Measure.map_map hg (measurable_pi_iff.mpr (fun i => hS.measurable _))).symm
  have hQ_eq : (stableLocalLaw 2 : Measure DLoc).map
        (fun w : DLoc => fun t : I => canonicalS w (t : ℝ≥0)) =
      ((stableLocalLaw 2 : Measure DLoc).map
        (fun (w : DLoc) (i : Fin k) => canonicalS w (u i))).map g := by
    have hfun : (fun w : DLoc => fun t : I => canonicalS w (t : ℝ≥0)) =
        g ∘ (fun (w : DLoc) (i : Fin k) => canonicalS w (u i)) := by
      funext w t
      simp only [Function.comp_apply, g, u]
      rw [e.apply_symm_apply t]
    rw [hfun]
    exact (Measure.map_map hg
      (measurable_pi_iff.mpr (fun i => canonicalS_isHalfStable.measurable _))).symm
  rw [hP_eq, hQ_eq, hgrid]

/-- **E1.3.** The law of any half-stable subordinator is the law of the canonical
passage-time subordinator. -/
theorem halfStable_process_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → ℝ≥0 → ℝ} {P : Measure Ω} (hS : IsHalfStableSubordinator S P) :
    P.map S = (stableLocalLaw 2 : Measure DLoc).map canonicalS := by
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_isHalfStableSubordinator hS
  let Q : Measure DLoc := (stableLocalLaw 2 : Measure DLoc)
  have hX : AEMeasurable (fun ω : Ω => fun t : ℝ≥0 => S ω t) P :=
    (measurable_pi_iff.mpr hS.measurable).aemeasurable
  have hXcan : AEMeasurable (fun w : DLoc => fun t : ℝ≥0 => canonicalS w t) Q :=
    (measurable_pi_iff.mpr canonicalS_isHalfStable.measurable).aemeasurable
  have hlimP : IsProjectiveLimit (P.map S)
      (fun I : Finset ℝ≥0 =>
        P.map (fun ω : Ω => I.restrict (fun t : ℝ≥0 => S ω t))) :=
    isProjectiveLimit_map hX
  have hlimQ : IsProjectiveLimit (Q.map canonicalS)
      (fun I : Finset ℝ≥0 =>
        Q.map (fun w : DLoc => I.restrict (fun t : ℝ≥0 => canonicalS w t))) :=
    isProjectiveLimit_map hXcan
  have hfam : (fun I : Finset ℝ≥0 =>
        P.map (fun ω : Ω => I.restrict (fun t : ℝ≥0 => S ω t))) =
      (fun I : Finset ℝ≥0 =>
        Q.map (fun w : DLoc => I.restrict (fun t : ℝ≥0 => canonicalS w t))) := by
    funext I
    exact halfStable_finset_restrict_map_eq hS I
  rw [← hfam] at hlimQ
  exact hlimP.unique hlimQ

/-- Positive times `{t : ℝ≥0 // 0 < t}`. -/
abbrev PosTime := {t : ℝ≥0 // 0 < t}

/-- The positive-time reciprocal transform `t ↦ 1 / (1 + f t)` of a real process. -/
private noncomputable def reciprocalTransform (f : ℝ≥0 → ℝ) (t : PosTime) : ℝ :=
  1 / (1 + f t.1)

/-- **E1.3, positive-time form.** The law of the positive-time reciprocal transform
`t ↦ 1 / (1 + S_t)` is determined by `IsHalfStableSubordinator`. -/
theorem halfStable_positive_process_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → ℝ≥0 → ℝ} {P : Measure Ω} (hS : IsHalfStableSubordinator S P) :
    P.map (fun ω (t : PosTime) => 1 / (1 + S ω t)) =
      (stableLocalLaw 2 : Measure DLoc).map
        (fun w (t : PosTime) => 1 / (1 + canonicalS w t)) := by
  let Q : Measure DLoc := (stableLocalLaw 2 : Measure DLoc)
  have hΦ : Measurable reciprocalTransform := by
    rw [measurable_pi_iff]
    intro t
    exact measurable_const.div
      (measurable_const.add (measurable_pi_apply (t : ℝ≥0)))
  have hSmeas : Measurable S := measurable_pi_iff.mpr hS.measurable
  have hcan_meas : Measurable canonicalS :=
    measurable_pi_iff.mpr canonicalS_isHalfStable.measurable
  calc
    P.map (fun ω (t : PosTime) => 1 / (1 + S ω t))
        = P.map (reciprocalTransform ∘ S) := rfl
    _ = (P.map S).map reciprocalTransform :=
        (Measure.map_map hΦ hSmeas).symm
    _ = (Q.map canonicalS).map reciprocalTransform := by
        rw [halfStable_process_map_eq hS]
    _ = Q.map (reciprocalTransform ∘ canonicalS) := Measure.map_map hΦ hcan_meas
    _ = Q.map (fun w (t : PosTime) => 1 / (1 + canonicalS w t)) := rfl

/-! ### Simultaneous path properties (E1.4) -/

/-- The reciprocal passage process `Z_t(w) = (1 + T_{√2 t}(w))⁻¹`. -/
noncomputable def canonicalZ (w : DLoc) (t : ℝ≥0) : ℝ :=
  1 / (1 + canonicalS w t)

private theorem canonicalZ_apply (f : DLoc) (t : ℝ≥0) :
    canonicalZ f t = (1 + ((passageTime (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))⁻¹ := by
  simp [canonicalZ, canonicalS, one_div]

private theorem iSup_passage_eq_coe_passageTimeMinus {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0)) (x : ℝ≥0) :
    (⨆ y : Set.Iio x, firstPassageBelow y f) = (passageTimeMinus x f : WithTop ℝ≥0) := by
  have hb : (⨆ y : Set.Iio x, firstPassageBelow y f) ≤ firstPassageBelow x f :=
    iSup_le fun y => firstPassageBelow_mono f y.2.le
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (by rw [hT x]; exact WithTop.coe_ne_top) hb)
  simp only [passageTimeMinus, ← ht, WithTop.untopD_coe]

private theorem passageTime_le_passageTimeMinus {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0))
    {x y : ℝ≥0} (hyx : y < x) : passageTime y f ≤ passageTimeMinus x f := by
  have h := le_iSup (fun z : Set.Iio x => firstPassageBelow z f) ⟨y, hyx⟩
  rw [iSup_passage_eq_coe_passageTimeMinus hT x, hT y] at h
  exact_mod_cast h

private theorem tendsto_passageTime_left_nhdsLT {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0))
    (hm : StrictMono (fun x => passageTime x f)) {x : ℝ≥0} :
    Tendsto (fun y => passageTime y f) (𝓝[<] x) (𝓝[<] (passageTimeMinus x f)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_order.2
    constructor
    · intro a ha
      have hex : ∃ y : Set.Iio x, a < passageTime y f := by
        by_contra hn
        have hs : (⨆ y : Set.Iio x, firstPassageBelow y f) ≤ (a : WithTop ℝ≥0) := by
          apply iSup_le
          intro y
          rw [hT y]
          exact_mod_cast (le_of_not_gt (fun hy => hn ⟨y, hy⟩))
        rw [iSup_passage_eq_coe_passageTimeMinus hT x] at hs
        have : passageTimeMinus x f ≤ a := by exact_mod_cast hs
        exact ha.not_ge this
      obtain ⟨y, hy⟩ := hex
      filter_upwards [Ioo_mem_nhdsLT y.2] with z hz
      exact hy.trans_le (hm.monotone hz.1.le)
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (passageTime_le_passageTimeMinus hT hy).trans_lt hb
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact passageTime_lt_passageTimeMinus hT hm hy

private theorem tendsto_passageTime_left_nhds {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0))
    (hm : StrictMono (fun x => passageTime x f)) {x : ℝ≥0} :
    Tendsto (fun y => passageTime y f) (𝓝[<] x) (𝓝 (passageTimeMinus x f)) :=
  (tendsto_passageTime_left_nhdsLT hT hm).mono_right nhdsWithin_le_nhds

private theorem leftLim_passageTime_eq {f : DLoc}
    (hT : ∀ x, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0))
    (hm : StrictMono (fun x => passageTime x f)) {x : ℝ≥0} (hx : 0 < x) :
    Function.leftLim (fun y : ℝ≥0 => ((passageTime y f : ℝ≥0) : ℝ)) x =
      ((passageTimeMinus x f : ℝ≥0) : ℝ) := by
  have hne : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
  exact leftLim_eq_of_tendsto
    ((NNReal.continuous_coe.tendsto _).comp (tendsto_passageTime_left_nhds hT hm))

private theorem passageJumpSet_infinite_of_lifetime_sum {f : DLoc}
    (hsum : ∀ K : ℝ≥0,
      passageTime K f =
        ∑' x : {x ∈ passageJumpSet f | x ≤ K}, (jumpExcursion x f).lifetime)
    (htop : Tendsto (fun x : ℝ≥0 => passageTime x f) atTop atTop) :
    (passageJumpSet f).Infinite := by
  intro hfin
  by_cases hne : (passageJumpSet f).Nonempty
  · let F := hfin.toFinset
    have hFne : F.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hfin.mem_toFinset.mpr hx⟩
    let M : ℝ≥0 := F.max' hFne
    have hM : ∀ x ∈ passageJumpSet f, x ≤ M := by
      intro x hx
      exact F.le_max' x (hfin.mem_toFinset.mpr hx)
    have hconst : ∀ K : ℝ≥0, M ≤ K → passageTime K f = passageTime M f := by
      intro K hK
      rw [hsum K, hsum M]
      have hset : {x ∈ passageJumpSet f | x ≤ K} = {x ∈ passageJumpSet f | x ≤ M} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hx; exact ⟨hx.1, hM x hx.1⟩
        · intro hx; exact ⟨hx.1, hx.2.trans hK⟩
      rw [hset]
    obtain ⟨K0, hK0⟩ := tendsto_atTop_atTop.mp htop (passageTime M f + 1)
    have h1 : M ≤ max K0 M := le_max_right _ _
    have h2 : K0 ≤ max K0 M := le_max_left _ _
    have hle := hK0 (max K0 M) h2
    rw [hconst (max K0 M) h1] at hle
    exact (not_le_of_gt (lt_add_one (passageTime M f))) hle
  · have hempty : passageJumpSet f = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hzero : ∀ K : ℝ≥0, passageTime K f = 0 := by
      intro K
      rw [hsum K]
      have : IsEmpty {x ∈ passageJumpSet f | x ≤ K} :=
        ⟨fun x => hne ⟨x.1, x.2.1⟩⟩
      simp
    obtain ⟨K0, hK0⟩ := tendsto_atTop_atTop.mp htop (1 : ℝ≥0)
    have hle := hK0 K0 le_rfl
    rw [hzero K0] at hle
    exact (not_le_of_gt (by norm_num : (0 : ℝ≥0) < 1)) hle

private theorem tendsto_sqrt_two_mul_nhdsGT :
    Tendsto (fun t : ℝ≥0 => NNReal.sqrt 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun t : ℝ≥0 => NNReal.sqrt 2 * t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ≥0)) (a := 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (NNReal.sqrt_pos_of_pos (by norm_num)) ht

private theorem tendsto_sqrt_two_mul_nhdsLT (t : ℝ≥0) :
    Tendsto (fun y : ℝ≥0 => NNReal.sqrt 2 * y) (𝓝[<] t) (𝓝[<] (NNReal.sqrt 2 * t)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun y : ℝ≥0 => NNReal.sqrt 2 * y) := by fun_prop
    simpa using (hcont.tendsto t).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio t) (a := t))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_lt_mul_of_pos_left hy (NNReal.sqrt_pos_of_pos (by norm_num))

private theorem tendsto_sqrt_two_mul_atTop :
    Tendsto (fun t : ℝ≥0 => NNReal.sqrt 2 * t) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun a ha => ?_⟩
  have h1 : (1 : ℝ≥0) ≤ NNReal.sqrt 2 := by
    rw [NNReal.one_le_sqrt]
    norm_num
  calc
    b ≤ a := ha
    _ = a * 1 := (mul_one a).symm
    _ ≤ a * NNReal.sqrt 2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : ℝ≥0) ≤ a)
    _ = NNReal.sqrt 2 * a := mul_comm _ _

private theorem tendsto_coe_nnreal_atTop :
    Tendsto (fun x : ℝ≥0 => (x : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨Real.toNNReal (max b 0), fun a ha => ?_⟩
  have hmax : b ≤ (Real.toNNReal (max b 0) : ℝ) := by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact le_max_left _ _
  exact hmax.trans (by exact_mod_cast ha)

private theorem tendsto_one_add_atTop : Tendsto (fun u : ℝ => 1 + u) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b - 1, fun a ha => ?_⟩
  linarith

private theorem continuousAt_one_div_one_add (x : ℝ) (hx : -1 < x) :
    ContinuousAt (fun u : ℝ => 1 / (1 + u)) x := by
  have hden : (1 + x) ≠ 0 := by linarith
  exact continuousAt_const.div (continuousAt_const.add continuousAt_id) hden

/-- Deterministic simultaneous path properties of a typical passage-time process under
`stableLocalLaw 2`. -/
structure GoodPassagePath (f : DLoc) : Prop where
  passage_finite : ∀ x : ℝ≥0, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0)
  passage_zero : passageTime 0 f = 0
  strictMono : StrictMono (fun x : ℝ≥0 => passageTime x f)
  cadlag : IsCadlag (fun x : ℝ≥0 => ((passageTime x f : ℝ≥0) : ℝ))
  tendsto_atTop : Tendsto (fun x : ℝ≥0 => passageTime x f) atTop atTop
  tendsto_left : ∀ x : ℝ≥0, 0 < x →
    Tendsto (fun y : ℝ≥0 => passageTime y f) (𝓝[<] x) (𝓝 (passageTimeMinus x f))
  leftLim_eq : ∀ x : ℝ≥0, 0 < x →
    Function.leftLim (fun y : ℝ≥0 => ((passageTime y f : ℝ≥0) : ℝ)) x =
      ((passageTimeMinus x f : ℝ≥0) : ℝ)
  creeping : ∀ x : ℝ≥0, f.1 (passageTime x f) = -(x : ℝ)
  localTime_passageTime : ∀ x : ℝ≥0,
    localTime f (passageTime x f) = x ∧ localTime f (passageTimeMinus x f) = x
  jumpSet_countable : (passageJumpSet f).Countable
  jump_intervals_disjoint : ∀ x ∈ passageJumpSet f, ∀ y ∈ passageJumpSet f,
    x < y → passageTime x f < passageTimeMinus y f
  lifetime_sum : ∀ K : ℝ≥0,
    passageTime K f = ∑' x : {x ∈ passageJumpSet f | x ≤ K}, (jumpExcursion x f).lifetime
  jumpSet_infinite : (passageJumpSet f).Infinite
  z_pos_lt_one : ∀ t : ℝ≥0, 0 < t → 0 < canonicalZ f t ∧ canonicalZ f t < 1
  z_zero : canonicalZ f 0 = 1
  z_tendsto_zero_right : Tendsto (canonicalZ f) (𝓝[>] 0) (𝓝 1)
  z_tendsto_atTop : Tendsto (canonicalZ f) atTop (𝓝 0)
  z_leftLim : ∀ t : ℝ≥0, 0 < t →
    Function.leftLim (canonicalZ f) t =
      1 / (1 + ((passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))

/-- The passage-jump intervals `(T_{x-}, T_x)` are pairwise disjoint. -/
theorem GoodPassagePath.jump_intervals_pairwiseDisjoint {f : DLoc} (hf : GoodPassagePath f) :
    (passageJumpSet f).PairwiseDisjoint
      (fun x => Set.Ioo (passageTimeMinus x f) (passageTime x f)) := by
  intro x hx y hy hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact Set.disjoint_left.mpr fun t ht ht' =>
      (ht.2.trans (hf.jump_intervals_disjoint x hx y hy hxy)).not_gt ht'.1
  · exact Set.disjoint_left.mpr fun t ht ht' =>
      (ht'.2.trans (hf.jump_intervals_disjoint y hy x hx hyx)).not_gt ht.1

/-- **E1.4.** Simultaneous almost-sure path properties of the passage-time process under
`stableLocalLaw 2`. -/
theorem ae_goodPassagePath :
    ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), GoodPassagePath f := by
  filter_upwards [ae_passageTime_eq_firstPassageBelow halfStable_two,
    ae_creeping_passageTime halfStable_two,
    ae_isCadlag_monotone_passage halfStable_two,
    ae_tendsto_passageTime_atTop halfStable_two,
    ae_localTime_passageTime halfStable_two,
    ae_passageJumpSet_countable halfStable_two,
    ae_jump_intervals_disjoint halfStable_two,
    ae_passageTime_eq_tsum_lifetime halfStable_two]
    with f hT hcreep hcad htop hloc hcount hjump hsum
  have hT' : ∀ x : ℝ≥0, firstPassageBelow x f = (passageTime x f : WithTop ℝ≥0) := hT.1
  have hzero : passageTime 0 f = 0 := hT.2
  have hstrict : StrictMono (fun x : ℝ≥0 => passageTime x f) :=
    strictMono_passageTime_of_creeping hT' hcreep
  have hleft : ∀ x : ℝ≥0, Tendsto (fun y : ℝ≥0 => passageTime y f) (𝓝[<] x)
      (𝓝 (passageTimeMinus x f)) :=
    fun x => tendsto_passageTime_left_nhds hT' hstrict
  have hleftLim : ∀ x : ℝ≥0, 0 < x →
      Function.leftLim (fun y : ℝ≥0 => ((passageTime y f : ℝ≥0) : ℝ)) x =
        ((passageTimeMinus x f : ℝ≥0) : ℝ) :=
    fun x hx => leftLim_passageTime_eq hT' hstrict hx
  have hinf : (passageJumpSet f).Infinite :=
    passageJumpSet_infinite_of_lifetime_sum hsum htop
  have hzpos : ∀ t : ℝ≥0, 0 < t → 0 < canonicalZ f t ∧ canonicalZ f t < 1 := by
    intro t ht
    have hx0 : (0 : ℝ≥0) < NNReal.sqrt 2 * t :=
      mul_pos (NNReal.sqrt_pos_of_pos (by norm_num)) ht
    have hTpos : (0 : ℝ≥0) < passageTime (NNReal.sqrt 2 * t) f := by
      simpa [hzero] using hstrict hx0
    have hx : (0 : ℝ) < ((passageTime (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ) := by
      exact_mod_cast hTpos
    simp only [canonicalZ, canonicalS]
    constructor
    · exact one_div_pos.mpr (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith
  have hzzero : canonicalZ f 0 = 1 := by
    simp [canonicalZ, canonicalS, hzero]
  have hz0right : Tendsto (canonicalZ f) (𝓝[>] 0) (𝓝 1) := by
    have hTright : Tendsto (fun x : ℝ≥0 => ((passageTime x f : ℝ≥0) : ℝ)) (𝓝[>] 0)
        (𝓝 0) := by
      have h := hcad.1.isRightContinuous 0
      have h' : Tendsto (fun x : ℝ≥0 => ((passageTime x f : ℝ≥0) : ℝ)) (𝓝[>] 0)
          (𝓝 (((passageTime 0 f : ℝ≥0) : ℝ))) := h.tendsto
      simpa [hzero] using h'
    have hcomp : Tendsto (fun t : ℝ≥0 => ((passageTime (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))
        (𝓝[>] 0) (𝓝 0) := hTright.comp tendsto_sqrt_two_mul_nhdsGT
    have hrecip : Tendsto (fun u : ℝ => 1 / (1 + u)) (𝓝 0) (𝓝 1) := by
      have hcont := (continuousAt_one_div_one_add 0 (by norm_num)).tendsto
      simpa using hcont
    have hfinal := hrecip.comp hcomp
    have hfinal' : Tendsto (fun t : ℝ≥0 =>
        (1 + ((passageTime (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using hfinal
    exact hfinal'.congr fun t => (canonicalZ_apply f t).symm
  have hztop : Tendsto (canonicalZ f) atTop (𝓝 0) := by
    have hTtop : Tendsto (fun t : ℝ≥0 => ((passageTime (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))
        atTop atTop :=
      tendsto_coe_nnreal_atTop.comp (htop.comp tendsto_sqrt_two_mul_atTop)
    have hrecip : Tendsto (fun u : ℝ => 1 / (1 + u)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).div_atTop
        tendsto_one_add_atTop
    have hfinal := hrecip.comp hTtop
    have hfinal' : Tendsto (fun t : ℝ≥0 =>
        (1 + ((passageTime (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hfinal
    exact hfinal'.congr fun t => (canonicalZ_apply f t).symm
  have hzleft : ∀ t : ℝ≥0, 0 < t →
      Function.leftLim (canonicalZ f) t =
        1 / (1 + ((passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ)) := by
    intro t ht
    have hTleft : Tendsto (fun s : ℝ≥0 => passageTime s f) (𝓝[<] (NNReal.sqrt 2 * t))
        (𝓝 (passageTimeMinus (NNReal.sqrt 2 * t) f)) :=
      (tendsto_passageTime_left_nhdsLT hT' hstrict).mono_right nhdsWithin_le_nhds
    have hcomp : Tendsto (fun y : ℝ≥0 => passageTime (NNReal.sqrt 2 * y) f) (𝓝[<] t)
        (𝓝 (passageTimeMinus (NNReal.sqrt 2 * t) f)) :=
      hTleft.comp (tendsto_sqrt_two_mul_nhdsLT t)
    have hreal : Tendsto (fun y : ℝ≥0 => ((passageTime (NNReal.sqrt 2 * y) f : ℝ≥0) : ℝ))
        (𝓝[<] t) (𝓝 ((passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp hcomp
    have hden : -1 < ((passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ) := by
      have := NNReal.coe_nonneg (passageTimeMinus (NNReal.sqrt 2 * t) f)
      linarith
    have hrecip :=
      (continuousAt_one_div_one_add _ hden).tendsto.comp hreal
    have hfinal' : Tendsto (fun y : ℝ≥0 =>
        (1 + ((passageTime (NNReal.sqrt 2 * y) f : ℝ≥0) : ℝ))⁻¹) (𝓝[<] t)
        (𝓝 ((1 + ((passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))⁻¹)) := by
      simpa [Function.comp_def] using hrecip
    have hfinal : Tendsto (canonicalZ f) (𝓝[<] t)
        (𝓝 ((1 + ((passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ≥0) : ℝ))⁻¹)) :=
      hfinal'.congr fun y => (canonicalZ_apply f y).symm
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    simpa [one_div] using (leftLim_eq_of_tendsto hfinal)
  exact
    { passage_finite := hT'
      passage_zero := hzero
      strictMono := hstrict
      cadlag := hcad.1
      tendsto_atTop := htop
      tendsto_left := fun x _ => hleft x
      leftLim_eq := hleftLim
      creeping := hcreep
      localTime_passageTime := hloc
      jumpSet_countable := hcount
      jump_intervals_disjoint := hjump
      lifetime_sum := hsum
      jumpSet_infinite := hinf
      z_pos_lt_one := hzpos
      z_zero := hzzero
      z_tendsto_zero_right := hz0right
      z_tendsto_atTop := hztop
      z_leftLim := hzleft }
