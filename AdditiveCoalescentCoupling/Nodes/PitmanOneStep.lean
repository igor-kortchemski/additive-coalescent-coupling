module

public import BGW.ContinuumTrees.StandardBrownianExcursionAuxRadial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The Pitman one-step identity

This file proves the deterministic change-of-variables identity (P) for the Pitman transform of
the running minimum of Brownian motion. It is a purely real-analytic theorem: for every
nonnegative measurable test function `F` and every `h > 0`, `r ≥ 0`,

`∫ U_r(da) ∫_{m,d>0} k_h(m+d) F(y, c') dm dd
  = ∫_{y>0} K_h(r,y) ∫ U_y(dc') F(y, c') dy`,

where `U_r` is uniform on `[0,r]` (or `dirac 0` at `r = 0`), `k_h(u) = 2u p_h(u)/h` is the
joint density of `(M_h, B_h + M_h)`, and `K_h` is BGW's radial transition kernel
`Radial.radialKernel h r y`.

In Lean, `∂` binds the nearest `∫⁻`, so the nested integrals below are parenthesized before
`∂(uniformRadius r)`.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open BGW.ContinuumTrees.StandardBrownianExcursion
open scoped ENNReal NNReal

namespace AdditiveCoalescentCoupling.Pitman

/-- The centered Gaussian density of variance `h`: BGW's `Radial.pdf`. -/
noncomputable abbrev p (h v : ℝ) : ℝ :=
  BGW.ContinuumTrees.StandardBrownianExcursion.Radial.pdf h v

/-- The joint density `k_h(u) = 2u p_h(u)/h` of `(M_h, B_h + M_h)` on `u > 0`. -/
noncomputable def k (h u : ℝ) : ℝ :=
  2 * u / h * p h u

/-- The uniform probability measure on `[0, r]` for `r > 0`, and `dirac 0` at `r = 0`. -/
noncomputable def uniformRadius (r : ℝ) : Measure ℝ :=
  if 0 < r then (ENNReal.ofReal r)⁻¹ • (volume.restrict (Icc 0 r)) else Measure.dirac 0

lemma uniformRadius_zero : uniformRadius 0 = Measure.dirac 0 := by
  simp [uniformRadius]

lemma uniformRadius_of_pos {r : ℝ} (hr : 0 < r) :
    uniformRadius r = (ENNReal.ofReal r)⁻¹ • (volume.restrict (Icc 0 r)) := by
  simp only [uniformRadius, hr, ↓reduceIte]

/-- The updated regulator `c'` in the Pitman one-step transformation. -/
def newRegulator (r a m : ℝ) : ℝ :=
  a + max (m - r + a) 0

/-- The updated radius `y` in the Pitman one-step transformation. -/
def newRadius (r a m d : ℝ) : ℝ :=
  newRegulator r a m + d + max (r - a - m) 0

lemma p_eq {h : ℝ} (hh : 0 < h) (v : ℝ) :
    p h v = (√(2 * π * h))⁻¹ * exp (-v ^ 2 / (2 * h)) :=
  BGW.ContinuumTrees.StandardBrownianExcursion.Radial.pdf_eq hh v

lemma p_pos {h : ℝ} (hh : 0 < h) (v : ℝ) : 0 < p h v := by
  rw [p_eq hh]
  positivity

lemma p_nonneg {h : ℝ} (hh : 0 < h) (v : ℝ) : 0 ≤ p h v :=
  (p_pos hh v).le

lemma p_even {h : ℝ} (hh : 0 < h) (v : ℝ) : p h (-v) = p h v := by
  rw [p_eq hh, p_eq hh]
  simp only [neg_sq]

lemma continuous_p {h : ℝ} (hh : 0 < h) : Continuous (p h) := by
  have hfun : p h = fun v => (√(2 * π * h))⁻¹ * exp (-v ^ 2 / (2 * h)) := by
    funext v; exact p_eq hh v
  rw [hfun]
  fun_prop

lemma measurable_p (h : ℝ) : Measurable (p h) :=
  BGW.ContinuumTrees.StandardBrownianExcursion.Radial.measurable_pdf h

lemma continuous_k {h : ℝ} (hh : 0 < h) : Continuous (k h) := by
  unfold k
  exact (continuous_const.mul continuous_id).div_const h |>.mul (continuous_p hh)

lemma measurable_k (h : ℝ) : Measurable (k h) := by
  unfold k
  exact (measurable_const.mul measurable_id).div_const h |>.mul (measurable_p h)

lemma k_nonneg {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) : 0 ≤ k h u := by
  unfold k
  have : 0 ≤ 2 * u / h := by positivity
  exact mul_nonneg this (p_nonneg hh u)

/-- The `r > 0` branch of BGW's radial kernel in terms of `p h`. -/
lemma radialKernel_of_pos {h r y : ℝ} (hr : 0 < r) :
    Radial.radialKernel h r y = y / r * (p h (y - r) - p h (y + r)) := by
  unfold Radial.radialKernel
  simp only [ne_of_gt hr, ↓reduceIte]

/-- The `r = 0` branch of BGW's radial kernel in terms of `p h`. -/
lemma radialKernel_zero_eq (h y : ℝ) :
    Radial.radialKernel h 0 y = 2 * y ^ 2 * p h y / h := by
  unfold Radial.radialKernel p
  simp

private lemma hasDerivAt_p {h : ℝ} (hh : 0 < h) (v : ℝ) :
    HasDerivAt (p h) (-(v / h * p h v)) v := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * h)) (-v / h) v := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v)
    have hneg : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * v)) v := hpow.neg
    have hdiv := hneg.div_const (2 * h)
    convert hdiv using 1
    field_simp
  have h2 : HasDerivAt (fun x : ℝ => exp (-x ^ 2 / (2 * h)))
      (exp (-v ^ 2 / (2 * h)) * (-v / h)) v := h1.exp
  have h3 := h2.const_mul (√(2 * π * h))⁻¹
  have hfun : p h = fun x => (√(2 * π * h))⁻¹ * exp (-x ^ 2 / (2 * h)) := by
    funext x; exact p_eq hh x
  have h3' : HasDerivAt (p h)
      ((√(2 * π * h))⁻¹ * (exp (-v ^ 2 / (2 * h)) * (-v / h))) v := by
    simpa only [hfun] using h3
  convert h3' using 1
  rw [p_eq hh]
  ring

private lemma hasDerivAt_comp_p {h r y z : ℝ} (hh : 0 < h) :
    HasDerivAt (fun z : ℝ => p h (r + y - 2 * z)) (k h (r + y - 2 * z)) z := by
  have hlin : HasDerivAt (fun z : ℝ => r + y - 2 * z) (-2) z := by
    have h := (hasDerivAt_const z (r + y)).add ((hasDerivAt_id z).const_mul (-2 : ℝ))
    convert h using 1
    · funext z; simp only [Pi.add_apply, id_eq]; ring
    · ring
  have hcomp := (hasDerivAt_p hh (r + y - 2 * z)).comp z hlin
  have hderiv : HasDerivAt (fun z : ℝ => p h (r + y - 2 * z))
      (-((r + y - 2 * z) / h * p h (r + y - 2 * z)) * -2) z := by
    simpa only [Function.comp_def] using hcomp
  convert hderiv using 1
  unfold k
  ring

/-- The one-dimensional integration identity behind the change of variables: for `r ≥ 0` and
`y > 0`,
`∫_0^{min r y} k_h(r + y - 2z) dz = p_h(y - r) - p_h(y + r)`. -/
lemma lintegral_kernel_shift {h r y : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hy : 0 < y) :
    ∫⁻ z in Ioo (0 : ℝ) (min r y), ENNReal.ofReal (k h (r + y - 2 * z))
      = ENNReal.ofReal (p h (y - r) - p h (y + r)) := by
  set m := min r y with hm
  have hm0 : 0 ≤ m := le_min hr hy.le
  have hk_cont : Continuous (fun z : ℝ => k h (r + y - 2 * z)) :=
    (continuous_k hh).comp (by fun_prop)
  have hint : IntegrableOn (fun z : ℝ => k h (r + y - 2 * z)) (Ioo 0 m) volume :=
    (hk_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 m)] (fun z : ℝ => k h (r + y - 2 * z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hzm : z < m := hz.2
    have hzr : z < r := lt_of_lt_of_le hzm (min_le_left r y)
    have hzy : z < y := lt_of_lt_of_le hzm (min_le_right r y)
    have hu : 0 ≤ r + y - 2 * z := by linarith
    exact k_nonneg hh hu
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm0]
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) m, HasDerivAt (fun z : ℝ => p h (r + y - 2 * z))
      (k h (r + y - 2 * z)) z := fun z _ => hasDerivAt_comp_p hh
  have hint2 : IntervalIntegrable (fun z : ℝ => k h (r + y - 2 * z)) volume 0 m :=
    hk_cont.intervalIntegrable 0 m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
  have harg : r + y - 2 * m = |y - r| := by
    rcases le_total r y with hry | hyr
    · rw [hm, min_eq_left hry, abs_of_nonneg (sub_nonneg.mpr hry)]
      ring
    · rw [hm, min_eq_right hyr, abs_of_nonpos (sub_nonpos.mpr hyr)]
      ring
  rw [harg]
  simp only [mul_zero, sub_zero]
  have hpabs : p h |y - r| = p h (y - r) := by
    rcases le_total r y with hry | hyr
    · rw [abs_of_nonneg (sub_nonneg.mpr hry)]
    · rw [abs_of_nonpos (sub_nonpos.mpr hyr), p_even hh (y - r)]
  rw [hpabs, add_comm r y]

private lemma lintegral_sub_right_eq_self' (f : ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ x, f (c - x) = ∫⁻ x, f x := by
  calc ∫⁻ x, f (c - x) = ∫⁻ x, (fun y => f (c + y)) (-x) := rfl
    _ = ∫⁻ x, f (c + x) := lintegral_neg_eq_self (fun y => f (c + y))
    _ = ∫⁻ x, f x := lintegral_add_left_eq_self f c

/-- Translating a half-line integral. -/
private lemma lintegral_Ioi_comp_add {H : ℝ → ℝ≥0∞} (s : ℝ) :
    ∫⁻ d in Ioi (0 : ℝ), H (d + s) = ∫⁻ y in Ioi s, H y := by
  rw [← lintegral_indicator measurableSet_Ioi]
  have hfun : (Ioi (0 : ℝ)).indicator (fun d => H (d + s))
      = fun d => (Ioi s).indicator H (d + s) := by
    funext d
    by_cases hd : 0 < d
    · have hds : s < d + s := by linarith
      simp [indicator, hd, hds]
    · have hds : ¬ s < d + s := by linarith
      simp [indicator, hd, hds]
  rw [hfun]
  calc ∫⁻ d, (Ioi s).indicator H (d + s)
      = ∫⁻ d, (fun y => (Ioi s).indicator H y) (d + s) := rfl
    _ = ∫⁻ y, (Ioi s).indicator H y := lintegral_add_right_eq_self _ s
    _ = ∫⁻ y in Ioi s, H y := lintegral_indicator measurableSet_Ioi H

/-- Reflecting and translating a half-line integral. -/
private lemma lintegral_Ioi_comp_sub {H : ℝ → ℝ≥0∞} (r : ℝ) :
    ∫⁻ m in Ioi (0 : ℝ), H (r - m) = ∫⁻ s in Iio r, H s := by
  rw [← lintegral_indicator measurableSet_Ioi]
  have hfun : (Ioi (0 : ℝ)).indicator (fun m => H (r - m))
      = fun m => (Iio r).indicator H (r - m) := by
    funext m
    by_cases hm : 0 < m
    · have hrm : r - m < r := by linarith
      simp [indicator, hm, hrm]
    · have hrm : ¬ r - m < r := by linarith
      simp [indicator, hm, hrm]
  rw [hfun]
  calc ∫⁻ m, (Iio r).indicator H (r - m)
      = ∫⁻ m, (fun s => (Iio r).indicator H s) (r - m) := rfl
    _ = ∫⁻ s, (Iio r).indicator H s := lintegral_sub_right_eq_self' _ r
    _ = ∫⁻ s in Iio r, H s := lintegral_indicator measurableSet_Iio H

/-- Splitting a half-line below `r` at a point `a ≤ r`. -/
private lemma lintegral_Iio_split {G : ℝ → ℝ≥0∞} {a r : ℝ} (har : a ≤ r) :
    ∫⁻ s in Iio r, G s = (∫⁻ s in Ioo a r, G s) + (∫⁻ s in Iio a, G s) := by
  have hset : Iio a ∪ Ico a r = Iio r := by
    ext s
    simp only [mem_union, mem_Iio, mem_Ico]
    constructor
    · rintro (hs | ⟨hs1, hs2⟩) <;> linarith
    · intro hs
      by_cases hsa : s < a
      · exact Or.inl hsa
      · exact Or.inr ⟨le_of_not_gt hsa, hs⟩
  have hdisj : Disjoint (Iio a) (Ico a r) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Iio, mem_Ico] at hx1 hx2
    linarith [hx1, hx2.1]
  rw [← hset, lintegral_union measurableSet_Ico hdisj]
  have hcongr : ∫⁻ s in Ioo a r, G s = ∫⁻ s in Ico a r, G s :=
    setLIntegral_congr (Ioo_ae_eq_Ico (μ := volume) (a := a) (b := r))
  rw [← hcongr, add_comm]
private lemma setLIntegral_indicator_one_mul {f : ℝ → ℝ≥0∞} {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫⁻ x in s, f x = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x * f x := by
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private lemma lintegral_swap_outer {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    (∫⁻ a, ∫⁻ s, ∫⁻ y, f a s y) = ∫⁻ s, ∫⁻ a, ∫⁻ y, f a s y := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2) := by
    exact hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hint : Measurable (fun p : ℝ × ℝ => ∫⁻ y, f p.1 p.2 y) := by
    simpa only [Function.comp_def] using hm.lintegral_prod_right'
  exact lintegral_lintegral_swap hint.aemeasurable

private lemma lintegral_swap_inner {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    (∫⁻ s, ∫⁻ a, ∫⁻ y, f a s y) = ∫⁻ s, ∫⁻ y, ∫⁻ a, f a s y := by
  apply lintegral_congr
  intro s
  have hf_s : Measurable (fun q : ℝ × ℝ => f q.1 s q.2) := by
    have hm : Measurable (fun q : ℝ × ℝ => (q.1, s, q.2)) := by
      exact measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact hf.comp hm
  exact lintegral_lintegral_swap hf_s.aemeasurable

private lemma lintegral_swap_outer_sy {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    (∫⁻ s, ∫⁻ y, ∫⁻ a, f a s y) = ∫⁻ y, ∫⁻ s, ∫⁻ a, f a s y := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => f q.2 q.1.1 q.1.2) := by
    exact hf.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd))
  have hint : Measurable (fun p : ℝ × ℝ => ∫⁻ a, f a p.1 p.2) := by
    simpa only [Function.comp_def] using hm.lintegral_prod_right'
  exact lintegral_lintegral_swap hint.aemeasurable

private lemma lintegral_reorder_123 {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    (∫⁻ a, ∫⁻ s, ∫⁻ y, f a s y) = ∫⁻ y, ∫⁻ s, ∫⁻ a, f a s y := by
  rw [lintegral_swap_outer hf, lintegral_swap_inner hf, lintegral_swap_outer_sy hf]

private lemma branchA_reindex_aux
    {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2))
    {r : ℝ} (_hr : 0 < r) :
    (∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ s in Ioo a r, ∫⁻ y in Ioi s, H a s y)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 (min r y), ∫⁻ a in Ioo 0 s, H a s y := by
  let I : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a s y =>
    (Ioo (0 : ℝ) r).indicator (fun _ => (1 : ℝ≥0∞)) a *
      ((Ioo a r).indicator (fun _ => (1 : ℝ≥0∞)) s *
        ((Ioi s).indicator (fun _ => (1 : ℝ≥0∞)) y * H a s y))
  have hI : Measurable (fun p : ℝ × ℝ × ℝ => I p.1 p.2.1 p.2.2) := by
    have hset2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo p.1 r} := by
      have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      exact (measurableSet_lt h1 h2).inter (measurableSet_lt h2 measurable_const)
    have hset3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioi p.2.1} := by
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      have h3 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
      exact measurableSet_lt h2 h3
    have h1 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioo (0 : ℝ) r).indicator (fun _ => (1 : ℝ≥0∞)) p.1) :=
      (measurable_const.indicator measurableSet_Ioo).comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioo p.1 r).indicator (fun _ => (1 : ℝ≥0∞)) p.2.1) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo p.1 r}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset2
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    have h3 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioi p.2.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2.2) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioi p.2.1}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset3
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    exact h1.mul (h2.mul (h3.mul hH))
  have hLHS :
      (∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ s in Ioo a r, ∫⁻ y in Ioi s, H a s y)
        = ∫⁻ a, ∫⁻ s, ∫⁻ y, I a s y := by
    rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
    apply lintegral_congr
    intro a
    by_cases ha : a ∈ Ioo (0 : ℝ) r
    · rw [Set.indicator_of_mem ha, one_mul]
      rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
      apply lintegral_congr
      intro s
      by_cases hs : s ∈ Ioo a r
      · rw [Set.indicator_of_mem hs, one_mul]
        rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ Ioi s
        · rw [Set.indicator_of_mem hy, one_mul]
          simp [I, Set.indicator_of_mem, ha, hs, hy]
        · rw [Set.indicator_of_notMem hy]
          have hIz : I a s y = 0 := by
            simp [I, Set.indicator_of_notMem hy]
          rw [hIz, zero_mul]
      · rw [Set.indicator_of_notMem hs]
        have hIz : ∀ y, I a s y = 0 := by
          intro y
          simp [I, Set.indicator_of_notMem hs]
        simp [hIz]
    · rw [Set.indicator_of_notMem ha]
      have hIz : ∀ s y, I a s y = 0 := by
        intro s y
        simp [I, Set.indicator_of_notMem ha]
      simp [hIz]
  calc (∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ s in Ioo a r, ∫⁻ y in Ioi s, H a s y)
      = ∫⁻ a, ∫⁻ s, ∫⁻ y, I a s y := hLHS
    _ = ∫⁻ y, ∫⁻ s, ∫⁻ a, I a s y := lintegral_reorder_123 hI
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 (min r y), ∫⁻ a in Ioo 0 s, H a s y := by
      rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
      apply lintegral_congr
      intro y
      by_cases hy : 0 < y
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hy), one_mul]
        rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
        apply lintegral_congr
        intro s
        by_cases hs : s ∈ Ioo (0 : ℝ) (min r y)
        · rw [Set.indicator_of_mem hs, one_mul]
          rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
          apply lintegral_congr
          intro a
          by_cases ha : a ∈ Ioo (0 : ℝ) s
          · have ha0r : a ∈ Ioo (0 : ℝ) r :=
              ⟨ha.1, lt_of_lt_of_le ha.2 (le_trans (le_of_lt hs.2) (min_le_left r y))⟩
            have har : s ∈ Ioo a r :=
              ⟨ha.2, lt_of_lt_of_le hs.2 (min_le_left r y)⟩
            have hys : y ∈ Ioi s := lt_of_lt_of_le hs.2 (min_le_right r y)
            rw [Set.indicator_of_mem ha, one_mul]
            simp [I, Set.indicator_of_mem, ha0r, har, hys]
          · rw [Set.indicator_of_notMem ha]
            have hIz : I a s y = 0 := by
              by_cases ha0r : a ∈ Ioo (0 : ℝ) r
              · have hnot : s ∉ Ioo a r := by
                  intro h
                  exact ha ⟨ha0r.1, h.1⟩
                simp [I, Set.indicator_of_notMem hnot]
              · simp [I, Set.indicator_of_notMem ha0r]
            rw [hIz, zero_mul]
        · rw [Set.indicator_of_notMem hs]
          have hIz : ∀ a, I a s y = 0 := by
            intro a
            by_cases ha0r : a ∈ Ioo (0 : ℝ) r
            · by_cases har : s ∈ Ioo a r
              · have hys : y ∉ Ioi s := by
                  intro hys
                  exact hs ⟨lt_trans ha0r.1 har.1, lt_min har.2 hys⟩
                simp [I, Set.indicator_of_notMem hys]
              · simp [I, Set.indicator_of_notMem har]
            · simp [I, Set.indicator_of_notMem ha0r]
          simp [hIz]
      · rw [Set.indicator_of_notMem (by simpa using hy)]
        have hIz : ∀ s a, I a s y = 0 := by
          intro s a
          by_cases ha0r : a ∈ Ioo (0 : ℝ) r
          · by_cases har : s ∈ Ioo a r
            · have hy' : y ≤ 0 := le_of_not_gt hy
              have hys : y ∉ Ioi s := by
                intro hys
                have h0y : 0 < y := lt_trans (lt_trans ha0r.1 har.1) hys
                linarith
              simp [I, Set.indicator_of_notMem hys]
            · simp [I, Set.indicator_of_notMem har]
          · simp [I, Set.indicator_of_notMem ha0r]
        simp [hIz]

private lemma branchA_reindex
    {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2))
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Ioo a r, ∫⁻ y in Ioi s, H a s y)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 (min r y), ∫⁻ a in Ioo 0 s, H a s y := by
  rw [← setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := r))]
  exact branchA_reindex_aux hH hr

private lemma lintegral_swap_23 {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    (∫⁻ a, ∫⁻ c, ∫⁻ y, f a c y) = ∫⁻ a, ∫⁻ y, ∫⁻ c, f a c y := by
  apply lintegral_congr
  intro a
  have hf_a : Measurable (fun q : ℝ × ℝ => f a q.1 q.2) := by
    have hm : Measurable (fun q : ℝ × ℝ => (a, q.1, q.2)) := by
      exact measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
    exact hf.comp hm
  exact lintegral_lintegral_swap hf_a.aemeasurable

private lemma lintegral_swap_13 {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    (∫⁻ a, ∫⁻ y, ∫⁻ c, f a c y) = ∫⁻ y, ∫⁻ a, ∫⁻ c, f a c y := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.2 q.1.2) := by
    exact hf.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hint : Measurable (fun p : ℝ × ℝ => ∫⁻ c, f p.1 c p.2) := by
    simpa only [Function.comp_def] using hm.lintegral_prod_right'
  exact lintegral_lintegral_swap hint.aemeasurable

private lemma lintegral_reorder_132 {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    (∫⁻ a, ∫⁻ c, ∫⁻ y, f a c y) = ∫⁻ y, ∫⁻ a, ∫⁻ c, f a c y := by
  rw [lintegral_swap_23 hf, lintegral_swap_13 hf]

private lemma branchB_reindex_aux
    {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2))
    {r : ℝ} (_hr : 0 < r) :
    (∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ c in Ioi a, ∫⁻ y in Ioi c, H c a y)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioo 0 (min r y), ∫⁻ c in Ioo z y, H c z y := by
  let I : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a c y =>
    (Ioo (0 : ℝ) r).indicator (fun _ => (1 : ℝ≥0∞)) a *
      ((Ioi a).indicator (fun _ => (1 : ℝ≥0∞)) c *
        ((Ioi c).indicator (fun _ => (1 : ℝ≥0∞)) y * H c a y))
  have hI : Measurable (fun p : ℝ × ℝ × ℝ => I p.1 p.2.1 p.2.2) := by
    have hset2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioi p.1} := by
      have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      exact measurableSet_lt h1 h2
    have hset3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioi p.2.1} := by
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      have h3 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
      exact measurableSet_lt h2 h3
    have h1 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioo (0 : ℝ) r).indicator (fun _ => (1 : ℝ≥0∞)) p.1) :=
      (measurable_const.indicator measurableSet_Ioo).comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioi p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2.1) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioi p.1}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset2
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    have h3 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioi p.2.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2.2) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioi p.2.1}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset3
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    have hHswap : Measurable (fun p : ℝ × ℝ × ℝ => H p.2.1 p.1 p.2.2) := by
      have hm : Measurable (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2)) := by
        exact (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      simpa only [Function.comp_def] using hH.comp hm
    exact h1.mul (h2.mul (h3.mul hHswap))
  have hLHS :
      (∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ c in Ioi a, ∫⁻ y in Ioi c, H c a y)
        = ∫⁻ a, ∫⁻ c, ∫⁻ y, I a c y := by
    rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
    apply lintegral_congr
    intro a
    by_cases ha : a ∈ Ioo (0 : ℝ) r
    · rw [Set.indicator_of_mem ha, one_mul]
      rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
      apply lintegral_congr
      intro c
      by_cases hc : c ∈ Ioi a
      · rw [Set.indicator_of_mem hc, one_mul]
        rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ Ioi c
        · rw [Set.indicator_of_mem hy, one_mul]
          simp [I, Set.indicator_of_mem, ha, hc, hy]
        · rw [Set.indicator_of_notMem hy]
          have hIz : I a c y = 0 := by
            simp [I, Set.indicator_of_notMem hy]
          rw [hIz, zero_mul]
      · rw [Set.indicator_of_notMem hc]
        have hIz : ∀ y, I a c y = 0 := by
          intro y
          simp [I, Set.indicator_of_notMem hc]
        simp [hIz]
    · rw [Set.indicator_of_notMem ha]
      have hIz : ∀ c y, I a c y = 0 := by
        intro c y
        simp [I, Set.indicator_of_notMem ha]
      simp [hIz]
  calc (∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ c in Ioi a, ∫⁻ y in Ioi c, H c a y)
      = ∫⁻ a, ∫⁻ c, ∫⁻ y, I a c y := hLHS
    _ = ∫⁻ y, ∫⁻ a, ∫⁻ c, I a c y := lintegral_reorder_132 hI
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioo 0 (min r y), ∫⁻ c in Ioo z y, H c z y := by
      rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
      apply lintegral_congr
      intro y
      by_cases hy : 0 < y
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hy), one_mul]
        rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ Ioo (0 : ℝ) (min r y)
        · rw [Set.indicator_of_mem hz, one_mul]
          rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
          apply lintegral_congr
          intro c
          by_cases hc : c ∈ Ioo z y
          · have hz0r : z ∈ Ioo (0 : ℝ) r :=
              ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left r y)⟩
            have hzc : z < c := hc.1
            have hcy : c < y := hc.2
            rw [Set.indicator_of_mem hc, one_mul]
            simp [I, Set.indicator_of_mem, hz0r, mem_Ioi.mpr hzc, mem_Ioi.mpr hcy]
          · rw [Set.indicator_of_notMem hc]
            have hIz : I z c y = 0 := by
              by_cases hz0r : z ∈ Ioo (0 : ℝ) r
              · by_cases hzc : c ∈ Ioi z
                · have hy' : y ∉ Ioi c := by
                    intro hcy
                    exact hc ⟨mem_Ioi.mp hzc, mem_Ioi.mp hcy⟩
                  simp [I, Set.indicator_of_notMem hy']
                · simp [I, Set.indicator_of_notMem hzc]
              · simp [I, Set.indicator_of_notMem hz0r]
            rw [hIz, zero_mul]
        · rw [Set.indicator_of_notMem hz]
          have hIz : ∀ c, I z c y = 0 := by
            intro c
            by_cases hz0r : z ∈ Ioo (0 : ℝ) r
            · by_cases hzc : c ∈ Ioi z
              · have hy' : y ∉ Ioi c := by
                  intro hcy
                  have hcy' : c < y := mem_Ioi.mp hcy
                  have hzc' : z < c := mem_Ioi.mp hzc
                  have hzmin : z < min r y := lt_min hz0r.2 (lt_trans hzc' hcy')
                  exact hz ⟨hz0r.1, hzmin⟩
                simp [I, Set.indicator_of_notMem hy']
              · simp [I, Set.indicator_of_notMem hzc]
            · simp [I, Set.indicator_of_notMem hz0r]
          simp [hIz]
      · rw [Set.indicator_of_notMem (by simpa using hy)]
        have hIz : ∀ z c, I z c y = 0 := by
          intro z c
          by_cases hz0r : z ∈ Ioo (0 : ℝ) r
          · by_cases hzc : c ∈ Ioi z
            · have hcy : y ∉ Ioi c := by
                intro hcy
                have hcy' : c < y := mem_Ioi.mp hcy
                have hzc' : z < c := mem_Ioi.mp hzc
                have h0y : 0 < y := lt_trans (lt_trans hz0r.1 hzc') hcy'
                exact hy h0y
              simp [I, Set.indicator_of_notMem hcy]
            · simp [I, Set.indicator_of_notMem hzc]
          · simp [I, Set.indicator_of_notMem hz0r]
        simp [hIz]

private lemma lintegral_Iio_comp_two_sub (G : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ s in Iio a, G s = ∫⁻ c in Ioi a, G (2 * a - c) := by
  rw [← lintegral_indicator measurableSet_Iio]
  have hfun : (Iio a).indicator G =
      fun s => (Ioi a).indicator (fun c => G (2 * a - c)) (2 * a - s) := by
    funext s
    by_cases hs : s < a
    · have hmem : 2 * a - s ∈ Ioi a := by simp only [mem_Ioi]; linarith
      simp [Set.indicator, hs, hmem]
    · have hmem : 2 * a - s ∉ Ioi a := by simp only [mem_Ioi]; linarith
      simp [Set.indicator, hs, hmem]
  rw [hfun]
  calc ∫⁻ s, (fun c => (Ioi a).indicator (fun c => G (2 * a - c)) c) (2 * a - s)
      = ∫⁻ s, (fun c => (Ioi a).indicator (fun c => G (2 * a - c)) c) s :=
        lintegral_sub_right_eq_self' _ (2 * a)
    _ = ∫⁻ c in Ioi a, G (2 * a - c) := lintegral_indicator measurableSet_Ioi _

private lemma branchB_reindex
    {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2))
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio a, ∫⁻ y in Ioi (2 * a - s),
        H (2 * a - s) a y)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioo 0 (min r y), ∫⁻ c in Ioo z y, H c z y := by
  rw [← setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := r))]
  calc (∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ s in Iio a,
          ∫⁻ y in Ioi (2 * a - s), H (2 * a - s) a y)
      = ∫⁻ a in Ioo (0 : ℝ) r, ∫⁻ c in Ioi a, ∫⁻ y in Ioi c, H c a y := by
        apply lintegral_congr
        intro a
        rw [lintegral_Iio_comp_two_sub
          (fun s => ∫⁻ y in Ioi (2 * a - s), H (2 * a - s) a y) a]
        apply lintegral_congr
        intro c
        have hc : 2 * a - (2 * a - c) = c := by ring
        simp only [hc]
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioo 0 (min r y), ∫⁻ c in Ioo z y, H c z y :=
        branchB_reindex_aux hH hr

private lemma newRegulator_comp (r a s : ℝ) :
    newRegulator r a (r - s) = a + max (a - s) 0 := by
  unfold newRegulator
  congr 2
  ring

private lemma newRadius_comp (r a s d : ℝ) :
    newRadius r a (r - s) d = (a + max (a - s) 0) + d + max (s - a) 0 := by
  unfold newRadius newRegulator
  rw [show r - s - r + a = a - s by ring, show r - a - (r - s) = s - a by ring]

private lemma measurable_H {h r : ℝ} (hh : 0 < h) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × ℝ × ℝ =>
      ENNReal.ofReal (k h (r + p.2.2 - 2 * p.2.1)) * F p.2.2 p.1) := by
  have hk : Measurable (fun p : ℝ × ℝ × ℝ =>
      ENNReal.ofReal (k h (r + p.2.2 - 2 * p.2.1))) := by
    apply ENNReal.measurable_ofReal.comp
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ => r + p.2.2 - 2 * p.2.1) := by fun_prop
    exact (continuous_k hh).measurable.comp hcont.measurable
  have hF' : Measurable (fun p : ℝ × ℝ × ℝ => F p.2.2 p.1) := by
    have hm : Measurable (fun p : ℝ × ℝ × ℝ => (p.2.2, p.1)) := by
      exact (measurable_snd.comp measurable_snd).prodMk measurable_fst
    exact hF.comp hm
  exact hk.mul hF'

private lemma setLIntegral_swap {A B : Set ℝ}
    {K : ℝ → ℝ → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) :
    (∫⁻ x in A, ∫⁻ y in B, K x y) = ∫⁻ y in B, ∫⁻ x in A, K x y := by
  have hmeas : AEMeasurable (Function.uncurry K) ((volume.prod volume).restrict (A ×ˢ B)) :=
    hK.aemeasurable.mono_measure Measure.restrict_le_self
  calc (∫⁻ x in A, ∫⁻ y in B, K x y)
      = ∫⁻ p in A ×ˢ B, Function.uncurry K p :=
        (setLIntegral_prod (Function.uncurry K) hmeas).symm
    _ = ∫⁻ y in B, ∫⁻ x in A, K x y :=
        setLIntegral_prod_symm (Function.uncurry K) hmeas

private lemma measurable_inner_integral {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    Measurable (fun y : ℝ => ∫⁻ s, ∫⁻ a, f a s y) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => f q.2 q.1.1 q.1.2) := by
    exact hf.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd))
  have hinner : Measurable (fun p : ℝ × ℝ => ∫⁻ a, f a p.1 p.2) := by
    simpa only [Function.comp_def] using hm.lintegral_prod_right'
  simpa only [Function.comp_def] using hinner.lintegral_prod_left'

private lemma measurable_branchA_y {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (r : ℝ) :
    Measurable (fun y : ℝ => ∫⁻ s in Ioo (0 : ℝ) (min r y), ∫⁻ a in Ioo 0 s, f a s y) := by
  let K : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a s y =>
    (Ioo (0 : ℝ) (min r y)).indicator (fun _ => (1 : ℝ≥0∞)) s *
      ((Ioo (0 : ℝ) s).indicator (fun _ => (1 : ℝ≥0∞)) a * f a s y)
  have hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) := by
    have hset2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo (0 : ℝ) (min r p.2.2)} := by
      have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => min r p.2.2) :=
        measurable_const.min (measurable_snd.comp measurable_snd)
      exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 h2)
    have hset3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) p.2.1} := by
      have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 h2)
    have h1 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioo (0 : ℝ) (min r p.2.2)).indicator (fun _ => (1 : ℝ≥0∞)) p.2.1) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo (0 : ℝ) (min r p.2.2)}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset2
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    have h2 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioo (0 : ℝ) p.2.1).indicator (fun _ => (1 : ℝ≥0∞)) p.1) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) p.2.1}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset3
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    exact h1.mul (h2.mul hf)
  have hEq : (fun y : ℝ => ∫⁻ s in Ioo (0 : ℝ) (min r y), ∫⁻ a in Ioo 0 s, f a s y)
      = fun y => ∫⁻ s, ∫⁻ a, K a s y := by
    funext y
    rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
    apply lintegral_congr
    intro s
    rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
    have hg : Measurable (fun a : ℝ => (Ioo (0 : ℝ) s).indicator (fun _ => (1 : ℝ≥0∞)) a *
        f a s y) := by
      have hm : Measurable (fun a : ℝ => (a, s, y)) := by
        exact measurable_id.prodMk (measurable_const.prodMk measurable_const)
      exact ((measurable_const.indicator measurableSet_Ioo).comp measurable_id).mul
        (hf.comp (by
          have hm' : Measurable (fun a : ℝ => (a, s, y)) :=
            measurable_id.prodMk (measurable_const.prodMk measurable_const)
          exact hm'))
    rw [lintegral_const_mul _ hg]
  rw [hEq]
  exact measurable_inner_integral hK

private lemma measurable_branchB_y {f : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (r : ℝ) :
    Measurable (fun y : ℝ => ∫⁻ z in Ioo (0 : ℝ) (min r y), ∫⁻ c in Ioo z y, f c z y) := by
  let K : ℝ → ℝ → ℝ → ℝ≥0∞ := fun c z y =>
    (Ioo (0 : ℝ) (min r y)).indicator (fun _ => (1 : ℝ≥0∞)) z *
      ((Ioo z y).indicator (fun _ => (1 : ℝ≥0∞)) c * f c z y)
  have hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) := by
    have hset2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo (0 : ℝ) (min r p.2.2)} := by
      have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => min r p.2.2) :=
        measurable_const.min (measurable_snd.comp measurable_snd)
      exact (measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 h2)
    have hset3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo p.2.1 p.2.2} := by
      have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
      have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
      have h3 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
      exact (measurableSet_lt h2 h1).inter (measurableSet_lt h1 h3)
    have h1 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioo (0 : ℝ) (min r p.2.2)).indicator (fun _ => (1 : ℝ≥0∞)) p.2.1) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo (0 : ℝ) (min r p.2.2)}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset2
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    have h2 : Measurable (fun p : ℝ × ℝ × ℝ =>
        (Ioo p.2.1 p.2.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1) := by
      have hm : Measurable ({p : ℝ × ℝ × ℝ | p.1 ∈ Ioo p.2.1 p.2.2}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset3
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    exact h1.mul (h2.mul hf)
  have hEq : (fun y : ℝ => ∫⁻ z in Ioo (0 : ℝ) (min r y), ∫⁻ c in Ioo z y, f c z y)
      = fun y => ∫⁻ z, ∫⁻ c, K c z y := by
    funext y
    rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
    apply lintegral_congr
    intro z
    rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
    have hg : Measurable (fun c : ℝ => (Ioo z y).indicator (fun _ => (1 : ℝ≥0∞)) c *
        f c z y) := by
      have hm : Measurable (fun c : ℝ => (c, z, y)) := by
        exact measurable_id.prodMk (measurable_const.prodMk measurable_const)
      exact ((measurable_const.indicator measurableSet_Ioo).comp measurable_id).mul (hf.comp hm)
    rw [lintegral_const_mul _ hg]
  rw [hEq]
  exact measurable_inner_integral hK

private lemma restrict_Iio_eq_add {a r : ℝ} (har : a ≤ r) :
    volume.restrict (Iio r) = volume.restrict (Ioo a r) + volume.restrict (Iio a) := by
  rcases lt_or_eq_of_le har with hlt | rfl
  · have hset : Iio r = Ioo a r ∪ Iio a ∪ {a} := by
      ext s
      simp only [mem_union, mem_Ioo, mem_Iio, mem_singleton_iff]
      constructor
      · intro hs
        by_cases h1 : s < a
        · exact Or.inl (Or.inr h1)
        · by_cases h2 : a < s
          · exact Or.inl (Or.inl ⟨h2, hs⟩)
          · exact Or.inr (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))
      · rintro ((⟨h1, h2⟩ | h1) | rfl)
        · linarith
        · linarith
        · exact hlt
    rw [hset]
    have hdisj1 : Disjoint (Ioo a r) (Iio a) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Ioo, mem_Iio] at hx1 hx2
      linarith [hx1.1, hx2]
    have hdisj2 : Disjoint (Ioo a r ∪ Iio a) {a} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [mem_union, mem_Ioo, mem_Iio, mem_singleton_iff] at hx1 hx2
      rcases hx1 with ⟨h1, _⟩ | h1
      · linarith
      · linarith
    rw [Measure.restrict_union hdisj2 (measurableSet_singleton a),
      Measure.restrict_union hdisj1 measurableSet_Iio]
    have hsing : volume.restrict ({a} : Set ℝ) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_singleton a)
    rw [hsing, add_zero]
  · simp

private lemma p_diff_nonneg {h r y : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hy : 0 < y) :
    0 ≤ p h (y - r) - p h (y + r) := by
  rw [p_eq hh, p_eq hh, sub_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.exp_le_exp.mpr (by
    have hsq : (y - r) ^ 2 ≤ (y + r) ^ 2 := by
      nlinarith [mul_nonneg hy.le hr]
    have hpos : 0 < 2 * h := by positivity
    have := div_le_div_of_nonneg_right (show -(y + r) ^ 2 ≤ -(y - r) ^ 2 by linarith) hpos.le
    linarith)

private lemma ennreal_ofReal_scale {y r Δ : ℝ} (hy : 0 < y) (hr : 0 < r) (_hΔ : 0 ≤ Δ) :
    ENNReal.ofReal (y / r * Δ) * (ENNReal.ofReal y)⁻¹ =
      (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal Δ := by
  have hy0 : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.mpr hy).ne'
  have hy_top : ENNReal.ofReal y ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : y / r * Δ = y * (Δ / r) := by ring
  rw [h1, ENNReal.ofReal_mul hy.le]
  have hdiv : ENNReal.ofReal (Δ / r) = ENNReal.ofReal Δ * (ENNReal.ofReal r)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hr]
    rfl
  rw [hdiv]
  calc (ENNReal.ofReal y * (ENNReal.ofReal Δ * (ENNReal.ofReal r)⁻¹)) * (ENNReal.ofReal y)⁻¹
      = (ENNReal.ofReal y * (ENNReal.ofReal y)⁻¹) * (ENNReal.ofReal Δ * (ENNReal.ofReal r)⁻¹) := by
        ring
    _ = ENNReal.ofReal Δ * (ENNReal.ofReal r)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hy0 hy_top, one_mul]
    _ = (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal Δ := mul_comm _ _

private lemma measurable_lintegral_Ioo_zero_left {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)) (y : ℝ) :
    Measurable (fun z : ℝ => ∫⁻ c in Ioo (0 : ℝ) z, H c z y) := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun c z =>
    (Ioo (0 : ℝ) z).indicator (fun _ => (1 : ℝ≥0∞)) c * H c z y
  have hK : Measurable (fun q : ℝ × ℝ => K q.1 q.2) := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) q.2} := by
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have h1 : Measurable (fun q : ℝ × ℝ => (Ioo (0 : ℝ) q.2).indicator (fun _ => (1 : ℝ≥0∞)) q.1) := by
      have hm : Measurable ({q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) q.2}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset
      convert hm using 1
      funext q
      simp only [Set.indicator, Set.mem_ofPred_eq]
    have h2 : Measurable (fun q : ℝ × ℝ => H q.1 q.2 y) := by
      have hm : Measurable (fun q : ℝ × ℝ => (q.1, q.2, y)) := by
        exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      simpa only [Function.comp_def] using hH.comp hm
    exact h1.mul h2
  have hEq : (fun z : ℝ => ∫⁻ c in Ioo (0 : ℝ) z, H c z y) =
      fun z => ∫⁻ c, K c z := by
    funext z
    exact setLIntegral_indicator_one_mul measurableSet_Ioo
  rw [hEq]
  have hK' : Measurable (fun q : ℝ × ℝ => K q.2 q.1) := by
    simpa only [Function.comp_def, Prod.swap] using hK.comp measurable_swap
  exact hK'.lintegral_prod_right

private lemma combine_branches
    {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2))
    {r y : ℝ} :
    (∫⁻ s in Ioo (0 : ℝ) (min r y), ∫⁻ a in Ioo 0 s, H a s y)
      + (∫⁻ z in Ioo (0 : ℝ) (min r y), ∫⁻ c in Ioo z y, H c z y)
      = ∫⁻ c in Ioo (0 : ℝ) y, ∫⁻ z in Ioo 0 (min r y), H c z y := by
  have hB : (∫⁻ z in Ioo (0 : ℝ) (min r y), ∫⁻ c in Ioo z y, H c z y)
      = ∫⁻ z in Ioo (0 : ℝ) (min r y), ∫⁻ c in Ico z y, H c z y := by
    apply lintegral_congr
    intro z
    exact setLIntegral_congr (Ioo_ae_eq_Ico (μ := volume) (a := z) (b := y))
  rw [hB]
  have hAZ : Measurable (fun z : ℝ => ∫⁻ a in Ioo (0 : ℝ) z, H a z y) :=
    measurable_lintegral_Ioo_zero_left hH y
  have hcombine :
      (∫⁻ s in Ioo (0 : ℝ) (min r y), ∫⁻ a in Ioo (0 : ℝ) s, H a s y)
        + (∫⁻ z in Ioo (0 : ℝ) (min r y), ∫⁻ c in Ico z y, H c z y)
      = ∫⁻ z in Ioo (0 : ℝ) (min r y),
          ((∫⁻ a in Ioo (0 : ℝ) z, H a z y) + (∫⁻ c in Ico z y, H c z y)) := by
    rw [← lintegral_add_left hAZ]
  rw [hcombine]
  have hKy : Measurable (Function.uncurry fun c z : ℝ => H c z y) := by
    have hm : Measurable (fun q : ℝ × ℝ => (q.1, q.2, y)) := by
      exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    convert hH.comp hm using 1
    funext q
    rfl
  rw [setLIntegral_swap (A := Ioo (0 : ℝ) y) (B := Ioo (0 : ℝ) (min r y)) hKy]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hz0 : 0 < z := hz.1
  have hzy : z < y := lt_of_lt_of_le hz.2 (min_le_right r y)
  have hunion : Ioo (0 : ℝ) z ∪ Ico z y = Ioo (0 : ℝ) y := by
    ext c
    simp only [mem_union, mem_Ioo, mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_trans h2 hzy⟩
      · exact ⟨lt_of_lt_of_le hz0 h1, h2⟩
    · intro hc
      by_cases hcz : c < z
      · exact Or.inl ⟨hc.1, hcz⟩
      · exact Or.inr ⟨le_of_not_gt hcz, hc.2⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) z) (Ico z y) := by
    rw [Set.disjoint_left]
    intro c hc1 hc2
    simp only [mem_Ioo, mem_Ico] at hc1 hc2
    linarith [hc1.2, hc2.1]
  exact (lintegral_union measurableSet_Ico hdisj).symm.trans (by rw [hunion])

private lemma measurable_lintegral_Ioo_right {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (r : ℝ) :
    Measurable (fun a : ℝ => ∫⁻ s in Ioo a r, f a s) := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun a s =>
    (Ioo a r).indicator (fun _ => (1 : ℝ≥0∞)) s * f a s
  have hK : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo p.1 r} := by
      exact (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    have h1 : Measurable (fun p : ℝ × ℝ => (Ioo p.1 r).indicator (fun _ => (1 : ℝ≥0∞)) p.2) := by
      have hm : Measurable ({p : ℝ × ℝ | p.2 ∈ Ioo p.1 r}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    exact h1.mul hf
  have hEq : (fun a : ℝ => ∫⁻ s in Ioo a r, f a s) = fun a => ∫⁻ s, K a s := by
    funext a
    exact setLIntegral_indicator_one_mul measurableSet_Ioo
  rw [hEq]
  exact hK.lintegral_prod_right

private lemma measurable_lintegral_Ioo_left {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (a : ℝ) :
    Measurable (fun b : ℝ => ∫⁻ x in Ioo a b, f x b) := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun x b =>
    (Ioo a b).indicator (fun _ => (1 : ℝ≥0∞)) x * f x b
  have hK : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo a p.2} := by
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have h1 : Measurable (fun p : ℝ × ℝ => (Ioo a p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1) := by
      have hm : Measurable ({p : ℝ × ℝ | p.1 ∈ Ioo a p.2}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    exact h1.mul hf
  have hEq : (fun b : ℝ => ∫⁻ x in Ioo a b, f x b) = fun b => ∫⁻ x, K x b := by
    funext b
    exact setLIntegral_indicator_one_mul measurableSet_Ioo
  rw [hEq]
  have hK' : Measurable (fun q : ℝ × ℝ => K q.2 q.1) := by
    simpa only [Function.comp_def, Prod.swap, Function.uncurry] using hK.comp measurable_swap
  exact hK'.lintegral_prod_right

private lemma measurable_J {h r : ℝ} (hh : 0 < h) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (k h (r - q.1.2 + q.2)) *
        F (newRadius r q.1.1 (r - q.1.2) q.2) (newRegulator r q.1.1 (r - q.1.2))) := by
  have hk : Continuous (fun q : (ℝ × ℝ) × ℝ => k h (r - q.1.2 + q.2)) :=
    (continuous_k hh).comp (by fun_prop)
  have hF' : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      F (newRadius r q.1.1 (r - q.1.2) q.2) (newRegulator r q.1.1 (r - q.1.2))) := by
    have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        (newRadius r q.1.1 (r - q.1.2) q.2, newRegulator r q.1.1 (r - q.1.2))) := by
      unfold newRadius newRegulator
      fun_prop
    exact hF.comp hm
  exact (ENNReal.measurable_ofReal.comp hk.measurable).mul hF'

lemma pitman_one_step_pos
    {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ a, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (m + d)) * F (newRadius r a m d) (newRegulator r a m))
      ∂(uniformRadius r))
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel h r y) *
          ∫⁻ c', F y c' ∂(uniformRadius y) := by
  let H : ℝ → ℝ → ℝ → ℝ≥0∞ := fun c z y =>
    ENNReal.ofReal (k h (r + y - 2 * z)) * F y c
  have hH : Measurable (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) := measurable_H hh hF
  let G : ℝ → ℝ → ℝ≥0∞ := fun a m =>
    ∫⁻ d in Ioi (0 : ℝ),
      ENNReal.ofReal (k h (m + d)) * F (newRadius r a m d) (newRegulator r a m)
  have hJ := measurable_J (r := r) hh hF
  have hGcomp : Measurable (Function.uncurry fun a s => G a (r - s)) := by
    have hm : Measurable (fun p : ℝ × ℝ => ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (r - p.2 + d)) *
          F (newRadius r p.1 (r - p.2) d) (newRegulator r p.1 (r - p.2))) :=
      hJ.lintegral_prod_right'
    convert hm using 1
    funext p
    rfl
  have hLHS_raw : (∫⁻ a, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (m + d)) * F (newRadius r a m d) (newRegulator r a m))
      ∂(uniformRadius r))
      = (ENNReal.ofReal r)⁻¹ * ∫⁻ a in Icc (0 : ℝ) r, ∫⁻ m in Ioi (0 : ℝ), G a m := by
    simp only [uniformRadius, hr, ↓reduceIte]
    rw [lintegral_smul_measure]
    simp only [G, smul_eq_mul]
  have h2 : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ m in Ioi (0 : ℝ), G a m)
      = ∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio r, G a (r - s) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro a _
    have h := lintegral_Ioi_comp_sub (H := fun s => G a (r - s)) r
    have hfun : (fun m => (fun s => G a (r - s)) (r - m)) = fun m => G a m := by
      funext m
      change G a (r - (r - m)) = G a m
      rw [show r - (r - m) = m by ring]
    rwa [hfun] at h
  have hGmeas : Measurable (fun a : ℝ => ∫⁻ s in Ioo a r, G a (r - s)) :=
    measurable_lintegral_Ioo_right hGcomp r
  have h3 : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio r, G a (r - s))
      = (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Ioo a r, G a (r - s))
        + (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio a, G a (r - s)) := by
    rw [← lintegral_add_left (μ := volume.restrict (Icc (0 : ℝ) r)) hGmeas]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro a ha
    exact lintegral_Iio_split (G := fun s => G a (r - s)) ha.2
  have hA1 : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Ioo a r, G a (r - s))
      = ∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Ioo a r, ∫⁻ y in Ioi s, H a s y := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro a ha
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have has' : a ≤ s := le_of_lt hs.1
    simp only [G, newRegulator_comp, newRadius_comp,
      max_eq_right (sub_nonpos.mpr has'), max_eq_left (sub_nonneg.mpr has')]
    have hcomp : (∫⁻ y in Ioi s, H a s y) = ∫⁻ d in Ioi (0 : ℝ), H a s (d + s) :=
      (lintegral_Ioi_comp_add (H := H a s) s).symm
    rw [hcomp]
    apply lintegral_congr
    intro d
    simp only [H]
    have harg1 : a + 0 + d + (s - a) = d + s := by ring
    have harg2 : r + (d + s) - 2 * s = r - s + d := by ring
    rw [harg1, harg2, add_zero]
  have hA2 : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Ioo a r, ∫⁻ y in Ioi s, H a s y)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 (min r y), ∫⁻ a in Ioo 0 s, H a s y :=
    branchA_reindex hH hr
  have hB1 : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio a, G a (r - s))
      = ∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio a,
          ∫⁻ y in Ioi (2 * a - s), H (2 * a - s) a y := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro a ha
    apply setLIntegral_congr_fun measurableSet_Iio
    intro s hs
    have hsa' : s ≤ a := le_of_lt hs
    simp only [G, newRegulator_comp, newRadius_comp,
      max_eq_left (sub_nonneg.mpr hsa'), max_eq_right (sub_nonpos.mpr hsa')]
    have hcomp : (∫⁻ y in Ioi (2 * a - s), H (2 * a - s) a y)
        = ∫⁻ d in Ioi (0 : ℝ), H (2 * a - s) a (d + (2 * a - s)) :=
      (lintegral_Ioi_comp_add (H := H (2 * a - s) a) (2 * a - s)).symm
    rw [hcomp]
    apply lintegral_congr
    intro d
    simp only [H]
    have harg1 : a + (a - s) + d + 0 = d + (2 * a - s) := by ring
    have harg2 : r + (d + (2 * a - s)) - 2 * a = r - s + d := by ring
    have harg3 : a + (a - s) = 2 * a - s := by ring
    rw [harg1, harg2, harg3]
  have hB2 : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio a,
          ∫⁻ y in Ioi (2 * a - s), H (2 * a - s) a y)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioo 0 (min r y), ∫⁻ c in Ioo z y, H c z y :=
    branchB_reindex hH hr
  have hAB : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Ioo a r, G a (r - s))
        + (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio a, G a (r - s))
      = (∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 (min r y), ∫⁻ a in Ioo 0 s, H a s y)
        + (∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioo 0 (min r y), ∫⁻ c in Ioo z y, H c z y) := by
    rw [hA1, hA2, hB1, hB2]
  have hAB' : (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Ioo a r, G a (r - s))
        + (∫⁻ a in Icc (0 : ℝ) r, ∫⁻ s in Iio a, G a (r - s))
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ c in Ioo 0 y, ∫⁻ z in Ioo 0 (min r y), H c z y := by
    rw [hAB]
    have hA_meas : Measurable (fun y : ℝ =>
        ∫⁻ s in Ioo (0 : ℝ) (min r y), ∫⁻ a in Ioo 0 s, H a s y) :=
      measurable_branchA_y hH r
    rw [← lintegral_add_left (μ := volume.restrict (Ioi (0 : ℝ))) hA_meas]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y _
    exact combine_branches hH
  have houter : (∫⁻ y in Ioi (0 : ℝ), ∫⁻ c in Ioo 0 y, ∫⁻ z in Ioo 0 (min r y), H c z y)
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (p h (y - r) - p h (y + r))
          * ∫⁻ c in Ioo 0 y, F y c := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hz : ∀ c : ℝ, (∫⁻ z in Ioo (0 : ℝ) (min r y), H c z y)
        = ENNReal.ofReal (p h (y - r) - p h (y + r)) * F y c := by
      intro c
      simp only [H]
      have hg : Measurable (fun z : ℝ => ENNReal.ofReal (k h (r + y - 2 * z))) :=
        ENNReal.measurable_ofReal.comp ((continuous_k hh).measurable.comp (by fun_prop))
      rw [lintegral_mul_const _ hg, lintegral_kernel_shift hh hr.le hy]
    simp only [hz]
    have hFc : Measurable (fun c : ℝ => F y c) := by
      have hm : Measurable (fun c : ℝ => (y, c)) := measurable_const.prodMk measurable_id
      exact hF.comp hm
    rw [lintegral_const_mul _ hFc]
  have hLHS_final : (∫⁻ a, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (m + d)) * F (newRadius r a m d) (newRegulator r a m))
      ∂(uniformRadius r))
      = (ENNReal.ofReal r)⁻¹ * ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (p h (y - r) - p h (y + r)) * ∫⁻ c in Ioo 0 y, F y c := by
    rw [hLHS_raw, h2, h3, hAB', houter]
  have hgmeas : Measurable (fun y : ℝ =>
      ENNReal.ofReal (p h (y - r) - p h (y + r)) * ∫⁻ c in Ioo 0 y, F y c) := by
    have h1 : Measurable (fun y : ℝ =>
        ENNReal.ofReal (p h (y - r) - p h (y + r))) := by
      apply ENNReal.measurable_ofReal.comp
      exact ((continuous_p hh).comp (by fun_prop)).sub
        ((continuous_p hh).comp (by fun_prop)) |>.measurable
    have h2 : Measurable (fun y : ℝ => ∫⁻ c in Ioo (0 : ℝ) y, F y c) := by
      have hFswap : Measurable (Function.uncurry fun c y : ℝ => F y c) := by
        convert hF.comp measurable_swap using 1
        funext q
        rfl
      exact measurable_lintegral_Ioo_left hFswap 0
    exact h1.mul h2
  have hscale : (ENNReal.ofReal r)⁻¹ * (∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (p h (y - r) - p h (y + r)) * ∫⁻ c in Ioo 0 y, F y c)
      = ∫⁻ y in Ioi (0 : ℝ),
          (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal (p h (y - r) - p h (y + r)) *
            ∫⁻ c in Ioo 0 y, F y c) := by
    rw [← lintegral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) (ENNReal.ofReal r)⁻¹ hgmeas]
  have hRHS_eq :
      (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel h r y) *
          ∫⁻ c', F y c' ∂(uniformRadius y))
      = ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (y / r * (p h (y - r) - p h (y + r))) *
            ((ENNReal.ofReal y)⁻¹ * ∫⁻ c in Ioo 0 y, F y c) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hy0 : 0 < y := hy
    have huy : uniformRadius y =
        (ENNReal.ofReal y)⁻¹ • (volume.restrict (Icc (0 : ℝ) y)) := by
      simp only [uniformRadius, hy0, ↓reduceIte]
    rw [huy, lintegral_smul_measure]
    simp only [smul_eq_mul]
    have hIcc : (∫⁻ c' in Icc (0 : ℝ) y, F y c') = ∫⁻ c in Ioo (0 : ℝ) y, F y c :=
      (setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := y))).symm
    rw [hIcc]
    have hrk : Radial.radialKernel h r y = y / r * (p h (y - r) - p h (y + r)) := by
      simp only [Radial.radialKernel, ne_of_gt hr, ↓reduceIte]
    rw [hrk]
  have hintegrand_eq :
      (∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (y / r * (p h (y - r) - p h (y + r))) *
            ((ENNReal.ofReal y)⁻¹ * ∫⁻ c in Ioo 0 y, F y c))
      = ∫⁻ y in Ioi (0 : ℝ),
          (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal (p h (y - r) - p h (y + r)) *
            ∫⁻ c in Ioo 0 y, F y c) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hΔ : 0 ≤ p h (y - r) - p h (y + r) := p_diff_nonneg hh hr.le hy
    rw [← mul_assoc, ennreal_ofReal_scale hy hr hΔ, mul_assoc]
  rw [hLHS_final, hscale, ← hintegrand_eq, ← hRHS_eq]

private lemma newRegulator_zero_zero {m : ℝ} (hm : 0 < m) : newRegulator 0 0 m = m := by
  unfold newRegulator
  rw [zero_add, sub_zero, add_zero, max_eq_left hm.le]

private lemma newRadius_zero_zero {m d : ℝ} (hm : 0 < m) :
    newRadius 0 0 m d = m + d := by
  unfold newRadius
  rw [newRegulator_zero_zero hm]
  have h : (0 : ℝ) - 0 - m = -m := by ring
  rw [h, max_eq_right (by linarith : -m ≤ 0), add_zero]

private lemma measurable_H0 {h : ℝ} (hh : 0 < h) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun y c : ℝ => ENNReal.ofReal (k h y) * F y c) := by
  have hk : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (k h p.1)) :=
    ENNReal.measurable_ofReal.comp ((continuous_k hh).measurable.comp measurable_fst)
  exact hk.mul hF

private lemma zero_branch_reindex {H0 : ℝ → ℝ → ℝ≥0∞}
    (hH0 : Measurable (Function.uncurry H0)) :
    (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), H0 (m + d) m)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ c in Ioo (0 : ℝ) y, H0 y c := by
  have h1 : (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), H0 (m + d) m)
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ y in Ioi m, H0 y m := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro m _
    have h := lintegral_Ioi_comp_add (H := fun y => H0 y m) m
    convert h using 1
    apply lintegral_congr
    intro d
    rw [add_comm m d]
  let K : ℝ → ℝ → ℝ≥0∞ := fun m y =>
    (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) m *
      ((Ioi m).indicator (fun _ => (1 : ℝ≥0∞)) y * H0 y m)
  have hK : Measurable (Function.uncurry K) := by
    have hset2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioi p.1} :=
      measurableSet_lt measurable_fst measurable_snd
    have h1 : Measurable (fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) p.1) :=
      (measurable_const.indicator measurableSet_Ioi).comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ =>
        (Ioi p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2) := by
      have hm : Measurable ({p : ℝ × ℝ | p.2 ∈ Ioi p.1}.indicator
          (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hset2
      convert hm using 1
      funext p
      simp only [Set.indicator, Set.mem_ofPred_eq]
    have hH0' : Measurable (fun p : ℝ × ℝ => H0 p.2 p.1) := by
      convert hH0.comp measurable_swap using 1
      funext p
      rfl
    exact h1.mul (h2.mul hH0')
  have h2 : (∫⁻ m in Ioi (0 : ℝ), ∫⁻ y in Ioi m, H0 y m)
      = ∫⁻ m, ∫⁻ y, K m y := by
    rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
    apply lintegral_congr
    intro m
    by_cases hm : 0 < m
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hm), one_mul]
      rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
      apply lintegral_congr
      intro y
      by_cases hy : m < y
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hy), one_mul]
        simp [K, Set.indicator, hm, hy]
      · rw [Set.indicator_of_notMem (show y ∉ Ioi m from by simp only [mem_Ioi]; exact hy)]
        simp [K, Set.indicator, hy]
    · rw [Set.indicator_of_notMem (show m ∉ Ioi (0 : ℝ) from by simp only [mem_Ioi]; exact hm)]
      have hKz : ∀ y, K m y = 0 := by
        intro y
        simp [K, Set.indicator, hm]
      simp [hKz]
  have h3 : (∫⁻ m, ∫⁻ y, K m y) = ∫⁻ y, ∫⁻ m, K m y :=
    lintegral_lintegral_swap hK.aemeasurable
  have h4 : (∫⁻ y, ∫⁻ m, K m y) = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ c in Ioo (0 : ℝ) y, H0 y c := by
    rw [setLIntegral_indicator_one_mul measurableSet_Ioi]
    apply lintegral_congr
    intro y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hy), one_mul]
      rw [setLIntegral_indicator_one_mul measurableSet_Ioo]
      apply lintegral_congr
      intro m
      by_cases hm : m ∈ Ioo (0 : ℝ) y
      · rw [Set.indicator_of_mem hm, one_mul]
        simp [K, Set.indicator, hm.1, hm.2]
      · rw [Set.indicator_of_notMem hm]
        have hKz : K m y = 0 := by
          by_cases hm0 : 0 < m
          · have hmy : ¬ m < y := by
              intro h
              exact hm ⟨hm0, h⟩
            simp [K, Set.indicator, hmy]
          · simp [K, Set.indicator, hm0]
        rw [hKz, zero_mul]
    · rw [Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from by simp only [mem_Ioi]; exact hy)]
      have hKz : ∀ m, K m y = 0 := by
        intro m
        by_cases hm0 : 0 < m
        · have hmy : ¬ m < y := by
            intro h
            have : 0 < y := lt_trans hm0 h
            linarith
          simp [K, Set.indicator, hmy]
        · simp [K, Set.indicator, hm0]
      simp [hKz]
  rw [h1, h2, h3, h4]

private lemma ennreal_ofReal_mul_inv_self {y a : ℝ} (hy : 0 < y) (_ha : 0 ≤ a) :
    ENNReal.ofReal (y * a) * (ENNReal.ofReal y)⁻¹ = ENNReal.ofReal a := by
  rw [ENNReal.ofReal_mul hy.le]
  have hy0 : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.mpr hy).ne'
  have hytop : ENNReal.ofReal y ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal y * ENNReal.ofReal a) * (ENNReal.ofReal y)⁻¹
      = (ENNReal.ofReal y * (ENNReal.ofReal y)⁻¹) * ENNReal.ofReal a := by ring
    _ = ENNReal.ofReal a := by rw [ENNReal.mul_inv_cancel hy0 hytop, one_mul]

private lemma radialKernel_zero (h y : ℝ) : Radial.radialKernel h 0 y = y * k h y := by
  unfold Radial.radialKernel k
  simp only [↓reduceIte]
  ring

lemma pitman_one_step_zero
    {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ a, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (m + d)) * F (newRadius 0 a m d) (newRegulator 0 a m))
      ∂(uniformRadius 0))
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel h 0 y) *
          ∫⁻ c', F y c' ∂(uniformRadius y) := by
  let H0 : ℝ → ℝ → ℝ≥0∞ := fun y c => ENNReal.ofReal (k h y) * F y c
  have hH0 : Measurable (Function.uncurry H0) := measurable_H0 hh hF
  have hLHS : (∫⁻ a, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (m + d)) * F (newRadius 0 a m d) (newRegulator 0 a m))
      ∂(uniformRadius 0))
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), H0 (m + d) m := by
    simp only [uniformRadius, lt_irrefl, ↓reduceIte]
    rw [lintegral_dirac]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro m hm
    apply lintegral_congr
    intro d
    simp only [newRegulator_zero_zero hm, newRadius_zero_zero hm, H0]
  have hLHS' : (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), H0 (m + d) m)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ c in Ioo (0 : ℝ) y, H0 y c :=
    zero_branch_reindex hH0
  have hLHS'' : (∫⁻ y in Ioi (0 : ℝ), ∫⁻ c in Ioo (0 : ℝ) y, H0 y c)
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (k h y) * ∫⁻ c in Ioo (0 : ℝ) y, F y c := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y _
    have hFc : Measurable (fun c : ℝ => F y c) := by
      have hm : Measurable (fun c : ℝ => (y, c)) := measurable_const.prodMk measurable_id
      exact hF.comp hm
    simp only [H0]
    rw [lintegral_const_mul _ hFc]
  have hRHS : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel h 0 y) *
          ∫⁻ c', F y c' ∂(uniformRadius y))
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (k h y) * ∫⁻ c in Ioo (0 : ℝ) y, F y c := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hy0 : 0 < y := hy
    have huy : uniformRadius y =
        (ENNReal.ofReal y)⁻¹ • (volume.restrict (Icc (0 : ℝ) y)) := by
      simp only [uniformRadius, hy0, ↓reduceIte]
    rw [huy, lintegral_smul_measure]
    simp only [smul_eq_mul]
    have hIcc : (∫⁻ c' in Icc (0 : ℝ) y, F y c') = ∫⁻ c in Ioo (0 : ℝ) y, F y c :=
      (setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := y))).symm
    rw [hIcc, radialKernel_zero]
    have hk0 : 0 ≤ k h y := k_nonneg hh hy0.le
    rw [← mul_assoc, ennreal_ofReal_mul_inv_self hy0 hk0]
  rw [hLHS, hLHS', hLHS'', hRHS]

/-- The Pitman one-step identity (P): for every `h > 0`, every `r ≥ 0` and every nonnegative
measurable test function `F`, the Pitman update from the current radius `r` and regulator
`a ~ U_r` has the law described by BGW's radial kernel `Radial.radialKernel h r y` and the uniform
regulator `U_y`. -/
theorem pitman_one_step
    {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ a, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (m + d)) * F (newRadius r a m d) (newRegulator r a m))
      ∂(uniformRadius r))
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel h r y) *
          ∫⁻ c', F y c' ∂(uniformRadius y) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · exact pitman_one_step_zero hh hF
  · exact pitman_one_step_pos hh hrpos hF

end AdditiveCoalescentCoupling.Pitman

end
