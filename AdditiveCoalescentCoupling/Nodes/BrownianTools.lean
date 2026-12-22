module

public import BGW.StableTrees.StableLocalLaw
public import BGW.StableTrees.StableProcessBrownian
public import BGW.StableTrees.StablePassageSubordinator
public import BGW.StableTrees.StableLocalMarkov
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Algebra.Order.Group.CompleteLattice
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Bornology
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Brownian coordinate and scalar Gaussian tools (route of Lemma 3.16)

On the index-two local stable law `Q = stableLocalLaw 2` on `DLoc`, we define the Brownian
coordinate `B t = w(t) / √2`, the running-minimum coordinate `M t = L_t / √2` (with
`L_t = -inf_{u ≤ t} w(u)` the stable local time), and the Pitman transform
`R t = B t + 2 M t`.

We prove that `B` is a standard Brownian motion under `Q` (Gaussian finite-dimensional laws,
zero mean, covariance `min s t`, continuous paths almost surely), that its increments are
independent and independent of the right-continuous `DLoc.filtration`, and we record the
scalar Gaussian and reflection identities used in the reflection argument.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees.BrownianD

namespace AdditiveCoalescentCoupling.Pitman

/-! ## The index-two law and the Brownian coordinates -/

/-- The index-two local stable law `Q = stableLocalLaw 2` on local càdlàg paths. -/
noncomputable def Q : Measure DLoc := (stableLocalLaw 2 : Measure DLoc)

/-- The Brownian coordinate `B_t = w(t) / √2` of the local index-two stable path. -/
noncomputable def B (t : ℝ≥0) (f : DLoc) : ℝ := f.1 t / Real.sqrt 2

/-- The running-minimum coordinate `M_t = L_t / √2 = -inf_{u ≤ t} B_u`, where
`L_t = -inf_{u ≤ t} w(u)` is the stable local time at the infimum. -/
noncomputable def M (t : ℝ≥0) (f : DLoc) : ℝ := localTime f t / Real.sqrt 2

/-- The Pitman transform `R_t = B_t + 2 M_t`. -/
noncomputable def R (t : ℝ≥0) (f : DLoc) : ℝ := B t f + 2 * M t f

@[simp] theorem Q_def : Q = (stableLocalLaw 2 : Measure DLoc) := rfl

@[simp] theorem B_apply (t : ℝ≥0) (f : DLoc) : B t f = f.1 t / Real.sqrt 2 := rfl

@[simp] theorem M_apply (t : ℝ≥0) (f : DLoc) : M t f = localTime f t / Real.sqrt 2 := rfl

@[simp] theorem R_apply (t : ℝ≥0) (f : DLoc) : R t f = B t f + 2 * M t f := rfl

theorem R_eq_add_localTime (t : ℝ≥0) (f : DLoc) :
    R t f = (f.1 t + 2 * localTime f t) / Real.sqrt 2 := by
  calc
    R t f = f.1 t / Real.sqrt 2 + 2 * (localTime f t / Real.sqrt 2) := rfl
    _ = f.1 t / Real.sqrt 2 + (2 * localTime f t) / Real.sqrt 2 := by
      rw [mul_div_assoc]
    _ = (f.1 t + 2 * localTime f t) / Real.sqrt 2 := by
      rw [add_div]

/-- The Brownian running minimum is the negative running infimum of `B`. -/
theorem M_eq_neg_iInf (t : ℝ≥0) (f : DLoc) :
    M t f = -⨅ u : Set.Iic t, B u f := by
  have : Nonempty (Set.Iic t) := ⟨⟨0, by simp⟩⟩
  have hcompact : IsCompact (Set.Iic t) := by
    rw [show Set.Iic t = Set.Icc (0 : ℝ≥0) t by ext; simp]
    exact isCompact_Icc
  have hbounded : Bornology.IsBounded (f.1 '' (Set.Iic t)) :=
    isBounded_image_of_isCadlag_of_isCompact f.2 hcompact
  have hbdd : BddBelow (Set.range (fun u : Set.Iic t => f.1 u)) := by
    have h : BddBelow (f.1 '' (Set.Iic t)) := hbounded.bddBelow
    simpa [Set.image_eq_range] using h
  have hc : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : (⨅ u : Set.Iic t, f.1 u) / Real.sqrt 2 =
      ⨅ u : Set.Iic t, B u f := by
    have h := (OrderIso.divRight₀ (Real.sqrt 2) hc).map_ciInf
      (f := fun u : Set.Iic t => f.1 u) hbdd
    simpa [B, OrderIso.divRight₀_apply] using h
  rw [M, localTime, runningInfLoc, neg_div, hdiv]

/-! ## Measurability and adaptedness -/

theorem measurable_B (t : ℝ≥0) : Measurable (B t) := by
  change Measurable (fun f : DLoc => f.1 t / Real.sqrt 2)
  simpa [DLoc.eval, div_eq_mul_inv] using (DLoc.measurable_eval t).mul_const (Real.sqrt 2)⁻¹

theorem measurable_M (t : ℝ≥0) : Measurable (M t) := by
  change Measurable (fun f : DLoc => localTime f t / Real.sqrt 2)
  have h0 : StronglyMeasurable[DLoc.filtration t] (fun f : DLoc => localTime f t) :=
    stronglyAdapted_localTime t
  have h : Measurable (fun f : DLoc => localTime f t) :=
    (h0.mono (DLoc.filtration.le t)).measurable
  exact h.div_const _

theorem measurable_R (t : ℝ≥0) : Measurable (R t) := by
  exact (measurable_B t).add ((measurable_M t).const_mul 2)

theorem measurable_B_uncurry : Measurable (fun p : ℝ≥0 × DLoc => B p.1 p.2) := by
  change Measurable (fun p : ℝ≥0 × DLoc => p.2.1 p.1 / Real.sqrt 2)
  have h : Measurable (fun p : ℝ≥0 × DLoc => p.2.1 p.1) :=
    DLoc.measurable_eval₂.comp (measurable_swap (α := ℝ≥0) (β := DLoc))
  simpa [DLoc.eval, div_eq_mul_inv] using h.mul_const (Real.sqrt 2)⁻¹

theorem measurable_M_uncurry : Measurable (fun p : ℝ≥0 × DLoc => M p.1 p.2) := by
  change Measurable (fun p : ℝ≥0 × DLoc => localTime p.2 p.1 / Real.sqrt 2)
  simpa [div_eq_mul_inv] using measurable_localTime_uncurry.mul_const (Real.sqrt 2)⁻¹

theorem adapted_B : Adapted DLoc.filtration (fun t (f : DLoc) => B t f) := by
  intro t
  change Measurable[DLoc.filtration t] (fun f : DLoc => f.1 t / Real.sqrt 2)
  simpa [DLoc.eval, div_eq_mul_inv] using (DLoc.adapted_eval t).mul_const (Real.sqrt 2)⁻¹

theorem stronglyAdapted_B : StronglyAdapted DLoc.filtration (fun t (f : DLoc) => B t f) := by
  intro t
  change StronglyMeasurable[DLoc.filtration t] (fun f : DLoc => f.1 t / Real.sqrt 2)
  have h : StronglyMeasurable[DLoc.filtration t] (fun f : DLoc => f.1 t) :=
    DLoc.adapted_eval.stronglyAdapted t
  simpa [DLoc.eval, div_eq_mul_inv] using h.mul_const (Real.sqrt 2)⁻¹

theorem stronglyAdapted_M :
    StronglyAdapted DLoc.filtration (fun t (f : DLoc) => M t f) := by
  intro t
  change StronglyMeasurable[DLoc.filtration t] (fun f : DLoc => localTime f t / Real.sqrt 2)
  have h : StronglyMeasurable[DLoc.filtration t] (fun f : DLoc => localTime f t) :=
    stronglyAdapted_localTime t
  simpa [div_eq_mul_inv] using h.mul_const (Real.sqrt 2)⁻¹

theorem stronglyAdapted_R :
    StronglyAdapted DLoc.filtration (fun t (f : DLoc) => R t f) := by
  intro t
  have h1 : StronglyMeasurable[DLoc.filtration t] (fun f : DLoc => B t f) :=
    stronglyAdapted_B t
  have h2 : StronglyMeasurable[DLoc.filtration t] (fun f : DLoc => 2 * M t f) :=
    (stronglyAdapted_M t).const_mul 2
  exact h1.add h2

/-! ## Restriction to compact horizons -/

theorem map_restrict_Q {T : ℝ≥0} (hT : 0 < T) :
    Q.map (DLoc.restrict T) =
      (wienerD (NNReal.sqrt 2) (T : ℝ) : Measure (D (T : ℝ) ℝ)) := by
  rw [Q, map_restrict_stableLocalLaw (θ := 2) (by norm_num) hT,
    coe_stableProcessLaw_two (T := (T : ℝ)) (by exact_mod_cast hT)]

@[simp] theorem Q_univ : Q Set.univ = 1 := by
  change (stableLocalLaw 2 : Measure DLoc) Set.univ = 1
  exact measure_univ

instance e31IsProbabilityMeasureQ : IsProbabilityMeasure Q :=
  ⟨Q_univ⟩

/-! ## Gaussian identification -/

/-- Two real Gaussian processes with the same one-dimensional means and the same pairwise
covariances have the same finite-dimensional laws. -/
theorem map_finset_eq_of_isGaussianProcess
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q' : Measure Ω'}
    {ι : Type*} {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q')
    (hmean : ∀ t, ∫ ω, X t ω ∂P = ∫ ω', Y t ω' ∂Q')
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q']) :
    ∀ I : Finset ι,
      P.map (fun ω => fun t : I => X t ω) =
        Q'.map (fun ω' => fun t : I => Y t ω') := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hQ : IsProbabilityMeasure Q' := hY.isProbabilityMeasure
  intro I
  let Z : Ω → I → ℝ := fun ω => I.restrict (fun t : ι => X t ω)
  let Z' : Ω' → I → ℝ := fun ω' => I.restrict (fun t : ι => Y t ω')
  let μ : Measure (I → ℝ) := P.map Z
  let ν : Measure (I → ℝ) := Q'.map Z'
  have hμ : IsGaussian μ := (hX.hasGaussianLaw I).isGaussian_map
  have hν : IsGaussian ν := (hY.hasGaussianLaw I).isGaussian_map
  have hLawX : HasLaw Z (P.map Z) P := hasLaw_map (hX.hasGaussianLaw I).aemeasurable
  have hLawY : HasLaw Z' (Q'.map Z') Q' := hasLaw_map (hY.hasGaussianLaw I).aemeasurable
  change μ = ν
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  let e : (I → ℝ) ≃L[ℝ] WithLp 2 (I → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  change (μ.map e = ν.map e)
  apply IsGaussian.ext
  · -- equality of means
    simp only [id_eq]
    have hmapint (M : Measure (I → ℝ)) :
        (∫ y : WithLp 2 (I → ℝ), y ∂(M.map e)) = e (∫ y : I → ℝ, y ∂M) := by
      change (∫ y : WithLp 2 (I → ℝ), id y ∂(M.map e)) = e (∫ y : I → ℝ, id y ∂M)
      rw [integral_map e.continuous.measurable.aemeasurable aestronglyMeasurable_id]
      exact ContinuousLinearEquiv.integral_comp_comm e id
    rw [hmapint μ, hmapint ν]
    congr 1
    ext i
    have hμcoord : (∫ y : I → ℝ, y ∂μ) i = ∫ ω, X i ω ∂P := by
      change (∫ y : I → ℝ, id y ∂(P.map Z)) i = _
      rw [eval_integral (f := id) (fun j => (hμ.hasGaussianLaw_id.eval j).integrable) i]
      simp only [id_eq]
      rw [integral_map (hX.hasGaussianLaw I).aemeasurable
        (measurable_pi_apply (X := fun _ : I => ℝ) i).aestronglyMeasurable]
      rfl
    have hνcoord : (∫ y : I → ℝ, y ∂ν) i = ∫ ω', Y i ω' ∂Q' := by
      change (∫ y : I → ℝ, id y ∂(Q'.map Z')) i = _
      rw [eval_integral (f := id) (fun j => (hν.hasGaussianLaw_id.eval j).integrable) i]
      simp only [id_eq]
      rw [integral_map (hY.hasGaussianLaw I).aemeasurable
        (measurable_pi_apply (X := fun _ : I => ℝ) i).aestronglyMeasurable]
      rfl
    rw [hμcoord, hνcoord, hmean i]
  · -- equality of covariance bilinear forms
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    have hcovμ (i j : I) :
        cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; μ] = cov[X i.1, X j.1; P] := by
      change cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; P.map Z] = _
      rw [← hLawX.covariance_fun_comp
        (f := fun x : I → ℝ => x i) (g := fun x : I → ℝ => x j)
        (measurable_pi_apply (X := fun _ : I => ℝ) i).aemeasurable
        (measurable_pi_apply (X := fun _ : I => ℝ) j).aemeasurable]
      rfl
    have hcovν (i j : I) :
        cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; ν] = cov[Y i.1, Y j.1; Q'] := by
      change cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; Q'.map Z'] = _
      rw [← hLawY.covariance_fun_comp
        (f := fun x : I → ℝ => x i) (g := fun x : I → ℝ => x j)
        (measurable_pi_apply (X := fun _ : I => ℝ) i).aemeasurable
        (measurable_pi_apply (X := fun _ : I => ℝ) j).aemeasurable]
      rfl
    have hcovμ_apply (x y : EuclideanSpace ℝ I) :
        covarianceBilin (μ.map (WithLp.toLp 2)) x y =
          ∑ i, ∑ j, x i * y j * cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; μ] :=
      covarianceBilin_apply_pi (X := fun (i : I) (f : I → ℝ) => f i)
        (fun i => (hμ.hasGaussianLaw_id.eval i).memLp_two) x y
    have hcovν_apply (x y : EuclideanSpace ℝ I) :
        covarianceBilin (ν.map (WithLp.toLp 2)) x y =
          ∑ i, ∑ j, x i * y j * cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; ν] :=
      covarianceBilin_apply_pi (X := fun (i : I) (f : I → ℝ) => f i)
        (fun i => (hν.hasGaussianLaw_id.eval i).memLp_two) x y
    calc
      covarianceBilin (μ.map (WithLp.toLp 2)) x x
          = ∑ i, ∑ j, x i * x j * cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; μ] :=
            hcovμ_apply x x
      _ = ∑ i, ∑ j, x i * x j * cov[fun f : I → ℝ => f i, fun f : I → ℝ => f j; ν] := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hcovμ i j, hcovν i j, hcov i.1 j.1]
      _ = covarianceBilin (ν.map (WithLp.toLp 2)) x x := (hcovν_apply x x).symm

/-! ## Continuity of the Brownian coordinate -/

/-- Continuity at a deterministic time from continuity of a compact restriction. -/
theorem continuousAt_of_restrict {f : DLoc} {t T : ℝ≥0} (htT : t < T)
    (h : ContinuousAt (DLoc.restrict T f) ⟨t, t.2, htT.le⟩) :
    ContinuousAt (fun s : ℝ≥0 => f.1 s) t := by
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

/-- Continuity on `ℝ≥0` from continuity of all integer-horizon restrictions. -/
theorem continuous_of_forall_restrict_succ {f : DLoc}
    (h : ∀ n : ℕ, Continuous (DLoc.restrict ((n : ℝ≥0) + 1) f)) :
    Continuous (fun t : ℝ≥0 => f.1 t) := by
  rw [continuous_iff_continuousAt]
  intro t
  let n : ℕ := ⌈(t : ℝ)⌉₊
  have hle : (t : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
  have hlt : (t : ℝ) < (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) := by
    push_cast
    linarith
  have htT : t < ((n : ℝ≥0) + 1) := by exact_mod_cast hlt
  exact continuousAt_of_restrict htT ((h n).continuousAt)

/-- Under `Q`, the local coordinate path is continuous almost surely. -/
theorem ae_continuous_eval_Q : ∀ᵐ f ∂Q, Continuous (fun t : ℝ≥0 => f.1 t) := by
  have hcont (n : ℕ) : ∀ᵐ f ∂Q,
      Continuous (DLoc.restrict ((n : ℝ≥0) + 1) f) := by
    let T : ℝ≥0 := (n : ℝ≥0) + 1
    have hT : 0 < T := by positivity
    have hmem := ae_mem_range_ofContinuous_stableProcessLaw_two
      (T := (T : ℝ)) (by exact_mod_cast hT)
    have hmap : Q.map (DLoc.restrict T) =
        (stableProcessLaw 2 (T : ℝ) : Measure (D (T : ℝ) ℝ)) := by
      rw [Q, map_restrict_stableLocalLaw (θ := 2) (by norm_num) hT]
    rw [← hmap] at hmem
    have hmem' := ae_of_ae_map (DLoc.measurable_restrict T).aemeasurable hmem
    filter_upwards [hmem'] with f hf
    obtain ⟨g, hg⟩ := hf
    rw [← hg]
    exact g.continuous
  have hall : ∀ᵐ f ∂Q, ∀ n : ℕ, Continuous (DLoc.restrict ((n : ℝ≥0) + 1) f) :=
    ae_all_iff.mpr hcont
  filter_upwards [hall] with f hf
  exact continuous_of_forall_restrict_succ hf

/-- Under `Q`, the Brownian coordinate `B` has continuous paths almost surely. -/
theorem ae_continuous_B : ∀ᵐ f ∂Q, Continuous (fun t : ℝ≥0 => B t f) := by
  filter_upwards [ae_continuous_eval_Q] with f hf
  exact hf.div_const _

/-! ## Brownian finite-dimensional laws -/

/-- The one-dimensional marginal of `wienerD (√2) T` is `N(0, 2t)`. -/
theorem map_eval_wienerD_sqrt_two {T : ℝ} (t : Set.Icc (0 : ℝ) T) :
    (wienerD (NNReal.sqrt 2) T : Measure (D T ℝ)).map (fun g => g t) =
      gaussianReal 0 (NNReal.mk (2 * (t : ℝ)) (by have h := t.2.1; positivity)) := by
  have hG := isGaussianProcess_eval_wienerD (NNReal.sqrt 2) T
  have hmap := (hG.hasGaussianLaw_eval t).map_eq_gaussianReal
  rw [integral_eval_wienerD] at hmap
  have hvar : Var[fun g : D T ℝ => g t; (wienerD (NNReal.sqrt 2) T : Measure (D T ℝ))] =
      (NNReal.sqrt 2 : ℝ) ^ 2 * (t : ℝ) := by
    rw [← covariance_self (measurable_eval t).aemeasurable, covariance_eval_wienerD, min_self]
  rw [hvar] at hmap
  have hsqrt2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by
    simp [Real.coe_sqrt]
  rw [hsqrt2] at hmap
  have htoNN : (2 * (t : ℝ)).toNNReal =
      NNReal.mk (2 * (t : ℝ)) (by have h := t.2.1; positivity) :=
    Real.toNNReal_of_nonneg (by have h := t.2.1; positivity)
  rw [htoNN] at hmap
  simpa using hmap

/-- The increment `g t - g s` of `wienerD (√2) T` has law `N(0, 2(t-s))`. -/
theorem map_increment_wienerD_sqrt_two {T : ℝ} {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) :
    (wienerD (NNReal.sqrt 2) T : Measure (D T ℝ)).map (fun g => g t - g s) =
      gaussianReal 0 (NNReal.mk (2 * ((t : ℝ) - (s : ℝ))) (by
        have h' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
        linarith)) := by
  let P : Measure (D T ℝ) := (wienerD (NNReal.sqrt 2) T : Measure (D T ℝ))
  have hG : IsGaussianProcess (fun (u : Set.Icc (0 : ℝ) T) (f : D T ℝ) => f u) P :=
    isGaussianProcess_eval_wienerD (NNReal.sqrt 2) T
  have hmem (u : Set.Icc (0 : ℝ) T) := (hG.hasGaussianLaw_eval u).memLp_two
  have hlaw := hG.hasGaussianLaw_fun_sub (s := t) (t := s)
  have hmap := hlaw.map_eq_gaussianReal
  have hint : ∫ f : D T ℝ, f t - f s ∂P = 0 := by
    rw [integral_sub (hG.hasGaussianLaw_eval _).integrable (hG.hasGaussianLaw_eval _).integrable,
      integral_eval_wienerD, integral_eval_wienerD, sub_self]
  have hvar : Var[fun f : D T ℝ => f t - f s; P] = 2 * ((t : ℝ) - (s : ℝ)) := by
    rw [variance_fun_sub (hmem _) (hmem _), ← covariance_self (measurable_eval _).aemeasurable,
      ← covariance_self (measurable_eval _).aemeasurable, covariance_eval_wienerD,
      covariance_eval_wienerD, covariance_eval_wienerD, min_self]
    have hle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    rw [min_eq_right hle]
    have hsqrt2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by simp [Real.coe_sqrt]
    rw [hsqrt2, min_self]
    ring
  rw [hint, hvar] at hmap
  have htoNN : (2 * ((t : ℝ) - (s : ℝ))).toNNReal =
      NNReal.mk (2 * ((t : ℝ) - (s : ℝ))) (by
        have h' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
        linarith) :=
    Real.toNNReal_of_nonneg (by
      have h' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
      linarith)
  rw [htoNN] at hmap
  simpa using hmap

/-- The joint law of the increments of `wienerD (√2) T` along a monotone grid. -/
theorem map_increments_wienerD_sqrt_two {T : ℝ} {n : ℕ}
    (t : Fin (n + 1) → Set.Icc (0 : ℝ) T) (ht : Monotone t) :
    (wienerD (NNReal.sqrt 2) T : Measure (D T ℝ)).map
        (fun g (i : Fin n) => g (t i.succ) - g (t i.castSucc)) =
      Measure.pi (fun i : Fin n =>
        gaussianReal 0 (NNReal.mk (2 * ((t i.succ : ℝ) - (t i.castSucc : ℝ))) (by
          have h' : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) := by
            exact_mod_cast ht (Fin.castSucc_le_succ i)
          linarith))) := by
  let P : Measure (D T ℝ) := (wienerD (NNReal.sqrt 2) T : Measure (D T ℝ))
  let X : Fin n → Unit → D T ℝ → ℝ := fun i _ f => f (t i.succ) - f (t i.castSucc)
  have hG : IsGaussianProcess (fun (s : Set.Icc (0 : ℝ) T) (f : D T ℝ) => f s) P :=
    isGaussianProcess_eval_wienerD (NNReal.sqrt 2) T
  have hmeas (i : Fin n) : AEMeasurable (X i ()) P :=
    ((measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))).aemeasurable
  have hX : IsGaussianProcess (fun (p : (i : Fin n) × Unit) => X p.1 p.2) P := by
    apply hG.of_isGaussianProcess
    rintro ⟨i, ⟨⟩⟩
    refine ⟨{t i.succ, t i.castSucc},
      { toFun := fun x => x ⟨t i.succ, by simp⟩ - x ⟨t i.castSucc, by simp⟩
        map_add' := ?_
        map_smul' := ?_ }, ?_⟩
    · intro x y
      simp only [Pi.add_apply]
      ring
    · intro c x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · intro f
      rfl
  have hmem (s : Set.Icc (0 : ℝ) T) := (hG.hasGaussianLaw_eval s).memLp_two
  have hcov (i j : Fin n) (hij : i < j) :
      cov[X i (), X j (); P] = 0 := by
    have hcs : i.castSucc ≤ j.castSucc := hij.le
    have hss : i.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hij.le
    have hsc : i.succ ≤ j.castSucc := by
      apply Fin.le_def.mpr
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [covariance_fun_sub_fun_sub (hmem _) (hmem _) (hmem _) (hmem _),
      covariance_eval_wienerD, covariance_eval_wienerD, covariance_eval_wienerD,
      covariance_eval_wienerD]
    have hss' : (t i.succ : ℝ) ≤ t j.succ := by exact_mod_cast ht hss
    have hsc' : (t i.succ : ℝ) ≤ t j.castSucc := by exact_mod_cast ht hsc
    have hcsj : (t i.castSucc : ℝ) ≤ t j.succ := by
      have h1 : (t i.castSucc : ℝ) ≤ (t j.castSucc : ℝ) := by exact_mod_cast ht hcs
      have h2 : (t j.castSucc : ℝ) ≤ (t j.succ : ℝ) := by
        exact_mod_cast ht (Fin.castSucc_le_succ j)
      exact h1.trans h2
    have hcs' : (t i.castSucc : ℝ) ≤ t j.castSucc := by exact_mod_cast ht hcs
    rw [min_eq_left hss', min_eq_left hsc', min_eq_left hcsj, min_eq_left hcs']
    have hsqrt2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by simp [Real.coe_sqrt]
    rw [hsqrt2]
    ring
  have hindP : iIndepFun (fun i f (_ : Unit) => X i () f) P := by
    apply hX.iIndepFun_of_covariance_eq_zero (fun i _ => hmeas i)
    intro i j hij _ _
    rcases lt_or_gt_of_ne hij with h | h
    · exact hcov i j h
    · rw [covariance_comm]
      exact hcov j i h
  have hind : iIndepFun (fun i f => X i () f) P := by
    have hcomp := hindP.comp (fun _ (g : Unit → ℝ) => g ()) (fun _ => measurable_pi_apply ())
    simpa only [Function.comp_def] using hcomp
  change Measure.map (fun f : D T ℝ => fun i : Fin n => X i () f) P = _
  rw [hind.map_fun_eq_pi_map (fun i => hmeas i)]
  congr 1
  funext i
  have hlaw := hG.hasGaussianLaw_fun_sub (s := t i.succ) (t := t i.castSucc)
  have hmap := hlaw.map_eq_gaussianReal
  have hint : ∫ f : D T ℝ, f (t i.succ) - f (t i.castSucc) ∂P = 0 := by
    rw [integral_sub (hG.hasGaussianLaw_eval _).integrable (hG.hasGaussianLaw_eval _).integrable,
      integral_eval_wienerD, integral_eval_wienerD, sub_self]
  have hvar : Var[fun f : D T ℝ => f (t i.succ) - f (t i.castSucc); P] =
      2 * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) := by
    rw [variance_fun_sub (hmem _) (hmem _), ← covariance_self (measurable_eval _).aemeasurable,
      ← covariance_self (measurable_eval _).aemeasurable, covariance_eval_wienerD,
      covariance_eval_wienerD, covariance_eval_wienerD, min_self]
    have hle : (t i.castSucc : ℝ) ≤ t i.succ := by
      have h := ht (Fin.castSucc_le_succ i)
      exact_mod_cast h
    rw [min_eq_right hle]
    have hsqrt2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by
      simp [Real.coe_sqrt]
    rw [hsqrt2, min_self]
    ring
  rw [hint, hvar] at hmap
  have hΔ : 0 ≤ 2 * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) := by
    have h' : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) := by
      exact_mod_cast ht (Fin.castSucc_le_succ i)
    linarith
  have htoNN : (2 * ((t i.succ : ℝ) - (t i.castSucc : ℝ))).toNNReal =
      NNReal.mk (2 * ((t i.succ : ℝ) - (t i.castSucc : ℝ))) hΔ :=
    Real.toNNReal_of_nonneg hΔ
  rw [htoNN] at hmap
  simpa using hmap

/-- The one-dimensional marginal of `B` at time `s` is `N(0, s)`. -/
theorem hasLaw_eval_B (s : ℝ≥0) :
    HasLaw (fun f : DLoc => B s f) (gaussianReal 0 s) Q := by
  let T : ℝ≥0 := s + 1
  have hT : 0 < T := by positivity
  let s' : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨(s : ℝ), s.2, by exact_mod_cast (show s ≤ T from le_add_right le_rfl)⟩
  have hLaw : HasLaw (DLoc.restrict T)
      (wienerD (NNReal.sqrt 2) (T : ℝ) : Measure (D (T : ℝ) ℝ)) Q :=
    ⟨(DLoc.measurable_restrict T).aemeasurable, map_restrict_Q hT⟩
  have hscale : Measurable (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) :=
    measurable_const.mul measurable_id
  have heval : Measurable (fun g : D (T : ℝ) ℝ => g s') :=
    BGW.Skorokhod.measurable_eval s'
  have hmap : Q.map (fun f : DLoc => B s f) =
      ((wienerD (NNReal.sqrt 2) (T : ℝ) : Measure (D (T : ℝ) ℝ)).map (fun g => g s')).map
        (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) := by
    have hcomp : (fun f : DLoc => B s f) =
        (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) ∘ (fun g : D (T : ℝ) ℝ => g s') ∘
          DLoc.restrict T := by
      funext f
      simp only [Function.comp_apply, B]
      have hres : (DLoc.restrict T f) s' = f.1 s := rfl
      rw [hres, div_eq_inv_mul]
    rw [hcomp]
    change Q.map (((fun x : ℝ => (Real.sqrt 2)⁻¹ * x) ∘ (fun g : D (T : ℝ) ℝ => g s')) ∘
      DLoc.restrict T) = _
    rw [← Measure.map_map
      (g := (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) ∘ (fun g : D (T : ℝ) ℝ => g s'))
      (f := DLoc.restrict T) (hscale.comp heval) (DLoc.measurable_restrict T), hLaw.map_eq]
    rw [← Measure.map_map (g := fun x : ℝ => (Real.sqrt 2)⁻¹ * x)
      (f := fun g : D (T : ℝ) ℝ => g s') hscale heval]
  refine ⟨(measurable_B s).aemeasurable, ?_⟩
  rw [hmap, map_eval_wienerD_sqrt_two, gaussianReal_map_const_mul, mul_zero]
  have hvar : NNReal.mk (((Real.sqrt 2)⁻¹) ^ 2) (by positivity) *
      NNReal.mk (2 * (s : ℝ)) (by have h := s.2; positivity) = s := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    ring
  rw [hvar]

/-- The increment `B (s + u) - B s` is centered Gaussian with variance `u`. -/
theorem hasLaw_increment_B (s u : ℝ≥0) :
    HasLaw (fun f : DLoc => B (s + u) f - B s f) (gaussianReal 0 u) Q := by
  let T : ℝ≥0 := s + u + 1
  have hT : 0 < T := by positivity
  have hTval : (T : ℝ) = (s : ℝ) + (u : ℝ) + 1 := by
    simp [T]
  have hu : (0 : ℝ) ≤ (u : ℝ) := u.2
  let s' : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨(s : ℝ), s.2, by rw [hTval]; linarith⟩
  let t' : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨((s + u : ℝ≥0) : ℝ), (s + u).2, by
      rw [hTval]
      push_cast
      linarith⟩
  have hst : s' ≤ t' := by
    change (s : ℝ) ≤ ((s + u : ℝ≥0) : ℝ)
    exact_mod_cast (show s ≤ s + u from le_add_right le_rfl)
  have hLaw : HasLaw (DLoc.restrict T)
      (wienerD (NNReal.sqrt 2) (T : ℝ) : Measure (D (T : ℝ) ℝ)) Q :=
    ⟨(DLoc.measurable_restrict T).aemeasurable, map_restrict_Q hT⟩
  have hscale : Measurable (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) :=
    measurable_const.mul measurable_id
  have heval : Measurable (fun g : D (T : ℝ) ℝ => g t' - g s') :=
    (BGW.Skorokhod.measurable_eval t').sub (BGW.Skorokhod.measurable_eval s')
  have hmap : Q.map (fun f : DLoc => B (s + u) f - B s f) =
      ((wienerD (NNReal.sqrt 2) (T : ℝ) : Measure (D (T : ℝ) ℝ)).map
        (fun g => g t' - g s')).map (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) := by
    have hcomp : (fun f : DLoc => B (s + u) f - B s f) =
        (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) ∘ (fun g : D (T : ℝ) ℝ => g t' - g s') ∘
          DLoc.restrict T := by
      funext f
      simp only [Function.comp_apply, B]
      have h1 : (DLoc.restrict T f) t' = f.1 (s + u) := rfl
      have h2 : (DLoc.restrict T f) s' = f.1 s := rfl
      rw [h1, h2, ← sub_div, div_eq_inv_mul]
    rw [hcomp]
    change Q.map (((fun x : ℝ => (Real.sqrt 2)⁻¹ * x) ∘ (fun g : D (T : ℝ) ℝ => g t' - g s')) ∘
      DLoc.restrict T) = _
    rw [← Measure.map_map
      (g := (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) ∘ (fun g : D (T : ℝ) ℝ => g t' - g s'))
      (f := DLoc.restrict T) (hscale.comp heval) (DLoc.measurable_restrict T), hLaw.map_eq]
    rw [← Measure.map_map (g := fun x : ℝ => (Real.sqrt 2)⁻¹ * x)
      (f := fun g : D (T : ℝ) ℝ => g t' - g s') hscale heval]
  refine ⟨((measurable_B (s + u)).sub (measurable_B s)).aemeasurable, ?_⟩
  rw [hmap, map_increment_wienerD_sqrt_two hst, gaussianReal_map_const_mul, mul_zero]
  have hvar : NNReal.mk (((Real.sqrt 2)⁻¹) ^ 2) (by positivity) *
      NNReal.mk (2 * ((t' : ℝ) - (s' : ℝ))) (by
        have h' : (s' : ℝ) ≤ (t' : ℝ) := by exact_mod_cast hst
        linarith) = u := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    simp only [s', t']
    push_cast
    ring
  rw [hvar]

/-- The joint law of the increments of `B` along any monotone grid. -/
theorem map_increments_B {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    Q.map (fun f (i : Fin n) => B (t i.succ) f - B (t i.castSucc) f) =
      Measure.pi (fun i : Fin n => gaussianReal 0 (t i.succ - t i.castSucc)) := by
  let T : ℝ≥0 := (Finset.univ : Finset (Fin (n + 1))).sup t + 1
  have hT : 0 < T := by positivity
  have hle : ∀ i, t i ≤ T := by
    intro i
    have h := Finset.le_sup (f := t) (Finset.mem_univ i)
    exact h.trans (le_add_right le_rfl)
  let t' : Fin (n + 1) → Set.Icc (0 : ℝ) (T : ℝ) := fun i =>
    ⟨(t i : ℝ), (t i).2, by exact_mod_cast hle i⟩
  have ht' : Monotone t' := fun i j hij => by
    exact_mod_cast ht hij
  have hLaw : HasLaw (DLoc.restrict T)
      (wienerD (NNReal.sqrt 2) (T : ℝ) : Measure (D (T : ℝ) ℝ)) Q :=
    ⟨(DLoc.measurable_restrict T).aemeasurable, map_restrict_Q hT⟩
  let incW : D (T : ℝ) ℝ → (Fin n → ℝ) := fun g i => g (t' i.succ) - g (t' i.castSucc)
  let L : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => (Real.sqrt 2)⁻¹ * x i
  have hincW : Measurable incW := by
    rw [measurable_pi_iff]
    intro i
    exact (BGW.Skorokhod.measurable_eval (t' i.succ)).sub
      (BGW.Skorokhod.measurable_eval (t' i.castSucc))
  have hLmeas : Measurable L := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_const.mul (measurable_pi_apply i)
  have hfun : (fun f : DLoc => fun i : Fin n => B (t i.succ) f - B (t i.castSucc) f) =
      L ∘ incW ∘ DLoc.restrict T := by
    funext f i
    simp only [Function.comp_apply, L, incW, B, t']
    have h1 : (DLoc.restrict T f)
        ⟨((t i.succ : ℝ≥0) : ℝ), (t i.succ).2, by exact_mod_cast hle i.succ⟩ = f.1 (t i.succ) := rfl
    have h2 : (DLoc.restrict T f)
        ⟨((t i.castSucc : ℝ≥0) : ℝ), (t i.castSucc).2, by exact_mod_cast hle i.castSucc⟩ =
          f.1 (t i.castSucc) := rfl
    rw [h1, h2, ← sub_div, div_eq_mul_inv, mul_comm]
  rw [hfun]
  change Q.map ((L ∘ incW) ∘ DLoc.restrict T) = _
  rw [← Measure.map_map (g := L ∘ incW) (f := DLoc.restrict T) (hLmeas.comp hincW)
    (DLoc.measurable_restrict T), hLaw.map_eq]
  rw [← Measure.map_map (g := L) (f := incW) hLmeas hincW,
    map_increments_wienerD_sqrt_two t' ht']
  have hL : L = fun x i => (fun _ (y : ℝ) => (Real.sqrt 2)⁻¹ * y) i (x i) := rfl
  rw [hL, Measure.pi_map_pi (f := fun _ (y : ℝ) => (Real.sqrt 2)⁻¹ * y)
    (hμ := by
      intro i
      let v : ℝ≥0 := NNReal.mk (2 * ((t' i.succ : ℝ) - (t' i.castSucc : ℝ))) (by
        have h' : (t' i.castSucc : ℝ) ≤ (t' i.succ : ℝ) := by
          exact_mod_cast ht' (Fin.castSucc_le_succ i)
        linarith)
      change SigmaFinite (Measure.map (fun y : ℝ => (Real.sqrt 2)⁻¹ * y) (gaussianReal 0 v))
      infer_instance)
    (by intro i; exact (measurable_const_mul _).aemeasurable)]
  congr 1
  funext i
  let v : ℝ≥0 := NNReal.mk (2 * ((t' i.succ : ℝ) - (t' i.castSucc : ℝ))) (by
    have h' : (t' i.castSucc : ℝ) ≤ (t' i.succ : ℝ) := by
      exact_mod_cast ht' (Fin.castSucc_le_succ i)
    linarith)
  change Measure.map (fun y : ℝ => (Real.sqrt 2)⁻¹ * y) (gaussianReal 0 v) =
    gaussianReal 0 (t i.succ - t i.castSucc)
  have hle : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hvar : NNReal.mk (((Real.sqrt 2)⁻¹) ^ 2) (by positivity) * v =
      t i.succ - t i.castSucc := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq, NNReal.coe_sub hle]
    simp only [v, t']
    push_cast
    ring
  rw [gaussianReal_map_const_mul, mul_zero, hvar]

/-- The Brownian coordinate has independent increments. -/
theorem hasIndepIncrements_B : HasIndepIncrements B Q := by
  intro n t ht
  have hmeas (i : Fin n) :
      AEMeasurable (fun f : DLoc => B (t i.succ) f - B (t i.castSucc) f) Q :=
    ((measurable_B (t i.succ)).sub (measurable_B (t i.castSucc))).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas, map_increments_B t ht]
  congr 1
  funext i
  have hle : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hadd : t i.castSucc + (t i.succ - t i.castSucc) = t i.succ := add_tsub_cancel_of_le hle
  simpa [hadd] using (hasLaw_increment_B (t i.castSucc) (t i.succ - t i.castSucc)).map_eq.symm

/-- `B` is a standard pre-Brownian motion under `Q`. -/
theorem isPreBrownianReal_B : IsPreBrownianReal B Q :=
  HasIndepIncrements.isPreBrownianReal_of_hasLaw hasLaw_eval_B hasIndepIncrements_B

/-- `B` is a standard Brownian motion under `Q`. -/
theorem isBrownianReal_B : IsBrownianReal B Q :=
  { toIsPreBrownianReal := isPreBrownianReal_B
    cont := ae_continuous_B }

/-- The Brownian coordinate is a Gaussian process under `Q`. -/
theorem isGaussianProcess_B : IsGaussianProcess B Q :=
  isPreBrownianReal_B.isGaussianProcess

/-- Each evaluation of `B` has mean zero. -/
theorem integral_eval_B (s : ℝ≥0) : ∫ f, B s f ∂Q = 0 :=
  isPreBrownianReal_B.integral_eval s

/-- Pairwise covariances of the Brownian coordinate: `cov(B_s, B_t) = min s t`. -/
theorem covariance_eval_B (s t : ℝ≥0) :
    cov[B s, B t; Q] = min (s : ℝ) (t : ℝ) :=
  isPreBrownianReal_B.covariance_eval s t

/-- Time zero of the Brownian coordinate is zero almost surely. -/
theorem ae_eval_zero_B : ∀ᵐ f ∂Q, B 0 f = 0 :=
  isPreBrownianReal_B.eval_zero_ae_eq_zero

/-- The finite-dimensional laws of `B` are the standard Brownian projective family. -/
theorem hasLaw_finset_B (I : Finset ℝ≥0) :
    HasLaw (fun f : DLoc => I.restrict (fun t => B t f))
      (BrownianReal.projectiveFamily I) Q :=
  isPreBrownianReal_B.hasLaw I

/-- Brownian scaling: `t ↦ (√c)⁻¹ B_{ct}` is again a standard Brownian motion under `Q`. -/
theorem isBrownianReal_B_scaled {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianReal (fun t (f : DLoc) => (Real.sqrt c)⁻¹ * B (c * t) f) Q := by
  have h := isBrownianReal_B.smul hc
  simpa [Real.coe_sqrt] using h

/-- The shifted Brownian increment process has the same law as `B` itself. -/
theorem map_shift_B (s : ℝ≥0) :
    Q.map (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) =
      Q.map (fun (f : DLoc) (u : ℝ≥0) => B u f) := by
  have h : Q.map (DLoc.shift s) = Q :=
    map_shift_stableLocalLaw (θ := 2) (by norm_num) s
  have hmeasB : Measurable (fun (f : DLoc) (u : ℝ≥0) => B u f) := by
    rw [measurable_pi_iff]
    intro u
    exact measurable_B u
  have hfun : (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) =
      (fun (f : DLoc) (u : ℝ≥0) => B u f) ∘ DLoc.shift s := by
    funext f u
    simp only [Function.comp_apply, B, DLoc.shift]
    rw [← sub_div]
  rw [hfun, ← Measure.map_map hmeasB (DLoc.measurable_shift_fixed s), h]

/-- Independence of the future Brownian increment process from the BGW filtration. -/
theorem indep_filtration_B_shift (s : ℝ≥0) :
    Indep (DLoc.filtration s)
      (MeasurableSpace.comap (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f)
        (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) Q := by
  have h := indep_filtration_shift_stableLocalLaw (θ := 2) (by norm_num) s
  refine indep_of_indep_of_le h le_rfl ?_
  have hG : Measurable (fun g : DLoc => fun u : ℝ≥0 => DLoc.eval u g / Real.sqrt 2) := by
    rw [measurable_pi_iff]
    intro u
    exact (DLoc.measurable_eval u).div_const _
  have hfun : (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) =
      (fun g : DLoc => fun u : ℝ≥0 => DLoc.eval u g / Real.sqrt 2) ∘ DLoc.shift s := by
    funext f u
    simp only [Function.comp_apply, B, DLoc.eval, DLoc.shift]
    rw [← sub_div]
  rw [hfun, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hG.comap_le

/-- A single future Brownian increment is independent of the BGW filtration. -/
theorem indep_filtration_B_increment (s u : ℝ≥0) :
    Indep (DLoc.filtration s)
      (MeasurableSpace.comap (fun f : DLoc => B (s + u) f - B s f) inferInstance) Q := by
  have h := indep_filtration_B_shift s
  refine indep_of_indep_of_le h le_rfl ?_
  have hev : Measurable (fun g : ℝ≥0 → ℝ => g u) :=
    measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) u
  have hfun : (fun f : DLoc => B (s + u) f - B s f) =
      (fun g : ℝ≥0 → ℝ => g u) ∘ (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) := rfl
  rw [hfun, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hev.comap_le

/-- The weak Markov property in `IndepFun` form. -/
theorem indepFun_shift_B (s : ℝ≥0) :
    IndepFun (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f)
      (fun f : DLoc => fun t : Set.Iic s => B t f) Q :=
  isPreBrownianReal_B.indepFun_shift s

/-- The weak Markov property with respect to the BGW right-continuous filtration. -/
theorem indepFun_filtration_B_shift (s : ℝ≥0) :
    IndepFun (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f)
      (fun f : DLoc => fun t : Set.Iic s => B t f) Q := by
  have hX := indep_filtration_B_shift s
  have hY : MeasurableSpace.comap (fun f : DLoc => fun t : Set.Iic s => B t f)
      (inferInstance : MeasurableSpace (Set.Iic s → ℝ)) ≤ DLoc.filtration s := by
    rw [MeasurableSpace.comap_process_pi]
    exact iSup_le fun t =>
      ((stronglyAdapted_B t.1).mono (DLoc.filtration.mono t.2)).measurable.comap_le
  exact indep_of_indep_of_le hX.symm le_rfl hY

/-! ## The running minimum `M` and the Pitman transform `R` -/

/-- Almost sure properties of the running-minimum coordinate `M`. -/
theorem ae_M_spec :
    ∀ᵐ f ∂Q, M 0 f = 0 ∧ Monotone (fun t : ℝ≥0 => M t f) ∧
      Continuous (fun t : ℝ≥0 => M t f) ∧
      Tendsto (fun t : ℝ≥0 => M t f) atTop atTop := by
  have h := ae_localTime_spec (θ := 2) (by norm_num)
  filter_upwards [h] with f hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [M, hf.1]
  · intro s t hst
    exact div_le_div_of_nonneg_right (hf.2.1 hst) (Real.sqrt_nonneg 2)
  · exact hf.2.2.1.div_const _
  · have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    simpa [div_eq_mul_inv] using Tendsto.atTop_mul_const hpos hf.2.2.2

theorem ae_M_zero : ∀ᵐ f ∂Q, M 0 f = 0 :=
  ae_M_spec.mono fun _ hf => hf.1

theorem ae_continuous_M : ∀ᵐ f ∂Q, Continuous (fun t : ℝ≥0 => M t f) :=
  ae_M_spec.mono fun _ hf => hf.2.2.1

theorem ae_continuous_R : ∀ᵐ f ∂Q, Continuous (fun t : ℝ≥0 => R t f) := by
  filter_upwards [ae_continuous_B, ae_continuous_M] with f hB hM
  exact hB.add (hM.const_mul 2)

/-! ## Scalar Gaussian tools for the reflection argument -/

theorem gaussianReal_map_neg_zero (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
  simpa using gaussianReal_map_neg (μ := 0) (v := v)

theorem gaussianReal_map_add_const_zero (y : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 v).map (· + y) = gaussianReal y v := by
  simpa using gaussianReal_map_add_const (μ := 0) (v := v) y

theorem gaussianReal_map_const_sub_zero (y : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 v).map (y - ·) = gaussianReal y v := by
  simpa using gaussianReal_map_const_sub (μ := 0) (v := v) y

/-- Reflection of a centered Gaussian law about `-a`: `v ↦ -2a - v`. -/
theorem gaussianReal_map_reflect (a : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x : ℝ => -2 * a - x) = gaussianReal (-2 * a) v :=
  gaussianReal_map_const_sub_zero (-2 * a) v

theorem gaussianReal_map_const_mul_zero (c : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x : ℝ => c * x) =
      gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
  simpa using gaussianReal_map_const_mul (μ := 0) (v := v) c

/-- Nondegenerate real Gaussian laws have no atoms. -/
theorem gaussianReal_singleton_eq_zero {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal m v {x} = 0 :=
  @measure_singleton ℝ _ (gaussianReal m v) (nullSingletonClass_gaussianReal hv) x

/-- A centered Gaussian law is symmetric under negation. -/
theorem hasLaw_neg_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    HasLaw (fun ω => -X ω) (gaussianReal 0 v) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_neg_zero v⟩ hX

/-- Reflection of a centered Gaussian random variable about `-a`. -/
theorem hasLaw_reflect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    HasLaw (fun ω => -2 * a - X ω) (gaussianReal (-2 * a) v) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_reflect a v⟩ hX

/-- Sum of independent Gaussian random variables. -/
theorem hasLaw_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    HasLaw (X + Y) (gaussianReal (m₁ + m₂) (v₁ + v₂)) P :=
  ⟨hX.aemeasurable.add hY.aemeasurable,
    gaussianReal_add_gaussianReal_of_indepFun hXY hX hY⟩


end AdditiveCoalescentCoupling.Pitman
