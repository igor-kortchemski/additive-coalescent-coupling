module

public import AdditiveCoalescentCoupling.Nodes.BrownianTools
public import AdditiveCoalescentCoupling.Nodes.PitmanOneStep
public import BGW.StableTrees.StableStrongMarkov

/-!
# Reflection principle and the joint density of the minimum and terminal drawup (Lemma 3.16)

On the index-two local stable law `Q = stableLocalLaw 2`, the Brownian coordinate `B` and the
running-minimum coordinate `M` satisfy the reflection principle

`Q {M_h > a, B_h ∈ A} = ∫_A p_h(a + |v + a|) dv`  `(a ≥ 0)`,

and the pair `(M_h, B_h + M_h)` has density `k_h(m + d)` on `(0, ∞)²`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees.BrownianD

namespace AdditiveCoalescentCoupling.Pitman

/-! ## Pathwise facts about the first passage below a level -/

/-- The running minimum `M` in terms of the running infimum of the stable coordinate. -/
private lemma M_eq_neg_runningInfLoc_div (t : ℝ≥0) (f : DLoc) :
    M t f = -runningInfLoc f t / Real.sqrt 2 := by
  simp [M, localTime]

private lemma eval_bddBelow_Iic (t : ℝ≥0) (f : DLoc) :
    BddBelow (Set.range (fun u : Set.Iic t => f.1 u)) := by
  have hcompact : IsCompact (Set.Iic t) := by
    rw [show Set.Iic t = Set.Icc (0 : ℝ≥0) t by ext; simp]
    exact isCompact_Icc
  have hbounded : Bornology.IsBounded (f.1 '' (Set.Iic t)) :=
    isBounded_image_of_isCadlag_of_isCompact f.2 hcompact
  have h : BddBelow (f.1 '' (Set.Iic t)) := hbounded.bddBelow
  simpa [Set.image_eq_range] using h

private lemma runningInfLoc_le_eval (t : ℝ≥0) (f : DLoc) (u : Set.Iic t) :
    runningInfLoc f t ≤ DLoc.eval u f :=
  ciInf_le (eval_bddBelow_Iic t f) u

private lemma exists_eval_lt_of_runningInfLoc_lt {t : ℝ≥0} {f : DLoc} {c : ℝ}
    (hc : runningInfLoc f t < c) : ∃ u : Set.Iic t, DLoc.eval u f < c := by
  by_contra h
  push Not at h
  exact not_le_of_gt hc (le_ciInf h)

/-- The level `√2 a` as an element of `ℝ≥0` (for `a ≥ 0`). -/
private noncomputable def level (a : ℝ) : ℝ≥0 := Real.toNNReal (Real.sqrt 2 * a)

private lemma level_coe {a : ℝ} (ha : 0 ≤ a) : (level a : ℝ) = Real.sqrt 2 * a :=
  Real.coe_toNNReal _ (by positivity)

private lemma level_pos {a : ℝ} (ha : 0 < a) : 0 < level a := by
  rw [← NNReal.coe_pos, level_coe ha.le]
  positivity

/-- The strict passage time below `-√2 a`, viewed as an `ℝ≥0∞`-valued stopping time. -/
private noncomputable def levelPassage (a : ℝ) : DLoc → ENNReal :=
  fun f => firstPassageBelow (level a) f

private lemma levelPassage_apply (a : ℝ) (f : DLoc) :
    levelPassage a f = (firstPassageBelow (level a) f : ENNReal) := rfl

private lemma measurable_levelPassage (a : ℝ) : Measurable (levelPassage a) := by
  have hpair : Measurable (fun f : DLoc => (level a, f)) :=
    measurable_const.prodMk measurable_id
  exact measurable_firstPassageBelow_uncurry.comp hpair

/-- On the almost-sure event of the first-passage specification, `{M_h > a}` is the event that
the strict passage below `-√2 a` occurs before `h`. -/
private lemma M_gt_iff_levelPassage_lt {h : ℝ≥0} {a : ℝ} (ha : 0 < a) {f : DLoc}
    (hval : DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ)) :
    M h f > a ↔ levelPassage a f < (h : ENNReal) := by
  have hx : (level a : ℝ) = Real.sqrt 2 * a := level_coe ha.le
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hM : M h f > a ↔ runningInfLoc f h < -(level a : ℝ) := by
    rw [M_eq_neg_runningInfLoc_div, hx]
    constructor
    · intro hlt
      have hmul : a * Real.sqrt 2 < -runningInfLoc f h :=
        (lt_div_iff₀ hsqrt).mp (show a < -runningInfLoc f h / Real.sqrt 2 from hlt)
      linarith
    · intro hlt
      exact (lt_div_iff₀ hsqrt).mpr (by linarith : a * Real.sqrt 2 < -runningInfLoc f h)
  rw [hM]
  constructor
  · intro hlt
    have hle : levelPassage a f ≤ (h : ENNReal) :=
      (runningInf_lt_sandwich (level a) h f).2 hlt
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hne_top : levelPassage a f ≠ ⊤ := by rw [heq]; exact ENNReal.coe_ne_top
    have hval' : DLoc.eval h f = -(level a : ℝ) := by
      have htoNN : ENNReal.toNNReal (levelPassage a f) = h := by
        rw [heq]; simp
      rw [← htoNN]
      exact hval
    obtain ⟨u, hu⟩ := exists_eval_lt_of_runningInfLoc_lt (t := h) (f := f)
      (c := -(level a : ℝ)) hlt
    have hpass_le : levelPassage a f ≤ (u : ENNReal) :=
      firstPassageBelow_le_of_eval_lt hu
    have hu_le : (u : ℝ≥0) ≤ h := u.2
    rcases lt_or_eq_of_le hu_le with hu_lt | hu_eq
    · have : levelPassage a f < (h : ENNReal) := lt_of_le_of_lt hpass_le (by exact_mod_cast hu_lt)
      exact (lt_irrefl _ (heq ▸ this))
    · have : DLoc.eval h f < -(level a : ℝ) := by
        rw [← hu_eq]
        exact hu
      linarith
  · intro hlt
    exact (runningInf_lt_sandwich (level a) h f).1 hlt

/-- On `{τ < h}`, the value of `B_h` is `-a` plus the future Brownian coordinate at time
`h - τ`. -/
private lemma B_eq_neg_level_div_add_shift {h : ℝ≥0} {a : ℝ} (ha : 0 ≤ a) {f : DLoc}
    (hval : DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ))
    (hlt : levelPassage a f < (h : ENNReal)) :
    B h f = -a + B (h - ENNReal.toNNReal (levelPassage a f))
      (DLoc.shiftAt (levelPassage a) f) := by
  set τ := levelPassage a f
  have htop : levelPassage a f < ⊤ := lt_top_iff_ne_top.mpr (ne_top_of_lt (hlt.trans_le le_top))
  have hτh : ENNReal.toNNReal τ < h := ENNReal.toNNReal_lt_of_lt_coe hlt
  have hle : ENNReal.toNNReal τ ≤ h := le_of_lt hτh
  have harg : ENNReal.toNNReal τ + (h - ENNReal.toNNReal τ) = h :=
    add_tsub_cancel_of_le hle
  have heval : DLoc.eval (h - ENNReal.toNNReal τ) (DLoc.shiftAt (levelPassage a) f) =
      DLoc.eval h f - DLoc.eval (ENNReal.toNNReal τ) f := by
    rw [DLoc.eval_shiftAt (levelPassage a) (h - ENNReal.toNNReal τ) htop]
    rw [harg]
  have hval' : DLoc.eval (ENNReal.toNNReal τ) f = -(level a : ℝ) := hval
  have hx : (level a : ℝ) = Real.sqrt 2 * a := level_coe ha
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hB : B h f = DLoc.eval h f / Real.sqrt 2 := rfl
  have hBshift : B (h - ENNReal.toNNReal τ) (DLoc.shiftAt (levelPassage a) f) =
      DLoc.eval (h - ENNReal.toNNReal τ) (DLoc.shiftAt (levelPassage a) f) / Real.sqrt 2 := rfl
  rw [hB, hBshift, heval, hval']
  field_simp [hsqrt.ne']
  nlinarith

/-! ## Strong Markov and reflection invariance -/

private lemma measure_inter_preimage_shiftAt_Q
    {τ : DLoc → ENNReal} (hτ : IsStoppingTime DLoc.filtration τ) {A : Set DLoc}
    (hA : MeasurableSet[hτ.measurableSpace] A) (hAτ : A ⊆ {f | τ f < ⊤})
    {B : Set DLoc} (hB : MeasurableSet B) :
    Q (A ∩ DLoc.shiftAt τ ⁻¹' B) = Q A * Q B := by
  have h := measure_inter_preimage_shiftAt (θ := 2) (by norm_num) hτ hA hAτ hB
  simpa [Q] using h

/-- Freezing the post-passage future at a first passage time below a level. -/
private lemma integral_freeze_levelPassage
    {a : ℝ} {h : ℝ≥0} {H : ℝ≥0 × DLoc → ℝ} (hH : Measurable H)
    (hHb : ∃ C : ℝ, ∀ p, |H p| ≤ C) :
    ∫ f in {f | levelPassage a f < (h : ENNReal)},
        H (ENNReal.toNNReal (levelPassage a f), DLoc.shiftAt (levelPassage a) f) ∂Q
      = ∫ f in {f | levelPassage a f < (h : ENNReal)},
        (∫ g, H (ENNReal.toNNReal (levelPassage a f), g) ∂Q) ∂Q := by
  let τ := levelPassage a
  have hτ : IsStoppingTime DLoc.filtration τ := by
    exact isStoppingTime_firstPassageBelow (level a)
  have hA : MeasurableSet[hτ.measurableSpace] {f | τ f < (h : ENNReal)} :=
    hτ.measurable measurableSet_Iio
  have hAτ : {f | τ f < (h : ENNReal)} ⊆ {f | τ f < ⊤} := by
    intro f hf
    exact lt_of_lt_of_le (by simpa using hf) le_top
  have hY : Measurable[hτ.measurableSpace] (fun f => ENNReal.toNNReal (τ f)) :=
    hτ.measurable.ennreal_toNNReal
  have hZ : Measurable (DLoc.shiftAt τ) := DLoc.measurable_shiftAt hτ
  have hfact : ∀ B, MeasurableSet[hτ.measurableSpace] B →
      B ⊆ {f | τ f < (h : ENNReal)} →
      ∀ C, MeasurableSet[DLoc.instMeasurableSpace] C →
        Q (B ∩ DLoc.shiftAt τ ⁻¹' C) = Q B * Q C := by
    intro B hB hBA C hC
    exact measure_inter_preimage_shiftAt_Q hτ hB (fun f hf => hAτ (hBA hf)) hC
  exact integral_freeze_shiftAt Q Q hZ hH hHb hτ.measurableSpace_le hY hA hfact

private lemma measurable_B_sub (h : ℝ≥0) :
    Measurable (fun p : ℝ≥0 × DLoc => B (h - p.1) p.2) := by
  have h1 : Measurable (fun p : ℝ≥0 × DLoc => h - p.1) :=
    measurable_const.sub measurable_fst
  exact measurable_B_uncurry.comp (h1.prodMk measurable_snd)

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

private lemma integral_gaussianReal_neg {t : ℝ≥0} {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ∫ v, ψ (-v) ∂(gaussianReal 0 t) = ∫ v, ψ v ∂(gaussianReal 0 t) := by
  have hmap : (gaussianReal 0 t).map (fun v : ℝ => -v) = gaussianReal 0 t :=
    gaussianReal_map_neg_zero t
  calc ∫ v, ψ (-v) ∂(gaussianReal 0 t)
      = ∫ v, ψ v ∂((gaussianReal 0 t).map (fun v : ℝ => -v)) := by
        rw [integral_map measurable_neg.aemeasurable hψ.aestronglyMeasurable]
    _ = ∫ v, ψ v ∂(gaussianReal 0 t) := by rw [hmap]

private lemma integral_eval_B_comp_add {t : ℝ≥0} {a : ℝ} {φ : ℝ → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) :
    ∫ g, φ (-a + B t g) ∂Q = ∫ v, φ (-a + v) ∂(gaussianReal 0 t) := by
  have hmeas : Measurable (fun v : ℝ => φ (-a + v)) :=
    hφ.comp (measurable_const.add measurable_id)
  have hb : ∀ v, |φ (-a + v)| ≤ C := fun v => hC (-a + v)
  have hlaw := hasLaw_eval_B t
  rw [← hlaw.map_eq]
  rw [integral_map (measurable_B t).aemeasurable hmeas.aestronglyMeasurable]

private lemma integral_eval_B_comp_sub {t : ℝ≥0} {a : ℝ} {φ : ℝ → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) :
    ∫ g, φ (-a - B t g) ∂Q = ∫ v, φ (-a - v) ∂(gaussianReal 0 t) := by
  have hmeas : Measurable (fun v : ℝ => φ (-a - v)) :=
    hφ.comp (measurable_const.sub measurable_id)
  have hb : ∀ v, |φ (-a - v)| ≤ C := fun v => hC (-a - v)
  have hlaw := hasLaw_eval_B t
  rw [← hlaw.map_eq]
  rw [integral_map (measurable_B t).aemeasurable hmeas.aestronglyMeasurable]

/-- Reflection invariance of the terminal Brownian coordinate on `{M_h > a}` for `a > 0`. -/
private lemma reflection_invariance
    {h : ℝ≥0} {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) :
    ∫ f in {f | M h f > a}, φ (B h f) ∂Q
      = ∫ f in {f | M h f > a}, φ (-2 * a - B h f) ∂Q := by
  let A : Set DLoc := {f | levelPassage a f < (h : ENNReal)}
  let H : ℝ≥0 × DLoc → ℝ := fun p =>
    if p.1 < h then φ (-a + B (h - p.1) p.2) else 0
  let H' : ℝ≥0 × DLoc → ℝ := fun p =>
    if p.1 < h then φ (-a - B (h - p.1) p.2) else 0
  have hH_meas : Measurable H := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    exact hφ.comp (measurable_const.add (measurable_B_sub h))
  have hH'_meas : Measurable H' := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    exact hφ.comp (measurable_const.sub (measurable_B_sub h))
  have hH_bound : ∃ C' : ℝ, ∀ p, |H p| ≤ C' := by
    refine ⟨max C 0, fun p => ?_⟩
    by_cases hp : p.1 < h
    · simp only [H, hp, ite_true]
      exact (hC _).trans (le_max_left _ _)
    · simp only [H, hp, ite_false, abs_zero]
      exact le_max_right _ _
  have hH'_bound : ∃ C' : ℝ, ∀ p, |H' p| ≤ C' := by
    refine ⟨max C 0, fun p => ?_⟩
    by_cases hp : p.1 < h
    · simp only [H', hp, ite_true]
      exact (hC _).trans (le_max_left _ _)
    · simp only [H', hp, ite_false, abs_zero]
      exact le_max_right _ _
  -- The almost-sure first-passage specification.
  have hG : ∀ᵐ f ∂Q, f.1 0 = 0 ∧ ∀ x : ℝ≥0, 0 < x →
      firstPassageBelow x f < ⊤ ∧ 0 < firstPassageBelow x f ∧
        f.1 ((firstPassageBelow x f).untopD 0) = -(x : ℝ) := by
    have h := ae_firstPassageBelow_spec (θ := 2) (by norm_num)
    simpa [Q] using h
  have hval : ∀ f : DLoc, (f ∈ {f | f.1 0 = 0 ∧ ∀ x : ℝ≥0, 0 < x →
      firstPassageBelow x f < ⊤ ∧ 0 < firstPassageBelow x f ∧
        f.1 ((firstPassageBelow x f).untopD 0) = -(x : ℝ)}) →
      DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ) := by
    intro f hf
    have hspec := hf.2 (level a) (level_pos ha)
    have hnn : ENNReal.toNNReal (levelPassage a f) = (firstPassageBelow (level a) f).untopD 0 := rfl
    rw [hnn]
    exact hspec.2.2
  -- First integral rewritten using `H` and freezing.
  have h1 : ∫ f in {f | M h f > a}, φ (B h f) ∂Q
      = ∫ f in A, H (ENNReal.toNNReal (levelPassage a f),
          DLoc.shiftAt (levelPassage a) f) ∂Q := by
    rw [← integral_indicator (measurableSet_lt measurable_const (measurable_M h))]
    rw [← integral_indicator (by exact measurableSet_lt (measurable_levelPassage a) measurable_const)]
    apply integral_congr_ae
    filter_upwards [hG] with f hf
    have hspec := hval f hf
    have hspecE : DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ) := by
      simpa [DLoc.eval] using hspec
    by_cases hlt : levelPassage a f < (h : ENNReal)
    · have hMgt : M h f > a := (M_gt_iff_levelPassage_lt ha hspecE).mpr hlt
      have hA_mem : f ∈ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMgt, hA_mem, ite_true]
      have hB := B_eq_neg_level_div_add_shift ha.le hspecE hlt
      have hYlt : ENNReal.toNNReal (levelPassage a f) < h :=
        ENNReal.toNNReal_lt_of_lt_coe hlt
      simp only [H, hYlt, ite_true]
      rw [hB]
    · have hMge : ¬ (M h f > a) := fun hgt =>
        hlt ((M_gt_iff_levelPassage_lt ha hspecE).mp hgt)
      have hAf : f ∉ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMge, hAf, ite_false]
  -- Second integral rewritten using `H'` and freezing.
  have h2 : ∫ f in {f | M h f > a}, φ (-2 * a - B h f) ∂Q
      = ∫ f in A, H' (ENNReal.toNNReal (levelPassage a f),
          DLoc.shiftAt (levelPassage a) f) ∂Q := by
    rw [← integral_indicator (measurableSet_lt measurable_const (measurable_M h))]
    rw [← integral_indicator (by exact measurableSet_lt (measurable_levelPassage a) measurable_const)]
    apply integral_congr_ae
    filter_upwards [hG] with f hf
    have hspec := hval f hf
    have hspecE : DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ) := by
      simpa [DLoc.eval] using hspec
    by_cases hlt : levelPassage a f < (h : ENNReal)
    · have hMgt : M h f > a := (M_gt_iff_levelPassage_lt ha hspecE).mpr hlt
      have hA_mem : f ∈ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMgt, hA_mem, ite_true]
      have hB := B_eq_neg_level_div_add_shift ha.le hspecE hlt
      have hYlt : ENNReal.toNNReal (levelPassage a f) < h :=
        ENNReal.toNNReal_lt_of_lt_coe hlt
      simp only [H', hYlt, ite_true]
      rw [hB]
      ring_nf
    · have hMge : ¬ (M h f > a) := fun hgt =>
        hlt ((M_gt_iff_levelPassage_lt ha hspecE).mp hgt)
      have hAf : f ∉ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMge, hAf, ite_false]
  -- Freeze both integrals and compare the inner integrals.
  have hfreeze1 := integral_freeze_levelPassage (a := a) (h := h) hH_meas hH_bound
  have hfreeze2 := integral_freeze_levelPassage (a := a) (h := h) hH'_meas hH'_bound
  rw [h1, h2, hfreeze1, hfreeze2]
  apply setIntegral_congr_fun (by exact measurableSet_lt (measurable_levelPassage a) measurable_const)
  intro f hf
  have hYlt : ENNReal.toNNReal (levelPassage a f) < h := ENNReal.toNNReal_lt_of_lt_coe hf
  have hinner : ∀ p : ℝ≥0 × DLoc, p.1 < h → True := fun _ _ => trivial
  simp only [H, H', hYlt, ite_true]
  -- Compare the two Gaussian integrals
  have hEq1 : ∫ g, φ (-a + B (h - ENNReal.toNNReal (levelPassage a f)) g) ∂Q =
      ∫ v, φ (-a + v) ∂(gaussianReal 0 (h - ENNReal.toNNReal (levelPassage a f))) :=
    integral_eval_B_comp_add hφ hC
  have hEq2 : ∫ g, φ (-a - B (h - ENNReal.toNNReal (levelPassage a f)) g) ∂Q =
      ∫ v, φ (-a - v) ∂(gaussianReal 0 (h - ENNReal.toNNReal (levelPassage a f))) :=
    integral_eval_B_comp_sub hφ hC
  rw [hEq1, hEq2]
  let ψ : ℝ → ℝ := fun v => φ (-a + v)
  have hψmeas : Measurable ψ := hφ.comp (measurable_const.add measurable_id)
  have hψb : ∀ v, |ψ v| ≤ C := fun v => hC (-a + v)
  have hsym : ∫ v, φ (-a - v) ∂(gaussianReal 0 (h - ENNReal.toNNReal (levelPassage a f))) =
      ∫ v, ψ v ∂(gaussianReal 0 (h - ENNReal.toNNReal (levelPassage a f))) := by
    have hthis := integral_gaussianReal_neg (t := h - ENNReal.toNNReal (levelPassage a f))
      (ψ := ψ) hψmeas
    simpa [ψ, sub_eq_add_neg] using hthis
  exact hsym.symm

/-! ## The reflection principle -/

private lemma lintegral_freeze_levelPassage
    {a : ℝ} {h : ℝ≥0} {H : ℝ≥0 × DLoc → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ f in {f | levelPassage a f < (h : ENNReal)},
        H (ENNReal.toNNReal (levelPassage a f), DLoc.shiftAt (levelPassage a) f) ∂Q
      = ∫⁻ f in {f | levelPassage a f < (h : ENNReal)},
        (∫⁻ g, H (ENNReal.toNNReal (levelPassage a f), g) ∂Q) ∂Q := by
  let τ := levelPassage a
  let A : Set DLoc := {f | τ f < (h : ENNReal)}
  have hτ : IsStoppingTime DLoc.filtration τ := isStoppingTime_firstPassageBelow (level a)
  have hA : MeasurableSet[hτ.measurableSpace] A := hτ.measurable measurableSet_Iio
  have hAτ : A ⊆ {f | τ f < ⊤} := fun f hf => lt_of_lt_of_le (by simpa [A] using hf) le_top
  have hY : Measurable[hτ.measurableSpace] (fun f => ENNReal.toNNReal (τ f)) :=
    hτ.measurable.ennreal_toNNReal
  have hZ : Measurable (DLoc.shiftAt τ) := DLoc.measurable_shiftAt hτ
  have hYg : Measurable (fun f => ENNReal.toNNReal (τ f)) :=
    hY.mono hτ.measurableSpace_le le_rfl
  have hfact : ∀ B, MeasurableSet[hτ.measurableSpace] B → B ⊆ A →
      ∀ C, MeasurableSet[DLoc.instMeasurableSpace] C →
        Q (B ∩ DLoc.shiftAt τ ⁻¹' C) = Q B * Q C := by
    intro B hB hBA C hC
    exact measure_inter_preimage_shiftAt_Q hτ hB (fun f hf => hAτ (hBA hf)) hC
  have hj : (Q.restrict A).map (fun f => (ENNReal.toNNReal (τ f), DLoc.shiftAt τ f)) =
      ((Q.restrict A).map (fun f => ENNReal.toNNReal (τ f))).prod Q := by
    apply Measure.ext_prod
    intro B C hB hC
    rw [Measure.map_apply (hYg.prodMk hZ) (hB.prod hC),
      Measure.prod_prod, Measure.map_apply hYg hB]
    rw [Measure.restrict_apply ((hYg.prodMk hZ) (hB.prod hC)),
      Measure.restrict_apply (hYg hB)]
    have heq : (fun f => (ENNReal.toNNReal (τ f), DLoc.shiftAt τ f)) ⁻¹' (B ×ˢ C) ∩ A =
        (fun f => ENNReal.toNNReal (τ f)) ⁻¹' B ∩ A ∩ DLoc.shiftAt τ ⁻¹' C := by
      ext f
      simp only [mem_inter_iff, mem_preimage, mem_prod]
      tauto
    rw [heq]
    exact hfact _ ((hY hB).inter hA) inter_subset_right _ hC
  have hmeas_int : Measurable (fun y : ℝ≥0 => ∫⁻ g, H (y, g) ∂Q) :=
    hH.lintegral_prod_right'
  calc ∫⁻ f in A, H (ENNReal.toNNReal (τ f), DLoc.shiftAt τ f) ∂Q
      = ∫⁻ f, H (ENNReal.toNNReal (τ f), DLoc.shiftAt τ f) ∂(Q.restrict A) := rfl
    _ = ∫⁻ p, H p ∂((Q.restrict A).map
          (fun f => (ENNReal.toNNReal (τ f), DLoc.shiftAt τ f))) := by
        exact (lintegral_map hH (hYg.prodMk hZ)).symm
    _ = ∫⁻ p, H p ∂(((Q.restrict A).map (fun f => ENNReal.toNNReal (τ f))).prod Q) := by
        rw [hj]
    _ = ∫⁻ y, ∫⁻ g, H (y, g) ∂Q ∂((Q.restrict A).map (fun f => ENNReal.toNNReal (τ f))) :=
        lintegral_prod H hH.aemeasurable
    _ = ∫⁻ f, (∫⁻ g, H (ENNReal.toNNReal (τ f), g) ∂Q) ∂(Q.restrict A) :=
        lintegral_map hmeas_int hYg
    _ = ∫⁻ f in A, (∫⁻ g, H (ENNReal.toNNReal (τ f), g) ∂Q) ∂Q := rfl

private lemma lintegral_gaussianReal_neg {t : ℝ≥0} {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ v, ψ (-v) ∂(gaussianReal 0 t) = ∫⁻ v, ψ v ∂(gaussianReal 0 t) := by
  have hmap : (gaussianReal 0 t).map (fun v : ℝ => -v) = gaussianReal 0 t :=
    gaussianReal_map_neg_zero t
  calc ∫⁻ v, ψ (-v) ∂(gaussianReal 0 t)
      = ∫⁻ v, ψ v ∂((gaussianReal 0 t).map (fun v : ℝ => -v)) :=
        (lintegral_map hψ measurable_neg).symm
    _ = ∫⁻ v, ψ v ∂(gaussianReal 0 t) := by rw [hmap]

private lemma lintegral_eval_B_comp_add {t : ℝ≥0} {a : ℝ} {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ g, F (-a + B t g) ∂Q = ∫⁻ v, F (-a + v) ∂(gaussianReal 0 t) := by
  have hmeas : Measurable (fun v : ℝ => F (-a + v)) :=
    hF.comp (measurable_const.add measurable_id)
  rw [← (hasLaw_eval_B t).map_eq]
  exact (lintegral_map hmeas (measurable_B t)).symm

private lemma lintegral_eval_B_comp_sub {t : ℝ≥0} {a : ℝ} {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ g, F (-a - B t g) ∂Q = ∫⁻ v, F (-a - v) ∂(gaussianReal 0 t) := by
  have hmeas : Measurable (fun v : ℝ => F (-a - v)) :=
    hF.comp (measurable_const.sub measurable_id)
  rw [← (hasLaw_eval_B t).map_eq]
  exact (lintegral_map hmeas (measurable_B t)).symm

/-- Reflection invariance in `lintegral` form. -/
private lemma reflection_invariance_lintegral
    {h : ℝ≥0} {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ f in {f | M h f > a}, F (B h f) ∂Q
      = ∫⁻ f in {f | M h f > a}, F (-2 * a - B h f) ∂Q := by
  let A : Set DLoc := {f | levelPassage a f < (h : ENNReal)}
  let H : ℝ≥0 × DLoc → ℝ≥0∞ := fun p =>
    if p.1 < h then F (-a + B (h - p.1) p.2) else 0
  let H' : ℝ≥0 × DLoc → ℝ≥0∞ := fun p =>
    if p.1 < h then F (-a - B (h - p.1) p.2) else 0
  have hH_meas : Measurable H := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    exact hF.comp (measurable_const.add (measurable_B_sub h))
  have hH'_meas : Measurable H' := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    exact hF.comp (measurable_const.sub (measurable_B_sub h))
  have hG : ∀ᵐ f ∂Q, f.1 0 = 0 ∧ ∀ x : ℝ≥0, 0 < x →
      firstPassageBelow x f < ⊤ ∧ 0 < firstPassageBelow x f ∧
        f.1 ((firstPassageBelow x f).untopD 0) = -(x : ℝ) := by
    have h := ae_firstPassageBelow_spec (θ := 2) (by norm_num)
    simpa [Q] using h
  have hval : ∀ f : DLoc, (f ∈ {f | f.1 0 = 0 ∧ ∀ x : ℝ≥0, 0 < x →
      firstPassageBelow x f < ⊤ ∧ 0 < firstPassageBelow x f ∧
        f.1 ((firstPassageBelow x f).untopD 0) = -(x : ℝ)}) →
      DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ) := by
    intro f hf
    have hspec := hf.2 (level a) (level_pos ha)
    have hnn : ENNReal.toNNReal (levelPassage a f) = (firstPassageBelow (level a) f).untopD 0 := rfl
    rw [hnn]
    exact hspec.2.2
  have h1 : ∫⁻ f in {f | M h f > a}, F (B h f) ∂Q
      = ∫⁻ f in A, H (ENNReal.toNNReal (levelPassage a f),
          DLoc.shiftAt (levelPassage a) f) ∂Q := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const (measurable_M h))]
    rw [← lintegral_indicator (by exact measurableSet_lt (measurable_levelPassage a) measurable_const)]
    apply lintegral_congr_ae
    filter_upwards [hG] with f hf
    have hspec := hval f hf
    have hspecE : DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ) := by
      simpa [DLoc.eval] using hspec
    by_cases hlt : levelPassage a f < (h : ENNReal)
    · have hMgt : M h f > a := (M_gt_iff_levelPassage_lt ha hspecE).mpr hlt
      have hA_mem : f ∈ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMgt, hA_mem, ite_true]
      have hB := B_eq_neg_level_div_add_shift ha.le hspecE hlt
      have hYlt : ENNReal.toNNReal (levelPassage a f) < h :=
        ENNReal.toNNReal_lt_of_lt_coe hlt
      simp only [H, hYlt, ite_true]
      rw [hB]
    · have hMge : ¬ (M h f > a) := fun hgt =>
        hlt ((M_gt_iff_levelPassage_lt ha hspecE).mp hgt)
      have hAf : f ∉ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMge, hAf, ite_false]
  have h2 : ∫⁻ f in {f | M h f > a}, F (-2 * a - B h f) ∂Q
      = ∫⁻ f in A, H' (ENNReal.toNNReal (levelPassage a f),
          DLoc.shiftAt (levelPassage a) f) ∂Q := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const (measurable_M h))]
    rw [← lintegral_indicator (by exact measurableSet_lt (measurable_levelPassage a) measurable_const)]
    apply lintegral_congr_ae
    filter_upwards [hG] with f hf
    have hspec := hval f hf
    have hspecE : DLoc.eval (ENNReal.toNNReal (levelPassage a f)) f = -(level a : ℝ) := by
      simpa [DLoc.eval] using hspec
    by_cases hlt : levelPassage a f < (h : ENNReal)
    · have hMgt : M h f > a := (M_gt_iff_levelPassage_lt ha hspecE).mpr hlt
      have hA_mem : f ∈ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMgt, hA_mem, ite_true]
      have hB := B_eq_neg_level_div_add_shift ha.le hspecE hlt
      have hYlt : ENNReal.toNNReal (levelPassage a f) < h :=
        ENNReal.toNNReal_lt_of_lt_coe hlt
      simp only [H', hYlt, ite_true]
      rw [hB]
      ring_nf
    · have hMge : ¬ (M h f > a) := fun hgt =>
        hlt ((M_gt_iff_levelPassage_lt ha hspecE).mp hgt)
      have hAf : f ∉ A := hlt
      simp only [indicator, Set.mem_ofPred_eq, hMge, hAf, ite_false]
  rw [h1, h2, lintegral_freeze_levelPassage hH_meas, lintegral_freeze_levelPassage hH'_meas]
  apply setLIntegral_congr_fun (by exact measurableSet_lt (measurable_levelPassage a) measurable_const)
  intro f hf
  have hYlt : ENNReal.toNNReal (levelPassage a f) < h := ENNReal.toNNReal_lt_of_lt_coe hf
  simp only [H, H', hYlt, ite_true]
  have hEq1 := lintegral_eval_B_comp_add (t := h - ENNReal.toNNReal (levelPassage a f))
    (a := a) hF
  have hEq2 := lintegral_eval_B_comp_sub (t := h - ENNReal.toNNReal (levelPassage a f))
    (a := a) hF
  rw [hEq1, hEq2]
  let ψ : ℝ → ℝ≥0∞ := fun v => F (-a + v)
  have hψmeas : Measurable ψ := hF.comp (measurable_const.add measurable_id)
  have hthis := lintegral_gaussianReal_neg (t := h - ENNReal.toNNReal (levelPassage a f))
    (ψ := ψ) hψmeas
  rw [show (∫⁻ v, F (-a - v) ∂(gaussianReal 0 (h - ENNReal.toNNReal (levelPassage a f)))) =
      ∫⁻ v, ψ (-v) ∂(gaussianReal 0 (h - ENNReal.toNNReal (levelPassage a f))) by rfl]
  exact hthis.symm

private lemma M_gt_of_B_lt {h : ℝ≥0} {a : ℝ} (f : DLoc) (hB : B h f < -a) : a < M h f := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle : runningInfLoc f h ≤ DLoc.eval h f := runningInfLoc_le_eval h f ⟨h, le_rfl⟩
  have hBeq : B h f = DLoc.eval h f / Real.sqrt 2 := rfl
  rw [hBeq] at hB
  have hmul : DLoc.eval h f < -a * Real.sqrt 2 := by
    have h := mul_lt_mul_of_pos_right hB hsqrt
    rwa [div_mul_cancel₀ _ hsqrt.ne'] at h
  have hinf : runningInfLoc f h < -a * Real.sqrt 2 := lt_of_le_of_lt hle hmul
  rw [M_eq_neg_runningInfLoc_div]
  exact (lt_div_iff₀ hsqrt).mpr (by linarith)

private lemma reflect_map_eq {h : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    ((Q.restrict {f | M h f > a}).map (B h)).map (fun v => -2 * a - v)
      = (Q.restrict {f | M h f > a}).map (B h) := by
  set μ := (Q.restrict {f | M h f > a}).map (B h)
  apply Measure.ext
  intro A hA
  let F : ℝ → ℝ≥0∞ := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hA
  have hrefl : Measurable (fun v : ℝ => -2 * a - v) := by fun_prop
  have hrefl_inv := reflection_invariance_lintegral (h := h) ha hF
  have hleft : (μ.map (fun v => -2 * a - v)) A
      = ∫⁻ f in {f | M h f > a}, F (-2 * a - B h f) ∂Q := by
    rw [Measure.map_apply hrefl hA]
    have hpre : MeasurableSet ((fun v : ℝ => -2 * a - v) ⁻¹' A) := hrefl hA
    rw [← lintegral_indicator_one hpre]
    have hind : ((fun v : ℝ => -2 * a - v) ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞) =
        fun v => F (-2 * a - v) := by
      funext v
      simp only [Set.indicator, Set.mem_preimage, Pi.one_apply, F]
      rfl
    rw [hind]
    have hFcomp : Measurable (fun v : ℝ => F (-2 * a - v)) := hF.comp hrefl
    calc ∫⁻ v, F (-2 * a - v) ∂μ
        = ∫⁻ f, F (-2 * a - B h f) ∂(Q.restrict {f | M h f > a}) :=
          lintegral_map hFcomp (measurable_B h)
      _ = ∫⁻ f in {f | M h f > a}, F (-2 * a - B h f) ∂Q := rfl
  have hright : μ A = ∫⁻ f in {f | M h f > a}, F (B h f) ∂Q := by
    rw [← lintegral_indicator_one hA]
    calc ∫⁻ v, F v ∂μ
        = ∫⁻ f, F (B h f) ∂(Q.restrict {f | M h f > a}) :=
          lintegral_map hF (measurable_B h)
      _ = ∫⁻ f in {f | M h f > a}, F (B h f) ∂Q := rfl
  rw [hleft, hright, hrefl_inv]

private lemma eval_B_eq_gaussian_density {h : ℝ≥0} (hh : 0 < h) (A : Set ℝ)
    (hA : MeasurableSet A) :
    Q {f | B h f ∈ A} = ∫⁻ v in A, ENNReal.ofReal (p (h : ℝ) v) ∂volume := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hhne : h ≠ 0 := ne_of_gt hh
  calc Q {f | B h f ∈ A}
      = (Q.map (B h)) A := (Measure.map_apply (measurable_B h) hA).symm
    _ = gaussianReal 0 h A := by rw [(hasLaw_eval_B h).map_eq]
    _ = ∫⁻ v in A, gaussianPDF 0 h v ∂volume := by
        rw [gaussianReal_of_var_ne_zero 0 hhne, withDensity_apply _ hA]
    _ = ∫⁻ v in A, ENNReal.ofReal (p (h : ℝ) v) ∂volume := by
        congr 1
        funext v
        simp only [gaussianPDF, gaussianPDFReal, sub_zero, p_eq hhR v]

private lemma lintegral_reflect_preimage {a : ℝ} {f : ℝ → ℝ≥0∞} {A : Set ℝ}
    (hA : MeasurableSet A) :
    ∫⁻ v in (fun v : ℝ => -2 * a - v) ⁻¹' A, f v ∂volume
      = ∫⁻ u in A, f (-2 * a - u) ∂volume := by
  classical
  have hR : Measurable (fun v : ℝ => -2 * a - v) := by fun_prop
  have hpre : MeasurableSet ((fun v : ℝ => -2 * a - v) ⁻¹' A) := hR hA
  rw [← lintegral_indicator hpre]
  let h : ℝ → ℝ≥0∞ := fun v => ((fun v : ℝ => -2 * a - v) ⁻¹' A).indicator f v
  calc ∫⁻ u, h u ∂volume
      = ∫⁻ u, h (-2 * a - u) ∂volume :=
        (lintegral_sub_left_eq_self h (-2 * a)).symm
    _ = ∫⁻ u, A.indicator (fun u => f (-2 * a - u)) u ∂volume := by
        congr 1
        funext u
        by_cases hu : u ∈ A
        · simp [h, Set.indicator, hu]
        · simp [h, Set.indicator, hu]
    _ = ∫⁻ u in A, f (-2 * a - u) ∂volume := lintegral_indicator hA _

private lemma density_reflect_invariant (h : ℝ) (a : ℝ) (u : ℝ) :
    p h (a + |(-2 * a - u) + a|) = p h (a + |u + a|) := by
  have harg : (-2 * a - u) + a = -(u + a) := by ring
  rw [harg, abs_neg]

private lemma mu_Iio_eq {h : ℝ≥0} {a : ℝ} (hh : 0 < h) (A : Set ℝ) (hA : MeasurableSet A)
    (hAsub : A ⊆ Iio (-a)) :
    ((Q.restrict {f | M h f > a}).map (B h)) A =
      ∫⁻ v in A, ENNReal.ofReal (p (h : ℝ) (a + |v + a|)) ∂volume := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hhne : h ≠ 0 := ne_of_gt hh
  have hsub : {f | B h f ∈ A} ⊆ {f | M h f > a} := by
    intro f hf
    exact M_gt_of_B_lt f (hAsub hf)
  have hμ : ((Q.restrict {f | M h f > a}).map (B h)) A = Q {f | B h f ∈ A} := by
    rw [Measure.map_apply (measurable_B h) hA, Measure.restrict_apply (measurable_B h hA)]
    congr 1
    exact Set.inter_eq_left.mpr hsub
  rw [hμ, eval_B_eq_gaussian_density hh A hA]
  apply setLIntegral_congr_fun hA
  intro v hv
  change ENNReal.ofReal (p (h : ℝ) v) = ENNReal.ofReal (p (h : ℝ) (a + |v + a|))
  have hvlt : v < -a := hAsub hv
  have habs : a + |v + a| = -v := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs]
  congr 1
  exact (p_even hhR v).symm

private lemma mu_Ioi_eq {h : ℝ≥0} {a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAsub : A ⊆ Ioi (-a)) :
    ((Q.restrict {f | M h f > a}).map (B h)) A =
      ∫⁻ v in A, ENNReal.ofReal (p (h : ℝ) (a + |v + a|)) ∂volume := by
  let μ : Measure ℝ := (Q.restrict {f | M h f > a}).map (B h)
  let R : ℝ → ℝ := fun v => -2 * a - v
  have hR : Measurable R := measurable_const.sub measurable_id
  have hreflect : μ.map R = μ := by
    change ((Q.restrict {f | M h f > a}).map (B h)).map (fun v : ℝ => -2 * a - v) =
      (Q.restrict {f | M h f > a}).map (B h)
    exact reflect_map_eq (h := h) ha
  have h1 : μ A = μ (R ⁻¹' A) := by
    have h := congrArg (fun ν : Measure ℝ => ν A) hreflect
    rw [Measure.map_apply hR hA] at h
    exact h.symm
  have hsub : R ⁻¹' A ⊆ Iio (-a) := by
    intro v hv
    have hgt : -a < -2 * a - v := hAsub hv
    show v < -a
    linarith
  have hpre : MeasurableSet (R ⁻¹' A) := hR hA
  have h2 : μ (R ⁻¹' A) =
      ∫⁻ v in R ⁻¹' A, ENNReal.ofReal (p (h : ℝ) (a + |v + a|)) ∂volume :=
    mu_Iio_eq (h := h) (a := a) hh (R ⁻¹' A) hpre hsub
  have h3 : (∫⁻ v in R ⁻¹' A, ENNReal.ofReal (p (h : ℝ) (a + |v + a|)) ∂volume) =
      ∫⁻ u in A, ENNReal.ofReal (p (h : ℝ) (a + |(-2 * a - u) + a|)) ∂volume := by
    have h := lintegral_reflect_preimage (a := a)
      (f := fun v : ℝ => ENNReal.ofReal (p (h : ℝ) (a + |v + a|))) hA
    exact h
  have h4 : (∫⁻ u in A, ENNReal.ofReal (p (h : ℝ) (a + |(-2 * a - u) + a|)) ∂volume) =
      ∫⁻ u in A, ENNReal.ofReal (p (h : ℝ) (a + |u + a|)) ∂volume := by
    apply setLIntegral_congr_fun hA
    intro u _
    exact congrArg ENNReal.ofReal (density_reflect_invariant (h : ℝ) a u)
  exact h1.trans (h2.trans (h3.trans h4))

private lemma lintegral_Iio_neg_comp {f : ℝ → ℝ≥0∞} (a : ℝ) :
    ∫⁻ v in Iio (-a), f (-v) ∂volume = ∫⁻ u in Ioi a, f u ∂volume := by
  classical
  rw [← lintegral_indicator measurableSet_Iio]
  calc ∫⁻ v, (Iio (-a)).indicator (fun v => f (-v)) v ∂volume
      = ∫⁻ v, (Ioi a).indicator f (-v) ∂volume := by
        congr 1
        funext v
        simp only [Set.indicator, Set.mem_Ioi]
        by_cases hv : v < -a
        · have hv' : a < -v := by linarith
          simp [hv, hv']
        · have hv' : ¬ a < -v := by linarith
          simp [hv, hv']
    _ = ∫⁻ v, (Ioi a).indicator f v ∂volume := by
        rw [lintegral_neg_eq_self]
    _ = ∫⁻ u in Ioi a, f u ∂volume := lintegral_indicator measurableSet_Ioi f

private lemma lintegral_Ioi_comp_add {f : ℝ → ℝ≥0∞} (a : ℝ) :
    ∫⁻ v in Ioi (-a), f (v + 2 * a) ∂volume = ∫⁻ u in Ioi a, f u ∂volume := by
  classical
  rw [← lintegral_indicator measurableSet_Ioi]
  calc ∫⁻ v, (Ioi (-a)).indicator (fun v => f (v + 2 * a)) v ∂volume
      = ∫⁻ v, (Ioi a).indicator f (v + 2 * a) ∂volume := by
        congr 1
        funext v
        simp only [Set.indicator, Set.mem_Ioi]
        by_cases hv : -a < v
        · have hv' : a < v + 2 * a := by linarith
          simp [hv, hv']
        · have hv' : ¬ a < v + 2 * a := by linarith
          simp [hv, hv']
    _ = ∫⁻ u, (Ioi a).indicator f u ∂volume :=
        lintegral_add_right_eq_self ((Ioi a).indicator f) (2 * a)
    _ = ∫⁻ u in Ioi a, f u ∂volume := lintegral_indicator measurableSet_Ioi f

private lemma lintegral_reflection_density (h a : ℝ) :
    ∫⁻ v, ENNReal.ofReal (p h (a + |v + a|)) ∂volume
      = 2 * ∫⁻ u in Ioi a, ENNReal.ofReal (p h u) ∂volume := by
  classical
  let g : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (p h (a + |v + a|))
  have hcompl : (Iio (-a))ᶜ = Ioi (-a) ∪ ({-a} : Set ℝ) := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_Iio, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro hv
      rcases lt_trichotomy v (-a) with hlt | heq | hgt
      · exact (hv hlt).elim
      · exact Or.inr heq
      · exact Or.inl hgt
    · rintro (hgt | heq)
      · exact not_lt.mpr hgt.le
      · rw [heq]
        exact lt_irrefl _
  have hdisj : Disjoint (Ioi (-a)) ({-a} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [Set.mem_Ioi, Set.mem_singleton_iff] at hv1 hv2
    linarith
  have hsing : ∫⁻ v in ({-a} : Set ℝ), g v ∂volume = 0 := by
    simp [g]
  have hsplit : ∫⁻ v, g v ∂volume
      = ∫⁻ v in Iio (-a), g v ∂volume + ∫⁻ v in Ioi (-a), g v ∂volume := by
    calc ∫⁻ v, g v ∂volume
        = ∫⁻ v in Iio (-a), g v ∂volume + ∫⁻ v in (Iio (-a))ᶜ, g v ∂volume :=
          (lintegral_add_compl g measurableSet_Iio).symm
      _ = ∫⁻ v in Iio (-a), g v ∂volume
            + (∫⁻ v in Ioi (-a), g v ∂volume + ∫⁻ v in {-a}, g v ∂volume) := by
          rw [hcompl, lintegral_union (measurableSet_singleton (-a)) hdisj]
      _ = ∫⁻ v in Iio (-a), g v ∂volume + ∫⁻ v in Ioi (-a), g v ∂volume := by
          rw [hsing, add_zero]
  have hIio : ∫⁻ v in Iio (-a), g v ∂volume = ∫⁻ u in Ioi a, ENNReal.ofReal (p h u) ∂volume := by
    calc ∫⁻ v in Iio (-a), g v ∂volume
        = ∫⁻ v in Iio (-a), ENNReal.ofReal (p h (-v)) ∂volume := by
          apply setLIntegral_congr_fun measurableSet_Iio
          intro v hv
          have hvlt : v < -a := hv
          have habs : a + |v + a| = -v := by
            rw [abs_of_neg (by linarith)]
            ring
          simp only [g, habs]
      _ = ∫⁻ u in Ioi a, ENNReal.ofReal (p h u) ∂volume :=
          lintegral_Iio_neg_comp (f := fun u => ENNReal.ofReal (p h u)) a
  have hIoi : ∫⁻ v in Ioi (-a), g v ∂volume = ∫⁻ u in Ioi a, ENNReal.ofReal (p h u) ∂volume := by
    calc ∫⁻ v in Ioi (-a), g v ∂volume
        = ∫⁻ v in Ioi (-a), ENNReal.ofReal (p h (v + 2 * a)) ∂volume := by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro v hv
          have hvgt : -a < v := hv
          have habs : a + |v + a| = v + 2 * a := by
            rw [abs_of_pos (by linarith)]
            ring
          simp only [g, habs]
      _ = ∫⁻ u in Ioi a, ENNReal.ofReal (p h u) ∂volume :=
          lintegral_Ioi_comp_add (f := fun u => ENNReal.ofReal (p h u)) a
  rw [hsplit, hIio, hIoi]
  rw [two_mul]

private lemma eval_B_singleton_eq_zero {h : ℝ≥0} (hh : 0 < h) (x : ℝ) :
    Q {f | B h f = x} = 0 := by
  have h := eval_B_eq_gaussian_density hh {x} (measurableSet_singleton x)
  simpa [Set.mem_singleton_iff] using h

/-- Reflection principle, measure form, for `a > 0`:
`(Q.restrict {M_h > a}).map B_h = volume.withDensity (v ↦ p_h(a + |v + a|))`. -/
theorem reflection_principle_pos {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 < a) :
    (Q.restrict {f | M h f > a}).map (B h) =
      volume.withDensity (fun v => ENNReal.ofReal (p (h : ℝ) (a + |v + a|))) := by
  set μ : Measure ℝ := (Q.restrict {f | M h f > a}).map (B h)
  set ν : Measure ℝ := volume.withDensity (fun v => ENNReal.ofReal (p (h : ℝ) (a + |v + a|)))
  let f : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (p (h : ℝ) (a + |v + a|))
  apply Measure.ext
  intro A hA
  have hA1 : MeasurableSet (A ∩ Iio (-a)) := hA.inter measurableSet_Iio
  have hA2 : MeasurableSet (A ∩ Ioi (-a)) := hA.inter measurableSet_Ioi
  have hA3 : MeasurableSet (A ∩ ({-a} : Set ℝ)) := hA.inter (measurableSet_singleton (-a))
  have hsplit : A = (A ∩ Iio (-a)) ∪ (A ∩ Ioi (-a)) ∪ (A ∩ {-a}) := by
    ext v
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi, mem_singleton_iff]
    constructor
    · intro hv
      rcases lt_trichotomy v (-a) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hv, hlt⟩)
      · exact Or.inr ⟨hv, heq⟩
      · exact Or.inl (Or.inr ⟨hv, hgt⟩)
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hdisj12 : Disjoint (A ∩ Iio (-a)) (A ∩ Ioi (-a)) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact (not_lt_of_gt hv2.2) hv1.2
  have hdisj123 : Disjoint ((A ∩ Iio (-a)) ∪ (A ∩ Ioi (-a))) (A ∩ {-a}) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have hv2eq : v = -a := hv2.2
    rcases hv1 with hv1 | hv1
    · rw [hv2eq] at hv1
      exact lt_irrefl _ hv1.2
    · rw [hv2eq] at hv1
      exact lt_irrefl _ hv1.2
  have hμA3 : μ (A ∩ {-a}) = 0 := by
    have hsub : (B h) ⁻¹' (A ∩ {-a}) ⊆ {f | B h f = -a} := by
      intro f hf
      have hmem : B h f ∈ A ∩ {-a} := hf
      simpa using hmem.2
    have hmap : μ (A ∩ {-a}) = Q ((B h) ⁻¹' (A ∩ {-a}) ∩ {f | M h f > a}) := by
      rw [Measure.map_apply (measurable_B h) hA3, Measure.restrict_apply (measurable_B h hA3)]
    apply le_antisymm
    · calc μ (A ∩ {-a})
          = Q ((B h) ⁻¹' (A ∩ {-a}) ∩ {f | M h f > a}) := hmap
        _ ≤ Q ((B h) ⁻¹' (A ∩ {-a})) := measure_mono Set.inter_subset_left
        _ ≤ Q {f | B h f = -a} := measure_mono hsub
        _ = 0 := eval_B_singleton_eq_zero hh (-a)
    · exact bot_le
  have hνA3 : ν (A ∩ {-a}) = 0 := by
    have hsing : ν ({-a} : Set ℝ) = 0 := by
      rw [show ν = volume.withDensity f from rfl, withDensity_apply _ (measurableSet_singleton (-a))]
      simp [f]
    exact measure_mono_null (Set.inter_subset_right) hsing
  have hμ_split : μ A = μ (A ∩ Iio (-a)) + μ (A ∩ Ioi (-a)) := by
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj123 hA3, measure_union hdisj12 hA2, add_assoc, hμA3, add_zero]
  have hν_split : ν A = ν (A ∩ Iio (-a)) + ν (A ∩ Ioi (-a)) := by
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj123 hA3, measure_union hdisj12 hA2, add_assoc, hνA3, add_zero]
  have hμ1 : μ (A ∩ Iio (-a)) =
      ∫⁻ v in A ∩ Iio (-a), f v ∂volume :=
    mu_Iio_eq (h := h) (a := a) hh (A ∩ Iio (-a)) hA1 Set.inter_subset_right
  have hμ2 : μ (A ∩ Ioi (-a)) =
      ∫⁻ v in A ∩ Ioi (-a), f v ∂volume :=
    mu_Ioi_eq (h := h) (a := a) hh ha (A ∩ Ioi (-a)) hA2 Set.inter_subset_right
  have hν1 : ν (A ∩ Iio (-a)) =
      ∫⁻ v in A ∩ Iio (-a), f v ∂volume := by
    rw [show ν = volume.withDensity f from rfl, withDensity_apply _ hA1]
  have hν2 : ν (A ∩ Ioi (-a)) =
      ∫⁻ v in A ∩ Ioi (-a), f v ∂volume := by
    rw [show ν = volume.withDensity f from rfl, withDensity_apply _ hA2]
  rw [hμ_split, hν_split, hμ1, hμ2, hν1, hν2]

private lemma p_eq_gaussianPDFReal {h : ℝ≥0} (hh : 0 < h) (u : ℝ) :
    p (h : ℝ) u = gaussianPDFReal 0 h u := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [p_eq hhR u]
  simp [gaussianPDFReal]

private lemma lintegral_Ioi_zero_eq_iSup {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in Ioi (0 : ℝ), f u ∂volume
      = ⨆ n : ℕ, ∫⁻ u in Ioi ((1 : ℝ) / (n + 1)), f u ∂volume := by
  have hset : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi ((1 : ℝ) / (n + 1)) := by
    ext u
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hu
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / u)
      refine ⟨n, ?_⟩
      have hu0 : 0 < u := hu
      have hdiv : 1 / u < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
      rw [div_lt_iff₀ hu0] at hdiv
      have hmul : 1 < u * ((n : ℝ) + 1) := by
        linarith [mul_comm u ((n : ℝ) + 1)]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hmul
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1) := one_div_pos.mpr (by positivity)
      linarith
  let g : ℕ → ℝ → ℝ≥0∞ := fun n u => (Ioi ((1 : ℝ) / (n + 1))).indicator f u
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    hf.indicator measurableSet_Ioi
  have hg_mono : Monotone g := by
    intro n m hnm u
    simp only [g, Set.indicator, Set.mem_Ioi, one_div]
    by_cases hu : ((n : ℝ) + 1)⁻¹ < u
    · have hle : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by
        apply inv_anti₀
        · positivity
        · exact_mod_cast Nat.succ_le_succ hnm
      have hu' : ((m : ℝ) + 1)⁻¹ < u := lt_of_le_of_lt hle hu
      simp [hu, hu']
    · simp [hu]
  have hsup : (fun u => (Ioi (0 : ℝ)).indicator f u) = ⨆ n, g n := by
    funext u
    by_cases hu : (0 : ℝ) < u
    · have hmem : u ∈ ⋃ n : ℕ, Ioi ((1 : ℝ) / (n + 1)) := by
        rw [← hset]
        exact hu
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      have hn' : ((n : ℝ) + 1)⁻¹ < u := by simpa [one_div] using hn
      have hsup_n : (⨆ m, g m u) = f u := by
        apply le_antisymm
        · apply iSup_le
          intro m
          by_cases hm : ((m : ℝ) + 1)⁻¹ < u
          · simp [g, Set.indicator, Set.mem_Ioi, one_div, hm]
          · simp [g, Set.indicator, Set.mem_Ioi, one_div, hm]
        · exact le_iSup_of_le n (by simp [g, Set.indicator, Set.mem_Ioi, one_div, hn'])
      simp [Set.indicator, hu, hsup_n]
    · have hnone : ∀ n : ℕ, ¬ ((n : ℝ) + 1)⁻¹ < u := by
        intro n hn
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hnpos
        linarith
      simp [Set.indicator, hu, g, Set.mem_Ioi, one_div, hnone]
  rw [hset]
  have hmeas_union : MeasurableSet (⋃ n : ℕ, Ioi ((1 : ℝ) / (n + 1))) :=
    MeasurableSet.iUnion fun n => measurableSet_Ioi
  calc ∫⁻ u in ⋃ n : ℕ, Ioi ((1 : ℝ) / ((n : ℝ) + 1)), f u ∂volume
      = ∫⁻ u, (⋃ n : ℕ, Ioi ((1 : ℝ) / ((n : ℝ) + 1))).indicator f u ∂volume :=
        (lintegral_indicator hmeas_union f).symm
    _ = ∫⁻ u, ⨆ n : ℕ, g n u ∂volume := by
        rw [show (⋃ n : ℕ, Ioi ((1 : ℝ) / ((n : ℝ) + 1))) = Ioi 0 from hset.symm, hsup]
        congr 1
        funext u
        exact iSup_apply
    _ = ⨆ n : ℕ, ∫⁻ u, g n u ∂volume := lintegral_iSup hg_meas hg_mono
    _ = ⨆ n : ℕ, ∫⁻ u in Ioi ((1 : ℝ) / ((n : ℝ) + 1)), f u ∂volume := by
        apply iSup_congr
        intro n
        exact lintegral_indicator measurableSet_Ioi f

private lemma lintegral_Ioi_zero_density {h : ℝ≥0} (hh : 0 < h) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (p (h : ℝ) u) ∂volume = 1 / 2 := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hhne : h ≠ 0 := ne_of_gt hh
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (p (h : ℝ) u)
  have htot : ∫⁻ u, f u ∂volume = 1 := by
    rw [← lintegral_gaussianPDFReal_eq_one 0 hhne]
    congr 1
    funext u
    simp only [f, p_eq_gaussianPDFReal hh u]
  have hsing : ∫⁻ u in ({(0 : ℝ)} : Set ℝ), f u ∂volume = 0 := by
    simp [f]
  have hcompl : (Iio (0 : ℝ))ᶜ = Ioi (0 : ℝ) ∪ ({(0 : ℝ)} : Set ℝ) := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_Iio, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro hu
      rcases lt_trichotomy u 0 with hlt | heq | hgt
      · exact (hu hlt).elim
      · exact Or.inr heq
      · exact Or.inl hgt
    · rintro (hgt | heq)
      · exact not_lt.mpr hgt.le
      · rw [heq]
        exact lt_irrefl _
  have hdisj : Disjoint (Ioi (0 : ℝ)) ({(0 : ℝ)} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_Ioi, Set.mem_singleton_iff] at hu1 hu2
    linarith
  have hsplit : ∫⁻ u, f u ∂volume
      = ∫⁻ u in Iio (0 : ℝ), f u ∂volume + ∫⁻ u in Ioi (0 : ℝ), f u ∂volume := by
    calc ∫⁻ u, f u ∂volume
        = ∫⁻ u in Iio (0 : ℝ), f u ∂volume + ∫⁻ u in (Iio (0 : ℝ))ᶜ, f u ∂volume :=
          (lintegral_add_compl f measurableSet_Iio).symm
      _ = ∫⁻ u in Iio (0 : ℝ), f u ∂volume
            + (∫⁻ u in Ioi (0 : ℝ), f u ∂volume + ∫⁻ u in {0}, f u ∂volume) := by
          rw [hcompl, lintegral_union (measurableSet_singleton 0) hdisj]
      _ = ∫⁻ u in Iio (0 : ℝ), f u ∂volume + ∫⁻ u in Ioi (0 : ℝ), f u ∂volume := by
          rw [hsing, add_zero]
  have hneg : ∫⁻ u in Iio (0 : ℝ), f u ∂volume = ∫⁻ u in Ioi (0 : ℝ), f u ∂volume := by
    have h1 : ∫⁻ u in Iio (0 : ℝ), f u ∂volume = ∫⁻ u in Iio (-0 : ℝ), f (-u) ∂volume := by
      rw [show (-0 : ℝ) = 0 by ring]
      apply setLIntegral_congr_fun measurableSet_Iio
      intro u _
      simp only [f]
      congr 1
      exact (p_even hhR u).symm
    rw [h1]
    exact lintegral_Iio_neg_comp (f := f) 0
  have htwo : (2 : ℝ≥0∞) * ∫⁻ u in Ioi (0 : ℝ), f u ∂volume = 1 := by
    rw [← htot, hsplit, hneg, two_mul]
  have hhalf : ∫⁻ u in Ioi (0 : ℝ), f u ∂volume = (2 : ℝ≥0∞)⁻¹ := by
    calc ∫⁻ u in Ioi (0 : ℝ), f u ∂volume
        = ((2 : ℝ≥0∞)⁻¹ * 2) * ∫⁻ u in Ioi (0 : ℝ), f u ∂volume := by
          rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ∫⁻ u in Ioi (0 : ℝ), f u ∂volume) := by ring
      _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [htwo]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [mul_one]
  rw [hhalf]
  norm_num

private lemma Q_M_pos_eq_one {h : ℝ≥0} (hh : 0 < h) :
    Q {f | M h f > 0} = 1 := by
  let S : ℕ → Set DLoc := fun n => {f | M h f > (1 : ℝ) / (n + 1)}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_lt measurable_const (measurable_M h)
  have hS_mono : Monotone S := by
    intro n m hnm f hf
    simp only [S, Set.mem_ofPred_eq] at hf ⊢
    have hle : (1 : ℝ) / (m + 1) ≤ 1 / (n + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.succ_le_succ hnm
    linarith
  have hset : {f | M h f > 0} = ⋃ n : ℕ, S n := by
    ext f
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / M h f)
      refine ⟨n, ?_⟩
      have hxpos : 0 < M h f := hx
      have hdiv : 1 / M h f < (n : ℝ) + 1 := lt_of_lt_of_le hn (by linarith)
      rw [div_lt_iff₀ hxpos] at hdiv
      change (1 : ℝ) / ((n : ℝ) + 1) < M h f
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      rw [mul_comm (M h f) ((n : ℝ) + 1)]
      exact hdiv
    · rintro ⟨n, hn⟩
      have hpos : 0 < (1 : ℝ) / (n + 1) := by positivity
      linarith
  have hQn : ∀ n, Q (S n) =
      2 * ∫⁻ u in Ioi ((1 : ℝ) / (n + 1)), ENNReal.ofReal (p (h : ℝ) u) ∂volume := by
    intro n
    have ha : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    have hlaw := reflection_principle_pos (h := h) hh ha
    have huniv := congrArg (fun ν : Measure ℝ => ν Set.univ) hlaw
    rw [Measure.map_apply (measurable_B h) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at huniv
    calc Q (S n)
        = (volume.withDensity (fun v => ENNReal.ofReal
            (p (h : ℝ) ((1 : ℝ) / (n + 1) + |v + (1 : ℝ) / (n + 1)|)))) Set.univ := huniv
      _ = ∫⁻ v, ENNReal.ofReal (p (h : ℝ) ((1 : ℝ) / (n + 1) + |v + (1 : ℝ) / (n + 1)|)) ∂volume := by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = 2 * ∫⁻ u in Ioi ((1 : ℝ) / (n + 1)), ENNReal.ofReal (p (h : ℝ) u) ∂volume :=
          lintegral_reflection_density (h : ℝ) ((1 : ℝ) / (n + 1))
  rw [hset, hS_mono.measure_iUnion]
  simp_rw [hQn]
  rw [← ENNReal.mul_iSup]
  have hmeas_f : Measurable (fun u : ℝ => ENNReal.ofReal (p (h : ℝ) u)) :=
    ENNReal.measurable_ofReal.comp (measurable_p (h : ℝ))
  have hcont : (⨆ n : ℕ, ∫⁻ u in Ioi ((1 : ℝ) / (n + 1)), ENNReal.ofReal (p (h : ℝ) u) ∂volume)
      = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (p (h : ℝ) u) ∂volume :=
    (lintegral_Ioi_zero_eq_iSup hmeas_f).symm
  rw [hcont, lintegral_Ioi_zero_density hh, one_div]
  exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)

/-- Reflection principle at `a = 0`: since `M_h > 0` almost surely, the restriction is the whole
law of `B_h`, which is the Gaussian density `p_h(|v|) = p_h(v)`. -/
theorem reflection_principle_zero {h : ℝ≥0} (hh : 0 < h) :
    (Q.restrict {f | M h f > 0}).map (B h) =
      volume.withDensity (fun v => ENNReal.ofReal (p (h : ℝ) (0 + |v + 0|))) := by
  have hQ0 := Q_M_pos_eq_one hh
  have hmeasS : MeasurableSet {f : DLoc | M h f > 0} :=
    measurableSet_lt measurable_const (measurable_M h)
  have hrestrict : Q.restrict {f | M h f > 0} = Q := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    rw [show {a : DLoc | a ∉ {f : DLoc | M h f > 0}} = ({f : DLoc | M h f > 0})ᶜ from rfl]
    rw [measure_compl hmeasS (by rw [hQ0]; simp), hQ0]
    simp
  rw [hrestrict]
  have hne : h ≠ 0 := ne_of_gt hh
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [(hasLaw_eval_B h).map_eq, gaussianReal_of_var_ne_zero 0 hne]
  congr 1
  funext v
  rw [gaussianPDF, ← p_eq_gaussianPDFReal hh v]
  congr 1
  simp only [zero_add, add_zero]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
  · rw [abs_of_nonpos hv, p_even hhR v]

/-- The reflection principle (R): for every `a ≥ 0` and Borel `A`,
`Q {M_h > a, B_h ∈ A} = ∫_A p_h(a + |v + a|) dv`. -/
theorem reflection_principle {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) :
    (Q.restrict {f | M h f > a}).map (B h) =
      volume.withDensity (fun v => ENNReal.ofReal (p (h : ℝ) (a + |v + a|))) := by
  rcases ha.eq_or_lt with rfl | hapos
  · exact reflection_principle_zero hh
  · exact reflection_principle_pos hh hapos

/-- The reflection principle in `lintegral` form: for every `a ≥ 0` and every measurable
`F : ℝ → ℝ≥0∞`,
`∫⁻ f ∈ {M_h > a}, F(B_h f) = ∫⁻ v, p_h(a + |v + a|) F(v) dv`. -/
theorem lintegral_reflection_principle {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ f in {f | M h f > a}, F (B h f) ∂Q
      = ∫⁻ v, ENNReal.ofReal (p (h : ℝ) (a + |v + a|)) * F v ∂volume := by
  have hmap := reflection_principle (h := h) hh ha
  have hdensity : Measurable (fun v : ℝ => ENNReal.ofReal (p (h : ℝ) (a + |v + a|))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine (measurable_p (h : ℝ)).comp ?_
    exact measurable_const.add (continuous_abs.measurable.comp (measurable_id.add measurable_const))
  rw [← lintegral_map hF (measurable_B h), hmap]
  exact lintegral_withDensity_eq_lintegral_mul volume hdensity hF

/-! ## The one-dimensional Gaussian derivative integral -/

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
  rw [p_eq hh v]
  ring

private lemma tendsto_p_add_atTop {h v : ℝ} (hh : 0 < h) :
    Tendsto (fun m : ℝ => p h (v + 2 * m)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun m : ℝ => v + 2 * m) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((b - v) / 2)] with m hm
    linarith
  have hsq : Tendsto (fun m : ℝ => (v + 2 * m) ^ 2) atTop atTop := by
    simpa [sq] using hlin.atTop_mul_atTop₀ hlin
  have hneg : Tendsto (fun m : ℝ => -(v + 2 * m) ^ 2 / (2 * h)) atTop atBot := by
    have hC : -(1 / (2 * h)) < 0 := by
      have hpos : (0 : ℝ) < 1 / (2 * h) := by positivity
      linarith
    have hT := Filter.Tendsto.neg_mul_atTop (C := -(1 / (2 * h))) hC
      (tendsto_const_nhds (x := -(1 / (2 * h)))) hsq
    have hfun : (fun m : ℝ => -(1 / (2 * h)) * (v + 2 * m) ^ 2) =
        fun m : ℝ => -(v + 2 * m) ^ 2 / (2 * h) := by
      funext m; ring
    rwa [hfun] at hT
  have hexp : Tendsto (fun m : ℝ => exp (-(v + 2 * m) ^ 2 / (2 * h))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp hneg
  have hfun : (fun m : ℝ => p h (v + 2 * m)) =
      fun m : ℝ => (√(2 * π * h))⁻¹ * exp (-(v + 2 * m) ^ 2 / (2 * h)) := by
    funext m; exact p_eq hh (v + 2 * m)
  rw [hfun]
  simpa using hexp.const_mul (√(2 * π * h))⁻¹

private lemma hasDerivAt_neg_p_comp_add {h v : ℝ} (hh : 0 < h) (m : ℝ) :
    HasDerivAt (fun x : ℝ => -p h (v + 2 * x)) (k h (v + 2 * m)) m := by
  have hlin : HasDerivAt (fun x : ℝ => v + 2 * x) 2 m := by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 m := by
      simpa using (hasDerivAt_id m).const_mul (2 : ℝ)
    have h := (hasDerivAt_const m v).add h2
    convert h using 1
    norm_num
  have hcomp := (hasDerivAt_p hh (v + 2 * m)).comp m hlin
  have hneg := hcomp.neg
  convert hneg using 1
  · funext x; rfl
  · unfold k; ring

private lemma lintegral_k_comp_add {h : ℝ} (hh : 0 < h) {c v : ℝ} (hc : 0 ≤ v + 2 * c) :
    ∫⁻ m in Ioi c, ENNReal.ofReal (k h (v + 2 * m)) ∂volume
      = ENNReal.ofReal (p h (v + 2 * c)) := by
  have hderiv : ∀ m ∈ Ici c, HasDerivAt (fun x : ℝ => -p h (v + 2 * x))
      (k h (v + 2 * m)) m := fun m _ => hasDerivAt_neg_p_comp_add hh m
  have hnonneg : ∀ m ∈ Ioi c, 0 ≤ k h (v + 2 * m) := by
    intro m hm
    apply k_nonneg hh
    have hcm : c < m := hm
    linarith
  have hlim : Tendsto (fun m : ℝ => -p h (v + 2 * m)) atTop (𝓝 0) := by
    simpa using (tendsto_p_add_atTop (h := h) (v := v) hh).neg
  have hint : IntegrableOn (fun m : ℝ => k h (v + 2 * m)) (Ioi c) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim
  have hreal : ∫ m in Ioi c, k h (v + 2 * m) = p h (v + 2 * c) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun m : ℝ => -p h (v + 2 * m))
      (f' := fun m : ℝ => k h (v + 2 * m))
      (a := c) (m := 0) hderiv hint hlim
    simpa using h
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioi c)] (fun m : ℝ => k h (v + 2 * m)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
    exact hnonneg m hm
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg_ae, hreal]

/-! ## The joint density of `(M_h, B_h)` and `(M_h, B_h + M_h)` -/

/-- Candidate joint density of `(M_h, B_h)` on `ℝ × ℝ`, with `(m, v)` coordinates:
`k_h(v + 2m)` on `{0 < m, 0 < v + m}`. -/
private noncomputable def rho (h : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 + q.1}).withDensity
    (fun q => ENNReal.ofReal (k h (q.2 + 2 * q.1)))

private lemma add_two_max (a v : ℝ) :
    v + 2 * max a (-v) = a + |v + a| := by
  rcases le_total (-a) v with hv | hv
  · have hmax : max a (-v) = a := max_eq_left (by linarith)
    rw [hmax, abs_of_nonneg (by linarith)]
    ring
  · have hmax : max a (-v) = -v := max_eq_right (by linarith)
    rw [hmax, abs_of_nonpos (by linarith)]
    ring

private lemma rho_rectangle {h : ℝ} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) {A : Set ℝ}
    (hA : MeasurableSet A) :
    rho h (Ioi a ×ˢ A)
      = ∫⁻ v in A, ENNReal.ofReal (p h (a + |v + a|)) ∂volume := by
  classical
  let S : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 + q.1}
  let g : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (k h (q.2 + 2 * q.1))
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_fst).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_snd.add measurable_fst))
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ((measurable_k h).comp ?_)
    exact measurable_snd.add (measurable_fst.const_mul 2)
  have hB : MeasurableSet (Ioi a ×ˢ A) := measurableSet_Ioi.prod hA
  have hT_eq : (Ioi a ×ˢ A) ∩ S = {q : ℝ × ℝ | max a (-q.2) < q.1 ∧ q.2 ∈ A} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, _, hqsum⟩
      exact ⟨max_lt_iff.mpr ⟨hq1, by linarith⟩, hq2⟩
    · rintro ⟨hmax, hq2⟩
      obtain ⟨hq1, hneg⟩ := max_lt_iff.mp hmax
      have hqsum : 0 < q.2 + q.1 := by linarith
      have hq1pos : 0 < q.1 := lt_of_le_of_lt ha hq1
      exact ⟨⟨hq1, hq2⟩, hq1pos, hqsum⟩
  have hmax_meas : Measurable (fun q : ℝ × ℝ => max a (-q.2)) :=
    measurable_const.max measurable_snd.neg
  have hS' : MeasurableSet {q : ℝ × ℝ | max a (-q.2) < q.1 ∧ q.2 ∈ A} :=
    (measurableSet_lt hmax_meas measurable_fst).inter (hA.preimage measurable_snd)
  have h1 : rho h (Ioi a ×ˢ A) = ∫⁻ q in (Ioi a ×ˢ A) ∩ S, g q ∂volume := by
    rw [rho, withDensity_apply _ hB, Measure.restrict_restrict hB]
  have h2 : ∫⁻ q in (Ioi a ×ˢ A) ∩ S, g q ∂volume
      = ∫⁻ v, ∫⁻ m, ({q : ℝ × ℝ | max a (-q.2) < q.1 ∧ q.2 ∈ A}).indicator g (m, v)
          ∂volume ∂volume := by
    rw [hT_eq, ← lintegral_indicator hS']
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod_symm' _ (hg.indicator hS')]
  have hinner : ∀ v : ℝ,
      ∫⁻ m, ({q : ℝ × ℝ | max a (-q.2) < q.1 ∧ q.2 ∈ A}).indicator g (m, v) ∂volume
        = if v ∈ A then ENNReal.ofReal (p h (a + |v + a|)) else 0 := by
    intro v
    by_cases hv : v ∈ A
    · have hfun : (fun m : ℝ =>
          ({q : ℝ × ℝ | max a (-q.2) < q.1 ∧ q.2 ∈ A}).indicator g (m, v))
          = (Ioi (max a (-v))).indicator (fun m => ENNReal.ofReal (k h (v + 2 * m))) := by
        funext m
        simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioi, g, hv, and_true]
      rw [hfun, lintegral_indicator measurableSet_Ioi]
      have hc : 0 ≤ v + 2 * max a (-v) := by
        rw [add_two_max a]
        positivity
      rw [lintegral_k_comp_add hh hc, add_two_max a]
      simp [hv]
    · have hfun : (fun m : ℝ =>
          ({q : ℝ × ℝ | max a (-q.2) < q.1 ∧ q.2 ∈ A}).indicator g (m, v)) = 0 := by
        funext m
        simp [Set.indicator, hv]
      rw [hfun, ite_eq_right hv]
      exact lintegral_zero_fun
  rw [h1, h2]
  calc ∫⁻ v, ∫⁻ m, ({q : ℝ × ℝ | max a (-q.2) < q.1 ∧ q.2 ∈ A}).indicator g (m, v)
        ∂volume ∂volume
      = ∫⁻ v, (if v ∈ A then ENNReal.ofReal (p h (a + |v + a|)) else 0) ∂volume := by
        apply lintegral_congr
        intro v
        exact hinner v
    _ = ∫⁻ v in A, ENNReal.ofReal (p h (a + |v + a|)) ∂volume :=
        lintegral_indicator hA _

private lemma lintegral_p_eq_one_real {h : ℝ} (hh : 0 < h) :
    ∫⁻ v, ENNReal.ofReal (p h v) ∂volume = 1 := by
  let hNN : ℝ≥0 := ⟨h, hh.le⟩
  have hhNN : 0 < hNN := hh
  have hhne : hNN ≠ 0 := ne_of_gt hhNN
  have hp : ∀ v : ℝ, p h v = gaussianPDFReal 0 hNN v := by
    intro v
    rw [p_eq hh v, gaussianPDFReal_def]
    change (√(2 * π * h))⁻¹ * exp (-v ^ 2 / (2 * h)) =
      (√(2 * π * h))⁻¹ * rexp (-(v - 0) ^ 2 / (2 * h))
    simp
  calc ∫⁻ v, ENNReal.ofReal (p h v) ∂volume
      = ∫⁻ v, ENNReal.ofReal (gaussianPDFReal 0 hNN v) ∂volume := by
        congr 1
        funext v
        rw [hp v]
    _ = 1 := lintegral_gaussianPDFReal_eq_one 0 hhne

private lemma rho_support_zero (h : ℝ) :
    rho h {q : ℝ × ℝ | q.1 ≤ 0} = 0 := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 + q.1}
  have hB : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 0} :=
    measurableSet_le measurable_fst (measurable_const (a := (0 : ℝ)))
  have hdisj : {q : ℝ × ℝ | q.1 ≤ 0} ∩ S = ∅ := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false, not_and]
    intro hq1 hq2
    linarith
  rw [rho, withDensity_apply _ hB, Measure.restrict_restrict hB, hdisj, Measure.restrict_empty,
    lintegral_zero_measure]

private lemma rho_univ_eq_one {h : ℝ} (hh : 0 < h) : rho h Set.univ = 1 := by
  have hsupp := rho_support_zero h
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 0} :=
    measurableSet_le measurable_fst (measurable_const (a := (0 : ℝ)))
  have hae : (Set.univ : Set (ℝ × ℝ)) =ᵐ[rho h] (Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have hnull : ∀ᵐ q ∂rho h, ¬ q ∈ {q : ℝ × ℝ | q.1 ≤ 0} := by
      rw [ae_iff]
      have hset : {q : ℝ × ℝ | ¬ ¬ q ∈ {q : ℝ × ℝ | q.1 ≤ 0}} =
          {q : ℝ × ℝ | q.1 ≤ 0} := by
        ext q
        simp only [Set.mem_ofPred_eq]
        tauto
      rw [hset]
      exact hsupp
    filter_upwards [hnull] with q hq
    have hq' : 0 < q.1 := by
      by_contra hle
      exact hq (by simpa using le_of_not_gt hle)
    simp [hq']
  rw [measure_congr hae, rho_rectangle hh le_rfl MeasurableSet.univ]
  have h1 : ∀ v : ℝ, ENNReal.ofReal (p h (0 + |v + 0|)) =
      ENNReal.ofReal (p h |v|) := by
    intro v; congr 1; ring_nf
  simp_rw [h1]
  have h2 : ∀ v : ℝ, ENNReal.ofReal (p h |v|) = ENNReal.ofReal (p h v) := by
    intro v
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, p_even hh v]
  simp_rw [h2]
  rw [setLIntegral_univ]
  exact lintegral_p_eq_one_real hh

private lemma map_pair_support {h : ℝ≥0} (hh : 0 < h) :
    (Q.map (fun f => (M h f, B h f))) {q : ℝ × ℝ | q.1 ≤ 0} = 0 := by
  have hQ0 := Q_M_pos_eq_one hh
  have hmeasS : MeasurableSet {f : DLoc | M h f > 0} :=
    measurableSet_lt measurable_const (measurable_M h)
  have hzero : Q {f : DLoc | M h f ≤ 0} = 0 := by
    have hcompl : {f : DLoc | M h f ≤ 0} = ({f : DLoc | M h f > 0})ᶜ := by
      ext f
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact not_lt.symm
    rw [hcompl, measure_compl hmeasS (by rw [hQ0]; simp), hQ0]
    simp
  have hmeas_pair : Measurable (fun f : DLoc => (M h f, B h f)) :=
    (measurable_M h).prodMk (measurable_B h)
  have hpre : (fun f : DLoc => (M h f, B h f)) ⁻¹' {q : ℝ × ℝ | q.1 ≤ 0} =
      {f | M h f ≤ 0} := by
    ext f
    simp
  rw [Measure.map_apply hmeas_pair
    (measurableSet_le measurable_fst (measurable_const (a := (0 : ℝ)))), hpre]
  exact hzero

private lemma map_pair_eq_rho_rectangle {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (Q.map (fun f => (M h f, B h f))) (Ioi a ×ˢ A) = rho (h : ℝ) (Ioi a ×ˢ A) := by
  have hmeas_pair : Measurable (fun f : DLoc => (M h f, B h f)) :=
    (measurable_M h).prodMk (measurable_B h)
  have hmap : (Q.map (fun f => (M h f, B h f))) (Ioi a ×ˢ A)
      = Q {f | M h f > a ∧ B h f ∈ A} := by
    rw [Measure.map_apply hmeas_pair (measurableSet_Ioi.prod hA)]
    congr 1
  rw [hmap]
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  calc Q {f | M h f > a ∧ B h f ∈ A}
      = ((Q.restrict {f | M h f > a}).map (B h)) A := by
        rw [Measure.map_apply (measurable_B h) hA, Measure.restrict_apply (measurable_B h hA)]
        congr 1
        ext f
        simp [Set.mem_inter_iff, and_comm]
    _ = (volume.withDensity (fun v => ENNReal.ofReal (p (h : ℝ) (a + |v + a|)))) A := by
        rw [reflection_principle hh ha]
    _ = ∫⁻ v in A, ENNReal.ofReal (p (h : ℝ) (a + |v + a|)) ∂volume := by
        rw [withDensity_apply _ hA]
    _ = rho (h : ℝ) (Ioi a ×ˢ A) := by
        rw [rho_rectangle hhR ha hA]

private lemma map_pair_eq_rho_rectangle_all {h : ℝ≥0} (hh : 0 < h) (a : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (Q.map (fun f => (M h f, B h f))) (Ioi a ×ˢ A) = rho (h : ℝ) (Ioi a ×ˢ A) := by
  by_cases ha : 0 ≤ a
  · exact map_pair_eq_rho_rectangle hh ha hA
  · have hlt : a < 0 := lt_of_not_ge ha
    let μ := Q.map (fun f => (M h f, B h f))
    have hμzero : μ {q : ℝ × ℝ | q.1 ≤ 0} = 0 := map_pair_support hh
    have hρzero : rho (h : ℝ) {q : ℝ × ℝ | q.1 ≤ 0} = 0 := rho_support_zero (h : ℝ)
    have hμ_ae : (Ioi a ×ˢ A) =ᵐ[μ] (Ioi (0 : ℝ) ×ˢ A) := by
      have hnull : ∀ᵐ q ∂μ, ¬ q ∈ {q : ℝ × ℝ | q.1 ≤ 0} := by
        rw [ae_iff]
        have hset : {q : ℝ × ℝ | ¬ ¬ q ∈ {q : ℝ × ℝ | q.1 ≤ 0}} =
            {q : ℝ × ℝ | q.1 ≤ 0} := by
          ext q
          simp only [Set.mem_ofPred_eq]
          tauto
        rw [hset]
        exact hμzero
      filter_upwards [hnull] with q hq
      have hq' : 0 < q.1 := by
        by_contra hle
        exact hq (by simpa using le_of_not_gt hle)
      simp only [Set.mem_prod, Set.mem_Ioi]
      apply propext
      constructor
      · rintro ⟨_, hA'⟩
        exact ⟨hq', hA'⟩
      · rintro ⟨_, hA'⟩
        exact ⟨lt_trans hlt hq', hA'⟩
    have hρ_ae : (Ioi a ×ˢ A) =ᵐ[rho (h : ℝ)] (Ioi (0 : ℝ) ×ˢ A) := by
      have hnull : ∀ᵐ q ∂rho (h : ℝ), ¬ q ∈ {q : ℝ × ℝ | q.1 ≤ 0} := by
        rw [ae_iff]
        have hset : {q : ℝ × ℝ | ¬ ¬ q ∈ {q : ℝ × ℝ | q.1 ≤ 0}} =
            {q : ℝ × ℝ | q.1 ≤ 0} := by
          ext q
          simp only [Set.mem_ofPred_eq]
          tauto
        rw [hset]
        exact hρzero
      filter_upwards [hnull] with q hq
      have hq' : 0 < q.1 := by
        by_contra hle
        exact hq (by simpa using le_of_not_gt hle)
      simp only [Set.mem_prod, Set.mem_Ioi]
      apply propext
      constructor
      · rintro ⟨_, hA'⟩
        exact ⟨hq', hA'⟩
      · rintro ⟨_, hA'⟩
        exact ⟨lt_trans hlt hq', hA'⟩
    calc μ (Ioi a ×ˢ A) = μ (Ioi (0 : ℝ) ×ˢ A) := measure_congr hμ_ae
      _ = rho (h : ℝ) (Ioi (0 : ℝ) ×ˢ A) := map_pair_eq_rho_rectangle hh le_rfl hA
      _ = rho (h : ℝ) (Ioi a ×ˢ A) := (measure_congr hρ_ae).symm

private lemma map_pair_eq_rho {h : ℝ≥0} (hh : 0 < h) :
    Q.map (fun f => (M h f, B h f)) = rho (h : ℝ) := by
  let μ := Q.map (fun f => (M h f, B h f))
  let C : Set (Set (ℝ × ℝ)) := insert Set.univ
    {s : Set (ℝ × ℝ) | ∃ a : ℝ, ∃ A : Set ℝ, MeasurableSet A ∧ s = Ioi a ×ˢ A}
  have hC_pi : IsPiSystem C := by
    intro s1 hs1 s2 hs2 _
    rcases hs1 with rfl | ⟨a1, A1, hA1, rfl⟩
    · rcases hs2 with rfl | ⟨a2, A2, hA2, rfl⟩
      · simp [C]
      · rw [Set.univ_inter]
        exact mem_insert_of_mem Set.univ ⟨a2, A2, hA2, rfl⟩
    · rcases hs2 with rfl | ⟨a2, A2, hA2, rfl⟩
      · rw [Set.inter_univ]
        exact mem_insert_of_mem Set.univ ⟨a1, A1, hA1, rfl⟩
      · refine mem_insert_of_mem Set.univ ⟨max a1 a2, A1 ∩ A2, hA1.inter hA2, ?_⟩
        ext q
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi]
        constructor
        · rintro ⟨⟨h1, hA1'⟩, h2, hA2'⟩
          exact ⟨max_lt_iff.mpr ⟨h1, h2⟩, hA1', hA2'⟩
        · rintro ⟨hmax, hA1', hA2'⟩
          obtain ⟨h1, h2⟩ := max_lt_iff.mp hmax
          exact ⟨⟨h1, hA1'⟩, h2, hA2'⟩
  have hC_le : MeasurableSpace.generateFrom C ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) := by
    apply MeasurableSpace.generateFrom_le
    intro s hs
    rcases hs with rfl | ⟨a, A, hA, rfl⟩
    · exact MeasurableSet.univ
    · exact measurableSet_Ioi.prod hA
  have hborel : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (range (Ioi : ℝ → Set ℝ)) :=
    (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioi ℝ)
  have hfst : Measurable[MeasurableSpace.generateFrom C] (Prod.fst : ℝ × ℝ → ℝ) := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ) ≤ _
    rw [hborel, MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨t, ⟨a, rfl⟩, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (mem_insert_of_mem _ ⟨a, Set.univ, MeasurableSet.univ, by ext q; simp⟩)
  have hsnd : Measurable[MeasurableSpace.generateFrom C] (Prod.snd : ℝ × ℝ → ℝ) := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace ℝ) ≤ _
    rw [hborel, MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨t, ⟨a, rfl⟩, rfl⟩
    have hset : (Prod.snd ⁻¹' Ioi a : Set (ℝ × ℝ)) = Set.univ ×ˢ (Ioi a : Set ℝ) := by
      ext q; simp
    rw [hset]
    have heq : (Set.univ ×ˢ (Ioi a : Set ℝ)) =
        ⋃ n : ℕ, (Ioi (-(n : ℝ)) ×ˢ (Ioi a : Set ℝ)) := by
      ext q
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_Ioi]
      constructor
      · intro hq
        obtain ⟨n, hn⟩ := exists_nat_gt (-q.1)
        exact ⟨n, by linarith, hq⟩
      · rintro ⟨n, _, hq⟩
        exact hq
    rw [heq]
    apply MeasurableSet.iUnion
    intro n
    exact MeasurableSpace.measurableSet_generateFrom
      (mem_insert_of_mem _ ⟨-(n : ℝ), Ioi a, measurableSet_Ioi, rfl⟩)
  have hC_gen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change (inferInstance : MeasurableSpace ℝ).prod (inferInstance : MeasurableSpace ℝ) ≤ _
      rw [MeasurableSpace.prod]
      exact sup_le (measurable_iff_comap_le.mp hfst) (measurable_iff_comap_le.mp hsnd)
    · exact hC_le
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hC_gen hC_pi
  · ext q
    simp
  · intro n
    exact Set.mem_insert _ _
  · intro n
    simp
  · intro s hs
    rcases hs with rfl | ⟨a, A, hA, rfl⟩
    · have hμ1 : μ Set.univ = 1 := by simp [μ]
      have hρ1 : rho (h : ℝ) Set.univ = 1 := rho_univ_eq_one (by exact_mod_cast hh)
      rw [hμ1, hρ1]
    · exact map_pair_eq_rho_rectangle_all hh a hA

/-- Push-forward of `rho h` by the shear `(m, v) ↦ (m, v + m)` (i.e. `d = v + m`). -/
private lemma lintegral_rho_shift {h : ℝ} {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ q, F q.1 (q.2 + q.1) ∂rho h
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k h (m + d)) * F m d := by
  let S : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 + q.1}
  let g : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (k h (q.2 + 2 * q.1))
  let G : ℝ × ℝ → ℝ≥0∞ := fun q => F q.1 (q.2 + q.1)
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_fst).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_snd.add measurable_fst))
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ((measurable_k h).comp ?_)
    exact measurable_snd.add (measurable_fst.const_mul 2)
  have hG : Measurable G :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add measurable_fst))
  have hSG : Measurable (S.indicator (fun q => g q * G q)) :=
    (hg.mul hG).indicator hS
  rw [rho, lintegral_withDensity_eq_lintegral_mul _ hg hG]
  change ∫⁻ q in S, g q * G q ∂volume
    = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k h (m + d)) * F m d
  rw [← lintegral_indicator hS]
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ hSG.aemeasurable]
  have hinner : ∀ m : ℝ,
      ∫⁻ v, S.indicator (fun q => g q * G q) (m, v) ∂volume
        = if 0 < m then ∫⁻ d in Ioi (0 : ℝ),
            ENNReal.ofReal (k h (m + d)) * F m d else 0 := by
    intro m
    by_cases hm : 0 < m
    · have hfun : (fun v : ℝ => S.indicator (fun q => g q * G q) (m, v))
          = (Ioi (-m)).indicator (fun v => ENNReal.ofReal (k h (v + 2 * m)) * F m (v + m)) := by
        funext v
        simp only [S, g, G, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioi, hm, true_and]
        by_cases hv : 0 < v + m
        · have hv' : -m < v := by linarith
          simp [hv, hv']
        · have hv' : ¬ -m < v := by linarith
          simp [hv, hv']
      rw [hfun, ite_eq_left hm]
      have hfun2 : (Ioi (-m)).indicator (fun v => ENNReal.ofReal (k h (v + 2 * m)) * F m (v + m))
          = fun v => (Ioi (0 : ℝ)).indicator
              (fun d => ENNReal.ofReal (k h (d + m)) * F m d) (v + m) := by
        funext v
        simp only [Set.indicator, Set.mem_Ioi]
        by_cases hv : 0 < v + m
        · have hv' : -m < v := by linarith
          have harg : v + 2 * m = (v + m) + m := by ring
          simp [hv, hv', harg]
        · have hv' : ¬ -m < v := by linarith
          simp [hv, hv']
      rw [hfun2, lintegral_add_right_eq_self _ m, lintegral_indicator measurableSet_Ioi]
      congr 1
      funext d
      rw [add_comm]
    · have hfun : (fun v : ℝ => S.indicator (fun q => g q * G q) (m, v)) = 0 := by
        funext v
        simp only [S, g, G, Set.indicator, Set.mem_ofPred_eq]
        have hnot : ¬ (0 < m ∧ 0 < v + m) := fun hcon => hm hcon.1
        simp [hnot]
      rw [hfun, ite_eq_right hm]
      exact lintegral_zero_fun
  simp_rw [hinner]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  simp [Set.indicator]

/-- **Joint density of the minimum and the terminal drawup** (J): for every `h > 0` and every
nonnegative measurable `F`, `(M_h, B_h + M_h)` has density `k_h(m + d)` on `(0, ∞)²`. -/
theorem joint_density_min_drawup {h : ℝ≥0} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ f, F (M h f) (B h f + M h f) ∂Q)
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (h : ℝ) (m + d)) * F m d := by
  have hmeas_pair : Measurable (fun f : DLoc => (M h f, B h f)) :=
    (measurable_M h).prodMk (measurable_B h)
  have hF_pair : Measurable (fun q : ℝ × ℝ => F q.1 (q.2 + q.1)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add measurable_fst))
  calc ∫⁻ f, F (M h f) (B h f + M h f) ∂Q
      = ∫⁻ q, F q.1 (q.2 + q.1) ∂(Q.map (fun f => (M h f, B h f))) :=
        (lintegral_map hF_pair hmeas_pair).symm
    _ = ∫⁻ q, F q.1 (q.2 + q.1) ∂rho (h : ℝ) := by rw [map_pair_eq_rho hh]
    _ = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (h : ℝ) (m + d)) * F m d :=
        lintegral_rho_shift hF

/-- The joint density in the `(R_h, M_h)` coordinates matching `pitman_one_step_zero`. -/
theorem joint_density_radius_min {h : ℝ≥0} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ f, F (R h f) (M h f) ∂Q)
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (h : ℝ) (m + d)) * F (m + d) m := by
  have hF' : Measurable (Function.uncurry (fun m d : ℝ => F (m + d) m)) := by
    exact hF.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)
  have hJ := joint_density_min_drawup (h := h) hh (F := fun m d => F (m + d) m) hF'
  have hR : ∀ f : DLoc, R h f = M h f + (B h f + M h f) := by
    intro f
    rw [R]
    ring
  have hL : (∫⁻ f, F (R h f) (M h f) ∂Q) =
      ∫⁻ f, F (M h f + (B h f + M h f)) (M h f) ∂Q := by
    apply lintegral_congr
    intro f
    rw [hR f]
  rw [hL]
  exact hJ

/-- Real-time form of `joint_density_min_drawup`. -/
theorem joint_density_min_drawup_real {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ f, F (M h.toNNReal f) (B h.toNNReal f + M h.toNNReal f) ∂Q)
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k h (m + d)) * F m d := by
  have hNN : (0 : ℝ≥0) < h.toNNReal := Real.toNNReal_pos.mpr hh
  have hcoe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh.le
  have hJ := joint_density_min_drawup (h := h.toNNReal) hNN hF
  simpa [hcoe] using hJ

/-- Real-time form of `joint_density_radius_min`. -/
theorem joint_density_radius_min_real {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ f, F (R h.toNNReal f) (M h.toNNReal f) ∂Q)
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k h (m + d)) * F (m + d) m := by
  have hNN : (0 : ℝ≥0) < h.toNNReal := Real.toNNReal_pos.mpr hh
  have hcoe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh.le
  have hJ := joint_density_radius_min (h := h.toNNReal) hNN hF
  simpa [hcoe] using hJ

/-! ## Conditional form given the past at a fixed time -/

/-- The σ-algebra of the future Brownian increment process after time `s`. -/
@[instance_reducible]
private noncomputable def futureSigma (s : ℝ≥0) : MeasurableSpace DLoc :=
  MeasurableSpace.comap (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) inferInstance

private lemma futureSigma_le (s : ℝ≥0) : futureSigma s ≤ DLoc.instMeasurableSpace := by
  have hg_meas : Measurable (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) := by
    rw [measurable_pi_iff]
    intro u
    exact (measurable_B (s + u)).sub (measurable_B s)
  exact measurable_iff_comap_le.mp hg_meas

private lemma lintegral_indep_filtration_futureSigma {s : ℝ≥0}
    {α : Type*} [MeasurableSpace α] {G : DLoc → α}
    (hG : Measurable[futureSigma s] G)
    {A : Set DLoc} (hA : MeasurableSet[DLoc.filtration s] A) {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ f in A, F (G f) ∂Q = Q A * ∫⁻ f, F (G f) ∂Q := by
  have hG' : Measurable G := hG.mono (futureSigma_le s) le_rfl
  have hind : Indep (DLoc.filtration s) (futureSigma s) Q := indep_filtration_B_shift s
  have hmap : (Q.restrict A).map G = Q A • (Q.map G) := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hG' hB, Measure.restrict_apply (hG' hB)]
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hG' hB]
    have h := hind A (G ⁻¹' B) hA (hG hB)
    rw [ae_dirac_eq] at h
    simpa [Kernel.const_apply, Set.inter_comm] using h
  calc ∫⁻ f in A, F (G f) ∂Q
      = ∫⁻ f, F (G f) ∂(Q.restrict A) := rfl
    _ = ∫⁻ y, F y ∂((Q.restrict A).map G) := (lintegral_map hF hG').symm
    _ = ∫⁻ y, F y ∂(Q A • (Q.map G)) := by rw [hmap]
    _ = Q A * ∫⁻ y, F y ∂(Q.map G) := by rw [lintegral_smul_measure, smul_eq_mul]
    _ = Q A * ∫⁻ f, F (G f) ∂Q := by rw [lintegral_map hF hG']

private lemma measurable_shift_eval_futureSigma (s : ℝ≥0) (u : ℝ≥0) :
    Measurable[futureSigma s] (fun f : DLoc => DLoc.eval u (DLoc.shift s f)) := by
  have hfun : (fun f : DLoc => DLoc.eval u (DLoc.shift s f)) =
      fun f => Real.sqrt 2 * (B (s + u) f - B s f) := by
    funext f
    simp only [DLoc.shift, DLoc.eval, B, Subtype.coe_mk]
    rw [← sub_div, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  rw [hfun]
  have hfuture : Measurable[futureSigma s]
      (fun f : DLoc => fun v : ℝ≥0 => B (s + v) f - B s f) :=
    comap_measurable _
  exact measurable_const.mul ((measurable_pi_apply u).comp hfuture)

private lemma measurable_shift_futureSigma (s : ℝ≥0) :
    Measurable[futureSigma s] (DLoc.shift s) := by
  rw [measurable_iff_comap_le]
  change (⨆ u : ℝ≥0, MeasurableSpace.comap (DLoc.eval u) inferInstance).comap (DLoc.shift s) ≤
    futureSigma s
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_shift_eval_futureSigma s u)

private lemma measurable_shift_M_futureSigma (s : ℝ≥0) (h : ℝ≥0) :
    Measurable[futureSigma s] (fun f : DLoc => M h (DLoc.shift s f)) :=
  (measurable_M h).comp (measurable_shift_futureSigma s)

private lemma measurable_shift_B_futureSigma (s : ℝ≥0) (h : ℝ≥0) :
    Measurable[futureSigma s] (fun f : DLoc => B h (DLoc.shift s f)) :=
  (measurable_B h).comp (measurable_shift_futureSigma s)

/-- Conditional form of (J) given the past at a fixed time `s`: the future pair
`(M_h ∘ shift s, (B_h + M_h) ∘ shift s)` is independent of `DLoc.filtration s` and has the
unconditional law of `(M_h, B_h + M_h)`. -/
theorem lintegral_shift_joint_density {s : ℝ≥0} {h : ℝ≥0} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {A : Set DLoc} (hA : MeasurableSet[DLoc.filtration s] A) :
    (∫⁻ f in A, F (M h (DLoc.shift s f))
        (B h (DLoc.shift s f) + M h (DLoc.shift s f)) ∂Q)
      = Q A * (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (h : ℝ) (m + d)) * F m d) := by
  let G : DLoc → ℝ × ℝ := fun f =>
    (M h (DLoc.shift s f), B h (DLoc.shift s f) + M h (DLoc.shift s f))
  have hG : Measurable[futureSigma s] G :=
    (measurable_shift_M_futureSigma s h).prodMk
      ((measurable_shift_B_futureSigma s h).add (measurable_shift_M_futureSigma s h))
  have hind_int := lintegral_indep_filtration_futureSigma hG hA hF
  have hshift_law : Q.map (DLoc.shift s) = Q := by
    simpa [Q] using map_shift_stableLocalLaw (θ := 2) (by norm_num) s
  have hmeas_shift : Measurable (DLoc.shift s) := DLoc.measurable_shift_fixed s
  have hmeas_G0 : Measurable (fun f : DLoc => (M h f, B h f + M h f)) :=
    (measurable_M h).prodMk ((measurable_B h).add (measurable_M h))
  have hUncond : (∫⁻ f, Function.uncurry F (G f) ∂Q)
      = ∫⁻ f, F (M h f) (B h f + M h f) ∂Q := by
    calc ∫⁻ f, Function.uncurry F (G f) ∂Q
        = ∫⁻ f, (fun y : ℝ × ℝ => F y.1 y.2) ((fun f : DLoc => (M h f, B h f + M h f))
            (DLoc.shift s f)) ∂Q := rfl
      _ = ∫⁻ y, (fun y : ℝ × ℝ => F y.1 y.2) y
            ∂(Q.map ((fun f : DLoc => (M h f, B h f + M h f)) ∘ DLoc.shift s)) := by
          exact (lintegral_map (f := fun y : ℝ × ℝ => F y.1 y.2)
            (g := (fun f : DLoc => (M h f, B h f + M h f)) ∘ DLoc.shift s)
            hF (hmeas_G0.comp hmeas_shift)).symm
      _ = ∫⁻ y, (fun y : ℝ × ℝ => F y.1 y.2) y
            ∂((Q.map (DLoc.shift s)).map (fun f : DLoc => (M h f, B h f + M h f))) := by
          rw [Measure.map_map hmeas_G0 hmeas_shift]
      _ = ∫⁻ f, F (M h f) (B h f + M h f) ∂Q := by
          rw [hshift_law]
          exact lintegral_map hF hmeas_G0
  change (∫⁻ f in A, Function.uncurry F (G f) ∂Q) =
    Q A * (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
      ENNReal.ofReal (k (h : ℝ) (m + d)) * F m d)
  rw [hind_int]
  congr 1
  rw [hUncond, joint_density_min_drawup hh hF]

/-- Real-time conditional form of (J) given the past at a fixed time `s`. -/
theorem lintegral_shift_joint_density_real {s : ℝ≥0} {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {A : Set DLoc} (hA : MeasurableSet[DLoc.filtration s] A) :
    (∫⁻ f in A, F (M h.toNNReal (DLoc.shift s f))
        (B h.toNNReal (DLoc.shift s f) + M h.toNNReal (DLoc.shift s f)) ∂Q)
      = Q A * (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k h (m + d)) * F m d) := by
  have hNN : (0 : ℝ≥0) < h.toNNReal := Real.toNNReal_pos.mpr hh
  have hcoe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh.le
  have hJ := lintegral_shift_joint_density (s := s) (h := h.toNNReal) hNN hF hA
  simpa [hcoe] using hJ

end AdditiveCoalescentCoupling.Pitman
