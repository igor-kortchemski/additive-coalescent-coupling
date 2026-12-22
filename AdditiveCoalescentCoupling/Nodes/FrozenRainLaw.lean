module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Nodes.TripleCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.SourceCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.SourcePullback
public import BGW.Fragmentation.BrownianMarkedCutsAuxRain
public import BGW.Fragmentation.BrownianMarkedCutsAuxLaw
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Freezing the geometric rain law (1.1/L2)

For a Brownian cut-rain source, the law of the slab configurations `Q = P.map points` carries
independent Poisson slab measures.  Freezing the coding marks at a deterministic dense sequence
`frozenTimes` therefore gives the same Poisson random measure law for the geometric rain as any
fixed coding sequence with dense sampled span, by uniqueness of Poisson random measures with
intrinsic length-time intensity.

Main results:
* `FrozenRainLaw.rainLaw_eq_frozenTimes` (and `..._of_isSlabLaw`): the (L2) measure-law equality
  `Q.map (rainMeasure e x ·) = Q.map (rainMeasure e frozenTimes ·)`;
* `FrozenRainLaw.observation_law_eq_frozenTimes` and
  `FrozenRainLaw.source_observation_law_eq_fresh`: the law of the observation `O_z(v)` equals
  that for an independent fresh probe `w` with the frozen dense rain;
* `FrozenRainLaw.frozenRain_jointLaw_eq` and
  `FrozenRainLaw.frozenRain_jointLaw_eq_source`: the fixed-codomain joint-law equality
  `(e, v, w, O_{e,v,p}(v), O_{e,v,p}(w), O_{e,v,p}(d))`
  `=^d (e, v, w, O_{e,d,p}(v), O_{e,d,p}(w), O_{e,d,p}(d))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Fragmentation BGW.Fragmentation.MarkedPoissonCuts BGW.MetricMeasure BGW.Probability
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

namespace FrozenRainLaw

/-- A fixed deterministic dense sequence of coding times, used to freeze the geometric rain. -/
noncomputable def frozenTimes : ℕ → I := TopologicalSpace.denseSeq I

/-- The deterministic sequence `frozenTimes` has dense range. -/
theorem denseRange_frozenTimes : DenseRange frozenTimes := by
  simpa only [frozenTimes] using TopologicalSpace.denseRange_denseSeq (α := I)

/-- A sequence with dense range gives dense sampled spans for every continuous code. -/
theorem dense_sampledSpan_of_denseRange (e : C(I, ℝ)) {x : ℕ → I} (hx : DenseRange x) :
    Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e x i)) := by
  have hpos : DenseRange (fun i => codedMarks e x (i + 1)) := by
    simpa only [codedMarks_succ, Function.comp_def] using
      (Coding.projection_surjective (codedExcursion e)).denseRange.comp hx
        (Coding.continuous_projection (codedExcursion e))
  apply hpos.mono
  rintro y ⟨i, rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i + 1, ?_⟩
  exact sample_mem_span (fun j : Fin (i + 2) => codedMarks e x j) (Fin.last (i + 1))

/-- The sampled spans of `frozenTimes` are dense for every continuous code. -/
theorem dense_sampledSpan_frozenTimes (e : C(I, ℝ)) :
    Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e frozenTimes i)) :=
  dense_sampledSpan_of_denseRange e denseRange_frozenTimes

/-- The slab-law assumptions needed to freeze the geometric rain: each slab measure is a
Poisson random measure with intensity `slabIntensity`, and the slab configurations are
independent. -/
structure IsSlabLaw (Q : Measure (RainSlab → FiniteSlab)) : Prop where
  probability : IsProbabilityMeasure Q
  prm : ∀ q, IsPoissonRandomMeasure Q (fun s => slabMeasures s q) slabIntensity
  indep : iIndepFun (fun q (s : RainSlab → FiniteSlab) => s q) Q

/-- The slab law `P.map points` of a Brownian cut-rain source is a slab law. -/
theorem IsSlabLaw.of_source {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    IsSlabLaw ((P : Measure Ω).map points) where
  probability := inferInstance
  prm q := by
    have hp : Measurable points := measurable_pi_iff.mpr hP.measurable_points
    have hξm : Measurable (fun s : RainSlab → FiniteSlab => slabMeasures s q) :=
      SourcePullback.measurable_slabMeasures q
    have hξ : IsPoissonRandomMeasure (P : Measure Ω)
        ((fun s : RainSlab → FiniteSlab => slabMeasures s q) ∘ points) slabIntensity :=
      SourcePullback.poisson_slabs_slabMeasures hP q
    have hcount : ∀ s : RainSlab → FiniteSlab, ∀ A : Set (ℝ≥0 × ℝ), MeasurableSet A →
        ∃ L : List (ℝ≥0 × ℝ), (slabMeasures s q).restrict A = (L.map Measure.dirac).sum := by
      intro s A hA
      exact SourcePullback.exists_restrict_list_dirac (List.ofFn (s q).2) hA
    exact prm_of_map hp hξm hξ hcount
  indep := by
    have hp : Measurable points := measurable_pi_iff.mpr hP.measurable_points
    exact iIndepFun_map hp (fun q => measurable_pi_apply q) (by
      simpa only [Function.comp_def] using hP.independent_slabs)

/-- Under a slab law, the geometric rain realized on any coding sequence with dense sampled span
is a Poisson random measure with the intrinsic length-time intensity. -/
theorem rainMeasure_isPoissonRandomMeasure_of_isSlabLaw
    {Q : Measure (RainSlab → FiniteSlab)} (hQ : IsSlabLaw Q)
    (e : C(I, ℝ)) (x : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e x i))) :
    IsPoissonRandomMeasure Q (fun s => rainMeasure e x s)
      (lebNN.prod (lengthMeasure (CRT e))) := by
  exact geometricRain_isPoissonRandomMeasure Q
    (Coding.fourPoint (codedExcursion e))
    (fun a b => (Coding.isRealTree (codedExcursion e) a b).1)
    (codedMarks e x) hdense id
    (fun s q => slabMeasures s q)
    (fun q => measurable_pi_apply q)
    (fun q => hQ.prm q)
    (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    hQ.indep

/-- Under a slab law, the geometric rain realized on any coding sequence with dense sampled span
is a Poisson random measure with the intrinsic length-time intensity. -/
theorem rainMeasure_isPoissonRandomMeasure_of_denseSpan {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (e₀ : C(I, ℝ)) (x : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e₀ x i))) :
    IsPoissonRandomMeasure ((P : Measure Ω).map points) (fun s => rainMeasure e₀ x s)
      (lebNN.prod (lengthMeasure (CRT e₀))) :=
  rainMeasure_isPoissonRandomMeasure_of_isSlabLaw (IsSlabLaw.of_source hP) e₀ x hdense

/-- Freezing the coding marks at `frozenTimes` preserves the law of the geometric rain, for any
slab law and any coding sequence with dense sampled span. -/
theorem rainLaw_eq_frozenTimes_of_isSlabLaw
    {Q : Measure (RainSlab → FiniteSlab)} (hQ : IsSlabLaw Q)
    (e : C(I, ℝ)) (x : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e x i))) :
    Q.map (fun s => rainMeasure e x s) =
      Q.map (fun s => rainMeasure e frozenTimes s) := by
  exact map_eq_of_isPoissonRandomMeasure_lengthMeasure
    (Coding.fourPoint (codedExcursion e))
    (fun a b => (Coding.isRealTree (codedExcursion e) a b).1)
    Q Q _ _
    (rainMeasure_isPoissonRandomMeasure_of_isSlabLaw hQ e x hdense)
    (rainMeasure_isPoissonRandomMeasure_of_isSlabLaw hQ e frozenTimes
      (dense_sampledSpan_frozenTimes e))

/-- L2: for a Brownian cut-rain source and a fixed code `e`, the law of the geometric rain
realized on any coding sequence `x` with dense sampled span equals the law realized on the
deterministic dense sequence `frozenTimes`. -/
theorem rainLaw_eq_frozenTimes {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (e₀ : C(I, ℝ)) (x : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e₀ x i))) :
    ((P : Measure Ω).map points).map (fun s => rainMeasure e₀ x s) =
      ((P : Measure Ω).map points).map (fun s => rainMeasure e₀ frozenTimes s) :=
  rainLaw_eq_frozenTimes_of_isSlabLaw (IsSlabLaw.of_source hP) e₀ x hdense

/-- For any measurable function of the geometric rain, freezing the coding marks preserves its
law under the source's slab law. -/
theorem map_comp_rainLaw_eq_frozenTimes_of_isSlabLaw
    {Q : Measure (RainSlab → FiniteSlab)} (hQ : IsSlabLaw Q)
    (e : C(I, ℝ)) (x : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e x i)))
    {α : Type*} [MeasurableSpace α]
    (Φ : Measure (ℝ≥0 × CRT e) → α) (hΦ : Measurable Φ) :
    Q.map (fun s => Φ (rainMeasure e x s)) =
      Q.map (fun s => Φ (rainMeasure e frozenTimes s)) := by
  have hx : Measurable (fun s => rainMeasure e x s) :=
    (rainMeasure_isPoissonRandomMeasure_of_isSlabLaw hQ e x hdense).measurable
  have hd : Measurable (fun s => rainMeasure e frozenTimes s) :=
    (rainMeasure_isPoissonRandomMeasure_of_isSlabLaw hQ e frozenTimes
      (dense_sampledSpan_frozenTimes e)).measurable
  calc
    Q.map (fun s => Φ (rainMeasure e x s))
        = (Q.map (fun s => rainMeasure e x s)).map Φ := by
            rw [Measure.map_map hΦ hx]
            rfl
    _ = (Q.map (fun s => rainMeasure e frozenTimes s)).map Φ := by
            rw [rainLaw_eq_frozenTimes_of_isSlabLaw hQ e x hdense]
    _ = Q.map (fun s => Φ (rainMeasure e frozenTimes s)) := by
            rw [Measure.map_map hΦ hd]
            rfl

/-- Measurability of the observation of a varying rain at a fixed probe sequence. -/
theorem measurable_observe_measure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : ℕ → X) :
    Measurable (fun R : Measure (ℝ≥0 × X) => observe R x) := by
  simp only [observe]
  apply Measurable.prodMk
  · exact measurable_const
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro q
    exact Measure.measurable_coe (measurableSet_Iic.prod (measurableSet_segment (x i) (x j)))

/-- Observation-level form of L2: at a fixed probe sequence, the law of the observation of the
source rain realized on `x` equals the law of the observation of the frozen dense rain. -/
theorem probeObs_law_eq_frozenTimes_of_isSlabLaw
    {Q : Measure (RainSlab → FiniteSlab)} (hQ : IsSlabLaw Q)
    (e : C(I, ℝ)) (x y : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e x i))) :
    Q.map (fun s => probeObs (e, x, s) y) =
      Q.map (fun s => probeObs (e, frozenTimes, s) y) := by
  have hΦ : Measurable (fun R : Measure (ℝ≥0 × CRT e) => observe R (crtMark e y)) :=
    measurable_observe_measure (crtMark e y)
  simpa only [probeObs] using
    (map_comp_rainLaw_eq_frozenTimes_of_isSlabLaw hQ e x hdense
      (fun R : Measure (ℝ≥0 × CRT e) => observe R (crtMark e y)) hΦ)

/-- Observation law equality for a source, at a fixed probe sequence. -/
theorem probeObs_law_eq_frozenTimes {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (e₀ : C(I, ℝ)) (x y : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e₀ x i))) :
    ((P : Measure Ω).map points).map (fun s => probeObs (e₀, x, s) y) =
      ((P : Measure Ω).map points).map (fun s => probeObs (e₀, frozenTimes, s) y) :=
  probeObs_law_eq_frozenTimes_of_isSlabLaw (IsSlabLaw.of_source hP) e₀ x y hdense


/-- Joint measurability of `probeObs` along a measurable family of source triples and probes. -/
theorem measurable_probeObs_comp {A : Type*} [MeasurableSpace A]
    {z : A → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)}
    {x : A → ℕ → I} (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun a => probeObs (z a) (x a)) :=
  measurable_probeObs.comp (hz.prodMk hx)

/-- The three probe observations of a source triple at `v`, `w` and `frozenTimes`. -/
noncomputable def probeTriple (z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab))
    (v w : ℕ → I) : Observation × Observation × Observation :=
  (probeObs z v, probeObs z w, probeObs z frozenTimes)

/-- Joint measurability of `probeTriple` along a measurable family of source triples and
probes. -/
theorem measurable_probeTriple_comp {A : Type*} [MeasurableSpace A]
    {z : A → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)}
    {v w : A → ℕ → I} (hz : Measurable z) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun a => probeTriple (z a) (v a) (w a)) :=
  (measurable_probeObs_comp hz hv).prodMk
    ((measurable_probeObs_comp hz hw).prodMk
      (measurable_probeObs_comp hz measurable_const))

/-- The three observations of a rain measure at `v`, `w` and `frozenTimes`. -/
noncomputable def observeTriple (e : C(I, ℝ)) (v w : ℕ → I)
    (R : Measure (ℝ≥0 × CRT e)) : Observation × Observation × Observation :=
  (observe R (crtMark e v), observe R (crtMark e w), observe R (crtMark e frozenTimes))

/-- Measurability of `observeTriple` in the rain measure. -/
theorem measurable_observeTriple (e : C(I, ℝ)) (v w : ℕ → I) :
    Measurable (observeTriple e v w) :=
  (measurable_observe_measure (crtMark e v)).prodMk
    ((measurable_observe_measure (crtMark e w)).prodMk
      (measurable_observe_measure (crtMark e frozenTimes)))

/-- Under a slab law, the law of the three observations of the source rain realized on `x` at
the probes `v`, `w`, `frozenTimes` equals that of the frozen dense rain. -/
theorem probeTriple_law_eq_frozenTimes_of_isSlabLaw
    {Q : Measure (RainSlab → FiniteSlab)} (hQ : IsSlabLaw Q)
    (e : C(I, ℝ)) (x v w : ℕ → I)
    (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e x i))) :
    Q.map (fun s => probeTriple (e, x, s) v w) =
      Q.map (fun s => probeTriple (e, frozenTimes, s) v w) := by
  simpa only [probeTriple, observeTriple, probeObs] using
    (map_comp_rainLaw_eq_frozenTimes_of_isSlabLaw hQ e x hdense
      (observeTriple e v w) (measurable_observeTriple e v w))

/-- Equality of laws of a random function with independent randomness, if the inner laws agree
almost surely in the first parameter. -/
private theorem map_prod_eq_of_ae_map_eq {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {μ : Measure A} {ν : Measure B}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F₁ F₂ : A → B → C}
    (hF₁ : Measurable (Function.uncurry F₁)) (hF₂ : Measurable (Function.uncurry F₂))
    (h : ∀ᵐ a ∂μ, ν.map (F₁ a) = ν.map (F₂ a)) :
    (μ.prod ν).map (fun p : A × B => (p.1, F₁ p.1 p.2)) =
      (μ.prod ν).map (fun p : A × B => (p.1, F₂ p.1 p.2)) := by
  have hG₁ : Measurable (fun p : A × B => (p.1, F₁ p.1 p.2)) := measurable_fst.prodMk hF₁
  have hG₂ : Measurable (fun p : A × B => (p.1, F₂ p.1 p.2)) := measurable_fst.prodMk hF₂
  apply Measure.ext_prod
  intro S T hS hT
  have hs₁ : MeasurableSet ((fun p : A × B => (p.1, F₁ p.1 p.2)) ⁻¹' (S ×ˢ T)) :=
    hG₁ (hS.prod hT)
  have hs₂ : MeasurableSet ((fun p : A × B => (p.1, F₂ p.1 p.2)) ⁻¹' (S ×ˢ T)) :=
    hG₂ (hS.prod hT)
  rw [Measure.map_apply hG₁ (hS.prod hT), Measure.map_apply hG₂ (hS.prod hT),
    Measure.prod_apply hs₁, Measure.prod_apply hs₂]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  by_cases haS : a ∈ S
  · have h1 : (Prod.mk a ⁻¹' ((fun p : A × B => (p.1, F₁ p.1 p.2)) ⁻¹' (S ×ˢ T))) =
        {b | F₁ a b ∈ T} := by
      ext b
      simp [haS]
    have h2 : (Prod.mk a ⁻¹' ((fun p : A × B => (p.1, F₂ p.1 p.2)) ⁻¹' (S ×ˢ T))) =
        {b | F₂ a b ∈ T} := by
      ext b
      simp [haS]
    have hF₁a : Measurable (F₁ a) := hF₁.comp (measurable_const.prodMk measurable_id)
    have hF₂a : Measurable (F₂ a) := hF₂.comp (measurable_const.prodMk measurable_id)
    rw [h1, h2]
    change ν (F₁ a ⁻¹' T) = ν (F₂ a ⁻¹' T)
    rw [← Measure.map_apply hF₁a hT, ← Measure.map_apply hF₂a hT, ha]
  · have h1 : (Prod.mk a ⁻¹' ((fun p : A × B => (p.1, F₁ p.1 p.2)) ⁻¹' (S ×ˢ T))) = ∅ := by
      ext b
      simp [haS]
    have h2 : (Prod.mk a ⁻¹' ((fun p : A × B => (p.1, F₂ p.1 p.2)) ⁻¹' (S ×ˢ T))) = ∅ := by
      ext b
      simp [haS]
    rw [h1, h2]

/-- The fixed-codomain joint-law equality of L2.  With `e ~ excursionLaw`, two independent fresh
uniform probes `v, w ~ probeLaw`, and a slab configuration `s ~ Q` independent of them, the joint
law of `(e, v, w)` and the three observations of the source rain at `v`, `w` and `frozenTimes`
equals the joint law with the frozen dense rain. -/
theorem frozenRain_jointLaw_eq {Q : Measure (RainSlab → FiniteSlab)} (hQ : IsSlabLaw Q) :
    let μ : Measure (C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab)) :=
      (excursionLaw : Measure C(I, ℝ)).prod
        ((probeLaw : Measure (ℕ → I)).prod
          ((probeLaw : Measure (ℕ → I)).prod Q))
    μ.map (fun z =>
      (z.1, z.2.1, z.2.2.1,
        probeObs (z.1, z.2.1, z.2.2.2) z.2.1,
        probeObs (z.1, z.2.1, z.2.2.2) z.2.2.1,
        probeObs (z.1, z.2.1, z.2.2.2) frozenTimes)) =
    μ.map (fun z =>
      (z.1, z.2.1, z.2.2.1,
        probeObs (z.1, frozenTimes, z.2.2.2) z.2.1,
        probeObs (z.1, frozenTimes, z.2.2.2) z.2.2.1,
        probeObs (z.1, frozenTimes, z.2.2.2) frozenTimes)) := by
  intro μ
  have : IsProbabilityMeasure Q := hQ.probability
  -- Stage 1: for fixed `e` and dense `x`, integrate the `Q`-law equality over the probe `w`.
  have hstage1 : ∀ (e : C(I, ℝ)) (x : ℕ → I),
      Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e x i)) →
      (probeLaw.prod Q).map
          (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
            (p.1, probeTriple (e, x, p.2) x p.1)) =
        (probeLaw.prod Q).map
          (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
            (p.1, probeTriple (e, frozenTimes, p.2) x p.1)) := by
    intro e x hdense
    refine map_prod_eq_of_ae_map_eq
      (μ := (probeLaw : Measure (ℕ → I))) (ν := Q)
      (F₁ := fun w s => probeTriple (e, x, s) x w)
      (F₂ := fun w s => probeTriple (e, frozenTimes, s) x w) ?_ ?_ ?_
    · have hz : Measurable (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
          (e, x, p.2)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_snd)
      have hv : Measurable (fun _ : (ℕ → I) × (RainSlab → FiniteSlab) => x) :=
        measurable_const
      have hw : Measurable (fun p : (ℕ → I) × (RainSlab → FiniteSlab) => p.1) :=
        measurable_fst
      exact measurable_probeTriple_comp hz hv hw
    · have hz : Measurable (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
          (e, frozenTimes, p.2)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_snd)
      have hv : Measurable (fun _ : (ℕ → I) × (RainSlab → FiniteSlab) => x) :=
        measurable_const
      have hw : Measurable (fun p : (ℕ → I) × (RainSlab → FiniteSlab) => p.1) :=
        measurable_fst
      exact measurable_probeTriple_comp hz hv hw
    · exact Filter.Eventually.of_forall fun w =>
        probeTriple_law_eq_frozenTimes_of_isSlabLaw hQ e x x w hdense
  -- Stage 2: integrate stage 1 over the retained probe `v ~ probeLaw`.
  have hstage2 : ∀ (e : C(I, ℝ)),
      (probeLaw.prod (probeLaw.prod Q)).map
          (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
            (p.1, (p.2.1, probeTriple (e, p.1, p.2.2) p.1 p.2.1))) =
        (probeLaw.prod (probeLaw.prod Q)).map
          (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
            (p.1, (p.2.1, probeTriple (e, frozenTimes, p.2.2) p.1 p.2.1))) := by
    intro e
    refine map_prod_eq_of_ae_map_eq
      (μ := (probeLaw : Measure (ℕ → I)))
      (ν := (probeLaw : Measure (ℕ → I)).prod Q)
      (F₁ := fun v b => (b.1, probeTriple (e, v, b.2) v b.1))
      (F₂ := fun v b => (b.1, probeTriple (e, frozenTimes, b.2) v b.1)) ?_ ?_ ?_
    · have hz : Measurable (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          (e, p.1, p.2.2)) :=
        measurable_const.prodMk (measurable_fst.prodMk measurable_snd.snd)
      have hv : Measurable (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          p.1) := measurable_fst
      have hw : Measurable (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          p.2.1) := measurable_snd.fst
      exact measurable_snd.fst.prodMk (measurable_probeTriple_comp hz hv hw)
    · have hz : Measurable (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          (e, frozenTimes, p.2.2)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_snd.snd)
      have hv : Measurable (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          p.1) := measurable_fst
      have hw : Measurable (fun p : (ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          p.2.1) := measurable_snd.fst
      exact measurable_snd.fst.prodMk (measurable_probeTriple_comp hz hv hw)
    · filter_upwards [ae_dense_codedSpan] with v hv
      exact hstage1 e v (hv e)
  -- Stage 3: integrate stage 2 over the excursion `e ~ excursionLaw`.
  refine map_prod_eq_of_ae_map_eq
    (μ := (excursionLaw : Measure C(I, ℝ)))
    (ν := (probeLaw : Measure (ℕ → I)).prod
      ((probeLaw : Measure (ℕ → I)).prod Q))
    (F₁ := fun e b => (b.1, (b.2.1, probeTriple (e, b.1, b.2.2) b.1 b.2.1)))
    (F₂ := fun e b => (b.1, (b.2.1, probeTriple (e, frozenTimes, b.2.2) b.1 b.2.1))) ?_ ?_ ?_
  · have hz : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab))) =>
          (p.1, p.2.1, p.2.2.2)) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
    have hv : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab))) =>
          p.2.1) := measurable_snd.fst
    have hw : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab))) =>
          p.2.2.1) := measurable_snd.snd.fst
    exact (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_probeTriple_comp hz hv hw)))
  · have hz : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab))) =>
          (p.1, frozenTimes, p.2.2.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd)
    have hv : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab))) =>
          p.2.1) := measurable_snd.fst
    have hw : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab))) =>
          p.2.2.1) := measurable_snd.snd.fst
    exact (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_probeTriple_comp hz hv hw)))
  · exact Filter.Eventually.of_forall fun e => hstage2 e


/-- The joint law of the source triple `(e, v, points)` is the product of the excursion law,
the uniform probe law, and the slab law. -/
theorem map_source_triple_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (fun ω => (e ω, v ω, points ω)) =
      (excursionLaw : Measure C(I, ℝ)).prod
        ((probeLaw : Measure (ℕ → I)).prod ((P : Measure Ω).map points)) := by
  have hmeasPts : Measurable (fun ω : Ω => ((e ω, v ω), points ω)) :=
    (hP.measurable_excursion.prodMk hP.measurable_times).prodMk
      (measurable_pi_iff.mpr hP.measurable_points)
  have hEv : (P : Measure Ω).map (fun ω => (e ω, v ω)) =
      (excursionLaw : Measure C(I, ℝ)).prod (probeLaw : Measure (ℕ → I)) := by
    rw [hP.independent_excursion_times.map_prod_eq_prod_map_map
      hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable]
    congr 1
    · exact hP.excursion_law.trans (congrArg (fun ν : ProbabilityMeasure C(I, ℝ) =>
        (ν : Measure C(I, ℝ))) StandardBrownianExcursion.law_eq_vervaatBridge.symm)
    · exact hP.time_law
  have hPts : (P : Measure Ω).map (fun ω => ((e ω, v ω), points ω)) =
      ((P : Measure Ω).map (fun ω => (e ω, v ω))).prod ((P : Measure Ω).map points) :=
    hP.independent_marks_slabs.map_prod_eq_prod_map_map
      (hP.measurable_excursion.prodMk hP.measurable_times).aemeasurable
      (measurable_pi_iff.mpr hP.measurable_points).aemeasurable
  calc
    (P : Measure Ω).map (fun ω => (e ω, v ω, points ω))
        = (P : Measure Ω).map (MeasurableEquiv.prodAssoc ∘
            fun ω => ((e ω, v ω), points ω)) := rfl
    _ = ((P : Measure Ω).map (fun ω => ((e ω, v ω), points ω))).map
          MeasurableEquiv.prodAssoc := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hmeasPts]
    _ = (((P : Measure Ω).map (fun ω => (e ω, v ω))).prod
          ((P : Measure Ω).map points)).map MeasurableEquiv.prodAssoc := by rw [hPts]
    _ = ((((excursionLaw : Measure C(I, ℝ)).prod (probeLaw : Measure (ℕ → I)))).prod
          ((P : Measure Ω).map points)).map MeasurableEquiv.prodAssoc := by rw [hEv]
    _ = (excursionLaw : Measure C(I, ℝ)).prod
          ((probeLaw : Measure (ℕ → I)).prod ((P : Measure Ω).map points)) :=
        Measure.prodAssoc_prod

/-- Under a source, adjoining an independent fresh uniform probe `w` gives the canonical
independent product law of `(e, v, w, points)`. -/
theorem source_prod_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ((P : Measure Ω).prod (probeLaw : Measure (ℕ → I))).map
      (fun z : Ω × (ℕ → I) => (e z.1, v z.1, z.2, points z.1)) =
      (excursionLaw : Measure C(I, ℝ)).prod
        ((probeLaw : Measure (ℕ → I)).prod
          ((probeLaw : Measure (ℕ → I)).prod ((P : Measure Ω).map points))) := by
  let Q : Measure (RainSlab → FiniteSlab) := (P : Measure Ω).map points
  let U : Measure (ℕ → I) := probeLaw
  let L : Measure C(I, ℝ) := excursionLaw
  have hTriple := map_source_triple_eq_prod hP
  have hmeasT : Measurable (fun ω : Ω => (e ω, v ω, points ω)) :=
    hP.measurable_excursion.prodMk (hP.measurable_times.prodMk
      (measurable_pi_iff.mpr hP.measurable_points))
  have h1 : ((P : Measure Ω).prod U).map
      (fun z : Ω × (ℕ → I) => ((e z.1, v z.1, points z.1), z.2)) =
      ((P : Measure Ω).map (fun ω => (e ω, v ω, points ω))).prod U := by
    change (Measure.map (Prod.map (fun ω => (e ω, v ω, points ω)) id)
        ((P : Measure Ω).prod U)) =
      (Measure.map (fun ω => (e ω, v ω, points ω)) (P : Measure Ω)).prod U
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (P : Measure Ω) U
        (f := fun ω => (e ω, v ω, points ω)) (g := id) hmeasT measurable_id).symm
  have hperm : (((L.prod (U.prod Q)).prod U)).map
      (fun x : (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) =>
        (x.1.1, x.1.2.1, x.2, x.1.2.2)) =
      L.prod (U.prod (U.prod Q)) := by
    -- Factor the permutation into associativity and a swap.
    let e1 : (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) ≃ᵐ
        C(I, ℝ) × ((ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) :=
      MeasurableEquiv.prodAssoc
    let e2 : (C(I, ℝ) × ((ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I)) ≃ᵐ
        C(I, ℝ) × ((ℕ → I) × ((RainSlab → FiniteSlab) × (ℕ → I))) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl C(I, ℝ))
        (MeasurableEquiv.prodAssoc (α := ℕ → I) (β := RainSlab → FiniteSlab) (γ := ℕ → I))
    let e3 : C(I, ℝ) × ((ℕ → I) × ((RainSlab → FiniteSlab) × (ℕ → I))) ≃ᵐ
        C(I, ℝ) × ((ℕ → I) × ((ℕ → I) × (RainSlab → FiniteSlab))) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl C(I, ℝ))
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℕ → I))
          (MeasurableEquiv.prodComm (α := RainSlab → FiniteSlab) (β := ℕ → I)))
    have hcomp : (fun x : (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) =>
        (x.1.1, x.1.2.1, x.2, x.1.2.2)) = e3 ∘ e2 ∘ e1 := by
      funext x
      rcases x with ⟨⟨e, ⟨v, p⟩⟩, w⟩
      rfl
    rw [hcomp]
    have mp1 : MeasurePreserving e1 ((L.prod (U.prod Q)).prod U)
        (L.prod ((U.prod Q).prod U)) :=
      measurePreserving_prodAssoc L (U.prod Q) U
    have mp2 : MeasurePreserving e2 (L.prod ((U.prod Q).prod U))
        (L.prod (U.prod (Q.prod U))) :=
      (MeasurePreserving.id L).prod (measurePreserving_prodAssoc U Q U)
    have mp3 : MeasurePreserving e3 (L.prod (U.prod (Q.prod U)))
        (L.prod (U.prod (U.prod Q))) := by
      refine (MeasurePreserving.id L).prod ((MeasurePreserving.id U).prod ?_)
      exact Measure.measurePreserving_swap (μ := Q) (ν := U)
    exact (mp3.comp (mp2.comp mp1)).map_eq
  calc
    ((P : Measure Ω).prod U).map
        (fun z : Ω × (ℕ → I) => (e z.1, v z.1, z.2, points z.1))
        = (((P : Measure Ω).prod U).map
            (fun z : Ω × (ℕ → I) => ((e z.1, v z.1, points z.1), z.2))).map
            (fun x : (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) =>
              (x.1.1, x.1.2.1, x.2, x.1.2.2)) := by
          rw [Measure.map_map]
          · rfl
          · exact measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
              (measurable_snd.prodMk measurable_fst.snd.snd))
          · exact (hmeasT.comp measurable_fst).prodMk measurable_snd
    _ = (((P : Measure Ω).map (fun ω => (e ω, v ω, points ω))).prod U).map
            (fun x : (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) =>
              (x.1.1, x.1.2.1, x.2, x.1.2.2)) := by rw [h1]
    _ = ((L.prod (U.prod Q)).prod U).map
            (fun x : (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) =>
              (x.1.1, x.1.2.1, x.2, x.1.2.2)) := by rw [hTriple]
    _ = L.prod (U.prod (U.prod Q)) := hperm


/-- Source-level fixed-codomain joint-law equality of L2.  Under a Brownian cut-rain source `P`,
adjoining an independent fresh uniform probe `w`, the joint law of `(e, v, w)` and the three
observations of the source rain at `v`, `w` and `frozenTimes` equals the joint law with the frozen
dense rain. -/
theorem frozenRain_jointLaw_eq_source {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ((P : Measure Ω).prod (probeLaw : Measure (ℕ → I))).map
      (fun z : Ω × (ℕ → I) =>
        (e z.1, v z.1, z.2,
          probeObs (e z.1, v z.1, points z.1) (v z.1),
          probeObs (e z.1, v z.1, points z.1) z.2,
          probeObs (e z.1, v z.1, points z.1) frozenTimes)) =
    ((P : Measure Ω).prod (probeLaw : Measure (ℕ → I))).map
      (fun z : Ω × (ℕ → I) =>
        (e z.1, v z.1, z.2,
          probeObs (e z.1, frozenTimes, points z.1) (v z.1),
          probeObs (e z.1, frozenTimes, points z.1) z.2,
          probeObs (e z.1, frozenTimes, points z.1) frozenTimes)) := by
  let Q : Measure (RainSlab → FiniteSlab) := (P : Measure Ω).map points
  let L : Measure C(I, ℝ) := excursionLaw
  let U : Measure (ℕ → I) := probeLaw
  let Θ : Ω × (ℕ → I) → C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) :=
    fun z => (e z.1, v z.1, z.2, points z.1)
  have hΘ : Measurable Θ := by
    have he : Measurable (fun z : Ω × (ℕ → I) => e z.1) :=
      hP.measurable_excursion.comp measurable_fst
    have hv : Measurable (fun z : Ω × (ℕ → I) => v z.1) :=
      hP.measurable_times.comp measurable_fst
    have hpt : Measurable (fun z : Ω × (ℕ → I) => points z.1) :=
      (measurable_pi_iff.mpr hP.measurable_points).comp measurable_fst
    exact he.prodMk (hv.prodMk (measurable_snd.prodMk hpt))
  have hlaw : ((P : Measure Ω).prod U).map Θ = L.prod (U.prod (U.prod Q)) :=
    source_prod_map_eq hP
  let Obs3 := Observation × Observation × Observation
  let Φ₁ : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) →
      C(I, ℝ) × (ℕ → I) × (ℕ → I) × Obs3 :=
    fun z => (z.1, z.2.1, z.2.2.1,
      probeObs (z.1, z.2.1, z.2.2.2) z.2.1,
      probeObs (z.1, z.2.1, z.2.2.2) z.2.2.1,
      probeObs (z.1, z.2.1, z.2.2.2) frozenTimes)
  let Φ₂ : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) →
      C(I, ℝ) × (ℕ → I) × (ℕ → I) × Obs3 :=
    fun z => (z.1, z.2.1, z.2.2.1,
      probeObs (z.1, frozenTimes, z.2.2.2) z.2.1,
      probeObs (z.1, frozenTimes, z.2.2.2) z.2.2.1,
      probeObs (z.1, frozenTimes, z.2.2.2) frozenTimes)
  have hsrc₁ : Measurable
      (fun z : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        (z.1, z.2.1, z.2.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have hsrc₂ : Measurable
      (fun z : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        (z.1, frozenTimes, z.2.2.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd)
  have hv : Measurable
      (fun z : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) => z.2.1) :=
    measurable_snd.fst
  have hw : Measurable
      (fun z : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) => z.2.2.1) :=
    measurable_snd.snd.fst
  have hΦ₁ : Measurable Φ₁ :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_probeTriple_comp hsrc₁ hv hw)))
  have hΦ₂ : Measurable Φ₂ :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_probeTriple_comp hsrc₂ hv hw)))
  have hΨ₁ : (fun z : Ω × (ℕ → I) =>
      (e z.1, v z.1, z.2,
        probeObs (e z.1, v z.1, points z.1) (v z.1),
        probeObs (e z.1, v z.1, points z.1) z.2,
        probeObs (e z.1, v z.1, points z.1) frozenTimes)) = Φ₁ ∘ Θ := by
    funext z
    rfl
  have hΨ₂ : (fun z : Ω × (ℕ → I) =>
      (e z.1, v z.1, z.2,
        probeObs (e z.1, frozenTimes, points z.1) (v z.1),
        probeObs (e z.1, frozenTimes, points z.1) z.2,
        probeObs (e z.1, frozenTimes, points z.1) frozenTimes)) = Φ₂ ∘ Θ := by
    funext z
    rfl
  rw [hΨ₁, hΨ₂]
  calc
    ((P : Measure Ω).prod U).map (Φ₁ ∘ Θ)
        = (((P : Measure Ω).prod U).map Θ).map Φ₁ := by
            rw [Measure.map_map hΦ₁ hΘ]
    _ = ((L.prod (U.prod (U.prod Q))).map Φ₁) := by rw [hlaw]
    _ = ((L.prod (U.prod (U.prod Q))).map Φ₂) := by
            simpa only [L, U, Q] using frozenRain_jointLaw_eq (IsSlabLaw.of_source hP)
    _ = (((P : Measure Ω).prod U).map Θ).map Φ₂ := by rw [hlaw]
    _ = ((P : Measure Ω).prod U).map (Φ₂ ∘ Θ) := by
            rw [Measure.map_map hΦ₂ hΘ]


/-- Observation law (L2): under `e ~ excursionLaw`, a probe `x ~ probeLaw`, and slab
configuration `s ~ Q` independent of them, the law of `(e, x, O_{e,x,s}(x))` equals the law of
`(e, x, O_{e,d,s}(x))` with the frozen dense rain.  Thus the source's retained observation has
the same law as the frozen dense rain observed at an independent fresh probe. -/
theorem observation_law_eq_frozenTimes {Q : Measure (RainSlab → FiniteSlab)} (hQ : IsSlabLaw Q) :
    ((excursionLaw : Measure C(I, ℝ)).prod
        ((probeLaw : Measure (ℕ → I)).prod Q)).map
      (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        (z.1, z.2.1, probeObs (z.1, z.2.1, z.2.2) z.2.1)) =
    ((excursionLaw : Measure C(I, ℝ)).prod
        ((probeLaw : Measure (ℕ → I)).prod Q)).map
      (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        (z.1, z.2.1, probeObs (z.1, frozenTimes, z.2.2) z.2.1)) := by
  have : IsProbabilityMeasure Q := hQ.probability
  have hstage : ∀ (e : C(I, ℝ)),
      (probeLaw.prod Q).map
          (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
            (p.1, probeObs (e, p.1, p.2) p.1)) =
        (probeLaw.prod Q).map
          (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
            (p.1, probeObs (e, frozenTimes, p.2) p.1)) := by
    intro e
    refine map_prod_eq_of_ae_map_eq
      (μ := (probeLaw : Measure (ℕ → I))) (ν := Q)
      (F₁ := fun x s => probeObs (e, x, s) x)
      (F₂ := fun x s => probeObs (e, frozenTimes, s) x) ?_ ?_ ?_
    · have hz : Measurable (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
          (e, p.1, p.2)) :=
        measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
      exact measurable_probeObs_comp hz measurable_fst
    · have hz : Measurable (fun p : (ℕ → I) × (RainSlab → FiniteSlab) =>
          (e, frozenTimes, p.2)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_snd)
      exact measurable_probeObs_comp hz measurable_fst
    · filter_upwards [ae_dense_codedSpan] with x hx
      exact probeObs_law_eq_frozenTimes_of_isSlabLaw hQ e x x (hx e)
  refine map_prod_eq_of_ae_map_eq
    (μ := (excursionLaw : Measure C(I, ℝ)))
    (ν := (probeLaw : Measure (ℕ → I)).prod Q)
    (F₁ := fun e b => (b.1, probeObs (e, b.1, b.2) b.1))
    (F₂ := fun e b => (b.1, probeObs (e, frozenTimes, b.2) b.1)) ?_ ?_ ?_
  · have hz : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          (p.1, p.2.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
    exact measurable_snd.fst.prodMk (measurable_probeObs_comp hz measurable_snd.fst)
  · have hz : Measurable
        (fun p : C(I, ℝ) × ((ℕ → I) × (RainSlab → FiniteSlab)) =>
          (p.1, frozenTimes, p.2.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd)
    exact measurable_snd.fst.prodMk (measurable_probeObs_comp hz measurable_snd.fst)
  · exact Filter.Eventually.of_forall fun e => hstage e


/-- Dropping an independent middle coordinate of a product measure, when that coordinate is a
probability measure. -/
private theorem map_prod_snd_prob {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} {ν : Measure B} {κ : Measure C}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    (μ.prod (ν.prod κ)).map (Prod.map id Prod.snd) = μ.prod κ := by
  rw [← Measure.map_prod_map μ (ν.prod κ) measurable_id measurable_snd,
    Measure.map_id, (measurePreserving_snd (μ := ν) (ν := κ)).map_eq]

/-- Source-level observation law (L2): the law of the source's retained observation
`(e, v, O_{e,v,p}(v))` equals the law of `(e, w, O_{e,d,p}(w))` with an independent fresh probe
`w ~ probeLaw` and the frozen dense rain. -/
theorem source_observation_law_eq_fresh {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (fun ω =>
      (e ω, v ω, probeObs (e ω, v ω, points ω) (v ω))) =
    ((P : Measure Ω).prod (probeLaw : Measure (ℕ → I))).map
      (fun z : Ω × (ℕ → I) =>
        (e z.1, z.2, probeObs (e z.1, frozenTimes, points z.1) z.2)) := by
  let Q : Measure (RainSlab → FiniteSlab) := (P : Measure Ω).map points
  let L : Measure C(I, ℝ) := excursionLaw
  let U : Measure (ℕ → I) := probeLaw
  let T : Ω → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) :=
    fun ω => (e ω, v ω, points ω)
  let Θ : Ω × (ℕ → I) → C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) :=
    fun z => (e z.1, v z.1, z.2, points z.1)
  let Φ₁ : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) →
      C(I, ℝ) × (ℕ → I) × Observation :=
    fun z => (z.1, z.2.1, probeObs z z.2.1)
  let Φ₂ : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) →
      C(I, ℝ) × (ℕ → I) × Observation :=
    fun z => (z.1, z.2.1, probeObs (z.1, frozenTimes, z.2.2) z.2.1)
  let Ξ : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) →
      C(I, ℝ) × (ℕ → I) × Observation :=
    fun z => (z.1, z.2.2.1, probeObs (z.1, frozenTimes, z.2.2.2) z.2.2.1)
  have hT : Measurable T :=
    hP.measurable_excursion.prodMk (hP.measurable_times.prodMk
      (measurable_pi_iff.mpr hP.measurable_points))
  have hΘ : Measurable Θ := by
    have he : Measurable (fun z : Ω × (ℕ → I) => e z.1) :=
      hP.measurable_excursion.comp measurable_fst
    have hv : Measurable (fun z : Ω × (ℕ → I) => v z.1) :=
      hP.measurable_times.comp measurable_fst
    have hpt : Measurable (fun z : Ω × (ℕ → I) => points z.1) :=
      (measurable_pi_iff.mpr hP.measurable_points).comp measurable_fst
    exact he.prodMk (hv.prodMk (measurable_snd.prodMk hpt))
  have hΦ₁ : Measurable Φ₁ := by
    have hprobe : Measurable (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        probeObs z z.2.1) :=
      measurable_probeObs_comp measurable_id measurable_snd.fst
    exact measurable_fst.prodMk (measurable_snd.fst.prodMk hprobe)
  have hΦ₂ : Measurable Φ₂ := by
    have hsrc : Measurable (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        (z.1, frozenTimes, z.2.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd)
    have hprobe : Measurable (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        probeObs (z.1, frozenTimes, z.2.2) z.2.1) :=
      measurable_probeObs_comp hsrc measurable_snd.fst
    exact measurable_fst.prodMk (measurable_snd.fst.prodMk hprobe)
  have hΞ : Measurable Ξ := by
    have hsrc : Measurable
        (fun z : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) =>
          (z.1, frozenTimes, z.2.2.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd)
    have hprobe : Measurable
        (fun z : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) =>
          probeObs (z.1, frozenTimes, z.2.2.2) z.2.2.1) :=
      measurable_probeObs_comp hsrc measurable_snd.snd.fst
    exact measurable_fst.prodMk (measurable_snd.snd.fst.prodMk hprobe)
  have hLHS : (P : Measure Ω).map (fun ω =>
      (e ω, v ω, probeObs (e ω, v ω, points ω) (v ω))) =
      ((P : Measure Ω).map T).map Φ₁ := by
    rw [Measure.map_map hΦ₁ hT]
    rfl
  have hRHS : ((P : Measure Ω).prod (probeLaw : Measure (ℕ → I))).map
      (fun z : Ω × (ℕ → I) =>
        (e z.1, z.2, probeObs (e z.1, frozenTimes, points z.1) z.2)) =
      (((P : Measure Ω).prod U).map Θ).map Ξ := by
    rw [Measure.map_map hΞ hΘ]
    rfl
  rw [hLHS, hRHS, map_source_triple_eq_prod hP, source_prod_map_eq hP]
  have hΞcomp : Ξ = Φ₂ ∘ (Prod.map (id : C(I, ℝ) → C(I, ℝ)) Prod.snd) := by
    funext z
    rcases z with ⟨e, vv, w, p⟩
    rfl
  rw [hΞcomp, ← Measure.map_map (f := Prod.map (id : C(I, ℝ) → C(I, ℝ)) Prod.snd) (g := Φ₂)
    hΦ₂ (measurable_id.prodMap measurable_snd), map_prod_snd_prob]
  simpa only [L, U, Q, Φ₁, Φ₂] using
    observation_law_eq_frozenTimes (IsSlabLaw.of_source hP)

end FrozenRainLaw

open FrozenRainLaw

end AdditiveCoalescentCoupling
