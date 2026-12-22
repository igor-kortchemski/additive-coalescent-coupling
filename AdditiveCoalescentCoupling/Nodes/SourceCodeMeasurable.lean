module

public import AdditiveCoalescentCoupling.Nodes.TripleCodeMeasurable
public import AdditiveCoalescentCoupling.Defs.Source
public import BGW.ContinuumTrees.Skeleton
public import BGW.Fragmentation.BrownianMarkedCuts
public import BGW.Fragmentation.BrownianMarkedCutsAuxRain
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Measurability of `sourceCode`

This file proves the three parts of B10b:

* B10b.1: for fixed source coordinates, the literal inner map `observe (rainMeasure e v p)` is
  measurable on `ℕ → CRT e`;
* B10b.2: `sourceCode e v p` is the pushforward of the i.i.d. uniform probe law by
  `probeObs (e, v, p)`, and hence is a probability measure;
* B10b.3: `(e, v, p) ↦ sourceCode e v p` is measurable for the Giry σ-algebra on measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

/-- The i.i.d. uniform probe law `U = volume^{⊗ℕ}` on coding times. -/
noncomputable def probeLaw : Measure (ℕ → I) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure I)

/-- The probe law is a probability measure. -/
instance sourceCodeMeasurable_probeLaw : IsProbabilityMeasure probeLaw := by
  unfold probeLaw
  infer_instance

/-- The observation of the source `z = (e, v, points)` on the probe marks coded by `w`. -/
noncomputable def probeObs (z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) (w : ℕ → I) :
    Observation :=
  observe (rainMeasure z.1 z.2.1 z.2.2) (crtMark z.1 w)

/-- At the source's own retained marks, the probe observation is its source triple code. -/
theorem probeObs_self (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    probeObs (e, v, points) v = sourceTripleCode e v points :=
  rfl

namespace SourceCodeMeasurable

open BGW.Fragmentation.BrownianCutDistanceLaw

/-- A finite list of Dirac masses has finite total mass on `univ`. -/
private theorem list_dirac_sum_univ_lt_top {Y : Type*} [MeasurableSpace Y] (L : List Y) :
    ((L.map Measure.dirac).sum) Set.univ < ∞ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨by simp, ih⟩

/-- The geometric rain is σ-finite for every slab configuration. -/
theorem sigmaFinite_rainMeasure (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) : SigmaFinite (rainMeasure e v points) := by
  obtain ⟨A, hAmeas, hAunion, hAfin⟩ :=
    exists_measurableCover_finite_geometricRainMeasure
      (Coding.fourPoint (codedExcursion e))
      (fun a b => (Coding.isRealTree (codedExcursion e) a b).1)
      (codedMarks e v)
  refine Measure.sigmaFinite_of_countable (S := Set.range A) (countable_range A) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    obtain ⟨marks, hmarks⟩ := hAfin points n
    rw [← Measure.restrict_apply_univ, hmarks]
    exact list_dirac_sum_univ_lt_top marks
  · rw [show (⋃₀ Set.range A) = ⋃ n, A n by simp]
    exact hAunion

/-- The rain count on a segment with arbitrary probe coding times is the library arc count. -/
theorem rainMeasure_segment_probe (e : C(I, ℝ)) (v w : ℕ → I)
    (points : RainSlab → FiniteSlab) (i j : ℕ) (q : ℚ≥0) :
    rainMeasure e v points
        (Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ RealTree.segment (crtMark e w i) (crtMark e w j)) =
      arcCount e v points (markTime w i) (markTime w j) (q : ℝ) := by
  congr 1
  change Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ
    RealTree.segment (codedMarks e w i) (codedMarks e w j) = _
  rw [← projection_markTime e w i, ← projection_markTime e w j]
  ext p
  simp only [arcStrip, mem_prod, mem_Iic, mem_ofPred_eq]
  norm_cast

end SourceCodeMeasurable

/-- B10b.1: the literal inner map `observe (rainMeasure e v points)` is measurable on
`ℕ → CRT e`. -/
theorem measurable_observe_rainMeasure (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) :
    Measurable (observe (rainMeasure e v points)) := by
  classical
  have nodeSigmaFiniteRain : SigmaFinite (rainMeasure e v points) :=
    SourceCodeMeasurable.sigmaFinite_rainMeasure e v points
  change Measurable (fun x : ℕ → CRT e => observe (rainMeasure e v points) x)
  simp only [observe]
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact continuous_dist.measurable.comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro q
    let c : ℝ≥0 := ((q : ℚ≥0) : ℝ≥0)
    let X := CRT e
    let s : Set ((X × X) × (ℝ≥0 × X)) :=
      {p | (p.2.1 : ℝ) ≤ (c : ℝ) ∧
        dist p.1.1 p.2.2 + dist p.2.2 p.1.2 = dist p.1.1 p.1.2}
    have hs : MeasurableSet s := by
      have h1 : Continuous (fun p : (X × X) × (ℝ≥0 × X) => (p.2.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      have h2 : Continuous (fun p : (X × X) × (ℝ≥0 × X) =>
          dist p.1.1 p.2.2 + dist p.2.2 p.1.2) :=
        (continuous_dist.comp (continuous_fst.fst.prodMk continuous_snd.snd)).add
          (continuous_dist.comp (continuous_snd.snd.prodMk continuous_fst.snd))
      have h3 : Continuous (fun p : (X × X) × (ℝ≥0 × X) =>
          dist p.1.1 p.1.2) :=
        continuous_dist.comp (continuous_fst.fst.prodMk continuous_fst.snd)
      exact (isClosed_le h1 continuous_const).measurableSet.inter
        (isClosed_eq h2 h3).measurableSet
    have ha : Measurable (fun a : X × X => (rainMeasure e v points) (Prod.mk a ⁻¹' s)) :=
      measurable_measure_prodMk_left hs
    have hcomp : Measurable (fun x : ℕ → X => (x i, x j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hfun : (fun x : ℕ → X => (rainMeasure e v points) (Prod.mk (x i, x j) ⁻¹' s))
        = (fun x : ℕ → X => (rainMeasure e v points)
            (Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ RealTree.segment (x i) (x j))) := by
      funext x
      apply congrArg (rainMeasure e v points)
      rfl
    rw [← hfun]
    simpa only [Function.comp_def] using ha.comp hcomp

/-- Joint measurability of the probe observation in the source and the probe coding times. -/
theorem measurable_probeObs : Measurable (Function.uncurry probeObs) := by
  change Measurable (fun p : (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I) =>
    probeObs p.1 p.2)
  simp only [probeObs, observe]
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    simp only [TripleCodeMeasurable.dist_crtMark]
    exact BGW.Fragmentation.BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
      (((continuous_const_smul (2 : ℝ)).measurable.comp
          (measurable_fst.comp measurable_fst)).prodMk
        (((BGW.Fragmentation.BrownianCutDistanceLaw.measurable_markTime i).comp measurable_snd).prodMk
          ((BGW.Fragmentation.BrownianCutDistanceLaw.measurable_markTime j).comp measurable_snd)))
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro q
    simp only [SourceCodeMeasurable.rainMeasure_segment_probe]
    exact BGW.Fragmentation.BrownianCutDistanceLaw.measurable_arcCount
      (measurable_fst.comp measurable_fst)
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
      (fun r =>
        (measurable_pi_apply r).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      ((BGW.Fragmentation.BrownianCutDistanceLaw.measurable_markTime i).comp measurable_snd)
      ((BGW.Fragmentation.BrownianCutDistanceLaw.measurable_markTime j).comp measurable_snd)
      measurable_const

namespace SourceCodeMeasurable

/-- Measurability of the probe observation at a fixed source. -/
theorem measurable_probeObs_apply
    (z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) :
    Measurable (probeObs z) := by
  exact measurable_probeObs.comp (measurable_const.prodMk measurable_id)

/-- The coding-mark map from i.i.d. uniform times is measurable. -/
private theorem measurable_crtMark (e : C(I, ℝ)) :
    Measurable (fun w : ℕ → I => crtMark e w) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | zero => exact measurable_const
  | succ i =>
    have h : (fun w : ℕ → I => crtMark e w (i + 1)) =
        fun w => Coding.projection (codedExcursion e) (w i) := by
      funext w
      rfl
    rw [h]
    exact (Coding.continuous_projection (codedExcursion e)).measurable.comp
      (measurable_pi_apply i)

/-- Pushing the uniform probe law through the coding-mark map gives the rooted sample law. -/
private theorem map_crtMark (e : C(I, ℝ)) :
    probeLaw.map (fun w : ℕ → I => crtMark e w) =
      rootedSampleLaw (crtRoot e) (crtMass e) := by
  let prepend : (ℕ → CRT e) → (ℕ → CRT e) :=
    fun y i => Nat.casesOn i (crtRoot e) fun j => y j
  have hprepend : Measurable prepend := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | zero => exact measurable_const
    | succ i => exact measurable_pi_apply i
  have hsucc : Measurable (fun w : ℕ → I => fun i : ℕ => codedMarks e w (i + 1)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Coding.continuous_projection (codedExcursion e)).measurable.comp
      (measurable_pi_apply i)
  have hcomp : (fun w : ℕ → I => crtMark e w) =
      prepend ∘ fun w : ℕ → I => fun i : ℕ => codedMarks e w (i + 1) := by
    funext w i
    cases i <;> rfl
  rw [hcomp, ← Measure.map_map hprepend hsucc]
  have hmap : probeLaw.map (fun w : ℕ → I => fun i : ℕ => codedMarks e w (i + 1)) =
      Measure.infinitePi (fun _ : ℕ => crtMass e) := by
    simpa only [probeLaw, crtMass] using map_codedMarks_succ e
  rw [hmap]
  rfl

end SourceCodeMeasurable

/-- B10b.2: the fixed-probe pushforward identity. -/
theorem sourceCode_eq_map_probeObs (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) :
    sourceCode e v points = probeLaw.map (probeObs (e, v, points)) := by
  have hobs := measurable_observe_rainMeasure e v points
  have hmark := SourceCodeMeasurable.measurable_crtMark e
  have hpush := SourceCodeMeasurable.map_crtMark e
  calc
    sourceCode e v points =
        (rootedSampleLaw (crtRoot e) (crtMass e)).map (observe (rainMeasure e v points)) := rfl
    _ = ((probeLaw.map (fun w : ℕ → I => crtMark e w)).map
        (observe (rainMeasure e v points))) := by rw [hpush]
    _ = probeLaw.map ((observe (rainMeasure e v points)) ∘
        (fun w : ℕ → I => crtMark e w)) := by
      rw [Measure.map_map hobs hmark]
    _ = probeLaw.map (probeObs (e, v, points)) := rfl

/-- The code `sourceCode e v points` is a probability measure. -/
theorem isProbabilityMeasure_sourceCode (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) : IsProbabilityMeasure (sourceCode e v points) := by
  rw [sourceCode_eq_map_probeObs]
  infer_instance

/-- B10b.3: Giry measurability of `sourceCode` on the entire source-coordinate space. -/
theorem measurable_sourceCode :
    Measurable (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
      sourceCode z.1 z.2.1 z.2.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let s : Set ((C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) × (ℕ → I)) :=
    (Function.uncurry probeObs) ⁻¹' A
  have hs : MeasurableSet s := measurable_probeObs hA
  have hmeas : Measurable (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
      probeLaw (Prod.mk z ⁻¹' s)) :=
    measurable_measure_prodMk_left hs
  have hfun : (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
      sourceCode z.1 z.2.1 z.2.2 A) =
      (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
        probeLaw (Prod.mk z ⁻¹' s)) := by
    funext z
    rw [sourceCode_eq_map_probeObs,
      Measure.map_apply (SourceCodeMeasurable.measurable_probeObs_apply z) hA]
    rfl
  rw [hfun]
  exact hmeas

/-- Composition form of `measurable_sourceCode`, for a source jointly realized on any measurable
space. -/
theorem measurable_sourceCode_comp {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v) (hp : Measurable points) :
    Measurable (fun ω => sourceCode (e ω) (v ω) (points ω)) :=
  measurable_sourceCode.comp (he.prodMk (hv.prodMk hp))

end AdditiveCoalescentCoupling
