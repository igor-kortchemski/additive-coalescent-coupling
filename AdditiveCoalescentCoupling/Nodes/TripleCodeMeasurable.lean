module

public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Defs.Source
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawArcs

/-!
# Measurability of the source triple code

The varying coded-tree carriers do not enter the measurability proof: both coordinates of the
observation are expressed on the fixed space of coding times.  The distance coordinates are
`Coding.codingDist`, and the rain coordinates are `BrownianCutDistanceLaw.arcCount`.
-/

public section

open MeasureTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

namespace TripleCodeMeasurable

open BGW.Fragmentation.BrownianCutDistanceLaw

/-- The source distance array is the coding distance at the coding times of the marks. -/
theorem dist_crtMark (e : C(I, ℝ)) (v : ℕ → I) (i j : ℕ) :
    dist (crtMark e v i) (crtMark e v j) =
      Coding.codingDist (codedExcursion e) (markTime v i) (markTime v j) := by
  change dist (codedMarks e v i) (codedMarks e v j) = _
  rw [← projection_markTime e v i, ← projection_markTime e v j]
  exact Coding.dist_projection _ _ _

/-- The source rain counts are the library arc counts at the coding times of the marks. -/
theorem rainMeasure_segment (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (i j : ℕ) (q : ℚ≥0) :
    rainMeasure e v points
        (Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ RealTree.segment (crtMark e v i) (crtMark e v j)) =
      arcCount e v points (markTime v i) (markTime v j) (q : ℝ) := by
  congr 1
  change Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ
    RealTree.segment (codedMarks e v i) (codedMarks e v j) = _
  rw [← projection_markTime e v i, ← projection_markTime e v j]
  ext p
  simp only [arcStrip, mem_prod, mem_Iic, mem_ofPred_eq]
  norm_cast

end TripleCodeMeasurable

open TripleCodeMeasurable
open BGW.Fragmentation.BrownianCutDistanceLaw

/-- Joint measurability of the source triple code on the product of excursion, retained marks,
and rain points. -/
theorem measurable_sourceTripleCode :
    Measurable (fun z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) =>
      sourceTripleCode z.1 z.2.1 z.2.2) := by
  simp only [sourceTripleCode, observe]
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    simp only [dist_crtMark]
    exact continuous_codingDistance.measurable.comp
      (((continuous_const_smul (2 : ℝ)).measurable.comp measurable_fst).prodMk
        (((measurable_markTime i).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_markTime j).comp (measurable_fst.comp measurable_snd))))
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro q
    simp only [rainMeasure_segment]
    exact measurable_arcCount measurable_fst (measurable_fst.comp measurable_snd)
      (fun r => (measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
      ((measurable_markTime i).comp (measurable_fst.comp measurable_snd))
      ((measurable_markTime j).comp (measurable_fst.comp measurable_snd))
      (measurable_const)

/-- Composition form of `measurable_sourceTripleCode`, for a source jointly realized on any
measurable space. -/
theorem measurable_sourceTripleCode_comp {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v) (hp : Measurable points) :
    Measurable (fun ω => sourceTripleCode (e ω) (v ω) (points ω)) :=
  measurable_sourceTripleCode.comp (he.prodMk (hv.prodMk hp))

end AdditiveCoalescentCoupling
