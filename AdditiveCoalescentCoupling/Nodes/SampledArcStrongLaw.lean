module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Nodes.TripleCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.PoissonStrongLaw
public import AdditiveCoalescentCoupling.Nodes.SourceKernelTransfer
public import BGW.ContinuumTrees.LengthMeasure
public import BGW.Fragmentation.BrownianMarkedCuts
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The strong law for sampled-arc rain counts

Conditionally on the excursion and the retained coding times, the geometric rain is a Poisson
random measure with intensity Lebesgue times skeletal length.  Applying the strong law for
strips of a Poisson random measure to the sampled arc between two marks gives, almost surely,
the convergence of the normalized counts to the distance between the marks.  The transfer
lemma for the conditional source kernel brings the statement back to the source.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric unitInterval
open scoped NNReal ENNReal Topology
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Fragmentation BGW.MetricMeasure
open BGW.Fragmentation.BrownianCutDistanceLaw

namespace AdditiveCoalescentCoupling.SampledArcStrongLaw

/-- The cast of a natural number to `ℝ≥0` through `ℚ≥0` is the natural cast. -/
private lemma natCast_qnnreal_to_nnreal (n : ℕ) : ((n : ℚ≥0) : ℝ≥0) = (n : ℝ≥0) := by
  norm_num

/-- Almost surely on every Brownian cut-rain source, the normalized rain counts on the sampled
arcs `⟦U_i, U_j⟧` converge to the distance between their endpoints. -/
theorem ae_tendsto_sampled_arcCount
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ,
      Tendsto
        (fun n : ℕ =>
          ((sourceTripleCode (e ω) (v ω) (points ω)).2 i j (n : ℚ≥0)).toReal / (n : ℝ))
        atTop (𝓝 (dist (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j))) := by
  -- The event whose probability we transfer back from the conditional kernel.
  let p : Ω → Prop := fun ω => ∀ i j : ℕ,
    Tendsto
      (fun n : ℕ =>
        ((sourceTripleCode (e ω) (v ω) (points ω)).2 i j (n : ℚ≥0)).toReal / (n : ℝ))
      atTop (𝓝 (dist (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j)))
  -- Measurability of the observation code, from B10a.
  have hpoints : Measurable points := measurable_pi_iff.mpr hP.measurable_points
  have hcode : Measurable (fun ω => sourceTripleCode (e ω) (v ω) (points ω)) :=
    measurable_sourceTripleCode_comp hP.measurable_excursion hP.measurable_times hpoints
  -- Measurability of each normalized arc-count sequence and of each limiting distance.
  have hseq (i j : ℕ) (n : ℕ) :
      Measurable (fun ω =>
        ((sourceTripleCode (e ω) (v ω) (points ω)).2 i j (n : ℚ≥0)).toReal / (n : ℝ)) := by
    have h2 : Measurable (fun z : Observation => z.2) := measurable_snd
    have hi : Measurable (fun f : ℕ → ℕ → ℚ≥0 → ℝ≥0∞ => f i) := measurable_pi_apply i
    have hj : Measurable (fun f : ℕ → ℚ≥0 → ℝ≥0∞ => f j) := measurable_pi_apply j
    have hq : Measurable (fun f : ℚ≥0 → ℝ≥0∞ => f (n : ℚ≥0)) := measurable_pi_apply (n : ℚ≥0)
    have hcoord : Measurable (fun z : Observation => z.2 i j (n : ℚ≥0)) :=
      hq.comp (hj.comp (hi.comp h2))
    exact (ENNReal.measurable_toReal.comp (hcoord.comp hcode)).div_const (n : ℝ)
  have hdist (i j : ℕ) :
      Measurable (fun ω => dist (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j)) := by
    have h1 : Measurable (fun z : Observation => z.1) := measurable_fst
    have hi : Measurable (fun f : ℕ → ℕ → ℝ => f i) := measurable_pi_apply i
    have hj : Measurable (fun f : ℕ → ℝ => f j) := measurable_pi_apply j
    have hcoord : Measurable (fun z : Observation => z.1 i j) := hj.comp (hi.comp h1)
    exact hcoord.comp hcode
  have hTendsto (i j : ℕ) :
      MeasurableSet {ω |
        Tendsto
          (fun n : ℕ =>
            ((sourceTripleCode (e ω) (v ω) (points ω)).2 i j (n : ℚ≥0)).toReal / (n : ℝ))
          atTop (𝓝 (dist (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j)))} :=
    measurableSet_tendsto_fun (hseq i j) (hdist i j)
  have hp : MeasurableSet {ω | p ω} := by
    have hset : {ω | p ω} = ⋂ i : ℕ, ⋂ j : ℕ, {ω |
        Tendsto
          (fun n : ℕ =>
            ((sourceTripleCode (e ω) (v ω) (points ω)).2 i j (n : ℚ≥0)).toReal / (n : ℝ))
          atTop (𝓝 (dist (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j)))} := by
      ext ω
      simp only [p, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => hTendsto i j
  -- Transfer from the conditional kernel.
  refine ae_of_sourceKernel_ae hP hp ?_
  filter_upwards [ae_sourceKernel_eq hP,
    conditional_brownianGeometricRain_isPoissonRandomMeasure (P : Measure Ω) e v
      hP.measurable_excursion hP.measurable_times hP.excursion_law hP.time_law
      hP.independent_excursion_times points ξ
      (fun q => hP.measurable_points q) hP.poisson_slabs hP.representation
      hP.independent_slabs hP.independent_marks_slabs] with ω₀ hfib hprm
  -- On the fibre over `ω₀`, the conditional rain is a Poisson random measure.
  let X : Type := CRT (e ω₀)
  let ζ : Ω → Measure (ℝ≥0 × X) := fun ω' =>
    geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω₀)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω₀)) a b).1)
      (codedMarks (e ω₀) (v ω₀)) (points ω')
  have : SigmaFinite (RealTree.lengthMeasure X) :=
    RealTree.sigmaFinite_lengthMeasure (Coding.fourPoint (codedExcursion (e ω₀)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω₀)) a b).1)
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  -- Fix the sampled marks and the arc they span.
  let x : ℕ → X := crtMark (e ω₀) (v ω₀)
  let A : Set X := RealTree.segment (x i) (x j)
  have hA : MeasurableSet A := RealTree.measurableSet_segment (x i) (x j)
  have hfin : RealTree.lengthMeasure X A < ⊤ := by
    rw [RealTree.lengthMeasure_segment (Coding.fourPoint (codedExcursion (e ω₀)))
      ((Coding.isRealTree (codedExcursion (e ω₀)) (x i) (x j)).1)]
    exact ENNReal.ofReal_lt_top
  -- The strong law for strips of the conditional Poisson random measure.
  have hstrip := ae_tendsto_prm_strip (sourceKernel P e v ω₀) ζ (RealTree.lengthMeasure X)
    hprm A hA hfin
  have hlen : (RealTree.lengthMeasure X A).toReal = dist (x i) (x j) := by
    rw [RealTree.lengthMeasure_segment (Coding.fourPoint (codedExcursion (e ω₀)))
      ((Coding.isRealTree (codedExcursion (e ω₀)) (x i) (x j)).1)]
    exact ENNReal.toReal_ofReal dist_nonneg
  -- Restrict to the fibre identity and identify the observation sequence with the strip count.
  filter_upwards [hstrip, hfib] with ω' hconv hfiber
  obtain ⟨heq, hveq⟩ := Prod.mk.inj hfiber
  rw [heq, hveq]
  change Tendsto
    (fun n : ℕ =>
      ((sourceTripleCode (e ω₀) (v ω₀) (points ω')).2 i j (n : ℚ≥0)).toReal / (n : ℝ))
    atTop (𝓝 (dist (x i) (x j)))
  rw [← hlen]
  refine hconv.congr' ?_
  filter_upwards with n
  simp only [sourceTripleCode, observe, ζ, rainMeasure, crtMark, x, A,
    natCast_qnnreal_to_nnreal n]

end AdditiveCoalescentCoupling.SampledArcStrongLaw
