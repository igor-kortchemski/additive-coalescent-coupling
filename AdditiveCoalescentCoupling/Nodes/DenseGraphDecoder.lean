module

public import BGW.MetricMeasure.RootedSampledReconstructionAuxProbability
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# A measurable decoder for dense samples of a continuous path

Evaluations on a fixed dense sequence identify a continuous map.  The resulting measurable
embedding has a measurable left inverse.  To decode an arbitrary dense sequence of samples, we
select the first sample in successively smaller neighbourhoods of each fixed dense point and take
the limit of its values.
-/

public section

open Filter MeasureTheory Set Topology unitInterval
open scoped Topology

namespace AdditiveCoalescentCoupling.DenseGraphDecoder

/-- The fixed dense sequence of evaluation points on the unit interval. -/
noncomputable def ratPoint : ℕ → I := TopologicalSpace.denseSeq I

@[simp]
theorem denseRange_ratPoint : DenseRange ratPoint := TopologicalSpace.denseRange_denseSeq I

/-- The evaluations of a continuous path at the fixed dense sequence `ratPoint`. -/
noncomputable def evalRat (f : C(I, ℝ)) : ℕ → ℝ := fun n => f (ratPoint n)

theorem continuous_evalRat : Continuous evalRat :=
  continuous_pi fun n => continuous_eval_const (ratPoint n)

theorem injective_evalRat : Function.Injective evalRat := by
  intro f g hfg
  have h : (f : I → ℝ) = (g : I → ℝ) := denseRange_ratPoint.equalizer
    f.continuous g.continuous (by
      funext n
      exact congrFun hfg n)
  exact ContinuousMap.ext (congrFun h)

/-- Evaluation at `ratPoint` is a measurable embedding of paths into a countable product. -/
theorem measurableEmbedding_evalRat : MeasurableEmbedding evalRat :=
  continuous_evalRat.measurableEmbedding injective_evalRat

theorem measurable_evalRat : Measurable evalRat := measurableEmbedding_evalRat.measurable

/-- The measurable left inverse of `evalRat`, with its canonical fallback off the range. -/
noncomputable def decodeRat : (ℕ → ℝ) → C(I, ℝ) := measurableEmbedding_evalRat.invFun

theorem measurable_decodeRat : Measurable decodeRat := measurableEmbedding_evalRat.measurable_invFun

@[simp]
theorem decodeRat_evalRat (f : C(I, ℝ)) : decodeRat (evalRat f) = f :=
  measurableEmbedding_evalRat.leftInverse_invFun f

private theorem firstNearExists (z : ℕ → I × ℝ) (x : I) (r : ℝ) :
    ∃ i, dist (z i).1 x < r ∨ ¬ ∃ j, dist (z j).1 x < r := by
  classical
  by_cases h : ∃ j, dist (z j).1 x < r
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr h⟩

/-- The first sample near `x`, or sample zero if there is no such sample. -/
private noncomputable def firstNear (z : ℕ → I × ℝ) (x : I) (r : ℝ) : ℕ := by
  classical
  exact Nat.find (firstNearExists z x r)

private theorem dist_firstNear_lt (z : ℕ → I × ℝ) (x : I) {r : ℝ}
    (h : ∃ j, dist (z j).1 x < r) : dist (z (firstNear z x r)).1 x < r := by
  classical
  rcases Nat.find_spec (firstNearExists z x r) with hnear | hnone
  · exact hnear
  · exact (hnone h).elim

private theorem measurableSet_near (x : I) (r : ℝ) (i : ℕ) :
    MeasurableSet {z : ℕ → I × ℝ | dist (z i).1 x < r} := by
  exact measurableSet_lt ((measurable_pi_apply i).fst.dist measurable_const) measurable_const

private theorem measurableSet_existsNear (x : I) (r : ℝ) :
    MeasurableSet {z : ℕ → I × ℝ | ∃ j, dist (z j).1 x < r} := by
  rw [show {z : ℕ → I × ℝ | ∃ j, dist (z j).1 x < r} =
      ⋃ j, {z : ℕ → I × ℝ | dist (z j).1 x < r} by ext; simp]
  exact MeasurableSet.iUnion (measurableSet_near x r)

private theorem measurable_firstNear (x : I) (r : ℝ) :
    Measurable fun z : ℕ → I × ℝ => firstNear z x r := by
  classical
  apply measurable_find (firstNearExists · x r)
  intro i
  exact (measurableSet_near x r i).union (measurableSet_existsNear x r).compl

/-- The value of the selected sample at resolution `1 / (k + 1)`. -/
private noncomputable def selectedValue (z : ℕ → I × ℝ) (x : I) (k : ℕ) : ℝ :=
  (z (firstNear z x (1 / (k + 1 : ℝ)))).2

private theorem measurable_selectedValue (x : I) (k : ℕ) :
    Measurable fun z : ℕ → I × ℝ => selectedValue z x k := by
  have h : Measurable fun p : (ℕ → I × ℝ) × ℕ => (p.1 p.2).2 :=
    measurable_from_prod_countable_left fun i => (measurable_pi_apply i).snd
  exact h.comp (measurable_id.prodMk (measurable_firstNear x (1 / (k + 1 : ℝ))))

/-- Pointwise measurable limit of the selected sample values. -/
noncomputable def sampledEvalRat (z : ℕ → I × ℝ) : ℕ → ℝ := fun n =>
  limUnder atTop (fun k => selectedValue z (ratPoint n) k)

theorem measurable_sampledEvalRat : Measurable sampledEvalRat := by
  apply Measurable.of_eval
  intro n
  exact (StronglyMeasurable.limUnder (l := (atTop : Filter ℕ)) fun k =>
    (measurable_selectedValue (ratPoint n) k).stronglyMeasurable).measurable

private theorem tendsto_selectedValue_of_denseRange {u : ℕ → I} (hu : DenseRange u)
    (f : C(I, ℝ)) (n : ℕ) :
    Tendsto (fun k => selectedValue (fun i => (u i, f (u i))) (ratPoint n) k)
      atTop (𝓝 (f (ratPoint n))) := by
  apply f.continuous.continuousAt.tendsto.comp
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg)
  · intro k
    apply (dist_firstNear_lt (fun i => (u i, f (u i))) (ratPoint n) ?_).le
    obtain ⟨i, hi⟩ := hu.exists_dist_lt (ratPoint n)
      (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
    exact ⟨i, by simpa [dist_comm] using hi⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem sampledEvalRat_samples_of_denseRange {u : ℕ → I} (hu : DenseRange u) (f : C(I, ℝ)) :
    sampledEvalRat (fun i => (u i, f (u i))) = evalRat f := by
  funext n
  change limUnder atTop (fun k => selectedValue (fun i => (u i, f (u i))) (ratPoint n) k) =
    f (ratPoint n)
  exact (tendsto_selectedValue_of_denseRange hu f n).limUnder_eq

/-- A measurable decoder of a continuous path from any dense sequence of marked samples. -/
noncomputable def H (z : ℕ → I × ℝ) : C(I, ℝ) := decodeRat (sampledEvalRat z)

theorem measurable_H : Measurable H := measurable_decodeRat.comp measurable_sampledEvalRat

@[simp]
theorem H_eq_of_denseRange {u : ℕ → I} (hu : DenseRange u) (f : C(I, ℝ)) :
    H (fun i => (u i, f (u i))) = f := by
  rw [H, sampledEvalRat_samples_of_denseRange hu f, decodeRat_evalRat]

private theorem isOpenPosMeasure_unitInterval :
    (volume : Measure I).IsOpenPosMeasure :=
  ⟨fun U hU hne => by
    rw [unitInterval.volume_apply]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    obtain ⟨t, ht⟩ := hne
    have hc : (t : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact t.property
    have hn := mem_closure_iff.mp hc V hV ht
    exact ((hV.inter isOpen_Ioo).measure_pos volume hn |>.trans_le
      (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'⟩

/-- Independent uniform samples of the unit interval are almost surely dense. -/
theorem ae_denseRange_of_iid_uniform :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure I)), DenseRange u := by
  let μ : ProbabilityMeasure I := ⟨volume, inferInstance⟩
  let nodeIsOpenPosMeasure : μ.toMeasure.IsOpenPosMeasure := isOpenPosMeasure_unitInterval
  filter_upwards [
    BGW.MetricMeasure.RootedSampledReconstructionAuxProbability.ae_exists_diracPrefix_tendsto_and_denseRange μ] with u hu
  exact hu.choose_spec.2.2

end AdditiveCoalescentCoupling.DenseGraphDecoder
