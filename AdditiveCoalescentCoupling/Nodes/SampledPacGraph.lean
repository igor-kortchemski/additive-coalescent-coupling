/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.SampledPacGraphExcursion
public import AdditiveCoalescentCoupling.Nodes.PacContinuity
public import BGW.Probability.WeakConvergence
public import BGW.Probability.SeparableRepresentation
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The sampled Pac-Man graph law (Proposition 3.18, K5)

This module combines K3, K4 (through the bridge `SampledPacGraphBridge`) and I2 to obtain the
continuum limit of the sampled rank/walk graph. The second limit identifies its law with
the Brownian-excursion graph sampled at independent uniform times.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators Topology unitInterval symmDiff

namespace AdditiveCoalescentCoupling.SampledPacGraph

open AdditiveCoalescentCoupling.Pattern
open AdditiveCoalescentCoupling.Prim
open AdditiveCoalescentCoupling.PrimDiscovery
open AdditiveCoalescentCoupling.PrimDiscoveryLaw
open AdditiveCoalescentCoupling.PrimClockCount
open AdditiveCoalescentCoupling.PrimTruncation
open AdditiveCoalescentCoupling.PrimWalkLimit
open AdditiveCoalescentCoupling.SampledRankWeight
open AdditiveCoalescentCoupling.EmpiricalPreceding
open AdditiveCoalescentCoupling.RecordOrientation
open AdditiveCoalescentCoupling.RecordConvergence
open AdditiveCoalescentCoupling.PacManRecord
open AdditiveCoalescentCoupling.PacManExhaustion
open BGW.Fragmentation
open BGW.Fragmentation.BrownianCutDistanceLaw
open BGW.MetricMeasure
open scoped BGW.MetricMeasure.RootedArcCompletion BGW.MetricMeasure.RootedSampledReconstruction
open BGW.Fragmentation.CayleyCutComparisonAux
open BGW.Combinatorics
open BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-! ## The continuum Pac-Man vector at finitely many sampled labels -/

/-- The Pac-Man value at the rank of `x`, with a harmless default off the almost-sure range
where the rank lies in `[0,1]`. -/
noncomputable def pacValueAt {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : RoutedTree X) (x : X) : ℝ :=
  if h : T.h₁ x ∈ Icc (0 : ℝ) 1 then T.pacValue ⟨T.h₁ x, h⟩ else 0

/-- The continuation of the sampled rank-weight vector where the truncated weight is replaced by
the full Pac-Man value at the rank. -/
noncomputable def continuumPacVector {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
    (k : ℕ) (ω : Ω) : Fin k → ℝ × ℝ :=
  fun i =>
    let T := routedCutTree (e ω) (v ω) (points ω)
    let x := cutLabel (e ω) (v ω) (points ω) (i.val + 1)
    (T.h₁ x, pacValueAt T x)

/-- Almost-sure pointwise convergence of the truncated rank-weight vectors to the full
rank/Pac-Man vectors as the truncation horizon tends to infinity. -/
theorem ae_tendsto_continuumVector_pac {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), Tendsto
      (fun u : ℕ => continuumVector e v points k (u : ℝ≥0) ω) atTop
      (𝓝 (continuumPacVector e v points k ω)) := by
  filter_upwards [ae_empirical_preceding_limits hP] with ω hω
  apply tendsto_pi_nhds.mpr
  intro i
  rcases hω i.val with ⟨hi, _, _, _, hlim⟩
  let T := routedCutTree (e ω) (v ω) (points ω)
  let x := cutLabel (e ω) (v ω) (points ω) (i.val + 1)
  have hpv : pacValueAt T x = T.pacValue ⟨T.h₁ x, hi⟩ := by
    unfold pacValueAt
    rw [dite_eq_left hi]
  change Tendsto (fun n : ℕ => (T.h₁ x, recordWeight T x (n : ℝ≥0))) atTop
    (𝓝 (T.h₁ x, pacValueAt T x))
  rw [hpv]
  have hconst : Tendsto (fun _ : ℕ => T.h₁ x) atTop (𝓝 (T.h₁ x)) := tendsto_const_nhds
  simpa [nhds_prod_eq, T, x] using hconst.prodMk hlim

theorem aemeasurable_continuumPacVector {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    AEMeasurable (continuumPacVector e v points k) (P : Measure Ω) := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (f := fun u : ℕ => continuumVector e v points k (u : ℝ≥0))
    (fun u => aemeasurable_continuumVector hP k (u : ℝ≥0))
  exact ae_tendsto_continuumVector_pac hP k

/-- The truncated continuum rank-weight laws converge to the law of the full rank/Pac-Man
vector as the horizon goes to infinity. -/
theorem tendsto_continuumRankWeight_pac {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    Tendsto (fun u : ℕ => continuumRankWeightLaw P e v points k (u : ℝ≥0)) atTop
      (𝓝 (P.map (continuumPacVector e v points k))) := by
  classical
  let g : ℕ → Ω → Fin k → ℝ × ℝ := fun u =>
    (aemeasurable_continuumVector hP k (u : ℝ≥0)).mk
      (continuumVector e v points k (u : ℝ≥0))
  let f : Ω → Fin k → ℝ × ℝ :=
    (aemeasurable_continuumPacVector hP k).mk (continuumPacVector e v points k)
  have hgmeas : ∀ u, Measurable (g u) := fun u => (aemeasurable_continuumVector hP k _).measurable_mk
  have hfmeas : Measurable f := (aemeasurable_continuumPacVector hP k).measurable_mk
  have hgP : ∀ u, (P : Measure Ω).map (g u) =
      (continuumRankWeightLaw P e v points k (u : ℝ≥0) : Measure (Fin k → ℝ × ℝ)) := by
    intro u
    apply Measure.map_congr
    exact (aemeasurable_continuumVector hP k (u : ℝ≥0)).ae_eq_mk.symm
  have hfP : (P : Measure Ω).map f = (P : Measure Ω).map (continuumPacVector e v points k) := by
    apply Measure.map_congr
    exact (aemeasurable_continuumPacVector hP k).ae_eq_mk.symm
  have hae : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun u : ℕ => g u ω) atTop (𝓝 (f ω)) := by
    have hallg : ∀ᵐ ω ∂(P : Measure Ω), ∀ u : ℕ, g u ω = continuumVector e v points k (u : ℝ≥0) ω :=
      (ae_all_iff.mpr fun u => (aemeasurable_continuumVector hP k (u : ℝ≥0)).ae_eq_mk.symm)
    have hallf : ∀ᵐ ω ∂(P : Measure Ω), f ω = continuumPacVector e v points k ω :=
      (aemeasurable_continuumPacVector hP k).ae_eq_mk.symm
    filter_upwards [hallg, hallf, ae_tendsto_continuumVector_pac hP k] with ω hgω hfω hlim
    simpa only [hgω, hfω] using hlim
  have h := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto
    P (g := g) (f := f) hgmeas hfmeas hae
  have hfun : (fun u : ℕ => P.map (g u)) =
      fun u : ℕ => continuumRankWeightLaw P e v points k (u : ℝ≥0) := by
    funext u
    apply ProbabilityMeasure.toMeasure_injective
    exact hgP u
  have hf_eq : P.map f = P.map (continuumPacVector e v points k) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hfP
  simpa [hfun, hf_eq] using h

/-! ## The sampled walk limit from K3, K4 and I2 -/

private theorem dist_ge_iff_sampleError {n k : ℕ} (H : ℝ≥0)
    (p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    ε ≤ dist (sampleWalk (n := n) k p) (sampleTarget (n := n) k H p) ↔
      ∃ i : Fin k, ε ≤ sampleError n k H i p := by
  classical
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    apply not_lt_of_ge h
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hfirst : (sampleWalk (n := n) k p i).1 =
        (sampleTarget (n := n) k H p i).1 := rfl
    have hsecond : |(sampleWalk (n := n) k p i).2 -
        (sampleTarget (n := n) k H p i).2| < ε := hnot i
    rw [max_lt_iff]
    refine ⟨?_, hsecond⟩
    simpa [hfirst] using hε
  · rintro ⟨i, hi⟩
    have hcoord : ε ≤ dist (sampleWalk (n := n) k p i) (sampleTarget (n := n) k H p i) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hfirst : (sampleWalk (n := n) k p i).1 =
          (sampleTarget (n := n) k H p i).1 := rfl
      have hsecond : ε ≤ |(sampleWalk (n := n) k p i).2 -
          (sampleTarget (n := n) k H p i).2| := hi
      exact le_max_of_le_right hsecond
    exact hcoord.trans (dist_le_pi_dist _ _ i)

/-- **K5 finite limit:** the sampled rank/walk graph converges to the continuum rank/Pac-Man
graph at the first `k` positive labels. -/
theorem tendsto_sampled_walk_continuumPac {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    Tendsto (fun n : ℕ => (sampleLaw n k).map (sampleWalk (n := n) k)) atTop
      (𝓝 (P.map (continuumPacVector e v points k))) := by
  classical
  have hY : ∀ n : ℕ, Measurable (sampleWalk (n := n) k) := fun n => measurable_sampleWalk k
  have hX : ∀ u n : ℕ, Measurable (sampleTarget (n := n) k (u : ℝ≥0)) :=
    fun u n => measurable_sampleTarget k (u : ℝ≥0)
  have hXZ : ∀ u : ℕ, Tendsto (fun n : ℕ =>
      (sampleLaw n k).map (sampleTarget (n := n) k (u : ℝ≥0))) atTop
      (𝓝 (continuumRankWeightLaw P e v points k (u : ℝ≥0))) :=
    fun u => tendsto_sampled_rank_weight hP k (u : ℝ≥0)
  have hZ := tendsto_continuumRankWeight_pac hP k
  refine BGW.Probability.tendsto_of_tendsto_approx (Ω := fun n : ℕ =>
      CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))
    (μ := fun n => sampleLaw n k) (Y := fun n => sampleWalk (n := n) k)
    (X := fun u n => sampleTarget (n := n) k (u : ℝ≥0))
    (Z := fun u => continuumRankWeightLaw P e v points k (u : ℝ≥0))
    (ν := P.map (continuumPacVector e v points k)) hY hX hXZ hZ ?_
  intro ε hε
  have herr := sample_primWalk_truncation_error k ε hε
  refine herr.congr' (Eventually.of_forall fun u => ?_)
  congr 1
  funext n
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  rw [dist_comm]
  exact (dist_ge_iff_sampleError (n := n) (u : ℝ≥0) p hε).symm


/-! ## Equality of finite and infinite sampled graph laws -/

/-- The finite Pac-Man graph vectors have the Brownian-excursion graph law. -/
theorem continuumPacVector_law_eq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    P.map (continuumPacVector e v points k) = excursionGraphLaw k :=
  tendsto_nhds_unique (tendsto_sampled_walk_continuumPac hP k)
    (tendsto_sampled_walk_excursionGraph k)

/-- The Pac-Man path sampled at the rank of each positive cut-tree label. -/
def continuumPacGraph {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
    (ω : Ω) : ℕ → ℝ × ℝ := by
  classical
  exact fun i =>
    let T := routedCutTree (e ω) (v ω) (points ω)
    let r := T.h₁ (cutLabel (e ω) (v ω) (points ω) (i + 1))
    (r, if h : r ∈ Icc (0 : ℝ) 1 then T.pacPath ⟨r, h⟩ else 0)

private theorem ae_continuumPacGraph_prefix {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    (fun ω (i : Fin k) => continuumPacGraph e v points ω i.val) =ᵐ[(P : Measure Ω)]
      continuumPacVector e v points k := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP, ae_empirical_preceding_limits hP]
    with ω hgood hlim
  funext i
  obtain ⟨hi, _⟩ := hlim i.val
  simp only [continuumPacGraph, continuumPacVector, pacValueAt, dite_eq_left hi,
    RoutedTree.pacPath, dite_eq_left hgood.pacValue_continuous.2, ContinuousMap.coe_mk]

theorem aemeasurable_continuumPacGraph {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    AEMeasurable (continuumPacGraph e v points) (P : Measure Ω) := by
  apply AEMeasurable.of_eval
  intro i
  let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hm := (aemeasurable_continuumPacVector hP (i + 1)).congr
    (ae_continuumPacGraph_prefix hP (i + 1)).symm
  exact (measurable_pi_apply j).comp_aemeasurable hm

/-- The Brownian-excursion graph law at a sequence of iid uniform times independent of the path. -/
def excursionGraphStreamLaw : Measure (ℕ → ℝ × ℝ) :=
  ((excursionLaw : Measure C(I, ℝ)).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).map excursionGraph

private theorem map_excursionGraphStreamLaw_prefix (k : ℕ) :
    excursionGraphStreamLaw.map (fun x (i : Fin k) => x i.val) =
      (excursionGraphLaw k : Measure (Fin k → ℝ × ℝ)) := by
  let take : (ℕ → I) → (Fin k → I) := fun x i => x i.val
  have ht : Measurable take := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hm : Measurable (fun x : ℕ → ℝ × ℝ => fun i : Fin k => x i.val) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hlaw : (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map take =
      Measure.pi fun _ : Fin k => (volume : Measure I) := by
    unfold take
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  unfold excursionGraphStreamLaw excursionGraphLaw
  rw [Measure.map_map hm measurable_excursionGraph, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]
  change ((excursionLaw : Measure _).prod (Measure.infinitePi fun _ : ℕ => volume)).map
    (excursionGraph ∘ Prod.map id take) = _
  rw [← Measure.map_map measurable_excursionGraph (measurable_id.prodMap ht),
    ← Measure.map_prod_map _ _ measurable_id ht, Measure.map_id, hlaw]

/-- Equality of the sampled graph laws on the full sequence of positive labels. -/
theorem sampled_pac_graph_law_eq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (continuumPacGraph e v points) = excursionGraphStreamLaw := by
  let μ := (P : Measure Ω).map (continuumPacGraph e v points)
  let ν := excursionGraphStreamLaw
  have hprefix (k : ℕ) : μ.map (fun x (i : Fin k) => x i.val) =
      ν.map (fun x (i : Fin k) => x i.val) := by
    have hm : Measurable (fun x : ℕ → ℝ × ℝ => fun i : Fin k => x i.val) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    rw [map_excursionGraphStreamLaw_prefix]
    unfold μ
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (aemeasurable_continuumPacGraph hP)]
    change (P : Measure Ω).map (fun ω (i : Fin k) => continuumPacGraph e v points ω i.val) = _
    rw [Measure.map_congr (ae_continuumPacGraph_prefix hP k), ← continuumPacVector_law_eq hP k,
      ProbabilityMeasure.toMeasure_map]
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    measurable_excursionGraph.aemeasurable).2 inferInstance
  let Q (s : Finset ℕ) := ν.map (s.restrict (π := fun _ => ℝ × ℝ))
  have sampledPacGraphFiniteProjection (s : Finset ℕ) : IsFiniteMeasure (Q s) :=
    Measure.isFiniteMeasure_map _ _
  refine IsProjectiveLimit.unique (P := Q) ?_ (fun _ => rfl)
  intro s
  let k := s.sup id + 1
  let select (x : Fin k → ℝ × ℝ) (i : s) : ℝ × ℝ :=
    x ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hs : Measurable select := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have ht : Measurable (fun x : ℕ → ℝ × ℝ => fun i : Fin k => x i.val) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  change μ.map (select ∘ (fun x (i : Fin k) => x i.val)) =
    ν.map (select ∘ (fun x (i : Fin k) => x i.val))
  rw [← Measure.map_map hs ht, ← Measure.map_map hs ht, hprefix]

end
