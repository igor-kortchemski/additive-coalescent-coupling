module

public import AdditiveCoalescentCoupling.Nodes.SampledPacGraph
public import AdditiveCoalescentCoupling.Nodes.DenseGraphDecoder
public import AdditiveCoalescentCoupling.Nodes.EmpiricalPreceding
public import Mathlib.Probability.HasLaw
public import BGW.ContinuumTrees.RootedSampledReconstructionAuxNets
public import Mathlib.Topology.Order.ProjIcc

/-!
# Decoding the Pac-Man path from the sampled graph (Proposition 3.18, K6)

The sampled Pac-Man graph `continuumPacGraph` records the rank `h₁` of every positive cut-tree
label together with the Pac-Man path at that rank.  The measurable decoder `DenseGraphDecoder.H`
recovers a continuous path from any dense sequence of marked samples.  Almost surely the ranks
are dense in `[0, 1]`, so `H` recovers `pacPath` on the cut-tree side, and it recovers the
Brownian excursion on the limit side.  The law identification follows from the K5 equality
`sampled_pac_graph_law_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.PacPathLaw

open AdditiveCoalescentCoupling.SampledPacGraph
open AdditiveCoalescentCoupling.DenseGraphDecoder
open AdditiveCoalescentCoupling.EmpiricalPreceding

noncomputable section

/-! ## Lifting the real-coordinate graph to the unit interval -/

/-- The clip map of the first coordinate of the sampled graph into the unit interval. -/
def rankLift (z : ℕ → ℝ × ℝ) : ℕ → I :=
  fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (z i).1

/-- The graph sample with its rank lifted to the unit interval. -/
def graphLift (z : ℕ → ℝ × ℝ) : ℕ → I × ℝ :=
  fun i => (rankLift z i, (z i).2)

theorem measurable_rankLift : Measurable rankLift := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact continuous_projIcc.measurable.comp (measurable_fst.comp (measurable_pi_apply i))

theorem measurable_graphLift : Measurable graphLift := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact ((measurable_pi_apply i).comp measurable_rankLift).prodMk
    ((measurable_pi_apply i).snd)

/-! ## Density of ranks -/

/-- The measurable event that the lifted first coordinates of a graph sequence are dense in `I`. -/
def DenseRanks : Set (ℕ → ℝ × ℝ) :=
  {z | DenseRange (rankLift z)}

/-- The set of sequences in `I` with dense range is measurable. -/
theorem measurableSet_denseRange_I :
    MeasurableSet {u : ℕ → I | DenseRange u} := by
  have heq : {u : ℕ → I | DenseRange u} =
      ⋂ n : ℕ, ⋂ i : ℕ, ⋃ j : ℕ,
        {u : ℕ → I | dist (ratPoint i) (u j) < 1 / (n + 1 : ℝ)} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hu n i
      exact hu.exists_dist_lt (ratPoint i) (by positivity)
    · intro h
      exact (BGW.MetricMeasure.RootedSampledReconstruction.denseRange_iff_cover_dense
        denseRange_ratPoint u).mpr h
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i =>
    MeasurableSet.iUnion fun j =>
      measurableSet_lt (continuous_const.dist (continuous_apply j)).measurable measurable_const

theorem measurableSet_DenseRanks : MeasurableSet DenseRanks :=
  measurableSet_denseRange_I.preimage measurable_rankLift

/-- Independent uniform samples of the unit interval give almost surely dense lifted ranks. -/
theorem ae_denseRanks_excursionGraphStreamLaw :
    ∀ᵐ z ∂excursionGraphStreamLaw, z ∈ DenseRanks := by
  change ∀ᵐ z ∂excursionGraphStreamLaw, DenseRange (rankLift z)
  unfold excursionGraphStreamLaw
  rw [ae_map_iff measurable_excursionGraph.aemeasurable measurableSet_DenseRanks]
  have hfun : (fun p : C(I, ℝ) × (ℕ → I) => DenseRange (rankLift (excursionGraph p))) =
      fun p => DenseRange p.2 := by
    funext p
    obtain ⟨f, u⟩ := p
    have hrank : rankLift (excursionGraph (f, u)) = u := by
      funext i
      exact Set.projIcc_of_mem zero_le_one (u i).2
    rw [hrank]
  rw [hfun]
  have hmeas : MeasurableSet {p : C(I, ℝ) × (ℕ → I) | DenseRange p.2} :=
    measurableSet_denseRange_I.preimage measurable_snd
  rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards with f
  filter_upwards [ae_denseRange_of_iid_uniform] with u hu
  exact hu

/-- Almost surely the lifted ranks of the positive cut-tree labels are dense in `[0, 1]`. -/
theorem ae_denseRange_rankLift
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      DenseRange (rankLift (continuumPacGraph e v points ω)) := by
  rw [← ae_map_iff (aemeasurable_continuumPacGraph hP) measurableSet_DenseRanks,
    sampled_pac_graph_law_eq hP]
  exact ae_denseRanks_excursionGraphStreamLaw

/-- Almost surely, the ranks `h₁` of the positive cut-tree labels form a dense sequence in
`[0, 1]`. -/
theorem ae_denseRange_ranks
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (h : ∀ i, (routedCutTree (e ω) (v ω) (points ω)).h₁
          (cutLabel (e ω) (v ω) (points ω) (i + 1)) ∈ Icc (0 : ℝ) 1),
        DenseRange (fun i => (⟨(routedCutTree (e ω) (v ω) (points ω)).h₁
          (cutLabel (e ω) (v ω) (points ω) (i + 1)), h i⟩ : I)) := by
  filter_upwards [ae_denseRange_rankLift hP] with ω hdense h
  have hfun : rankLift (continuumPacGraph e v points ω) = fun i =>
      (⟨(routedCutTree (e ω) (v ω) (points ω)).h₁
        (cutLabel (e ω) (v ω) (points ω) (i + 1)), h i⟩ : I) := by
    funext i
    exact Set.projIcc_of_mem zero_le_one (h i)
  rwa [hfun] at hdense

/-! ## The two sides of the decoder -/

/-- Almost surely, the decoder `H` applied to the lifted sampled graph is `pacPath`. -/
theorem ae_H_graphLift_eq_pacPath
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      DenseGraphDecoder.H (graphLift (continuumPacGraph e v points ω)) =
        (routedCutTree (e ω) (v ω) (points ω)).pacPath := by
  filter_upwards [ae_denseRange_rankLift hP, ae_empirical_preceding_limits hP] with ω hdense hlim
  let T := routedCutTree (e ω) (v ω) (points ω)
  let u : ℕ → I := fun i =>
    ⟨T.h₁ (cutLabel (e ω) (v ω) (points ω) (i + 1)), (hlim i).1⟩
  have hu_dense : DenseRange u := by
    have hrank : rankLift (continuumPacGraph e v points ω) = u := by
      funext i
      change Set.projIcc (0 : ℝ) 1 zero_le_one
        ((continuumPacGraph e v points ω i).1) = u i
      simp only [continuumPacGraph, u]
      exact Set.projIcc_of_mem zero_le_one (hlim i).1
    rwa [hrank] at hdense
  have hgraph : graphLift (continuumPacGraph e v points ω) = fun i => (u i, T.pacPath (u i)) := by
    funext i
    have hi : T.h₁ (cutLabel (e ω) (v ω) (points ω) (i + 1)) ∈ Icc (0 : ℝ) 1 := (hlim i).1
    have h1 : rankLift (continuumPacGraph e v points ω) i = u i :=
      Set.projIcc_of_mem zero_le_one hi
    have h2 : (continuumPacGraph e v points ω i).2 = T.pacPath (u i) := by
      change (if h : T.h₁ (cutLabel (e ω) (v ω) (points ω) (i + 1)) ∈ Icc (0 : ℝ) 1
        then T.pacPath ⟨_, h⟩ else 0) = T.pacPath (u i)
      rw [dite_eq_left hi]
    exact Prod.ext h1 h2
  rw [hgraph]
  exact DenseGraphDecoder.H_eq_of_denseRange hu_dense T.pacPath

/-- Decoding the Brownian-excursion graph stream almost surely returns the excursion. -/
theorem excursionGraphStreamLaw_map_H_graphLift :
    excursionGraphStreamLaw.map (DenseGraphDecoder.H ∘ graphLift) =
      (excursionLaw : Measure C(I, ℝ)) := by
  have hmeas : Measurable (DenseGraphDecoder.H ∘ graphLift) :=
    DenseGraphDecoder.measurable_H.comp measurable_graphLift
  rw [excursionGraphStreamLaw, Measure.map_map hmeas measurable_excursionGraph]
  have hprod : ∀ᵐ p ∂((excursionLaw : Measure C(I, ℝ)).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I))),
      ((DenseGraphDecoder.H ∘ graphLift) ∘ excursionGraph) p = Prod.fst p := by
    have hdense : ∀ᵐ p ∂((excursionLaw : Measure C(I, ℝ)).prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure I))), DenseRange p.2 := by
      have hmeas : MeasurableSet {p : C(I, ℝ) × (ℕ → I) | DenseRange p.2} :=
        measurableSet_denseRange_I.preimage measurable_snd
      rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas]
      filter_upwards with f
      filter_upwards [ae_denseRange_of_iid_uniform] with u hu
      exact hu
    filter_upwards [hdense] with p hp
    obtain ⟨f, u⟩ := p
    have hgraph : graphLift (excursionGraph (f, u)) = fun i => (u i, f (u i)) := by
      funext i
      exact Prod.ext (Set.projIcc_of_mem zero_le_one (u i).2) rfl
    change DenseGraphDecoder.H (graphLift (excursionGraph (f, u))) = f
    rw [hgraph]
    exact DenseGraphDecoder.H_eq_of_denseRange hp f
  rw [Measure.map_congr hprod]
  exact (measurePreserving_fst (μ := (excursionLaw : Measure C(I, ℝ)))
    (ν := (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).map_eq

/-! ## Proposition 3.18 -/

/-- **Proposition 3.18** (`prop:loie`): the Pac-Man path has the law of the standard Brownian
excursion. -/
theorem proposition_3_18_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath)
      (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) := by
  have hmeas : Measurable (DenseGraphDecoder.H ∘ graphLift) :=
    DenseGraphDecoder.measurable_H.comp measurable_graphLift
  have hG : AEMeasurable (continuumPacGraph e v points) (P : Measure Ω) :=
    aemeasurable_continuumPacGraph hP
  have hlaw : HasLaw ((DenseGraphDecoder.H ∘ graphLift) ∘ continuumPacGraph e v points)
      (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) := by
    refine ⟨hmeas.aemeasurable.comp_aemeasurable hG, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hG,
      sampled_pac_graph_law_eq hP]
    exact excursionGraphStreamLaw_map_H_graphLift
  refine hlaw.congr ?_
  filter_upwards [ae_H_graphLift_eq_pacPath hP] with ω hω
  exact hω.symm

end

end AdditiveCoalescentCoupling.PacPathLaw
