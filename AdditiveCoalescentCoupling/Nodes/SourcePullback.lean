module

public import AdditiveCoalescentCoupling.Defs.Source
public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs
public import BGW.Fragmentation.BrownianMarkedCutsAux

/-!
# Source pullback for Brownian cut-rain sources

A `BGW.Fragmentation.IsBrownianCutRainSource P e v points ξ` is determined, apart from the
measurability of its three coordinates, by the joint law of `(e, v, points)`. Its slab random
measure `ξ` is an independent datum in the structure, related to `points` by the a.e.
representation field; taking `ξ = slabMeasures ∘ points` makes the representation hold
everywhere.

The main results (source pullback for Theorem 1.1(ii)) are:

* `IsBrownianCutRainSource.comp_of_map_eq`: pullback along a measurable map `W` with
  `P'.map W = P`;
* `IsBrownianCutRainSource.of_jointLaw_eq`: transfer between two probability spaces whose triples
  `(e, v, points)` have the same joint law, with `ξ' = slabMeasures ∘ points'`;
* `IsBrownianCutRainSource.of_map_eq`: the same for a measurable map `Ψ` whose pushforward law is
  the law of a source triple;
* `IsBrownianCutRainSource.exists_of_aemeasurable_map_eq`: the a.e.-measurable version, which
  produces a measurable a.e. modification;
* `exists_isBrownianCutRainSource_of_map_eq_sourceTripleLaw`: the specialization to the canonical
  source law furnished by `BGW.Fragmentation.exists_brownianCutRainSource`.

The helper `SourcePullback.sourceTriple_isBrownianCutRainSource` places the source predicate on
the law of the triple `(e, v, points)`, and `SourcePullback.poisson_slabs_slabMeasures` shows that
any source has the PRM property for the slab measures computed from its slab configurations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.Fragmentation.MarkedPoissonCuts
open BGW.MetricMeasure BGW.Probability
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

namespace SourcePullback

/-- The joint law of the source triple `(e, v, points)` under `P`. -/
noncomputable abbrev sourceTripleLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I)
    (points : Ω → RainSlab → FiniteSlab) :
    ProbabilityMeasure (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)) :=
  P.map (fun ω => (e ω, v ω, points ω))

/-- The restriction of a finite Dirac sum to a measurable set is another finite Dirac sum. -/
theorem exists_restrict_list_dirac {M : Type*} [MeasurableSpace M]
    (L : List M) {A : Set M} (hA : MeasurableSet A) :
    ∃ K : List M, ((L.map Measure.dirac).sum).restrict A = (K.map Measure.dirac).sum := by
  classical
  exact ⟨L.filter (fun p => decide (p ∈ A)), restrict_list_dirac_eq L hA⟩

/-- The slab measures are measurable in the slab configuration. -/
theorem measurable_slabMeasures (q : RainSlab) :
    Measurable (fun points : RainSlab → FiniteSlab => slabMeasures points q) :=
  measurable_finiteSlabMeasure.comp (measurable_pi_apply q)

/-- The slab measures along a measurable family of slab configurations are measurable. -/
theorem measurable_slabMeasures_comp {Ω : Type*} [MeasurableSpace Ω]
    {points : Ω → RainSlab → FiniteSlab} (hpoints : ∀ q, Measurable (fun ω => points ω q))
    (q : RainSlab) : Measurable (fun ω => slabMeasures (points ω) q) :=
  measurable_finiteSlabMeasure.comp (hpoints q)

/-- The source predicate implies the Poisson random measure condition for the slab measures
computed from the slab configurations. -/
theorem poisson_slabs_slabMeasures {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (q : RainSlab) :
    IsPoissonRandomMeasure (P : Measure Ω) (fun ω => slabMeasures (points ω) q) slabIntensity := by
  have hmeas : Measurable (fun ω => slabMeasures (points ω) q) :=
    measurable_slabMeasures_comp hP.measurable_points q
  have hrepr : ∀ᵐ ω ∂(P : Measure Ω), ξ ω q = slabMeasures (points ω) q := by
    filter_upwards [hP.representation q] with ω hω
    simpa only [slabMeasures, finiteSlabMeasure] using hω
  exact prm_congr_ae (hP.poisson_slabs q) (fun ω => slabMeasures (points ω) q) hmeas hrepr

/-- Ordinary independence pulls back along a measurable map with prescribed image measure. -/
theorem indepFun_comp_of_map_eq {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {μ : Measure Ω'} {f : Ω → Ω'} {X : Ω' → α} {Y : Ω' → β}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hf : Measurable f) (hmap : P.map f = μ) (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y μ) : IndepFun (fun ω => X (f ω)) (fun ω => Y (f ω)) P := by
  change IndepFun (X ∘ f) (Y ∘ f) P
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.comp hf).aemeasurable
    (hY.comp hf).aemeasurable]
  change P.map ((fun x => (X x, Y x)) ∘ f) =
    (P.map (X ∘ f)).prod (P.map (Y ∘ f))
  rw [← Measure.map_map (hX.prodMk hY) hf, hmap, ← Measure.map_map hX hf, hmap,
    ← Measure.map_map hY hf, hmap]
  exact h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-- Ordinary independence passes to the image law along a measurable map. -/
theorem indepFun_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Ω'} {A : Ω' → α} {B : Ω' → β}
    (hf : Measurable f) (hA : Measurable A) (hB : Measurable B)
    (h : IndepFun (A ∘ f) (B ∘ f) P) : IndepFun A B (P.map f) := by
  let _ : IsProbabilityMeasure (P.map f) := inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable]
  calc
    (P.map f).map (fun x => (A x, B x)) = P.map ((fun x => (A x, B x)) ∘ f) :=
      Measure.map_map (hA.prodMk hB) hf
    _ = P.map (fun ω => ((A ∘ f) ω, (B ∘ f) ω)) := rfl
    _ = (P.map (A ∘ f)).prod (P.map (B ∘ f)) :=
      h.map_prod_eq_prod_map_map (hA.comp hf).aemeasurable (hB.comp hf).aemeasurable
    _ = ((P.map f).map A).prod ((P.map f).map B) := by
      rw [Measure.map_map hA hf, Measure.map_map hB hf]

/-- The source predicate on the law of the triple `(e, v, points)`, with the projection
coordinates and the slab measures computed from the slab configurations. -/
theorem sourceTriple_isBrownianCutRainSource {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    IsBrownianCutRainSource (sourceTripleLaw P e v points)
      (fun x => x.1) (fun x => x.2.1) (fun x => x.2.2)
      (fun x => slabMeasures (x.2.2)) := by
  let X := C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)
  let T : Ω → X := fun ω => (e ω, v ω, points ω)
  have hT : Measurable T :=
    hP.measurable_excursion.prodMk (hP.measurable_times.prodMk
      (measurable_pi_iff.mpr hP.measurable_points))
  have hlaw_e :
      ((sourceTripleLaw P e v points : ProbabilityMeasure X) : Measure X).map
          (fun x : X => x.1) = (P : Measure Ω).map e := by
    change ((P : Measure Ω).map T).map (fun x : X => x.1) = (P : Measure Ω).map e
    rw [Measure.map_map measurable_fst hT]
    rfl
  have hlaw_v :
      ((sourceTripleLaw P e v points : ProbabilityMeasure X) : Measure X).map
          (fun x : X => x.2.1) = (P : Measure Ω).map v := by
    change ((P : Measure Ω).map T).map (fun x : X => x.2.1) = (P : Measure Ω).map v
    rw [Measure.map_map measurable_snd.fst hT]
    rfl
  refine
    { measurable_excursion := measurable_fst
      excursion_law := ?_
      measurable_times := measurable_snd.fst
      time_law := ?_
      measurable_points := ?_
      poisson_slabs := ?_
      representation := ?_
      independent_slabs := ?_
      independent_excursion_times := ?_
      independent_marks_slabs := ?_ }
  · exact hlaw_e.trans hP.excursion_law
  · exact hlaw_v.trans hP.time_law
  · intro q
    exact (measurable_pi_apply q).comp
      (measurable_snd.snd : Measurable (fun x : X => x.2.2))
  · intro q
    have hξm : Measurable (fun x : X => slabMeasures (x.2.2) q) :=
      (measurable_slabMeasures q).comp
        (measurable_snd.snd : Measurable (fun x : X => x.2.2))
    have hξ : IsPoissonRandomMeasure (P : Measure Ω)
        ((fun x : X => slabMeasures (x.2.2) q) ∘ T) slabIntensity := by
      simpa only [Function.comp_def, T] using poisson_slabs_slabMeasures hP q
    have hcount : ∀ x : X, ∀ A : Set (ℝ≥0 × ℝ), MeasurableSet A →
        ∃ L : List (ℝ≥0 × ℝ),
          ((fun x : X => slabMeasures (x.2.2) q) x).restrict A = (L.map Measure.dirac).sum := by
      intro x A hA
      exact exists_restrict_list_dirac (List.ofFn ((x.2.2) q).2) hA
    exact prm_of_map hT hξm hξ hcount
  · intro q
    exact Filter.Eventually.of_forall fun x => rfl
  · have hX : ∀ q : RainSlab, Measurable (fun x : X => x.2.2 q) := fun q =>
      (measurable_pi_apply q).comp (measurable_snd.snd : Measurable (fun x : X => x.2.2))
    have h := iIndepFun_map hT hX (by simpa only [Function.comp_def, T] using hP.independent_slabs)
    change iIndepFun (fun q x => x.2.2 q) ((P : Measure Ω).map T)
    exact h
  · have h := indepFun_map hT measurable_fst measurable_snd.fst
      (by simpa only [Function.comp_def, T] using hP.independent_excursion_times)
    change IndepFun (fun x : X => x.1) (fun x : X => x.2.1) ((P : Measure Ω).map T)
    exact h
  · have hA : Measurable (fun x : X => (x.1, x.2.1)) := measurable_fst.prodMk measurable_snd.fst
    have hB : Measurable (fun x : X => fun q => x.2.2 q) :=
      measurable_pi_iff.mpr fun q =>
        (measurable_pi_apply q).comp (measurable_snd.snd : Measurable (fun x : X => x.2.2))
    have h := indepFun_map hT hA hB
      (by simpa only [Function.comp_def, T] using hP.independent_marks_slabs)
    change IndepFun (fun x : X => (x.1, x.2.1)) (fun x q => x.2.2 q) ((P : Measure Ω).map T)
    exact h

end SourcePullback

/-- Pulling back a Brownian cut-rain source along a measurable map preserves the source
predicate, with the slab measures taken from the pulled-back slab configurations. -/
theorem IsBrownianCutRainSource.comp_of_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ProbabilityMeasure Ω} {P' : ProbabilityMeasure Ω'}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    {W : Ω' → Ω} (hW : Measurable W) (hmap : (P' : Measure Ω').map W = (P : Measure Ω)) :
    IsBrownianCutRainSource P' (e ∘ W) (v ∘ W) (points ∘ W)
      (fun ω => slabMeasures ((points ∘ W) ω)) := by
  refine
    { measurable_excursion := hP.measurable_excursion.comp hW
      excursion_law := ?_
      measurable_times := hP.measurable_times.comp hW
      time_law := ?_
      measurable_points := fun q => (hP.measurable_points q).comp hW
      poisson_slabs := ?_
      representation := ?_
      independent_slabs := ?_
      independent_excursion_times := ?_
      independent_marks_slabs := ?_ }
  · calc
      (P' : Measure Ω').map (e ∘ W) = ((P' : Measure Ω').map W).map e :=
        (Measure.map_map hP.measurable_excursion hW).symm
      _ = (P : Measure Ω).map e := by rw [hmap]
      _ = (VervaatBridge.law : Measure C(I, ℝ)) := hP.excursion_law
  · calc
      (P' : Measure Ω').map (v ∘ W) = ((P' : Measure Ω').map W).map v :=
        (Measure.map_map hP.measurable_times hW).symm
      _ = (P : Measure Ω).map v := by rw [hmap]
      _ = Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) := hP.time_law
  · intro q
    have hslab : IsPoissonRandomMeasure (P : Measure Ω)
        (fun ω => slabMeasures (points ω) q) slabIntensity :=
      SourcePullback.poisson_slabs_slabMeasures hP q
    exact prm_comp_of_map_eq (P := (P' : Measure Ω')) (μ := (P : Measure Ω)) (f := W)
      (ξ := fun ω => slabMeasures (points ω) q) (η := slabIntensity) hW hmap hslab
  · intro q
    exact Filter.Eventually.of_forall fun ω => rfl
  · exact iIndepFun_comp_of_map_eq hW hmap hP.measurable_points hP.independent_slabs
  · exact SourcePullback.indepFun_comp_of_map_eq (P := (P' : Measure Ω')) (μ := (P : Measure Ω))
      (f := W) (X := e) (Y := v) hW hmap hP.measurable_excursion hP.measurable_times
      hP.independent_excursion_times
  · have hA : Measurable (fun ω => (e ω, v ω)) :=
      hP.measurable_excursion.prodMk hP.measurable_times
    have hB : Measurable (fun ω q => points ω q) :=
      measurable_pi_iff.mpr hP.measurable_points
    exact SourcePullback.indepFun_comp_of_map_eq hW hmap hA hB hP.independent_marks_slabs

/-- `IsBrownianCutRainSource` is determined by the joint law of `(e, v, points)` (plus the
measurability of the coordinates), with the slab measures taken from the slab configurations. -/
theorem IsBrownianCutRainSource.of_jointLaw_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ProbabilityMeasure Ω} {P' : ProbabilityMeasure Ω'}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    {e' : Ω' → C(I, ℝ)} {v' : Ω' → ℕ → I}
    {points' : Ω' → RainSlab → FiniteSlab}
    (he' : Measurable e') (hv' : Measurable v')
    (hp' : ∀ q, Measurable (fun ω => points' ω q))
    (hlaw : (P' : Measure Ω').map (fun ω => (e' ω, v' ω, points' ω)) =
      (P : Measure Ω).map (fun ω => (e ω, v ω, points ω))) :
    IsBrownianCutRainSource P' e' v' points' (fun ω => slabMeasures (points' ω)) := by
  let T' : Ω' → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) :=
    fun ω => (e' ω, v' ω, points' ω)
  have hT' : Measurable T' :=
    he'.prodMk (hv'.prodMk (measurable_pi_iff.mpr hp'))
  have hmap : (P' : Measure Ω').map T' =
      (SourcePullback.sourceTripleLaw P e v points : Measure
        (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab))) := by
    simpa only [T', SourcePullback.sourceTripleLaw, ProbabilityMeasure.toMeasure_map] using hlaw
  have h := IsBrownianCutRainSource.comp_of_map_eq
    (SourcePullback.sourceTriple_isBrownianCutRainSource hP) hT' hmap
  simpa only [Function.comp_def, T'] using h

/-- Source pullback for a measurable map on the source-triple space: if `Ψ` is measurable and
`P'.map Ψ` is the law of the source triple `(e, v, points)` under `P`, then the components of `Ψ`
form a Brownian cut-rain source with the slab measures from its slab configurations. -/
theorem IsBrownianCutRainSource.of_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ProbabilityMeasure Ω} {P' : ProbabilityMeasure Ω'}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    {Ψ : Ω' → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)}
    (hΨ : Measurable Ψ)
    (hmap : (P' : Measure Ω').map Ψ =
      (P : Measure Ω).map (fun ω => (e ω, v ω, points ω))) :
    IsBrownianCutRainSource P' (fun ω => (Ψ ω).1) (fun ω => (Ψ ω).2.1)
      (fun ω => (Ψ ω).2.2) (fun ω => slabMeasures ((Ψ ω).2.2)) := by
  have hfun : (fun ω => ((Ψ ω).1, (Ψ ω).2.1, (Ψ ω).2.2)) = Ψ := by
    funext ω
    rcases Ψ ω with ⟨a, b, c⟩
    rfl
  refine IsBrownianCutRainSource.of_jointLaw_eq hP
    (measurable_fst.comp hΨ) (measurable_snd.fst.comp hΨ)
    (fun q => (measurable_pi_apply q).comp (measurable_snd.snd.comp hΨ)) ?_
  rw [hfun]
  exact hmap

/-- If `Ψ` is only a.e. measurable and its law is the law of a source triple, then a measurable
a.e. modification `Ψ'` of `Ψ` has components forming a Brownian cut-rain source with
`ξ = slabMeasures ∘ points`. The original `Ψ` itself need not be measurable, and the measurability
fields of `IsBrownianCutRainSource` are not determined by the law. -/
theorem IsBrownianCutRainSource.exists_of_aemeasurable_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ProbabilityMeasure Ω} {P' : ProbabilityMeasure Ω'}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    {Ψ : Ω' → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)}
    (hΨ : AEMeasurable Ψ (P' : Measure Ω'))
    (hmap : (P' : Measure Ω').map Ψ =
      (P : Measure Ω).map (fun ω => (e ω, v ω, points ω))) :
    ∃ Ψ' : Ω' → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab),
      Measurable Ψ' ∧ Ψ' =ᵐ[(P' : Measure Ω')] Ψ ∧
      IsBrownianCutRainSource P' (fun ω => (Ψ' ω).1) (fun ω => (Ψ' ω).2.1)
        (fun ω => (Ψ' ω).2.2) (fun ω => slabMeasures ((Ψ' ω).2.2)) := by
  refine ⟨hΨ.mk, hΨ.measurable_mk, hΨ.ae_eq_mk.symm, ?_⟩
  refine IsBrownianCutRainSource.of_map_eq hP hΨ.measurable_mk ?_
  exact (Measure.map_congr hΨ.ae_eq_mk.symm).trans hmap

/-- The source-pullback statement for the canonical source law furnished by
`BGW.Fragmentation.exists_brownianCutRainSource`. There is a probability measure `L` on the source
triple space, the law of the canonical triple, such that any measurable map `Ψ` with `P.map Ψ = L`
has components forming a Brownian cut-rain source with `ξ = slabMeasures ∘ points`. -/
theorem exists_isBrownianCutRainSource_of_map_eq_sourceTripleLaw :
    ∃ L : ProbabilityMeasure (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
        (Ψ : Ω → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)),
        Measurable Ψ →
        (P : Measure Ω).map Ψ =
          (L : Measure (C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab))) →
        IsBrownianCutRainSource P (fun ω => (Ψ ω).1) (fun ω => (Ψ ω).2.1)
          (fun ω => (Ψ ω).2.2) (fun ω => slabMeasures ((Ψ ω).2.2)) := by
  classical
  obtain ⟨Ω₀, mΩ₀, _hBorel, P₀, e₀, v₀, points₀, ξ₀, hP₀⟩ :=
    BGW.Fragmentation.exists_brownianCutRainSource
  let _ : MeasurableSpace Ω₀ := mΩ₀
  refine ⟨SourcePullback.sourceTripleLaw P₀ e₀ v₀ points₀, ?_⟩
  intro Ω _ P Ψ hΨ hmap
  exact IsBrownianCutRainSource.of_map_eq hP₀ hΨ hmap

end AdditiveCoalescentCoupling
