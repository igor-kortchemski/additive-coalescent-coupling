module

public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Nodes.SourceCanonical
public import AdditiveCoalescentCoupling.Nodes.SourcePullback
public import AdditiveCoalescentCoupling.Nodes.KernelRandomization
public import BGW.MetricMeasure.RootedGHPCompleteness
public import BGW.MetricMeasure.RootedGHPSeparability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Helper module for Theorem 4.1

Owned by the proof of Theorem 4.1 (Broutin–Wang, Theorem 3.2(c)). The statements file imports
this module, so the theorem `Proofs.theorem_4_1_aux` proved here fills the frozen hole.

The proof builds the kernel from the canonical Brownian cut-rain source furnished by
`BGW.Fragmentation.exists_brownianCutRainSource`:
`K := condDistrib Y₀ X₀ P₀`, where `X₀` is the Brownian cut tree and `Y₀` the original CRT
class. The joint law `(X₀, Y₀)` is transferred to every source by the common measurable code
`(e, v, slabTests ∘ points)` of B12b.4–B12b.5, using the invariance of the cut tree under the
normalized slab measures (B12b.3) and the canonical law of the normalized coordinates (B12b.2).
The first marginal is `crtLaw` by the Brownian cut-tree law (Theorem 2.1, `brownianCutTree_hasLaw_standard`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

namespace Proofs

/-- The coding of a rooted measured tree by an excursion is measurable. This is the public
version of the coding stability theorem used for the CRT class. -/
theorem measurable_crtClass : Measurable crtClass :=
  Coding.measurable_rootedMeasuredGHSpace.comp
    (continuous_const_smul (2 : ℝ) :
      Continuous (fun e : C(I, ℝ) => (2 : ℝ) • e)).measurable

/-- The normalized coordinates `(e, v, slabMeasures ∘ points)` of a source are measurable as soon
as their three components are. -/
theorem measurable_normalizedCoordinates {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v)
    (hpoints : ∀ q, Measurable (fun ω => points ω q)) :
    Measurable (normalizedCoordinates e v points) := by
  refine Measurable.prodMk (he.prodMk hv) ?_
  exact measurable_pi_iff.mpr fun q =>
    SourcePullback.measurable_slabMeasures_comp hpoints q

/-- The measurable code of a source used for the common-code transfer: the excursion, the
uniform times and the countable slab test code of B12b.4. -/
noncomputable def normalizedSlabCode {Ω : Type*} (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I)
    (points : Ω → RainSlab → FiniteSlab) :
    Ω → (C(I, ℝ) × (ℕ → I)) × (RainSlab → Finset ℕ → ℝ≥0∞) :=
  fun ω => ((e ω, v ω), slabTests (points ω))

/-- The common code is measurable when its components are. -/
theorem measurable_normalizedSlabCode {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v)
    (hpoints : ∀ q, Measurable (fun ω => points ω q)) :
    Measurable (normalizedSlabCode e v points) := by
  refine Measurable.prodMk (he.prodMk hv) ?_
  exact measurable_slabTests.comp (measurable_pi_iff.mpr hpoints)

/-- The law of the common code is canonical: it depends only on the canonical law of the
normalized coordinates (B12b.2). -/
theorem map_normalizedSlabCode {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (normalizedSlabCode e v points) =
      (brownianMarkCoordinatesLaw.toMeasure.prod
        (Measure.infinitePi (fun _ : RainSlab => slabLaw))).map
        (fun z : (C(I, ℝ) × (ℕ → I)) × (RainSlab → Measure (ℝ≥0 × ℝ)) =>
          (z.1, fun q s => z.2 q (SourceCanonical.slabTestSet s))) := by
  let φ : (C(I, ℝ) × (ℕ → I)) × (RainSlab → Measure (ℝ≥0 × ℝ)) →
      (C(I, ℝ) × (ℕ → I)) × (RainSlab → Finset ℕ → ℝ≥0∞) :=
    fun z => (z.1, fun q s => z.2 q (SourceCanonical.slabTestSet s))
  have hφ : Measurable φ := by
    refine Measurable.prodMk measurable_fst ?_
    refine measurable_pi_iff.mpr fun q => measurable_pi_iff.mpr fun s => ?_
    exact (Measure.measurable_coe (SourceCanonical.measurableSet_slabTestSet s)).comp
      ((measurable_pi_apply q).comp measurable_snd)
  have hcoord : Measurable (normalizedCoordinates e v points) :=
    measurable_normalizedCoordinates hP.measurable_excursion hP.measurable_times
      hP.measurable_points
  have hcomp : normalizedSlabCode e v points = φ ∘ normalizedCoordinates e v points := by
    funext ω
    rfl
  rw [hcomp, ← Measure.map_map hφ hcoord, map_normalizedCoordinates hP]

/-- The common measurable code has the same law for any two Brownian cut-rain sources. -/
theorem map_normalizedSlabCode_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ProbabilityMeasure Ω} {P' : ProbabilityMeasure Ω'}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    {e' : Ω' → C(I, ℝ)} {v' : Ω' → ℕ → I} {points' : Ω' → RainSlab → FiniteSlab}
    {ξ' : Ω' → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (hP' : IsBrownianCutRainSource P' e' v' points' ξ') :
    (P : Measure Ω).map (normalizedSlabCode e v points) =
      (P' : Measure Ω').map (normalizedSlabCode e' v' points') := by
  rw [map_normalizedSlabCode hP, map_normalizedSlabCode hP']

/-- Any two Brownian cut-rain sources have the same joint law of the cut tree and the original
CRT class. The transfer is by the common measurable code of B12b.4 and the invariance of the cut
tree under the normalized slab measures (B12b.3). -/
theorem map_cutTree_crtClass_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {P' : ProbabilityMeasure Ω'}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    {e' : Ω' → C(I, ℝ)} {v' : Ω' → ℕ → I} {points' : Ω' → RainSlab → FiniteSlab}
    {ξ' : Ω' → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    (hP' : IsBrownianCutRainSource P' e' v' points' ξ')
    [StandardBorelSpace Ω'] [Nonempty Ω'] :
    (P : Measure Ω).map (fun ω =>
        (brownianCutTree (e ω) (v ω) (points ω), crtClass (e ω))) =
      (P' : Measure Ω').map (fun ω =>
        (brownianCutTree (e' ω) (v' ω) (points' ω), crtClass (e' ω))) := by
  have hZ : Measurable (normalizedSlabCode e v points) :=
    measurable_normalizedSlabCode hP.measurable_excursion hP.measurable_times
      hP.measurable_points
  have hZ' : Measurable (normalizedSlabCode e' v' points') :=
    measurable_normalizedSlabCode hP'.measurable_excursion hP'.measurable_times
      hP'.measurable_points
  have hZlaw : (P : Measure Ω).map (normalizedSlabCode e v points) =
      (P' : Measure Ω').map (normalizedSlabCode e' v' points') :=
    map_normalizedSlabCode_eq hP hP'
  refine map_eq_of_common_code hZ hZ' hZlaw ?_ ?_ ?_
  · exact ((brownianCutTree_hasLaw_standard hP).aemeasurable).prodMk
      (measurable_crtClass.comp hP.measurable_excursion).aemeasurable
  · exact ((brownianCutTree_hasLaw_standard hP').aemeasurable).prodMk
      (measurable_crtClass.comp hP'.measurable_excursion).aemeasurable
  · intro ω₁ ω₂ h
    have h1 : (e ω₁, v ω₁) = (e' ω₂, v' ω₂) := congrArg Prod.fst h
    have h2 : slabTests (points ω₁) = slabTests (points' ω₂) := congrArg Prod.snd h
    have he : e ω₁ = e' ω₂ := congrArg Prod.fst h1
    have hv : v ω₁ = v' ω₂ := congrArg Prod.snd h1
    have hp : slabMeasures (points ω₁) = slabMeasures (points' ω₂) :=
      (slabTests_eq_iff (points ω₁) (points' ω₂)).mp h2
    refine Prod.ext ?_ ?_
    · rw [he, hv]
      exact brownianCutTree_congr_slabMeasures hp
    · rw [he]

/-- **Theorem 4.1** (Broutin–Wang, Theorem 3.2(c)). There exists a Markov kernel `K` from the
Brownian CRT to itself such that for every Brownian cut-rain source, `(Cut(T), T)` has law
`crtLaw ⊗ₘ K`. -/
theorem theorem_4_1_aux :
    ∃ K : ProbabilityTheory.Kernel RootedMeasuredGHSpace.{0} RootedMeasuredGHSpace.{0},
      IsMarkovKernel K ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        (crtLaw : Measure RootedMeasuredGHSpace.{0}) ⊗ₘ K =
          (P : Measure Ω).map fun ω => (brownianCutTree (e ω) (v ω) (points ω), crtClass (e ω)) := by
  obtain ⟨Ω₀, mΩ₀, hBorel₀, P₀, e₀, v₀, points₀, ξ₀, hP₀⟩ :=
    BGW.Fragmentation.exists_brownianCutRainSource
  let _ : MeasurableSpace Ω₀ := mΩ₀
  have _ : StandardBorelSpace Ω₀ := hBorel₀
  have _ : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure (P₀ : Measure Ω₀)
  have _ : Nonempty RootedMeasuredGHSpace.{0} := ⟨crtClass 0⟩
  let X₀ : Ω₀ → RootedMeasuredGHSpace.{0} :=
    fun ω => brownianCutTree (e₀ ω) (v₀ ω) (points₀ ω)
  let Y₀ : Ω₀ → RootedMeasuredGHSpace.{0} := fun ω => crtClass (e₀ ω)
  let K : ProbabilityTheory.Kernel RootedMeasuredGHSpace.{0} RootedMeasuredGHSpace.{0} :=
    condDistrib Y₀ X₀ (P₀ : Measure Ω₀)
  refine ⟨K, inferInstance, ?_⟩
  intro Ω _ _ P e v points ξ hP
  have hX₀_ae : AEMeasurable X₀ (P₀ : Measure Ω₀) :=
    (brownianCutTree_hasLaw_standard hP₀).aemeasurable
  have hY₀_ae : AEMeasurable Y₀ (P₀ : Measure Ω₀) :=
    (measurable_crtClass.comp hP₀.measurable_excursion).aemeasurable
  have hcomp₀ : (crtLaw : Measure RootedMeasuredGHSpace.{0}) ⊗ₘ K =
      (P₀ : Measure Ω₀).map (fun ω => (X₀ ω, Y₀ ω)) := by
    rw [← (brownianCutTree_hasLaw_standard hP₀).map_eq]
    exact compProd_map_condDistrib hX₀_ae hY₀_ae
  rw [hcomp₀]
  exact (map_cutTree_crtClass_eq hP hP₀).symm

end Proofs

end AdditiveCoalescentCoupling
