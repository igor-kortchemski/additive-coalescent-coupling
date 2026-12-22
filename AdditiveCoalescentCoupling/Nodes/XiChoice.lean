module

public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Nodes.AeMemMap
public import AdditiveCoalescentCoupling.Nodes.HalfAgreement
public import AdditiveCoalescentCoupling.Nodes.PacRouting
public import AdditiveCoalescentCoupling.Nodes.RecoveryGood
public import AdditiveCoalescentCoupling.Nodes.SingletonHalfRouted
public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs

/-!
# Proposition 4.3: the choice map `Ξ` and its assembly (X1, X2, X3)

We construct the deterministic map `Ξ : C(I, ℝ) → HalfRoutedSpace` by classical choice over
deterministic cut inputs, with the singleton half-routed tree as fallback.  We prove:

* `Xi_valid`: every value of `Ξ` is a half-routed tree;
* `Xi_rightInverse_of_realizable`: `Ξ` is a right inverse on realizable paths;
* `Xi_leftInverse_of_good`: `Ξ` is a left inverse up to isomorphism on good inputs (via X3);
* `proposition_4_3_of_3_18`: Proposition 4.3 conditional on Proposition 3.18.

The hypothesis `h318` is stated for sources in the canonical universe `Type`, since the canonical
source furnished by `BGW.Fragmentation.exists_brownianCutRainSource` lives in `Type`; the
universe-polymorphic Proposition 3.18 specializes to it immediately.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace XiChoice

/-- The deterministic input of the cut-tree: an excursion, i.i.d. sample times, and the slab
points of the rain. -/
abbrev CutInput : Type :=
  C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)

/-- The routed cut-tree of a deterministic cut input. -/
noncomputable def fullTree (z : CutInput) :
    RoutedTree (CutTreeCarrier z.1 z.2.1 z.2.2) :=
  routedCutTree z.1 z.2.1 z.2.2

/-- The half-routed cut-tree of a deterministic cut input. -/
noncomputable def halfCut (z : CutInput) :
    HalfRoutedTree (CutTreeCarrier z.1 z.2.1 z.2.2) :=
  cutHalfRoutedTree z.1 z.2.1 z.2.2

/-- The half-routed cut-tree bundled as a half-routed space. -/
noncomputable def bundleCut (z : CutInput) : HalfRoutedSpace where
  carrier := CutTreeCarrier z.1 z.2.1 z.2.2
  tree := halfCut z

/-- The deterministic good predicate for a cut input: the routed cut-tree has the recovery data
and its half-routed version belongs to the half-routed space. -/
def Good (z : CutInput) : Prop :=
  (fullTree z).RecoveryGood ∧ (halfCut z).IsHalfRoutedTree

/-- `f` is realized by `z` if `z` is good and the Pac-Man path of its half-routed cut-tree is
`f`. -/
def Realizes (f : C(I, ℝ)) (z : CutInput) : Prop :=
  Good z ∧ (halfCut z).pacPath = f

/-- The deterministic choice map `Ξ : C(I, ℝ) → 𝕋_HR`: a chosen realizer when one exists, and
the singleton half-routed space otherwise. -/
noncomputable def Xi (f : C(I, ℝ)) : HalfRoutedSpace := by
  classical
  exact if h : ∃ z, Realizes f z then bundleCut h.choose else singletonHalfRoutedSpace

/-- Every value of `Ξ` is a half-routed tree. -/
theorem Xi_valid (f : C(I, ℝ)) : (Xi f).tree.IsHalfRoutedTree := by
  classical
  unfold Xi
  by_cases h : ∃ z, Realizes f z
  · rw [dite_eq_left h]
    exact (h.choose_spec.1).2
  · rw [dite_eq_right h]
    exact singletonHalfRoutedSpace_isHalfRoutedTree

/-- `Ξ` is a right inverse on realizable paths. -/
theorem Xi_rightInverse_of_realizable {f : C(I, ℝ)} (hf : ∃ z, Realizes f z) :
    (Xi f).tree.pacPath = f := by
  classical
  unfold Xi
  rw [dite_eq_left hf]
  exact (Classical.choose_spec hf).2

/-- `Ξ` is a left inverse up to half-routed isomorphism on good inputs, using X3. -/
theorem Xi_leftInverse_of_good {z : CutInput} (hz : Good z) :
    (Xi (halfCut z).pacPath).tree.IsIsomorphic (halfCut z) := by
  classical
  set f : C(I, ℝ) := (halfCut z).pacPath
  have hex : ∃ z', Realizes f z' := ⟨z, hz, rfl⟩
  set z' : CutInput := hex.choose
  have hz' : Good z' ∧ (halfCut z').pacPath = f := hex.choose_spec
  have hXi : Xi f = bundleCut z' := by
    unfold Xi
    rw [dite_eq_left hex]
  rw [hXi]
  change (halfCut z').IsIsomorphic (halfCut z)
  have hpath' : (fullTree z').pacPath = (halfCut z').pacPath := by
    rw [show halfCut z' = HalfAgreement.half (fullTree z') from rfl]
    exact (HalfAgreement.half_pacPath_eq (T := fullTree z') hz'.1.1.isGood).symm
  have hpath : (fullTree z).pacPath = (halfCut z).pacPath := by
    rw [show halfCut z = HalfAgreement.half (fullTree z) from rfl]
    exact (HalfAgreement.half_pacPath_eq (T := fullTree z) hz.1.isGood).symm
  have heq : (fullTree z').pacPath = (fullTree z).pacPath := by
    rw [hpath', hpath, hz'.2]
  have hiso := PacRouting.half_isIsomorphic_of_pacPath_eq (T := fullTree z') (U := fullTree z)
    hz'.1.1 hz.1 heq
  simpa only [halfCut, fullTree, HalfAgreement.cutHalfRoutedTree_eq_half] using hiso

/-- A Brownian cut-rain source realizes its cut-tree input almost surely. -/
theorem ae_realizes_cutInput {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Realizes (routedCutTree (e ω) (v ω) (points ω)).pacPath
        (e ω, v ω, points ω) := by
  filter_upwards [ae_routedCutTree_recoveryGood hP] with ω hω
  refine ⟨⟨hω.1, hω.2.1⟩, ?_⟩
  exact hω.2.2

/-- On the canonical Brownian cut-rain source, the realizable set has full `excursionLaw`
measure, assuming Proposition 3.18. -/
theorem ae_realizable_excursionLaw
    (h318 : ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
      (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
      (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      IsBrownianCutRainSource P e v points ξ →
      HasLaw (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath)
        (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω)) :
    ∀ᵐ f ∂(excursionLaw : Measure C(I, ℝ)), ∃ z, Realizes f z := by
  obtain ⟨Ω₀, mΩ₀, hBorel₀, P₀, e₀, v₀, points₀, ξ₀, hP₀⟩ :=
    BGW.Fragmentation.exists_brownianCutRainSource
  let _XiChoiceMeasurableSpace : MeasurableSpace Ω₀ := mΩ₀
  let _XiChoiceStandardBorelSpace : StandardBorelSpace Ω₀ := hBorel₀
  let _XiChoiceNonempty : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure (P₀ : Measure Ω₀)
  let F₀ : Ω₀ → C(I, ℝ) :=
    fun ω => (routedCutTree (e₀ ω) (v₀ ω) (points₀ ω)).pacPath
  have hLaw : HasLaw F₀ (excursionLaw : Measure C(I, ℝ)) (P₀ : Measure Ω₀) :=
    h318 P₀ e₀ v₀ points₀ ξ₀ hP₀
  have hA : ∀ᵐ ω ∂(P₀ : Measure Ω₀), F₀ ω ∈ {f : C(I, ℝ) | ∃ z, Realizes f z} := by
    filter_upwards [ae_realizes_cutInput hP₀] with ω hω
    exact ⟨(e₀ ω, v₀ ω, points₀ ω), hω⟩
  have hfull : ∀ᵐ f ∂((P₀ : Measure Ω₀).map F₀), ∃ z, Realizes f z :=
    ae_mem_of_ae_mem_map_standardBorel (P₀ : Measure Ω₀) hLaw.aemeasurable hA
  rw [hLaw.map_eq] at hfull
  exact hfull

/-- **Proposition 4.3**, conditional on Proposition 3.18. -/
theorem proposition_4_3_of_3_18
    (h318 : ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
      (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
      (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      IsBrownianCutRainSource P e v points ξ →
      HasLaw (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath)
        (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω)) :
    ∃ Ξ : C(I, ℝ) → HalfRoutedSpace,
      (∀ f, (Ξ f).tree.IsHalfRoutedTree) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        ∀ᵐ ω ∂(P : Measure Ω),
          (cutHalfRoutedTree (e ω) (v ω) (points ω)).IsHalfRoutedTree ∧
          (Ξ (cutHalfRoutedTree (e ω) (v ω) (points ω)).pacPath).tree.IsIsomorphic
            (cutHalfRoutedTree (e ω) (v ω) (points ω))) ∧
      ∀ᵐ f ∂(excursionLaw : Measure C(I, ℝ)), (Ξ f).tree.pacPath = f := by
  refine ⟨Xi, Xi_valid, ?_, ?_⟩
  · intro Ω _ _ P e v points ξ hP
    filter_upwards [ae_routedCutTree_recoveryGood hP] with ω hω
    have hgood : Good (e ω, v ω, points ω) := ⟨hω.1, hω.2.1⟩
    refine ⟨hω.2.1, ?_⟩
    change (Xi (halfCut (e ω, v ω, points ω)).pacPath).tree.IsIsomorphic
      (halfCut (e ω, v ω, points ω))
    exact Xi_leftInverse_of_good hgood
  · filter_upwards [ae_realizable_excursionLaw h318] with f hf
    exact Xi_rightInverse_of_realizable hf

end XiChoice

end AdditiveCoalescentCoupling
