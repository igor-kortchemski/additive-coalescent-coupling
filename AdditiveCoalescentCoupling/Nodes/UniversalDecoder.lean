module

public import AdditiveCoalescentCoupling.Nodes.PacPathDecoder
public import AdditiveCoalescentCoupling.Nodes.FrozenRainLaw
public import AdditiveCoalescentCoupling.Nodes.HewittSavage
public import AdditiveCoalescentCoupling.Nodes.SourceCodeMeasurable
public import AdditiveCoalescentCoupling.Statements.Batch2
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Fresh-label decoding and the universal measurable decoder `Φ` (B11a and T1i)

This module proves:

* B11a (`ae_ae_H_fresh`): for every Brownian cut-rain source, the total measurable decoder `H`
  of `PacPathDecoder` recovers the Pac-Man path from the observation of the source rain at an
  independent fresh sequence of uniform labels, almost surely in the source and in the fresh
  labels.

* T1i (`Φ` and `measurable_Φ`, `ae_Φ_sourceCode_eq`): the universal measurable map from
  observation codes to continuous paths,
  `Φ(c) = J⁻¹((n, q) ↦ c {o | q < H o (densePoint n)})`,
  decodes `pacPath` almost surely from `sourceCode`.

* Conditional Theorem 1.1(i)
  (`theorem_1_1_part_i_of_proposition_3_18`): assuming Proposition 3.18 for a source, `Φ ∘ sourceCode`
  has the Brownian excursion law, and the ranked-masses identity of Proposition 3.11 holds with
  `Φ ∘ sourceCode` in place of `pacPath`.

The proof of B11a combines finite-permutation invariance of `H` (`PacPathDecoder.H_permObservation`)
with the Hewitt–Savage lemma (`HewittSavage.ae_eq_of_fin_support_perm`) and the frozen-rain
joint-law equality (`FrozenRainLaw.frozenRain_jointLaw_eq_source`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace UniversalDecoder

open PacPathDecoder FrozenRainLaw

/-! ### Permutation shift and L1 on fresh probes -/

/-- Shift a permutation of `ℕ` to a permutation of `ℕ` fixing `0`, acting on the positive
labels `i + 1 ↦ π i + 1`. -/
def shiftPerm (π : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun := fun n => Nat.casesOn n 0 (fun i => π i + 1)
  invFun := fun n => Nat.casesOn n 0 (fun i => π.symm i + 1)
  left_inv := by
    intro n
    cases n with
    | zero => rfl
    | succ i => simp
  right_inv := by
    intro n
    cases n with
    | zero => rfl
    | succ i => simp

/-- The shifted permutation fixes the root label `0`. -/
theorem shiftPerm_zero (π : Equiv.Perm ℕ) : shiftPerm π 0 = 0 := rfl

/-- The shifted permutation acts on positive labels by `π`. -/
theorem shiftPerm_succ (π : Equiv.Perm ℕ) (i : ℕ) : shiftPerm π (i + 1) = π i + 1 := rfl

/-- A permutation that fixes all sufficiently large labels has finite support. -/
theorem finite_support_of_eventually_eq {π : Equiv.Perm ℕ}
    (hπ : ∃ N, ∀ n ≥ N, π n = n) : {m : ℕ | π m ≠ m}.Finite := by
  obtain ⟨N, hN⟩ := hπ
  have hfin : {i : ℕ | π i ≠ i}.Finite := by
    refine (Set.finite_lt_nat N).subset ?_
    intro i hi
    by_contra hnot
    exact hi (hN i (not_lt.mp hnot))
  exact hfin

/-- Shifting preserves finite support. -/
theorem shiftPerm_finiteSupport {π : Equiv.Perm ℕ} (hπ : ∃ N, ∀ n ≥ N, π n = n) :
    {m : ℕ | shiftPerm π m ≠ m}.Finite := by
  have hfin : {i : ℕ | π i ≠ i}.Finite := finite_support_of_eventually_eq hπ
  have hsub : {m : ℕ | shiftPerm π m ≠ m} ⊆ insert 0 (Nat.succ '' {i | π i ≠ i}) := by
    intro m hm
    cases m with
    | zero => exact Or.inl rfl
    | succ i =>
      simp only [Set.mem_ofPred_eq, shiftPerm_succ, Nat.succ_ne_succ_iff] at hm
      exact Or.inr ⟨i, hm, rfl⟩
  exact ((hfin.image Nat.succ).insert 0).subset hsub

/-- Precomposition of the probe marks by `π` corresponds to shifting the labels by
`shiftPerm π`. -/
theorem crtMark_comp_shiftPerm (e : C(I, ℝ)) (w : ℕ → I) (π : Equiv.Perm ℕ) :
    crtMark e (w ∘ π) = crtMark e w ∘ shiftPerm π := by
  funext i
  cases i <;> rfl

/-- Reindexing the probe points by a permutation permutes the observation labels. -/
theorem observe_comp_eq_permObservation {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (R : Measure (ℝ≥0 × X)) (x : ℕ → X) (π : Equiv.Perm ℕ) :
    observe R (x ∘ π) = CountDecoder.permObservation π (observe R x) := rfl

/-- Precomposing the probe sequence by `π` applies the shifted label permutation to the probe
observation. -/
theorem probeObs_comp_shiftPerm (e : C(I, ℝ)) (x : ℕ → I) (p : RainSlab → FiniteSlab)
    (π : Equiv.Perm ℕ) (w : ℕ → I) :
    probeObs (e, x, p) (w ∘ π) =
      CountDecoder.permObservation (shiftPerm π) (probeObs (e, x, p) w) := by
  unfold probeObs
  rw [crtMark_comp_shiftPerm]
  exact observe_comp_eq_permObservation _ _ _

/-- L1 on fresh probes: `H` of the frozen-rain probe observation is invariant under every
finitely supported permutation of the probe coordinates. -/
theorem H_probeObs_frozen_comp (e : C(I, ℝ)) (p : RainSlab → FiniteSlab)
    (π : Equiv.Perm ℕ) (hπ : ∃ N, ∀ n ≥ N, π n = n) (w : ℕ → I) :
    H (probeObs (e, frozenTimes, p) (w ∘ π)) =
      H (probeObs (e, frozenTimes, p) w) := by
  rw [probeObs_comp_shiftPerm]
  exact H_permObservation (shiftPerm π) (shiftPerm_zero π) (shiftPerm_finiteSupport hπ) _

/-! ### L3 for the frozen rain at fixed coding and slab data -/

/-- Hewitt–Savage for the frozen-rain observation: for every fixed `e` and slab configuration
`p`, the value `H (probeObs (e, frozenTimes, p) w)` is almost surely constant in the iid probe
sequence `w`. -/
theorem ae_eq_H_probeObs_frozen (e : C(I, ℝ)) (p : RainSlab → FiniteSlab) :
    ∀ᵐ z ∂((probeLaw : Measure (ℕ → I)).prod (probeLaw : Measure (ℕ → I))),
      H (probeObs (e, frozenTimes, p) z.1) =
        H (probeObs (e, frozenTimes, p) z.2) := by
  have hf : Measurable (fun w : ℕ → I => H (probeObs (e, frozenTimes, p) w)) :=
    measurable_H.comp (SourceCodeMeasurable.measurable_probeObs_apply _)
  have h := ae_eq_of_fin_support_perm (μ := (volume : Measure I))
    (fun w : ℕ → I => H (probeObs (e, frozenTimes, p) w)) hf
    (fun π hπ w => H_probeObs_frozen_comp e p π hπ w)
  simpa only [probeLaw] using h

/-! ### Lifting the frozen-rain equality to the source -/

/-- If a measurable relation `Q e p v w` holds for `(v, w)` almost surely under `ν × γ` for
every fixed `(e, p)`, then it holds almost surely for `(e, v, w, p)` under
`μ × (ν × (γ × ρ))`. -/
private theorem ae_prod_four_of_forall_ae_prod
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {μ : Measure α} {ν : Measure β} {κ : Measure γ} {ρ : Measure δ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    [IsProbabilityMeasure ρ]
    (Q : α → δ → β → γ → Prop)
    (hQ : MeasurableSet {x : α × δ × β × γ | Q x.1 x.2.1 x.2.2.1 x.2.2.2})
    (h : ∀ a d, ∀ᵐ z ∂(ν.prod κ), Q a d z.1 z.2) :
    ∀ᵐ x ∂(μ.prod (ν.prod (κ.prod ρ))), Q x.1 x.2.2.2 x.2.1 x.2.2.1 := by
  have step1 : ∀ a, ∀ᵐ d ∂ρ, ∀ᵐ z ∂(ν.prod κ), Q a d z.1 z.2 :=
    fun a => Filter.Eventually.of_forall (h a)
  have step2 : ∀ a, ∀ᵐ z ∂(ν.prod κ), ∀ᵐ d ∂ρ, Q a d z.1 z.2 := by
    intro a
    refine (Measure.ae_ae_comm (μ := ρ) (ν := ν.prod κ)
      (p := fun d z => Q a d z.1 z.2) ?_).mp (step1 a)
    exact hQ.preimage (measurable_const.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
  have step3 : ∀ a, ∀ᵐ x ∂(ν.prod (κ.prod ρ)), Q a x.2.2 x.1 x.2.1 := by
    intro a
    have h3 : ∀ᵐ v ∂ν, ∀ᵐ w ∂κ, ∀ᵐ d ∂ρ, Q a d v w :=
      Measure.ae_ae_of_ae_prod (step2 a)
    have h4 : ∀ᵐ v ∂ν, ∀ᵐ d ∂ρ, ∀ᵐ w ∂κ, Q a d v w := by
      refine Filter.Eventually.mono h3 ?_
      intro v hv
      refine (Measure.ae_ae_comm (μ := κ) (ν := ρ)
        (p := fun w d => Q a d v w) ?_).mp hv
      exact hQ.preimage (measurable_const.prodMk
        (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))
    have h5 : ∀ᵐ v ∂ν, ∀ᵐ y ∂(κ.prod ρ), Q a y.2 v y.1 := by
      refine Filter.Eventually.mono h4 ?_
      intro v hv
      have hmeas_dw : MeasurableSet {x : δ × γ | Q a x.1 v x.2} :=
        hQ.preimage (measurable_const.prodMk
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      have hv' : ∀ᵐ w ∂κ, ∀ᵐ d ∂ρ, Q a d v w :=
        (Measure.ae_ae_comm (μ := ρ) (ν := κ) (p := fun d w => Q a d v w) hmeas_dw).mp hv
      have hmeas_wd : MeasurableSet {y : γ × δ | Q a y.2 v y.1} :=
        hQ.preimage (measurable_const.prodMk
          (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))
      exact (Measure.ae_prod_iff_ae_ae (μ := κ) (ν := ρ)
        (p := fun y : γ × δ => Q a y.2 v y.1) hmeas_wd).mpr hv'
    refine (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := κ.prod ρ)
      (p := fun x : β × (γ × δ) => Q a x.2.2 x.1 x.2.1) ?_).mpr h5
    exact hQ.preimage (measurable_const.prodMk
      (measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)))
  refine (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := ν.prod (κ.prod ρ))
    (p := fun x : α × (β × (γ × δ)) => Q x.1 x.2.2.2 x.2.1 x.2.2.1) ?_).mpr ?_
  · exact hQ.preimage (measurable_fst.prodMk
      (measurable_snd.snd.snd.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))
  · exact Filter.Eventually.of_forall step3

/-- The frozen-rain observation at the source's own retained marks equals that at an independent
fresh probe, almost surely on the source product. -/
theorem ae_H_probeObs_frozen_source
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ z ∂((P : Measure Ω).prod (probeLaw : Measure (ℕ → I))),
      H (probeObs (e z.1, frozenTimes, points z.1) (v z.1)) =
        H (probeObs (e z.1, frozenTimes, points z.1) z.2) := by
  let Qm : Measure (RainSlab → FiniteSlab) := (P : Measure Ω).map points
  let Lm : Measure C(I, ℝ) := excursionLaw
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
  have hlaw : ((P : Measure Ω).prod U).map Θ = Lm.prod (U.prod (U.prod Qm)) :=
    source_prod_map_eq hP
  have hL : MeasurableSet {x : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) |
      H (probeObs (x.1, frozenTimes, x.2.2.2) x.2.1) =
        H (probeObs (x.1, frozenTimes, x.2.2.2) x.2.2.1)} := by
    have hz : Measurable
        (fun x : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) =>
          (x.1, frozenTimes, x.2.2.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd)
    have hv : Measurable
        (fun x : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) => x.2.1) :=
      measurable_snd.fst
    have hw : Measurable
        (fun x : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (RainSlab → FiniteSlab) => x.2.2.1) :=
      measurable_snd.snd.fst
    exact measurableSet_eq_fun
      (measurable_H.comp (measurable_probeObs_comp hz hv))
      (measurable_H.comp (measurable_probeObs_comp hz hw))
  have hfrozen : ∀ᵐ x ∂(Lm.prod (U.prod (U.prod Qm))),
      H (probeObs (x.1, frozenTimes, x.2.2.2) x.2.1) =
        H (probeObs (x.1, frozenTimes, x.2.2.2) x.2.2.1) := by
    refine ae_prod_four_of_forall_ae_prod (μ := Lm) (ν := U) (κ := U) (ρ := Qm)
      (Q := fun a d v w => H (probeObs (a, frozenTimes, d) v) =
        H (probeObs (a, frozenTimes, d) w)) ?_ ?_
    · have hz : Measurable
          (fun x : C(I, ℝ) × (RainSlab → FiniteSlab) × (ℕ → I) × (ℕ → I) =>
            (x.1, frozenTimes, x.2.1)) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd.fst)
      have hv : Measurable
          (fun x : C(I, ℝ) × (RainSlab → FiniteSlab) × (ℕ → I) × (ℕ → I) => x.2.2.1) :=
        measurable_snd.snd.fst
      have hw : Measurable
          (fun x : C(I, ℝ) × (RainSlab → FiniteSlab) × (ℕ → I) × (ℕ → I) => x.2.2.2) :=
        measurable_snd.snd.snd
      exact measurableSet_eq_fun
        (measurable_H.comp (measurable_probeObs_comp hz hv))
        (measurable_H.comp (measurable_probeObs_comp hz hw))
    · exact fun a d => ae_eq_H_probeObs_frozen a d
  have hpull : ∀ᵐ z ∂((P : Measure Ω).prod U),
      H (probeObs (e z.1, frozenTimes, points z.1) (v z.1)) =
        H (probeObs (e z.1, frozenTimes, points z.1) z.2) := by
    have h := (ae_map_iff (μ := (P : Measure Ω).prod U) hΘ.aemeasurable hL).mp ?_
    · exact h
    · rw [hlaw]
      exact hfrozen
  exact hpull

/-! ### B11a: fresh-label decoding -/

/-- Replacing the source's own coding marks by an independent fresh probe does not change the
value of `H` on the source observation. -/
theorem ae_H_probeObs_source_eq_fresh
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ z ∂((P : Measure Ω).prod (probeLaw : Measure (ℕ → I))),
      H (probeObs (e z.1, v z.1, points z.1) z.2) =
        H (probeObs (e z.1, v z.1, points z.1) (v z.1)) := by
  let U : Measure (ℕ → I) := probeLaw
  let F₁ : Ω × (ℕ → I) → C(I, ℝ) × C(I, ℝ) := fun z =>
    (H (probeObs (e z.1, v z.1, points z.1) (v z.1)),
      H (probeObs (e z.1, v z.1, points z.1) z.2))
  let F₂ : Ω × (ℕ → I) → C(I, ℝ) × C(I, ℝ) := fun z =>
    (H (probeObs (e z.1, frozenTimes, points z.1) (v z.1)),
      H (probeObs (e z.1, frozenTimes, points z.1) z.2))
  have he : Measurable (fun z : Ω × (ℕ → I) => e z.1) :=
    hP.measurable_excursion.comp measurable_fst
  have hv : Measurable (fun z : Ω × (ℕ → I) => v z.1) :=
    hP.measurable_times.comp measurable_fst
  have hp : Measurable (fun z : Ω × (ℕ → I) => points z.1) :=
    (measurable_pi_iff.mpr hP.measurable_points).comp measurable_fst
  have hw : Measurable (fun z : Ω × (ℕ → I) => z.2) := measurable_snd
  have hsrc₁ : Measurable (fun z : Ω × (ℕ → I) =>
      (e z.1, v z.1, points z.1)) := he.prodMk (hv.prodMk hp)
  have hsrc₂ : Measurable (fun z : Ω × (ℕ → I) =>
      (e z.1, frozenTimes, points z.1)) :=
    he.prodMk (measurable_const.prodMk hp)
  have ho₁ : Measurable (fun z : Ω × (ℕ → I) =>
      probeObs (e z.1, v z.1, points z.1) (v z.1)) :=
    measurable_probeObs_comp hsrc₁ hv
  have ho₂ : Measurable (fun z : Ω × (ℕ → I) =>
      probeObs (e z.1, v z.1, points z.1) z.2) :=
    measurable_probeObs_comp hsrc₁ hw
  have ho₃ : Measurable (fun z : Ω × (ℕ → I) =>
      probeObs (e z.1, frozenTimes, points z.1) (v z.1)) :=
    measurable_probeObs_comp hsrc₂ hv
  have ho₄ : Measurable (fun z : Ω × (ℕ → I) =>
      probeObs (e z.1, frozenTimes, points z.1) z.2) :=
    measurable_probeObs_comp hsrc₂ hw
  have hF₁ : Measurable F₁ := (measurable_H.comp ho₁).prodMk (measurable_H.comp ho₂)
  have hF₂ : Measurable F₂ := (measurable_H.comp ho₃).prodMk (measurable_H.comp ho₄)
  let G : C(I, ℝ) × (ℕ → I) × (ℕ → I) × (Observation × Observation × Observation) →
      C(I, ℝ) × C(I, ℝ) :=
    fun x => (H x.2.2.2.1, H x.2.2.2.2.1)
  have hG : Measurable G :=
    (measurable_H.comp (measurable_snd.snd.snd.fst)).prodMk
      (measurable_H.comp (measurable_snd.snd.snd.snd.fst))
  have hmap₁ : Measurable (fun z : Ω × (ℕ → I) =>
      (e z.1, v z.1, z.2,
        probeObs (e z.1, v z.1, points z.1) (v z.1),
        probeObs (e z.1, v z.1, points z.1) z.2,
        probeObs (e z.1, v z.1, points z.1) frozenTimes)) :=
    he.prodMk (hv.prodMk (hw.prodMk
      (ho₁.prodMk (ho₂.prodMk (measurable_probeObs_comp hsrc₁ measurable_const)))))
  have hmap₂ : Measurable (fun z : Ω × (ℕ → I) =>
      (e z.1, v z.1, z.2,
        probeObs (e z.1, frozenTimes, points z.1) (v z.1),
        probeObs (e z.1, frozenTimes, points z.1) z.2,
        probeObs (e z.1, frozenTimes, points z.1) frozenTimes)) :=
    he.prodMk (hv.prodMk (hw.prodMk
      (ho₃.prodMk (ho₄.prodMk (measurable_probeObs_comp hsrc₂ measurable_const)))))
  have hF₁eq : F₁ = G ∘ (fun z : Ω × (ℕ → I) =>
      (e z.1, v z.1, z.2,
        probeObs (e z.1, v z.1, points z.1) (v z.1),
        probeObs (e z.1, v z.1, points z.1) z.2,
        probeObs (e z.1, v z.1, points z.1) frozenTimes)) := rfl
  have hF₂eq : F₂ = G ∘ (fun z : Ω × (ℕ → I) =>
      (e z.1, v z.1, z.2,
        probeObs (e z.1, frozenTimes, points z.1) (v z.1),
        probeObs (e z.1, frozenTimes, points z.1) z.2,
        probeObs (e z.1, frozenTimes, points z.1) frozenTimes)) := rfl
  have hlaw : ((P : Measure Ω).prod U).map F₁ = ((P : Measure Ω).prod U).map F₂ := by
    rw [hF₁eq, hF₂eq, ← Measure.map_map hG hmap₁, ← Measure.map_map hG hmap₂,
      frozenRain_jointLaw_eq_source hP]
  let D : Set (C(I, ℝ) × C(I, ℝ)) := {x | x.1 = x.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hae₂ : ∀ᵐ z ∂((P : Measure Ω).prod U), F₂ z ∈ D := by
    filter_upwards [ae_H_probeObs_frozen_source hP] with z hz
    exact hz
  have hmem₂ : ((P : Measure Ω).prod U) (F₂ ⁻¹' D) = 1 := by
    rw [(ae_mem_iff_measure_eq (hF₂ hD).nullMeasurableSet).mp hae₂, measure_univ]
  have hmem₁ : ((P : Measure Ω).prod U) (F₁ ⁻¹' D) = 1 := by
    rw [← Measure.map_apply hF₁ hD, hlaw, Measure.map_apply hF₂ hD]
    exact hmem₂
  have hae₁ : ∀ᵐ z ∂((P : Measure Ω).prod U), F₁ z ∈ D :=
    (ae_mem_iff_measure_eq (hF₁ hD).nullMeasurableSet).mpr (by rw [hmem₁, measure_univ])
  filter_upwards [hae₁] with z hz
  exact hz.symm

/-- B11a: almost surely in the source and in an independent fresh probe sequence, the total
measurable decoder `H` reads the Pac-Man path from the source observation at the fresh probe. -/
theorem ae_ae_H_fresh
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ w ∂(probeLaw : Measure (ℕ → I)),
      H (probeObs (e ω, v ω, points ω) w) =
        (routedCutTree (e ω) (v ω) (points ω)).pacPath := by
  have houter : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ w ∂(probeLaw : Measure (ℕ → I)),
      H (probeObs (e ω, v ω, points ω) w) =
        H (probeObs (e ω, v ω, points ω) (v ω)) :=
    Measure.ae_ae_of_ae_prod (ae_H_probeObs_source_eq_fresh hP)
  have hB10c : ∀ᵐ ω ∂(P : Measure Ω),
      H (sourceTripleCode (e ω) (v ω) (points ω)) =
        (routedCutTree (e ω) (v ω) (points ω)).pacPath :=
    PacPathDecoder.ae_H_eq_pacPath hP
  filter_upwards [houter, hB10c] with ω hω hc
  filter_upwards [hω] with w hw
  rw [hw, probeObs_self]
  exact hc

/-! ### T1i: the universal measurable decoder `Φ` -/

/-- The universal measurable decoder of a continuous path from a measure on observations:
`Φ c = J⁻¹ (fun n q => c {o | q < H o (densePoint n)})`. -/
noncomputable def Φ (c : Measure Observation) : C(I, ℝ) :=
  measurableEmbedding_J.invFun
    (fun (n : ℕ) (q : ℚ) => c {o : Observation | (q : ℝ) < H o (densePoint n)})

/-- The universal decoder `Φ` is measurable for the Giry σ-algebra on measures. -/
theorem measurable_Φ : Measurable Φ := by
  unfold Φ
  refine measurableEmbedding_J.measurable_invFun.comp ?_
  apply measurable_pi_iff.mpr
  intro n
  apply measurable_pi_iff.mpr
  intro q
  have hHn : Measurable (fun o : Observation => H o (densePoint n)) :=
    (ContinuousMap.measurable_eval (densePoint n)).comp measurable_H
  have hs : MeasurableSet {o : Observation | (q : ℝ) < H o (densePoint n)} :=
    measurableSet_lt measurable_const hHn
  exact Measure.measurable_coe hs

/-- For a source observation whose `H`-value at almost every fresh probe equals `f`, the
universal decoder `Φ` recovers `f` from `sourceCode`. -/
theorem Φ_sourceCode_eq_of_ae
    {e : C(I, ℝ)} {v : ℕ → I} {p : RainSlab → FiniteSlab} {f : C(I, ℝ)}
    (h : ∀ᵐ w ∂(probeLaw : Measure (ℕ → I)),
      H (probeObs (e, v, p) w) = f) :
    Φ (sourceCode e v p) = f := by
  let z : C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) := (e, v, p)
  have hc : sourceCode e v p = (probeLaw : Measure (ℕ → I)).map (probeObs z) :=
    sourceCode_eq_map_probeObs e v p
  have hmeasObs : Measurable (probeObs z) :=
    SourceCodeMeasurable.measurable_probeObs_apply z
  have hcode : (fun (n : ℕ) (q : ℚ) => sourceCode e v p
      {o : Observation | (q : ℝ) < H o (densePoint n)}) = J f := by
    funext n q
    have hHn : Measurable (fun o : Observation => H o (densePoint n)) :=
      (ContinuousMap.measurable_eval (densePoint n)).comp measurable_H
    have hs : MeasurableSet {o : Observation | (q : ℝ) < H o (densePoint n)} :=
      measurableSet_lt measurable_const hHn
    have hset : sourceCode e v p {o | (q : ℝ) < H o (densePoint n)} =
        probeLaw {w | (q : ℝ) < H (probeObs z w) (densePoint n)} := by
      rw [hc, Measure.map_apply hmeasObs hs]
      rfl
    have hae_fun : (fun w => H (probeObs z w) (densePoint n)) =ᵐ[probeLaw]
        fun _ => f (densePoint n) := by
      filter_upwards [h] with w hw
      exact congrArg (fun g : C(I, ℝ) => g (densePoint n)) hw
    have hmeas_eq : probeLaw {w | (q : ℝ) < H (probeObs z w) (densePoint n)} =
        probeLaw {w | (q : ℝ) < f (densePoint n)} := by
      apply measure_congr
      filter_upwards [hae_fun] with w hw
      simp [hw]
    have hconst : probeLaw {w : ℕ → I | (q : ℝ) < f (densePoint n)} =
        if (q : ℝ) < f (densePoint n) then (1 : ℝ≥0∞) else 0 := by
      by_cases hq : (q : ℝ) < f (densePoint n)
      · have hsetuniv : {w : ℕ → I | (q : ℝ) < f (densePoint n)} = Set.univ := by
          ext w
          simp [hq]
        rw [hsetuniv, measure_univ]
        simp [hq]
      · have hsetempty : {w : ℕ → I | (q : ℝ) < f (densePoint n)} = ∅ := by
          ext w
          simp [hq]
        rw [hsetempty, measure_empty]
        simp [hq]
    rw [hset, hmeas_eq, hconst, J]
  unfold Φ
  rw [hcode]
  exact measurableEmbedding_J.leftInverse_invFun f

/-- T1i: almost surely, `Φ` applied to `sourceCode` recovers the Pac-Man path of the routed
cut-tree. -/
theorem ae_Φ_sourceCode_eq
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (fun ω => Φ (sourceCode (e ω) (v ω) (points ω))) =ᵐ[(P : Measure Ω)]
      (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath) := by
  filter_upwards [ae_ae_H_fresh hP] with ω hω
  exact Φ_sourceCode_eq_of_ae hω

/-- The measurable universal decoder `Φ`, and its almost-sure decoding identity on every
Brownian cut-rain source. -/
theorem universal_Φ_spec :
    Measurable Φ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        (fun ω => Φ (sourceCode (e ω) (v ω) (points ω))) =ᵐ[(P : Measure Ω)]
          (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath) := by
  refine ⟨measurable_Φ, ?_⟩
  intro Ω _ _ P e v points ξ hP
  exact ae_Φ_sourceCode_eq hP

/-! ### Conditional Theorem 1.1(i) assuming Proposition 3.18 -/

/-- Conditional part (i) of Theorem 1.1: given the conclusion of Proposition 3.18 for a source,
the decoded path `Φ ∘ sourceCode` has the Brownian excursion law and satisfies the ranked-masses
identity of Proposition 3.11. -/
theorem theorem_1_1_part_i_of_proposition_3_18
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : ProbabilityMeasure Ω) (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I)
    (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hP : IsBrownianCutRainSource P e v points ξ)
    (h3_18 : HasLaw (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath)
      (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω)) :
    HasLaw (fun ω => Φ (sourceCode (e ω) (v ω) (points ω)))
        (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) ∧
      ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
        componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) =
          excursionLengths (Φ (sourceCode (e ω) (v ω) (points ω))) t := by
  refine ⟨h3_18.congr (ae_Φ_sourceCode_eq hP), ?_⟩
  filter_upwards [proposition_3_11 hP, ae_Φ_sourceCode_eq hP] with ω h311 hΦ
  intro t ht
  rw [h311 t ht, ← hΦ]

end UniversalDecoder

end AdditiveCoalescentCoupling
