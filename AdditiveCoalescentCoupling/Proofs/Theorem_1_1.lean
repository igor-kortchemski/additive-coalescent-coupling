module

public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Nodes.KernelRandomization
public import AdditiveCoalescentCoupling.Nodes.SourceCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.SourcePullback
public import AdditiveCoalescentCoupling.Nodes.UniversalDecoder
public import AdditiveCoalescentCoupling.Statements.Batch2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Helper module for Theorem 1.1

Owned by the proof of Theorem 1.1; `Proofs.theorem_1_1_aux` fills the frozen hole in
`Statements/Batch1.lean`. Part (i) is obtained from Proposition 3.18 and the universal decoder
`UniversalDecoder.Φ`; part (ii) randomizes the canonical Brownian cut-rain source by kernel
randomization and pulls it back along the given excursion and uniform sequence.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

namespace Proofs

/-- **Theorem 1.1** (`thm:couplage`), auxiliary form filling the frozen statement: there is a
measurable decoder `Φ` of observation codes with properties (i) and (ii). -/
theorem theorem_1_1_aux :
    ∃ Φ : Measure Observation → C(I, ℝ), Measurable Φ ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
          (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
          (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
          IsBrownianCutRainSource P e v points ξ →
          HasLaw (fun ω => Φ (sourceCode (e ω) (v ω) (points ω)))
              (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) ∧
            ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
              componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) =
                excursionLengths (Φ (sourceCode (e ω) (v ω) (points ω))) t) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
          (b : Ω → C(I, ℝ)) (u : Ω → ℕ → I),
          Measurable b → Measurable u →
          HasLaw b (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) →
          HasLaw u (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) (P : Measure Ω) →
          IndepFun b u (P : Measure Ω) →
          ∃ Ψ : C(I, ℝ) × (ℕ → I) → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab),
            Measurable Ψ ∧
            IsBrownianCutRainSource P (fun ω => (Ψ (b ω, u ω)).1)
              (fun ω => (Ψ (b ω, u ω)).2.1) (fun ω => (Ψ (b ω, u ω)).2.2)
              (fun ω => slabMeasures (Ψ (b ω, u ω)).2.2) ∧
            ∀ᵐ ω ∂(P : Measure Ω),
              Φ (sourceCode (Ψ (b ω, u ω)).1 (Ψ (b ω, u ω)).2.1 (Ψ (b ω, u ω)).2.2) = b ω) := by
  refine ⟨UniversalDecoder.Φ, UniversalDecoder.measurable_Φ, ?_, ?_⟩
  · intro Ω _ _ P e v points ξ hP
    exact UniversalDecoder.theorem_1_1_part_i_of_proposition_3_18 P e v points ξ hP
      (Proofs.proposition_3_18_aux hP)
  · intro Ω _ P b u hb hu hb_law hu_law hindep
    obtain ⟨Ω₀, mΩ₀, hBorel₀, P₀, e₀, v₀, points₀, ξ₀, hP₀⟩ :=
      BGW.Fragmentation.exists_brownianCutRainSource
    let instMeasurableSpaceTheorem11 : MeasurableSpace Ω₀ := mΩ₀
    have instStandardBorelTheorem11 : StandardBorelSpace Ω₀ := hBorel₀
    have instNonemptyTheorem11 : Nonempty Ω₀ :=
      nonempty_of_isProbabilityMeasure (P₀ : Measure Ω₀)
    let Z₀ : Ω₀ → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) :=
      fun ω => (e₀ ω, v₀ ω, points₀ ω)
    have hZ₀ : Measurable Z₀ :=
      hP₀.measurable_excursion.prodMk
        (hP₀.measurable_times.prodMk (measurable_pi_iff.mpr hP₀.measurable_points))
    let X₀ : Ω₀ → C(I, ℝ) :=
      fun ω => UniversalDecoder.Φ (sourceCode (e₀ ω) (v₀ ω) (points₀ ω))
    have hX₀_meas : Measurable X₀ := by
      simpa only [X₀, Z₀, Function.comp_def] using
        UniversalDecoder.measurable_Φ.comp (measurable_sourceCode.comp hZ₀)
    have hX₀_law : HasLaw X₀ (excursionLaw : Measure C(I, ℝ)) (P₀ : Measure Ω₀) := by
      simpa only [X₀] using
        (UniversalDecoder.theorem_1_1_part_i_of_proposition_3_18 P₀ e₀ v₀ points₀ ξ₀ hP₀
          (Proofs.proposition_3_18_aux hP₀)).1
    let S : Set (C(I, ℝ) × Ω₀) := {p | X₀ p.2 = p.1}
    have hS : MeasurableSet S :=
      measurableSet_eq_fun (hX₀_meas.comp measurable_snd) measurable_fst
    have hYS : ∀ᵐ ω ∂(P₀ : Measure Ω₀), (X₀ ω, id ω) ∈ S :=
      Filter.Eventually.of_forall fun ω => rfl
    obtain ⟨G, hG_meas, hG_map, hG_ae_mem⟩ :=
      exists_measurable_map_eq_prod_volume_ae_mem (P₀ : Measure Ω₀) X₀ id
        hX₀_meas.aemeasurable measurable_id.aemeasurable hS hYS
    have hG_snd : ((excursionLaw : Measure C(I, ℝ)).prod (volume : Measure I)).map G =
        (P₀ : Measure Ω₀) := by
      have h1 := congrArg (fun ν : Measure (C(I, ℝ) × Ω₀) => ν.map Prod.snd) hG_map
      rw [Measure.map_map measurable_snd (measurable_fst.prodMk hG_meas),
        Measure.map_map measurable_snd (hX₀_meas.prodMk measurable_id)] at h1
      change (((P₀ : Measure Ω₀).map X₀).prod (volume : Measure I)).map G =
        (P₀ : Measure Ω₀).map id at h1
      rw [Measure.map_id, hX₀_law.map_eq] at h1
      exact h1
    have hG_ae : ∀ᵐ p ∂((excursionLaw : Measure C(I, ℝ)).prod (volume : Measure I)),
        X₀ (G p) = p.1 := by
      have h := hG_ae_mem
      rw [hX₀_law.map_eq] at h
      simpa only [S, Set.mem_ofPred_eq] using h
    let W : Ω → Ω₀ := fun ω => G (b ω, u ω 0)
    let Ψ : C(I, ℝ) × (ℕ → I) → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) :=
      fun p => Z₀ (G (p.1, p.2 0))
    have hbu0_meas : Measurable (fun ω : Ω => (b ω, u ω 0)) :=
      hb.prodMk ((measurable_pi_apply 0).comp hu)
    have hW_meas : Measurable W := hG_meas.comp hbu0_meas
    have hΨ_meas : Measurable Ψ := by
      have hpair : Measurable (fun p : C(I, ℝ) × (ℕ → I) => (p.1, p.2 0)) :=
        measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
      simpa only [Ψ, Function.comp_def] using hZ₀.comp (hG_meas.comp hpair)
    have hu0_map : (P : Measure Ω).map (fun ω => u ω 0) = (volume : Measure I) := by
      calc
        (P : Measure Ω).map (fun ω => u ω 0)
            = ((P : Measure Ω).map u).map (fun w : ℕ → I => w 0) :=
              (Measure.map_map (measurable_pi_apply 0) hu).symm
        _ = (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map
              (fun w : ℕ → I => w 0) := by rw [hu_law.map_eq]
        _ = (volume : Measure I) :=
              Measure.infinitePi_map_eval (μ := fun _ : ℕ => (volume : Measure I)) 0
    have hbu0_law : (P : Measure Ω).map (fun ω => (b ω, u ω 0)) =
        (excursionLaw : Measure C(I, ℝ)).prod (volume : Measure I) := by
      have hu0_meas : Measurable (fun ω : Ω => u ω 0) := (measurable_pi_apply 0).comp hu
      have hindep0 : IndepFun b (fun ω => u ω 0) (P : Measure Ω) := by
        simpa only [Function.comp_def, id_eq] using
          hindep.comp measurable_id (measurable_pi_apply 0)
      have hprod : (P : Measure Ω).map (fun ω => (b ω, u ω 0)) =
          ((P : Measure Ω).map b).prod ((P : Measure Ω).map (fun ω => u ω 0)) :=
        (indepFun_iff_map_prod_eq_prod_map_map hb.aemeasurable hu0_meas.aemeasurable).mp hindep0
      rw [hprod, hb_law.map_eq, hu0_map]
    have hW_law : (P : Measure Ω).map W = (P₀ : Measure Ω₀) := by
      calc
        (P : Measure Ω).map W
            = (P : Measure Ω).map (G ∘ fun ω => (b ω, u ω 0)) := rfl
        _ = ((P : Measure Ω).map (fun ω => (b ω, u ω 0))).map G :=
              (Measure.map_map hG_meas hbu0_meas).symm
        _ = ((excursionLaw : Measure C(I, ℝ)).prod (volume : Measure I)).map G := by
              rw [hbu0_law]
        _ = (P₀ : Measure Ω₀) := hG_snd
    have hΨω_eq : (fun ω : Ω => Ψ (b ω, u ω)) = Z₀ ∘ W := by
      funext ω
      rfl
    have hΨω_meas : Measurable (fun ω : Ω => Ψ (b ω, u ω)) := by
      exact hΨ_meas.comp (hb.prodMk hu)
    have hΨω_map : (P : Measure Ω).map (fun ω : Ω => Ψ (b ω, u ω)) =
        (P₀ : Measure Ω₀).map Z₀ := by
      rw [hΨω_eq, ← Measure.map_map hZ₀ hW_meas, hW_law]
    have hsource : IsBrownianCutRainSource P
        (fun ω => (Ψ (b ω, u ω)).1) (fun ω => (Ψ (b ω, u ω)).2.1)
        (fun ω => (Ψ (b ω, u ω)).2.2) (fun ω => slabMeasures (Ψ (b ω, u ω)).2.2) :=
      IsBrownianCutRainSource.of_map_eq hP₀ hΨω_meas hΨω_map
    have hdecode : ∀ᵐ ω ∂(P : Measure Ω),
        UniversalDecoder.Φ (sourceCode (Ψ (b ω, u ω)).1 (Ψ (b ω, u ω)).2.1
          (Ψ (b ω, u ω)).2.2) = b ω := by
      have h1 : ∀ᵐ p ∂((excursionLaw : Measure C(I, ℝ)).prod (volume : Measure I)),
          X₀ (G p) = p.1 := hG_ae
      rw [← hbu0_law] at h1
      have hset : MeasurableSet {p : C(I, ℝ) × I | X₀ (G p) = p.1} :=
        measurableSet_eq_fun (hX₀_meas.comp hG_meas) measurable_fst
      have h2 : ∀ᵐ ω ∂(P : Measure Ω), X₀ (G (b ω, u ω 0)) = b ω :=
        (ae_map_iff hbu0_meas.aemeasurable hset).mp h1
      have hfun : (fun ω : Ω => X₀ (G (b ω, u ω 0))) =
          fun ω => UniversalDecoder.Φ (sourceCode (Ψ (b ω, u ω)).1
            (Ψ (b ω, u ω)).2.1 (Ψ (b ω, u ω)).2.2) := by
        funext ω
        rfl
      filter_upwards [h2] with ω hω
      rw [← congrFun hfun ω]
      exact hω
    exact ⟨Ψ, hΨ_meas, hsource, hdecode⟩

end Proofs

end AdditiveCoalescentCoupling
