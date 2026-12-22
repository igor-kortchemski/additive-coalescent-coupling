module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation

/-!
# Kernel randomization (F8)

If `X : Ω → α` and `Y : Ω → β` are almost everywhere measurable on a probability space
`(Ω, μ)`, with `β` a nonempty standard Borel space, then there exists a measurable map
`G : α × I → β` (`I = unitInterval`) such that the law of `(x, G (x, u))` under the product
measure `(μ.map X).prod volume` equals the law of `(X, Y)` under `μ`.

This is the standard randomization of a regular conditional distribution
(`ProbabilityTheory.condDistrib`) by a single uniform variable
(`Kernel.exists_measurable_map_eq_unitInterval`).
-/

public section

open MeasureTheory Set ProbabilityTheory Function
open scoped ProbabilityTheory

namespace AdditiveCoalescentCoupling

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- A measurable family `g : α → I → β` is the image of `volume` under a kernel `K`; then
mapping the product `ν.prod volume` by `(x, u) ↦ (x, g x u)` yields the composition product
`ν ⊗ₘ K`. -/
private theorem prod_volume_map_uncurry_eq_compProd {ν : Measure α} [SFinite ν]
    (g : α → unitInterval → β) (hg : Measurable (uncurry g)) (K : Kernel α β)
    [IsSFiniteKernel K] (hK : ∀ a, (volume : Measure unitInterval).map (g a) = K a) :
    ((ν.prod (volume : Measure unitInterval)).map (fun p : α × unitInterval => (p.1, uncurry g p))) =
      ν ⊗ₘ K := by
  let Φ : α × unitInterval → α × β := fun p => (p.1, uncurry g p)
  have hΦ : Measurable Φ := measurable_fst.prodMk hg
  ext s hs
  rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs)]
  calc
    ∫⁻ x, (volume : Measure unitInterval) (Prod.mk x ⁻¹' (Φ ⁻¹' s)) ∂ν
        = ∫⁻ x, K x (Prod.mk x ⁻¹' s) ∂ν := by
          refine lintegral_congr fun x => ?_
          have hgx : Measurable (g x) := hg.of_uncurry_left
          have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' s) = (g x) ⁻¹' (Prod.mk x ⁻¹' s) := by
            ext u
            simp only [mem_preimage, Φ, uncurry]
          rw [hpre, ← Measure.map_apply hgx (measurable_prodMk_left hs), hK x]
    _ = (ν ⊗ₘ K) s := (Measure.compProd_apply hs).symm

/-- **Randomized graph concentration.** If `(X, Y)` lies in a measurable set `S` a.s. and `G`
realizes the law of `(X, Y)` from `(X, U)`, then `(X, G (X, U))` lies in `S` a.s. -/
theorem ae_mem_of_map_eq_prod_volume (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {G : α × unitInterval → β} (hG : Measurable G)
    (hGmap : ((μ.map X).prod (volume : Measure unitInterval)).map (fun p => (p.1, G p)) =
      μ.map (fun ω => (X ω, Y ω)))
    {S : Set (α × β)} (hS : MeasurableSet S)
    (hYS : ∀ᵐ ω ∂μ, (X ω, Y ω) ∈ S) :
    ∀ᵐ p ∂((μ.map X).prod (volume : Measure unitInterval)), (p.1, G p) ∈ S := by
  have hΦ : Measurable (fun p : α × unitInterval => (p.1, G p)) :=
    measurable_fst.prodMk hG
  have h1 : ∀ᵐ p ∂(((μ.map X).prod (volume : Measure unitInterval)).map
      (fun p : α × unitInterval => (p.1, G p))), p ∈ S := by
    rw [hGmap]
    exact (ae_map_iff (hX.prodMk hY) hS).2 hYS
  exact (ae_map_iff hΦ.aemeasurable hS).mp h1

section StandardBorel

variable [StandardBorelSpace β] [Nonempty β]

/-- **Kernel randomization.** Every a.e. measurable pair `(X, Y)` on a probability space
dominated by `X` is the image of `(X, U)` under a measurable map `(x, u) ↦ (x, G (x, u))`,
where `U` is uniform on `unitInterval` and independent of `X`. -/
theorem exists_measurable_map_eq_prod_volume (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → β) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    ∃ G : α × unitInterval → β, Measurable G ∧
      ((μ.map X).prod (volume : Measure unitInterval)).map (fun p => (p.1, G p)) =
        μ.map (fun ω => (X ω, Y ω)) := by
  obtain ⟨g, hg, hgK⟩ :=
    Kernel.exists_measurable_map_eq_unitInterval (condDistrib Y X μ)
  refine ⟨uncurry g, hg, ?_⟩
  rw [prod_volume_map_uncurry_eq_compProd (ν := μ.map X) g hg (condDistrib Y X μ) hgK,
    compProd_map_condDistrib hX hY]

/-- **Randomized graph concentration, existential form.** Under the hypotheses of kernel
randomization, one can choose `G` so that both the law identity holds and `(x, G (x, u)) ∈ S`
for `(μ.map X).prod volume`-a.e. `(x, u)`. -/
theorem exists_measurable_map_eq_prod_volume_ae_mem (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → β) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {S : Set (α × β)} (hS : MeasurableSet S)
    (hYS : ∀ᵐ ω ∂μ, (X ω, Y ω) ∈ S) :
    ∃ G : α × unitInterval → β, Measurable G ∧
      ((μ.map X).prod (volume : Measure unitInterval)).map (fun p => (p.1, G p)) =
        μ.map (fun ω => (X ω, Y ω)) ∧
      ∀ᵐ p ∂((μ.map X).prod (volume : Measure unitInterval)), (p.1, G p) ∈ S := by
  obtain ⟨G, hG, hGmap⟩ := exists_measurable_map_eq_prod_volume μ X Y hX hY
  exact ⟨G, hG, hGmap, ae_mem_of_map_eq_prod_volume μ X Y hX hY hG hGmap hS hYS⟩

end StandardBorel

end AdditiveCoalescentCoupling
