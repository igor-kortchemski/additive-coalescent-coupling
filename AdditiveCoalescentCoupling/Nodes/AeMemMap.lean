module

public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Generic conditional-distribution lemma (X2, Proposition 4.3 route)

If `F : Ω → β` is almost everywhere measurable, `μ` is a probability measure on a nonempty
standard Borel space `Ω`, and `F` takes values in an arbitrary set `A : Set β` almost surely,
then `μ.map F` is concentrated on `A` (in the outer-measure sense), provided `β` is standard
Borel. No measurability hypothesis on `A` is needed.
-/

public section

open MeasureTheory Filter Set
open scoped ProbabilityTheory

namespace AdditiveCoalescentCoupling

/-- If `F : Ω → β` is a.e. measurable and lands in an arbitrary set `A` a.e., then its
pushforward measure is carried by `A` (outer-measure sense), when `Ω` and `β` are standard Borel
spaces. -/
theorem ae_mem_of_ae_mem_map_standardBorel {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β] [StandardBorelSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → β} (hF : AEMeasurable F μ) {A : Set β}
    (hA : ∀ᵐ ω ∂μ, F ω ∈ A) : ∀ᵐ x ∂(μ.map F), x ∈ A := by
  obtain ⟨ω₀, hω₀⟩ := hA.exists
  obtain ⟨g, hg, hgA, hFg⟩ := hF.exists_ae_eq_range_subset hA ⟨F ω₀, hω₀⟩
  have hmap : μ.map F = μ.map g := Measure.map_congr hFg
  rw [hmap]
  -- The graph of `g` in `β × Ω` is measurable since `β` is standard Borel.
  have hgraph_meas : MeasurableSet {p : β × Ω | p.1 = g p.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  -- The joint law of `(g, id)` is carried by the graph of `g`.
  have hgraph : ∀ᵐ p ∂((μ.map g) ⊗ₘ ProbabilityTheory.condDistrib id g μ), p.1 = g p.2 := by
    rw [ProbabilityTheory.compProd_map_condDistrib hg.aemeasurable measurable_id.aemeasurable]
    rw [ae_map_iff (hg.prodMk measurable_id).aemeasurable hgraph_meas]
    exact Eventually.of_forall fun ω => rfl
  -- Disintegrate: for `(μ.map g)`-a.e. `x`, the kernel `condDistrib id g μ x` gives inner
  -- almost-everywhere equality `x = g ω`.
  have hcond : ∀ᵐ x ∂(μ.map g),
      ∀ᵐ ω ∂(ProbabilityTheory.condDistrib id g μ x), x = g ω :=
    Measure.ae_ae_of_ae_compProd hgraph
  -- A probability measure cannot be concentrated on an empty set, so `x` lies in `range g ⊆ A`.
  filter_upwards [hcond] with x hx
  by_contra hxA
  have hxrange : x ∉ range g := fun hxr => hxA (hgA hxr)
  have hset : {ω | ¬ x = g ω} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun h => hxrange ⟨ω, h.symm⟩
  rw [ae_iff, hset] at hx
  rw [measure_univ] at hx
  exact one_ne_zero hx

end AdditiveCoalescentCoupling
