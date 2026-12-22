module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Nodes.CutConservation
public import AdditiveCoalescentCoupling.Nodes.MassesExcursionsBijection

/-!
# Helper module for Proposition 3.11

The cut-component bijection and mass conservation hold simultaneously at every positive
horizon. The deterministic side correspondence transports the masses to the excursion
intervals. At time zero the uncut CRT and the open unit interval each give a single mass.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

open RoutedTree CutComponents MassesExcursions ExcursionIntervals

namespace Proofs

private theorem toNNReal_pos_iff {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {A : Set Y} :
    0 < (μ A).toNNReal ↔ 0 < μ A := by
  rw [ENNReal.toNNReal_pos_iff, and_iff_left (measure_lt_top _ _)]

private theorem ranked_of_component_equiv {f : C(I, ℝ)} {S : Set (CRT f)} {U : Set I}
    (E : {C : Set (CRT f) // C ∈ componentsOf S ∧ 0 < crtMass f C} ≃ componentsOf U)
    (hm : ∀ C, (volume : Measure I) (E C : Set I) = crtMass f (C : Set (CRT f))) :
    rankedComponentMassesOf (crtMass f) S = rankedComponentMassesOf (volume : Measure I) U := by
  let L : {C : componentsOf S // 0 < (crtMass f C).toNNReal} ≃
      {C : Set (CRT f) // C ∈ componentsOf S ∧ 0 < crtMass f C} :=
    { toFun := fun C => ⟨C.1, C.1.2, (toNNReal_pos_iff _).mp C.2⟩
      invFun := fun C => ⟨⟨C, C.2.1⟩, (toNNReal_pos_iff _).mpr C.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let R : {D : componentsOf U // 0 < ((volume : Measure I) D).toNNReal} ≃ componentsOf U :=
    Equiv.subtypeUnivEquiv fun D => by
      rw [← E.apply_symm_apply D, hm]
      exact (toNNReal_pos_iff _).mpr (E.symm D).2.2
  exact rankedComponentMassesOf_eq_of_equiv _ _ _ _ ((L.trans E).trans R.symm) fun C =>
    congrArg ENNReal.toNNReal (hm (L C))

private theorem component_eq_of_preconnected {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsPreconnected S) (C : componentsOf S) : (C : Set Y) = S := by
  obtain ⟨x, hx, heq⟩ := C.2
  rw [heq]
  exact (connectedComponentIn_subset _ _).antisymm (hS.subset_connectedComponentIn hx subset_rfl)

private theorem component_mem_of_preconnected {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsPreconnected S) (hne : S.Nonempty) : S ∈ componentsOf S := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, (component_eq_of_preconnected hS ⟨_, x, hx, rfl⟩).symm⟩

private theorem mass_eq_excursion_zero (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (hT : (routedCutTree f u p).RecoveryGood) :
    componentMasses (crtMass f) (cutSet f u p 0) =
      excursionLengths (routedCutTree f u p).pacPath 0 := by
  rw [componentMasses, excursionLengths, cutSet_nonpos f u p le_rfl, compl_empty,
    aboveRunningInf_zero hT]
  let U := Ioo (0 : I) 1
  have hcrt : IsPreconnected (univ : Set (CRT f)) := by
    have himage := isPreconnected_univ.image _ (Coding.continuous_projection (codedExcursion f)).continuousOn
    rwa [image_univ, (Coding.projection_surjective _).range_eq] at himage
  have hU : (volume : Measure I) U = 1 := by
    rw [volume_Ioo_unitInterval]
    simp
  let C₀ : {C : Set (CRT f) // C ∈ componentsOf univ ∧ 0 < crtMass f C} :=
    ⟨univ, component_mem_of_preconnected hcrt ⟨crtRoot f, mem_univ _⟩, by simp⟩
  let D₀ : componentsOf U :=
    ⟨U, component_mem_of_preconnected isPreconnected_Ioo (nonempty_Ioo.mpr zero_lt_one)⟩
  let E : {C : Set (CRT f) // C ∈ componentsOf univ ∧ 0 < crtMass f C} ≃ componentsOf U :=
    { toFun := fun _ => D₀
      invFun := fun _ => C₀
      left_inv := fun C => Subtype.ext (component_eq_of_preconnected hcrt ⟨C, C.2.1⟩).symm
      right_inv := fun D => Subtype.ext (component_eq_of_preconnected isPreconnected_Ioo D).symm }
  refine ranked_of_component_equiv E fun C => ?_
  change (volume : Measure I) U = crtMass f (C : Set (CRT f))
  rw [hU, component_eq_of_preconnected hcrt ⟨C, C.2.1⟩, measure_univ]

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
  {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
  {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Proposition 3.11, with the equality at every nonnegative time on one almost-sure event. -/
theorem proposition_3_11_aux (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
      componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) =
        excursionLengths (routedCutTree (e ω) (v ω) (points ω)).pacPath t := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP, ae_components_bijection hP,
    CutConservation.ae_cutTree_side_union_mass_one hP] with ω hgood hbij hfull t ht
  have hT := hgood.recoveryGood
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact mass_eq_excursion_zero _ _ _ hT
  · obtain ⟨Φ, hΦ, _⟩ := hbij t hpos
    obtain ⟨hcount, hfull⟩ := hfull t hpos
    let T := routedCutTree (e ω) (v ω) (points ω)
    have : Countable (ClockSide T t) := hcount
    obtain ⟨E, hE⟩ := exists_side_excursion_equiv hT hpos hfull
    exact ranked_of_component_equiv (Φ.trans E) fun C => (hE (Φ C)).trans (hΦ C)

end Proofs
end AdditiveCoalescentCoupling
