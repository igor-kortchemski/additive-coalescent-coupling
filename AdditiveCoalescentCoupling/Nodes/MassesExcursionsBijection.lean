module

public import AdditiveCoalescentCoupling.Nodes.MassesExcursionsSides

/-!
# Mass-preserving side and excursion correspondence

The preimage of a side agrees almost everywhere with the corresponding excursion interval.
Full mass of the union of the sides then gives full Lebesgue measure of the union of these
intervals. Each remaining excursion would have positive volume.
-/

public section

open MeasureTheory Set Filter unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.MassesExcursions

open RoutedTree PacManCrossing ExcursionIntervals

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X}

/-- A side above a cut-tree point of clock `t`. -/
abbrev ClockSide (T : RoutedTree X) (t : ℝ) :=
  {A : Set X // ∃ x y, T.τ x = ENNReal.ofReal t ∧ IsStrictAncestor T.root x y ∧ A = side x y}

private theorem side_eq_of_common_target (G : T.IsGood) {x y x' y' z : X} {t : ℝ}
    (ht : 0 < t) (hx : T.τ x = ENNReal.ofReal t) (hx' : T.τ x' = ENNReal.ofReal t)
    (hxy : IsStrictAncestor T.root x y) (hxy' : IsStrictAncestor T.root x' y')
    (hz : z ∈ side x y) (hz' : z ∈ side x' y') (hne : z ≠ x) (hne' : z ≠ x') :
    side x y = side x' y' := by
  have hnonleaf {b : X} (hc : T.τ b = ENNReal.ofReal t) (ha : IsStrictAncestor T.root b z) :
      ¬ RealTree.IsLeaf b := by
    intro hl
    rcases hl _ _ ha.1 with h | h
    · rw [h, PacManExhaustion.τ_root G] at hc
      exact (ENNReal.ofReal_pos.mpr ht).ne' hc.symm
    · exact ha.2 h
  have hanc := side_subset_descendants G.tree hxy.1 hz
  have hanc' := side_subset_descendants G.tree hxy'.1 hz'
  have hb : x = x' := by
    by_contra hb
    rcases isAncestor_total_of_ancestor G.tree hanc hanc' with h | h
    · have hlt := G.clock_strict _ _ ⟨h, hb⟩ (hnonleaf hx' ⟨hanc', hne'.symm⟩)
      rw [hx, hx'] at hlt
      exact (lt_irrefl _ hlt)
    · have hlt := G.clock_strict _ _ ⟨h, Ne.symm hb⟩ (hnonleaf hx ⟨hanc, hne.symm⟩)
      rw [hx, hx'] at hlt
      exact (lt_irrefl _ hlt)
  subst x'
  exact side_eq_of_mem_off_base hz hz' hne

/-- The preimage of a side agrees almost everywhere with its excursion interval. -/
theorem ae_eq_side_preimage (hT : T.RecoveryGood) {x y : X} {a b : I}
    (hvol : (volume : Measure I) (Ioo a b) = (T.ν : Measure X) (side x y))
    (hsub : ∀ h ∈ Ioo a b, T.pacPoint h ∈ side x y) :
    Ioo a b =ᵐ[(volume : Measure I)] T.pacPoint ⁻¹' side x y := by
  have hpre : (volume : Measure I) (T.pacPoint ⁻¹' side x y) = (T.ν : Measure X) (side x y) := by
    rw [← hT.map_pacPoint, Measure.map_apply_of_aemeasurable hT.aemeasurable_pacPoint
      (measurableSet_side hT.isGood.tree _ _)]
  exact ae_eq_of_subset_of_measure_ge hsub (hpre.trans hvol.symm).le
    measurableSet_Ioo.nullMeasurableSet (measure_ne_top _ _)

/-- If the sides at a positive clock cover full mass, the side-to-excursion assignment is a
mass-preserving bijection onto all excursions. -/
theorem exists_side_excursion_equiv (hT : T.RecoveryGood) {t : ℝ} (ht : 0 < t)
    [Countable (ClockSide T t)]
    (hfull : (T.ν : Measure X) (⋃ A : ClockSide T t, (A : Set X)) = 1) :
    ∃ E : ClockSide T t ≃ componentsOf (aboveRunningInf (drift T.pacPath t)),
      ∀ A, (volume : Measure I) (E A : Set I) = (T.ν : Measure X) (A : Set X) := by
  classical
  choose x y hclock hxy hside using (fun A : ClockSide T t => A.2)
  choose a b hab hc hm _ htarget using (fun A : ClockSide T t =>
    exists_side_excursion hT (hxy A) ht (hclock A))
  let C (A : ClockSide T t) : Set I := Ioo (a A) (b A)
  have hinj : Function.Injective C := by
    intro A B heq
    obtain ⟨h, hh⟩ := nonempty_Ioo.mpr (hab A)
    have hh' : h ∈ C B := heq ▸ hh
    have ha := htarget A h hh
    have hb := htarget B h hh'
    apply Subtype.ext
    rw [hside A, hside B]
    exact side_eq_of_common_target hT.isGood ht (hclock A) (hclock B) (hxy A) (hxy B)
      ha.1 hb.1 ha.2 hb.2
  have hdisj : Pairwise (Function.onFun Disjoint C) :=
    fun A B hne => disjoint_of_mem_componentsOf_ne (hc A) (hc B) (hinj.ne hne)
  have haeside (A : ClockSide T t) :
      C A =ᵐ[(volume : Measure I)] T.pacPoint ⁻¹' (A : Set X) := by
    rw [hside A]
    exact ae_eq_side_preimage hT (hm A) (fun h hh => (htarget A h hh).1)
  have hmset (A : ClockSide T t) : MeasurableSet (A : Set X) := by
    rw [hside A]
    exact measurableSet_side hT.isGood.tree _ _
  have hfullPre : (volume : Measure I) (T.pacPoint ⁻¹'
      (⋃ A : ClockSide T t, (A : Set X))) = 1 := by
    rw [← hT.map_pacPoint, Measure.map_apply_of_aemeasurable hT.aemeasurable_pacPoint
      (MeasurableSet.iUnion hmset)] at hfull
    exact hfull
  have hsum : (∑' A : ClockSide T t, (volume : Measure I) (C A)) = 1 := by
    rw [← measure_iUnion hdisj (fun _ => measurableSet_Ioo), ← hfullPre, preimage_iUnion]
    exact measure_congr (EventuallyEqSet.countable_iUnion haeside)
  let F (A : ClockSide T t) : componentsOf (aboveRunningInf (drift T.pacPath t)) :=
    ⟨C A, hc A⟩
  have hsurj : Function.Surjective F := by
    intro D
    obtain ⟨A, hA⟩ := exists_eq_of_mem_componentsOf_totalVolume_one
      (driftCM T.pacPath t) (terminal_minimum hT ht.le) hc hdisj hsum D.2
    exact ⟨A, Subtype.ext hA.symm⟩
  exact ⟨Equiv.ofBijective F ⟨fun _ _ h => hinj (congrArg Subtype.val h), hsurj⟩,
    fun A => (hm A).trans (congrArg (T.ν : Measure X) (hside A).symm)⟩

end AdditiveCoalescentCoupling.MassesExcursions
