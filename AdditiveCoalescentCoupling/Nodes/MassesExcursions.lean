module

public import AdditiveCoalescentCoupling.Nodes.RecoveryGood
public import AdditiveCoalescentCoupling.Nodes.ExcursionIntervals
public import AdditiveCoalescentCoupling.Nodes.PacTarget

/-!
# Excursion intervals of the drifted Pac-Man path

The endpoints of a side's appetite interval occur at the same running minimum at the
clock of its base point. Replay of the backward record gives the endpoint values, and
the crossing rule places interior targets strictly above the base in the tree.
-/

public section

open MeasureTheory Set Filter unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.MassesExcursions

open RoutedTree PacManCrossing PacManRecord PacTarget ExcursionIntervals

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X}

/-- On a recovery-good tree the continuous path is the Pac-Man value. -/
theorem pacPath_apply (hT : T.RecoveryGood) (h : I) : T.pacPath h = T.pacValue h := by
  simp only [RoutedTree.pacPath, dite_eq_left hT.pacValue_continuous, ContinuousMap.coe_mk]

/-- At zero drift the Pac-Man path is positive throughout the open unit interval. -/
theorem pacPath_pos (hT : T.RecoveryGood) {h : I} (hh : h ∈ Ioo (0 : I) 1) :
    0 < T.pacPath h := by
  have hroot := (pacPoint_eq_root_iff hT.isGood h).not.mpr (ne_of_lt hh.2)
  have hanc : IsStrictAncestor T.root T.root (T.pacPoint h) :=
    ⟨RealTree.left_mem_segment _ _, Ne.symm hroot⟩
  have hlt := hT.drift_strict _ _ hanc 1 h (PacManExhaustion.pacPoint_one hT.isGood) rfl hh.1
  rw [pacPath_apply hT]
  simpa only [RoutedTree.driftedPacValue, PacManExhaustion.τ_root hT.isGood,
    PacManExhaustion.pacValue_one hT.isGood, ENNReal.toReal_zero, zero_mul, sub_zero] using hlt

/-- At every nonnegative drift, the terminal point is a running minimum. -/
theorem terminal_minimum (hT : T.RecoveryGood) {t : ℝ} (ht : 0 ≤ t) :
    drift T.pacPath t 1 = runningInf (drift T.pacPath t) 1 := by
  refine drift_one_eq_runningInf _ (fun h => ?_) (PacManExhaustion.pacPath_one hT.isGood) ht
  simp [RoutedTree.pacPath, hT.pacValue_continuous, RoutedTree.pacValue]

/-- At zero drift the strict-excess set is the open unit interval. -/
theorem aboveRunningInf_zero (hT : T.RecoveryGood) :
    aboveRunningInf (drift T.pacPath 0) = Ioo (0 : I) 1 := by
  apply (aboveRunningInf_subset_Ioo (driftCM T.pacPath 0) (terminal_minimum hT le_rfl)).antisymm
  intro h hh
  have hle := runningInf_le_of_le (driftCM T.pacPath 0) (r := 0) hh.1.le
  change runningInf (drift T.pacPath 0) h ≤ drift T.pacPath 0 0 at hle
  rw [show drift T.pacPath 0 0 = 0 by simp [drift, PacManExhaustion.pacPath_zero hT.isGood]] at hle
  exact hle.trans_lt (by simpa [drift] using pacPath_pos hT hh)

end AdditiveCoalescentCoupling.MassesExcursions
