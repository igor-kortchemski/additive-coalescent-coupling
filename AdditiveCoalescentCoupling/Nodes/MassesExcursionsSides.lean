module

public import AdditiveCoalescentCoupling.Nodes.MassesExcursionsRecord

/-!
# Side masses and excursion lengths for Proposition 3.11

Incoming and outgoing sides give the intervals between the successive appetite endpoints
of their base point. At each positive clock these intervals are disjoint, and full mass of
the side union exhausts the excursion intervals.
-/

public section

open MeasureTheory Set Filter unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.MassesExcursions

open RoutedTree PacManCrossing PacManRecord PacTarget ExcursionIntervals

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X}

private theorem drift_apply (hT : T.RecoveryGood) (t : ℝ) (h : I) :
    driftCM T.pacPath t h = T.driftedPacValue t h := by
  change T.pacPath h - t * (h : ℝ) = T.pacValue h - t * (h : ℝ)
  rw [pacPath_apply hT]

private theorem running_min_at_right (g : C(I, ℝ)) {a b : I}
    (heq : g a = g b) (hbefore : ∀ h ≤ a, g a ≤ g h)
    (hinside : ∀ h ∈ Ioo a b, g a < g h) :
    g b = runningInf (⇑g) b := by
  apply le_antisymm _ (runningInf_le_self _ _)
  apply le_ciInf
  intro u
  rcases eq_or_lt_of_le u.2 with he | hu
  · exact le_of_eq (congrArg g (Subtype.ext he.symm))
  rw [← heq]
  by_cases hua : (u : I) ≤ a
  · exact hbefore u hua
  · exact (hinside u ⟨lt_of_not_ge hua, hu⟩).le

/-- The incoming appetite interval has right endpoint at the running minimum. -/
theorem incoming_running_minimum (hT : T.RecoveryGood) {x : X} {N : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    let a : I := ⟨T.h₀ x, h₀_mem hT.isGood hs hx⟩
    let b : I := ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf hT.isGood hs hx⟩
    let g := driftCM T.pacPath (T.τ x).toReal
    a < b ∧ g a = g b ∧ g b = runningInf (⇑g) b ∧
      ∀ h ∈ Ioo a b, g a < g h := by
  dsimp only
  let G := hT.isGood
  let a : I := ⟨T.h₀ x, h₀_mem G hs hx⟩
  let b : I := ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf G hs hx⟩
  let g := driftCM T.pacPath (T.τ x).toReal
  change a < b ∧ g a = g b ∧ g b = runningInf (⇑g) b ∧ _
  have hab : a < b := by
    change T.h₀ x < T.h₁ x
    rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf G hs hx, ← recordPrefixSum_eq_h₁ hs,
      record_prefixSum_succ_eq G hs hx]
    exact lt_add_of_pos_right _ (mass_side_pos_of_isStrictAncestor G (record_last_x_lt_L G hs hx))
  have heq : g a = g b := by
    simpa only [g, drift_apply hT] using drift_h₀_eq_h₁ G hs hx
  have hbefore (h : I) (hh : h ≤ a) : g a ≤ g h := by
    rw [heq]
    simpa only [g, drift_apply hT] using drift_h₁_le_before_h₀ hT hs hx hh
  have hinside (h : I) (hh : h ∈ Ioo a b) : g a < g h := by
    rw [heq]
    have hpos : 0 < (h : ℝ) := a.2.1.trans_lt hh.1
    have hanc := incoming_interior_target G hs hx (h := h) hh
    simpa only [g, drift_apply hT] using
      hT.drift_strict _ _ hanc b h (pacPoint_h₁_eq_of_not_isLeaf G hs hx _) rfl hpos
  exact ⟨hab, heq, running_min_at_right g heq hbefore hinside, hinside⟩

private theorem drift_h₁_eq_h₂ (hT : T.RecoveryGood) {x : X} {N : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) (hb : IsBranchpoint x) :
    T.driftedPacValue (T.τ x).toReal ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf hT.isGood hs hx⟩ =
      T.driftedPacValue (T.τ x).toReal ⟨T.h₂ x, h₂_mem_I hT.isGood hs hb⟩ := by
  let G := hT.isGood
  let a : I := ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf G hs hx⟩
  let b : I := ⟨T.h₂ x, h₂_mem_I G hs hb⟩
  have hv : T.pacValueENN b = T.pacValueENN a +
      T.τ x * (T.ν : Measure X) (side x (T.outgoingTarget x)) := by
    exact (pacValueENN_h₂_eq_sum G hs hb _).trans
      (congrArg (fun w : ℝ≥0∞ => w + _) (pacValueENN_h₁_eq_sum_of_not_isLeaf G hs hx _).symm)
  have he : T.pacValue b = T.pacValue a + (T.τ x).toReal *
      T.mass (side x (T.outgoingTarget x)) := by
    rw [RoutedTree.pacValue_def, hv,
      ENNReal.toReal_add (hT.pacValue_finite a)
        (ENNReal.mul_ne_top (G.finite_clock x hx) (measure_ne_top _ _)), ENNReal.toReal_mul]
    rfl
  change T.pacValue a - (T.τ x).toReal * T.h₁ x = T.pacValue b - (T.τ x).toReal * T.h₂ x
  rw [he, T.h₂_def x]
  ring

omit [BorelSpace X] in
private theorem volume_eq_side_of_sub {A : Set X} {a b : I}
    (hlen : (b : ℝ) - a = T.mass A) :
    (volume : Measure I) (Ioo a b) = (T.ν : Measure X) A := by
  rw [volume_Ioo_unitInterval, hlen, mass_eq_toReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A common point off the base identifies the side. -/
theorem side_eq_of_mem_off_base {x y z w : X}
    (hyw : w ∈ side x y) (hzw : w ∈ side x z) (hw : w ≠ x) :
    side x y = side x z := by
  have hy : w ∈ connectedComponentIn ({x}ᶜ) y := (mem_insert_iff.mp hyw).resolve_left hw
  have hz : w ∈ connectedComponentIn ({x}ᶜ) z := (mem_insert_iff.mp hzw).resolve_left hw
  exact congrArg (insert x) ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hz).symm)

/-- The appetite interval for each side at a positive clock is a whole excursion, with volume
equal to the side's mass. Each interior target belongs to that side and differs from its base. -/
theorem exists_side_excursion (hT : T.RecoveryGood) {x y : X}
    (hxy : IsStrictAncestor T.root x y) {t : ℝ} (ht : 0 < t)
    (hclock : T.τ x = ENNReal.ofReal t) :
    ∃ a b : I, a < b ∧
      Ioo a b ∈ componentsOf (aboveRunningInf (drift T.pacPath t)) ∧
      (volume : Measure I) (Ioo a b) = (T.ν : Measure X) (side x y) ∧
      (((a : ℝ) = T.h₀ x ∧ (b : ℝ) = T.h₁ x) ∨
        (IsBranchpoint x ∧ (a : ℝ) = T.h₁ x ∧ (b : ℝ) = T.h₂ x)) ∧
      ∀ h ∈ Ioo a b, T.pacPoint h ∈ side x y ∧ T.pacPoint h ≠ x := by
  let G := hT.isGood
  have hxroot : x ≠ T.root := by
    intro heq
    rw [heq, PacManExhaustion.τ_root G] at hclock
    exact (ENNReal.ofReal_pos.mpr ht).ne' hclock.symm
  have hx : ¬ RealTree.IsLeaf x := by
    intro hleaf
    exact (hleaf _ _ hxy.1).elim (fun h => hxroot h) hxy.2
  obtain ⟨N, hs⟩ := exists_recordStopsAt_of_not_isLeaf G hx
  have htt : (T.τ x).toReal = t := by rw [hclock, ENNReal.toReal_ofReal ht.le]
  let a : I := ⟨T.h₀ x, h₀_mem G hs hx⟩
  let b : I := ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf G hs hx⟩
  let g := driftCM T.pacPath (T.τ x).toReal
  obtain ⟨hab, heq, hbmin, habove⟩ := incoming_running_minimum hT hs hx
  have hcomponent : Ioo a b ∈ componentsOf (aboveRunningInf (drift T.pacPath t)) := by
    rw [← htt]
    exact mem_componentsOf_Ioo g hab heq hbmin habove
  by_cases hbbranch : IsBranchpoint x
  · have hN := record_stopsAt_pos hs
    have hex : ∃ n, (T.recordState x n).stopped = true := ⟨N, hs.1⟩
    have hfind : Nat.find hex = N := natFind_eq_of_recordStopsAt hs
    have hin : T.incomingTarget x = (T.recordState x (N - 1)).L := by
      simp [RoutedTree.incomingTarget, hex, hfind]
    have hstep : N - 1 + 1 = N := by omega
    have hdecomp := recordState_decomp G hs.1 hs.2 hbbranch (k := N - 1) (by omega)
    have hdesc := hdecomp.hdesc
    have hout := hdecomp.hLk1_strict
    rw [hstep, recordState_B_eq_of_stopped hs.1 hs.2, recordState_L_eq_outgoingTarget hs,
      ← hin] at hdesc
    rw [hstep, recordState_B_eq_of_stopped hs.1 hs.2, recordState_L_eq_outgoingTarget hs] at hout
    have hym : y ∈ side x (T.incomingTarget x) ∪ side x (T.outgoingTarget x) := by
      rw [← hdesc]
      exact hxy.1
    rcases hym with hy | hy
    · have hside := side_eq_of_mem_off_base (mem_insert_of_mem _ (mem_connectedComponentIn
        (show y ∈ ({x}ᶜ : Set X) from hxy.2.symm))) hy hxy.2.symm
      refine ⟨a, b, hab, hcomponent, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
      · rw [hside]
        apply volume_eq_side_of_sub
        change T.h₁ x - T.h₀ x = _
        rw [RoutedTree.h₀, ite_eq_left hbbranch]
        ring
      · intro h hh
        rw [hside]
        exact ⟨((G.pacPoint_target x).2 hbbranch).1 h ⟨hh.1, hh.2.le⟩,
          (incoming_interior_target G hs hx hh).2.symm⟩
    · have hside := side_eq_of_mem_off_base (mem_insert_of_mem _ (mem_connectedComponentIn
        (show y ∈ ({x}ᶜ : Set X) from hxy.2.symm))) hy hxy.2.symm
      let c : I := ⟨T.h₂ x, h₂_mem_I G hs hbbranch⟩
      have hbc : b < c := by
        change T.h₁ x < T.h₂ x
        rw [T.h₂_def x]
        exact lt_add_of_pos_right _ (mass_side_pos_of_isStrictAncestor G hout)
      have heq' : g b = g c := by
        simpa only [g, drift_apply hT] using drift_h₁_eq_h₂ hT hs hx hbbranch
      have hacc := accessible_recordState_of_isBranchpoint G hs hbbranch
      rw [recordPrefixSum_eq_h₁ hs] at hacc
      have htarget (h : I) (hh : h ∈ Ioo b c) :
          IsStrictAncestor T.root x (T.pacPoint h) :=
        accessible_interior_target G hacc (RealTree.left_mem_segment _ _) hh.1 hh.2
      have hinside (h : I) (hh : h ∈ Ioo b c) : g b < g h := by
        have hpos : 0 < (h : ℝ) := b.2.1.trans_lt hh.1
        simpa only [g, drift_apply hT] using hT.drift_strict _ _ (htarget h hh) b h
          (pacPoint_h₁_eq_of_not_isLeaf G hs hx _) rfl hpos
      have hbefore (h : I) (hh : h ≤ b) : g b ≤ g h := by
        rw [hbmin]
        exact runningInf_le_of_le g hh
      have hcmin := running_min_at_right g heq' hbefore hinside
      refine ⟨b, c, hbc, ?_, ?_, Or.inr ⟨hbbranch, rfl, rfl⟩, ?_⟩
      · rw [← htt]
        exact mem_componentsOf_Ioo g hbc heq' hcmin hinside
      · rw [hside]
        exact volume_eq_side_of_sub (add_sub_cancel_left _ _)
      · intro h hh
        rw [hside]
        exact ⟨((G.pacPoint_target x).2 hbbranch).2.1 h ⟨hh.1.le, hh.2.le⟩,
          (htarget h hh).2.symm⟩
  · have hside := descendants_eq_side_of_not_isBranchpoint G hxroot hxy hbbranch
    refine ⟨a, b, hab, hcomponent, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
    · rw [← hside]
      exact volume_eq_side_of_sub (PacPushforward.h₁_sub_h₀ hbbranch)
    · intro h hh
      rw [← hside]
      exact ⟨((G.pacPoint_target x).1 ⟨hx, hbbranch⟩).1 h ⟨hh.1, hh.2.le⟩,
        (incoming_interior_target G hs hx hh).2.symm⟩

end AdditiveCoalescentCoupling.MassesExcursions
