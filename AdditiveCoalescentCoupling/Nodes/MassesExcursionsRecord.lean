module

public import AdditiveCoalescentCoupling.Nodes.MassesExcursions

/-!
# Record endpoints and running minima for Proposition 3.11
-/

public section

open MeasureTheory Set Filter unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.MassesExcursions

open RoutedTree PacManCrossing PacManRecord PacTarget ExcursionIntervals

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X}

/-- If the remaining appetite is smaller than the mass beyond a point of the current
segment, the crossing and the final target both lie strictly beyond that point. -/
theorem accessible_interior_target (hT : T.IsGood) {k : ℕ} {b L c : X} {a d : ℝ}
    (hacc : Accessible T k b L a d) (hc : c ∈ RealTree.segment b L) {h : I}
    (hlo : a < (h : ℝ)) (hhi : (h : ℝ) < a + T.mass (side c L)) :
    IsStrictAncestor T.root c (T.pacPoint h) := by
  let u := (h : ℝ) - a
  have hu : 0 < u := sub_pos.mpr hlo
  have hum : u < T.mass (side c L) := by change (h : ℝ) - a < T.mass (side c L); linarith
  have hud : u ≤ d := hum.le.trans (by
    rw [hacc.hd]
    exact mass_mono T (side_subset_side_of_mem_segment hT.tree hc))
  have hs := hacc.hstate u hu hud
  rw [show a + u = (h : ℝ) by dsimp [u]; ring] at hs
  let z := T.firstCrossing b L u
  have hzseg : z ∈ RealTree.segment b L := firstCrossing_mem_segment hT _ _ hu.le
  have hzm : T.mass (side z L) ≤ u := firstCrossing_mass_le hT _ _ hu.le
  have hcL : IsAncestor T.root c L := mem_segment_of_mem_segment_right hacc.hbL.1 hc
  have hzc : z ∉ RealTree.segment b c := by
    intro hz
    have hza : IsAncestor T.root z c :=
      mem_segment_of_mem_segment_right
        (mem_segment_of_mem_segment_left_of_mid hacc.hbL.1 hc) hz
    exact (not_le_of_gt hum) ((mass_mono T
      (side_subset_side_of_mem_segment hT.tree (mem_segment_of_isAncestor_trans hza hcL))).trans hzm)
  rw [segment_split hT.tree hc, mem_union] at hzseg
  have hzright := hzseg.resolve_left hzc
  have hcz : IsStrictAncestor T.root c z :=
    ⟨mem_segment_of_mem_segment_left_of_mid hcL hzright,
      fun heq => hzc (heq ▸ RealTree.right_mem_segment b c)⟩
  have hstep : (T.pacState (h : ℝ) (k + 1)).B = z := by
    rw [pacState_succ_B hs.2.2.2, hs.1, hs.2.1, hs.2.2.1]
  have hfinal := PacManExhaustion.isAncestor_pacState_B_pacPoint hT h.2.1 h.2.2 (k + 1)
  rw [hstep] at hfinal
  refine ⟨isAncestor_trans hT.tree hcz.1 hfinal, ?_⟩
  intro heq
  rw [← heq] at hfinal
  exact hcz.2 (isAncestor_antisymm hT.tree hcz.1 hfinal)

private theorem record_interior_target (hT : T.IsGood) {x : X} {N k : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) (hk : k < N) {h : I}
    (hlo : recordPrefixSum T x k < (h : ℝ))
    (hhi : (h : ℝ) < recordPrefixSum T x (k + 1)) :
    IsStrictAncestor T.root (T.recordState x (k + 1)).B (T.pacPoint h) := by
  have hact := hs.2 k hk
  refine accessible_interior_target hT (accessible_recordState_of_lt hT hs hx hk) ?_ hlo ?_
  · rw [recordState_succ_B_of_not_stopped T x hact]
    exact meet_mem_right hT.tree _ _ _
  · rwa [← recordState_succ_meal_toReal_eq hact, ← recordPrefixSum_succ]

/-- The interior targets of the incoming interval are strict descendants of its base. -/
theorem incoming_interior_target (hT : T.IsGood) {x : X} {N : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) {h : I}
    (hh : (h : ℝ) ∈ Ioo (T.h₀ x) (T.h₁ x)) :
    IsStrictAncestor T.root x (T.pacPoint h) := by
  have hN := record_stopsAt_pos hs
  have hstep : N - 1 + 1 = N := by omega
  have hlo := hh.1
  rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hs hx] at hlo
  have hhi : (h : ℝ) < recordPrefixSum T x (N - 1 + 1) := by
    rw [hstep, recordPrefixSum_eq_h₁ hs]
    exact hh.2
  have ht := record_interior_target hT hs hx (show N - 1 < N by omega) hlo hhi
  rwa [hstep, recordState_B_eq_of_stopped hs.1 hs.2] at ht

omit [BorelSpace X] in
private theorem prefix_mono (T : RoutedTree X) (x : X) :
    Monotone (recordPrefixSum T x) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [recordPrefixSum_succ]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

private theorem prefix_mem (hT : T.IsGood) {x : X} {N k : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) (hk : k ≤ N) :
    recordPrefixSum T x k ∈ Icc (0 : ℝ) 1 :=
  ⟨by simpa [recordPrefixSum] using prefix_mono T x (Nat.zero_le k),
    (prefix_mono T x hk).trans (by
      rw [recordPrefixSum_eq_h₁ hs]
      exact (h₁_mem_I_of_not_isLeaf hT hs hx).2)⟩

private theorem record_B_ancestor (hT : T.IsGood) {x : X} {N k : ℕ}
    (hs : RecordStopsAt T x N) (hk : k ≤ N) :
    IsAncestor T.root (T.recordState x k).B x := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact (recordState_inv_of_not_stopped hT x k (hs.2 k hlt)).hBx
  · rw [recordState_B_eq_of_stopped hs.1 hs.2]
    exact RealTree.right_mem_segment _ _

private noncomputable def weightedPrefix (T : RoutedTree X) (x : X) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range k, ((T.τ (T.recordState x (n + 1)).B).toReal - t) *
    (T.recordState x (n + 1)).meal.toReal

private theorem weightedPrefix_antitone (hT : T.IsGood) {x : X} {N j k : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) (hjk : j ≤ k) (hk : k ≤ N) :
    weightedPrefix T x (T.τ x).toReal k ≤ weightedPrefix T x (T.τ x).toReal j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
      apply le_trans _ (ih (Nat.le_of_succ_le hk))
      rw [weightedPrefix, Finset.sum_range_succ, ← weightedPrefix]
      apply add_le_of_nonpos_right
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (ENNReal.toReal_mono (hT.finite_clock _ hx)
          (hT.clock_mono _ _ (record_B_ancestor hT hs hk)))) ENNReal.toReal_nonneg

private theorem prefix_endpoint (hT : T.IsGood) {x : X} {N k : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) (hk : k ≤ N) (t : ℝ) :
    let a : I := ⟨recordPrefixSum T x k, prefix_mem hT hs hx hk⟩
    T.driftedPacValue t a = weightedPrefix T x t k ∧
      (0 < k → T.pacPoint a = (T.recordState x k).B) := by
  dsimp only
  suffices h : T.pacValue (⟨recordPrefixSum T x k, prefix_mem hT hs hx hk⟩ : I) =
      ∑ n ∈ Finset.range k, (T.τ (T.recordState x (n + 1)).B).toReal *
        (T.recordState x (n + 1)).meal.toReal ∧
      (0 < k → T.pacPoint (⟨recordPrefixSum T x k, prefix_mem hT hs hx hk⟩ : I) =
        (T.recordState x k).B) by
    refine ⟨?_, h.2⟩
    change T.pacValue _ - t * recordPrefixSum T x k = _
    rw [h.1]
    simp only [weightedPrefix, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      recordPrefixSum]
  rcases k.eq_zero_or_pos with rfl | hkpos
  · have ha : (⟨recordPrefixSum T x 0, prefix_mem hT hs hx hk⟩ : I) = 0 :=
      Subtype.ext (by simp [recordPrefixSum])
    simp only [ha, PacManExhaustion.pacValue_zero hT, Finset.range_zero, Finset.sum_empty,
      Nat.lt_irrefl, false_implies, and_true]
  rcases lt_or_eq_of_le hk with hlt | rfl
  · have hhI := h₁_mem_I_of_not_isLeaf hT hs hx
    have hact : ∀ i ≤ k, (T.pacState (T.h₁ x) i).stopped = false := by
      intro i hi
      have hiN := hi.trans_lt hlt
      rw [(pacState_h₁_eq_recordState_of_lt_of_not_isLeaf hT hs hx hiN).2.2.2.1]
      exact hs.2 i hiN
    obtain ⟨hs', hB, _, hmeal, hh₁⟩ := pacState_record_prefix hT hhI.1 hhI.2 hkpos hact
    have hb := pacState_h₁_B_eq_recordState_of_le_of_not_isLeaf hT hs hx hk
    rw [hb] at hs' hB hmeal hh₁
    have hbbr := (recordState_inv_of_not_stopped hT x k (hs.2 k hlt)).hBbranch
      (Nat.ne_of_gt hkpos)
    have hh : T.h₁ (T.recordState x k).B = recordPrefixSum T x k := by
      rw [hh₁, recordPrefixSum]
      exact Finset.sum_congr rfl fun n hn => congrArg ENNReal.toReal
        (pacState_h₁_meal_eq_recordState_of_le_of_not_isLeaf hT hs hx
          (Nat.succ_le_of_lt (Finset.mem_range.mp hn) |>.trans hk))
    have ha : (⟨recordPrefixSum T x k, prefix_mem hT hs hx hk⟩ : I) =
        ⟨T.h₁ (T.recordState x k).B, h₁_mem_I hT hs' hbbr⟩ := Subtype.ext hh.symm
    rw [ha]
    refine ⟨?_, fun _ => pacPoint_h₁_eq hT hs' hbbr⟩
    rw [pacValue_h₁_eq_sum hT hs' hbbr]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hj := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
    rw [hB _ hj, hmeal _ hj,
      pacState_h₁_B_eq_recordState_of_le_of_not_isLeaf hT hs hx (hj.trans hk),
      pacState_h₁_meal_eq_recordState_of_le_of_not_isLeaf hT hs hx (hj.trans hk)]
  · have ha : (⟨recordPrefixSum T x k, prefix_mem hT hs hx hk⟩ : I) =
        ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf hT hs hx⟩ :=
      Subtype.ext (recordPrefixSum_eq_h₁ hs)
    rw [ha]
    exact ⟨pacValue_h₁_eq_sum_of_not_isLeaf hT hs hx _,
      fun _ => (pacPoint_h₁_eq_of_not_isLeaf hT hs hx _).trans
        (recordState_B_eq_of_stopped hs.1 hs.2).symm⟩

theorem h₀_mem (hT : T.IsGood) {x : X} {N : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) : T.h₀ x ∈ Icc (0 : ℝ) 1 := by
  rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hs hx]
  exact prefix_mem hT hs hx (Nat.sub_le ..)

/-- The drift at the clock of the base has the same value at the incoming endpoints. -/
theorem drift_h₀_eq_h₁ (hT : T.IsGood) {x : X} {N : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) :
    T.driftedPacValue (T.τ x).toReal ⟨T.h₀ x, h₀_mem hT hs hx⟩ =
      T.driftedPacValue (T.τ x).toReal ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf hT hs hx⟩ := by
  have ha : (⟨T.h₀ x, h₀_mem hT hs hx⟩ : I) =
      ⟨recordPrefixSum T x (N - 1), prefix_mem hT hs hx (Nat.sub_le ..)⟩ :=
    Subtype.ext (h₀_eq_recordPrefixSum_pred_of_not_isLeaf hT hs hx)
  have hb : (⟨T.h₁ x, h₁_mem_I_of_not_isLeaf hT hs hx⟩ : I) =
      ⟨recordPrefixSum T x N, prefix_mem hT hs hx le_rfl⟩ :=
    Subtype.ext (recordPrefixSum_eq_h₁ hs).symm
  rw [ha, hb, (prefix_endpoint hT hs hx (Nat.sub_le N 1) _).1,
    (prefix_endpoint hT hs hx le_rfl _).1]
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (record_stopsAt_pos hs)
  conv_rhs => rw [← hN, weightedPrefix, Finset.sum_range_succ, ← weightedPrefix, hN,
    recordState_B_eq_of_stopped hs.1 hs.2, sub_self, zero_mul, add_zero]

/-- At the clock of a non-leaf, the incoming right endpoint is a running minimum on the
portion of the path preceding the incoming interval. -/
theorem drift_h₁_le_before_h₀ (hT : T.RecoveryGood) {x : X} {N : ℕ}
    (hs : RecordStopsAt T x N) (hx : ¬ RealTree.IsLeaf x) {h : I}
    (hh : (h : ℝ) ≤ T.h₀ x) :
    T.driftedPacValue (T.τ x).toReal ⟨T.h₁ x, h₁_mem_I_of_not_isLeaf hT.isGood hs hx⟩ ≤
      T.driftedPacValue (T.τ x).toReal h := by
  classical
  let G := hT.isGood
  have hb : (⟨T.h₁ x, h₁_mem_I_of_not_isLeaf G hs hx⟩ : I) =
      ⟨recordPrefixSum T x N, prefix_mem G hs hx le_rfl⟩ :=
    Subtype.ext (recordPrefixSum_eq_h₁ hs).symm
  rw [hb, (prefix_endpoint G hs hx le_rfl _).1]
  by_cases hh0 : h = 0
  · rw [hh0, RoutedTree.driftedPacValue, PacManExhaustion.pacValue_zero G]
    simpa [weightedPrefix] using weightedPrefix_antitone G hs hx (Nat.zero_le N) le_rfl
  have hhpos : 0 < (h : ℝ) := lt_of_le_of_ne h.2.1 fun heq => hh0 (Subtype.ext heq.symm)
  rw [h₀_eq_recordPrefixSum_pred_of_not_isLeaf G hs hx] at hh
  let P := fun k => (h : ℝ) ≤ recordPrefixSum T x k
  have hex : ∃ k, P k := ⟨N - 1, hh⟩
  let k := Nat.find hex
  have hle : (h : ℝ) ≤ recordPrefixSum T x k := Nat.find_spec hex
  have hkN : k < N := by
    have hk : k ≤ N - 1 := Nat.find_min' hex hh
    have := record_stopsAt_pos hs
    omega
  have hk0 : k ≠ 0 := by
    intro heq
    rw [heq, recordPrefixSum, Finset.range_zero, Finset.sum_empty] at hle
    exact (not_le_of_gt hhpos) hle
  have hlt : recordPrefixSum T x (k - 1) < (h : ℝ) :=
    lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
  let a : I := ⟨recordPrefixSum T x k, prefix_mem G hs hx hkN.le⟩
  have hap := prefix_endpoint G hs hx hkN.le (T.τ x).toReal
  have hpoint : T.pacPoint a = (T.recordState x k).B := hap.2 (Nat.pos_of_ne_zero hk0)
  have hdrift : T.driftedPacValue (T.τ (T.recordState x k).B).toReal a ≤
      T.driftedPacValue (T.τ (T.recordState x k).B).toReal h := by
    rcases lt_or_eq_of_le hle with hstrict | heq
    · have hhi : (h : ℝ) < recordPrefixSum T x (k - 1 + 1) := by
        rwa [show k - 1 + 1 = k by omega]
      have hanc := record_interior_target G hs hx (show k - 1 < N by omega) hlt hhi
      rw [show k - 1 + 1 = k by omega] at hanc
      exact (hT.drift_strict _ _ hanc a h hpoint rfl hhpos).le
    · rw [show h = a from Subtype.ext heq]
  apply (weightedPrefix_antitone G hs hx hkN.le le_rfl).trans
  rw [← hap.1]
  have hclock := ENNReal.toReal_mono (G.finite_clock x hx)
    (G.clock_mono _ _ (record_B_ancestor G hs hkN.le))
  have hha : (h : ℝ) ≤ (a : ℝ) := hle
  unfold RoutedTree.driftedPacValue at hdrift ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hclock) (sub_nonneg.mpr hha)]

end AdditiveCoalescentCoupling.MassesExcursions
