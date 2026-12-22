module

public import AdditiveCoalescentCoupling.Nodes.RecoveryGood
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry

/-!
# Density of the first appetite coordinate at branchpoints

This is the deterministic density argument used in the proof of Theorem 1.1.  Lemma 3.13
transfers the leaf support of the routing measure to almost every positive Pac-Man appetite.
Such a run cannot stop at a leaf, and the first appetite coordinates of its successive
branchpoints converge to the initial appetite.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.BranchpointDensity

open AdditiveCoalescentCoupling RoutedTree
open PacManCrossing PacManExhaustion PacManRecord

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Before Pac-Man stops, a positive remaining appetite cannot become zero. -/
theorem pacState_H_pos_of_pos {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hh : 0 < h) {n : ℕ}
    (hact : ∀ k ≤ n, (T.pacState h k).stopped = false) : 0 < (T.pacState h n).H := by
  cases n with
  | zero => simpa [RoutedTree.pacState_zero] using hh
  | succ n =>
      have hnonneg := pacState_H_nonneg hT h0 h1 (n + 1)
      have hne : (T.pacState h (n + 1)).H ≠ 0 := by
        intro hH
        have hstop := (pacState_succ_stopped_iff (T := T) (hact n (Nat.le_succ n))).mpr ?_
        · rw [hact (n + 1) le_rfl] at hstop
          exact Bool.noConfusion hstop
        · rw [← pacState_succ_H (T := T) (hact n (Nat.le_succ n)), hH]
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- A positive Pac-Man run whose endpoint is a nonroot leaf never stops. -/
theorem pacState_never_stops_of_pos_of_pacPoint_isLeaf {T : RoutedTree X} (hT : T.IsGood)
    (h : I) (hh : 0 < (h : ℝ)) (hleaf : RealTree.IsLeaf (T.pacPoint h))
    (hroot : T.pacPoint h ≠ T.root) (n : ℕ) :
    (T.pacState (h : ℝ) n).stopped = false := by
  by_contra hn
  have hstop : (T.pacState (h : ℝ) n).stopped = true := Bool.eq_true_of_not_eq_false hn
  let P : ℕ → Prop := fun k => (T.pacState (h : ℝ) k).stopped = true
  have hP : ∃ k, P k := ⟨n, hstop⟩
  have hN : (T.pacState (h : ℝ) (Nat.find hP)).stopped = true := Nat.find_spec hP
  have hmin (k : ℕ) (hk : k < Nat.find hP) : (T.pacState (h : ℝ) k).stopped = false :=
    Bool.eq_false_of_not_eq_true (Nat.find_min hP hk)
  cases hfind : Nat.find hP with
  | zero =>
      rw [hfind] at hN
      simp [RoutedTree.pacState_zero] at hN
  | succ N =>
      have hact : (T.pacState (h : ℝ) N).stopped = false := by
        apply hmin
        omega
      have hact' : (T.pacState (h : ℝ) (N + 1)).stopped = true := by
        rwa [← hfind]
      have hprior : ∀ k ≤ N, (T.pacState (h : ℝ) k).stopped = false := by
        intro k hk
        apply hmin
        omega
      have hHpos : 0 < (T.pacState (h : ℝ) N).H :=
        pacState_H_pos_of_pos hT h.2.1 h.2.2 hh hprior
      have hgood := pacState_good hT h.2.1 h.2.2 N
      have hcross := firstCrossing_mem_segment_and_ne_target hT (hgood.hactive hact)
        (hgood.hleaf hact) hHpos (hgood.hHle hact)
      rw [← pacState_succ_B (T := T) hact] at hcross
      have hBleaf : RealTree.IsLeaf (T.pacState (h : ℝ) (N + 1)).B := by
        rw [← T.pacPoint_of_stopped h (N + 1) hact']
        exact hleaf
      have hBroot : (T.pacState (h : ℝ) (N + 1)).B ≠ T.root := by
        rw [← T.pacPoint_of_stopped h (N + 1) hact']
        exact hroot
      have hBstrict : IsStrictAncestor T.root (T.pacState (h : ℝ) (N + 1)).B
          (T.pacState (h : ℝ) N).L := by
        refine ⟨mem_segment_of_mem_segment_right (hgood.hactive hact).1 hcross.1, hcross.2⟩
      have hBnb : ¬ IsBranchpoint (T.pacState (h : ℝ) (N + 1)).B :=
        not_isBranchpoint_of_isLeaf hT hBleaf
      have hside : side (T.pacState (h : ℝ) (N + 1)).B (T.pacState (h : ℝ) N).L =
          {(T.pacState (h : ℝ) (N + 1)).B} := by
        rw [← descendants_eq_side_of_not_isBranchpoint hT hBroot hBstrict hBnb]
        exact descendants_eq_singleton_of_isLeaf hBleaf hBroot
      have hmeal : (T.pacState (h : ℝ) (N + 1)).meal = 0 := by
        rw [pacState_succ_meal (T := T) hact, ← pacState_succ_B (T := T) hact, hside,
          hT.no_atoms]
      have hsub := (pacState_succ_stopped_iff (T := T) hact).mp hact'
      rw [← pacState_succ_meal (T := T) hact, hmeal] at hsub
      simp only [ENNReal.toReal_zero, sub_zero] at hsub
      linarith

/-- At an infinite Pac-Man run, the first appetite coordinates of the successive positions
are the partial meal sums. -/
theorem h₁_pacState_B_eq_sum_of_all_active {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hact : ∀ n, (T.pacState h n).stopped = false) {n : ℕ}
    (hn : 1 ≤ n) :
    T.h₁ (T.pacState h n).B =
      ∑ k ∈ Finset.range n, (T.pacState h (k + 1)).meal.toReal :=
  h₁_pacState_B_eq_sum hT h0 h1 hn (fun k _ => hact k)

/-- At an infinite Pac-Man run, the first appetite coordinates of the successive positions
converge to the initial appetite. -/
theorem tendsto_h₁_pacState_B_of_all_active {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hact : ∀ n, (T.pacState h n).stopped = false) :
    Tendsto (fun n : ℕ => T.h₁ (T.pacState h (n + 1)).B) atTop (𝓝 h) := by
  have hlim := (pacState_meal_prefix_tendsto hT h0 h1).comp (tendsto_add_atTop_nat 1)
  refine hlim.congr (fun n => ?_)
  exact (h₁_pacState_B_eq_sum_of_all_active hT h0 h1 hact (Nat.succ_pos n)).symm

/-- Almost every positive appetite is approximated by first appetite coordinates of
branchpoints. -/
theorem ae_mem_closure_h₁_branchpoints {T : RoutedTree X} (hT : T.IsGood)
    (hmeas : AEMeasurable T.pacPoint (volume : Measure I))
    (hmap : (volume : Measure I).map T.pacPoint = (T.ν : Measure X)) :
    ∀ᵐ h ∂(volume : Measure I),
      h ∈ closure {h : I | ∃ b, IsBranchpoint b ∧ T.h₁ b = (h : ℝ)} := by
  have hleafν : ∀ᵐ x ∂(T.ν : Measure X), RealTree.IsLeaf x := by
    change {x | RealTree.IsLeaf x} ∈ ae (T.ν : Measure X)
    rw [mem_ae_iff]
    simpa only [compl_ofPred] using hT.leaf_mass
  have hrootν : ∀ᵐ x ∂(T.ν : Measure X), x ≠ T.root := by
    change {x | x ≠ T.root} ∈ ae (T.ν : Measure X)
    rw [mem_ae_iff]
    simpa only [compl_ofPred, not_not, ofPred_eq_eq_singleton] using hT.no_atoms T.root
  have hleaf : ∀ᵐ h ∂(volume : Measure I), RealTree.IsLeaf (T.pacPoint h) := by
    apply ae_of_ae_map hmeas
    rw [hmap]
    exact hleafν
  have hroot : ∀ᵐ h ∂(volume : Measure I), T.pacPoint h ≠ T.root := by
    apply ae_of_ae_map (p := fun x => x ≠ T.root) hmeas
    rw [hmap]
    exact hrootν
  have hzero : ∀ᵐ h ∂(volume : Measure I), h ≠ 0 :=
    Measure.ae_ne (volume : Measure I) 0
  filter_upwards [hleaf, hroot, hzero] with h hleaf hroot hzero
  have hh : 0 < (h : ℝ) := by
    apply lt_of_le_of_ne h.2.1
    intro heq
    apply hzero
    exact Subtype.ext heq.symm
  have hact : ∀ n, (T.pacState (h : ℝ) n).stopped = false :=
    pacState_never_stops_of_pos_of_pacPoint_isLeaf hT h hh hleaf hroot
  have hbranch (n : ℕ) : IsBranchpoint (T.pacState (h : ℝ) (n + 1)).B :=
    pacState_succ_B_isBranchpoint_of_not_stopped hT h.2.1 h.2.2 (hact n) (hact (n + 1))
  choose N hN using fun n => exists_recordStopsAt_of_isBranchpoint hT (hbranch n)
  let b : ℕ → I := fun n =>
    ⟨T.h₁ (T.pacState (h : ℝ) (n + 1)).B, h₁_mem_I hT (hN n) (hbranch n)⟩
  have hbmem (n : ℕ) : b n ∈ {h : I | ∃ b, IsBranchpoint b ∧ T.h₁ b = (h : ℝ)} :=
    ⟨(T.pacState (h : ℝ) (n + 1)).B, hbranch n, rfl⟩
  have htend : Tendsto b atTop (𝓝 h) := by
    rw [tendsto_subtype_rng]
    exact tendsto_h₁_pacState_B_of_all_active hT h.2.1 h.2.2 hact
  exact mem_closure_of_tendsto htend (Eventually.of_forall hbmem)

/-- The first appetite coordinates of branchpoints are dense in the unit interval. -/
theorem dense_h₁_branchpoints {T : RoutedTree X} (hT : T.IsGood)
    (hmeas : AEMeasurable T.pacPoint (volume : Measure I))
    (hmap : (volume : Measure I).map T.pacPoint = (T.ν : Measure X)) :
    Dense {h : I | ∃ b, IsBranchpoint b ∧ T.h₁ b = (h : ℝ)} := by
  let branchpointDensityOpenPosMeasure : (volume : Measure I).IsOpenPosMeasure :=
    CutTreeGeometry.isOpenPosMeasure_unitInterval
  have hae := ae_mem_closure_h₁_branchpoints hT hmeas hmap
  intro h
  by_contra hh
  have hnull : (volume : Measure I) (closure {h : I | ∃ b, IsBranchpoint b ∧
      T.h₁ b = (h : ℝ)})ᶜ = 0 := by
    rw [← mem_ae_iff]
    exact hae
  have hpos : 0 < (volume : Measure I) (closure {h : I | ∃ b, IsBranchpoint b ∧
      T.h₁ b = (h : ℝ)})ᶜ :=
    (branchpointDensityOpenPosMeasure.open_pos _ isClosed_closure.isOpen_compl ⟨h, hh⟩).bot_lt
  exact hpos.ne' hnull

/-- Recovery data give density of the first appetite coordinates of branchpoints. -/
theorem dense_h₁_branchpoints_of_recoveryGood {T : RoutedTree X}
    (hT : T.RecoveryGood) : Dense {h : I | ∃ b, IsBranchpoint b ∧ T.h₁ b = (h : ℝ)} :=
  AdditiveCoalescentCoupling.BranchpointDensity.dense_h₁_branchpoints hT.isGood
    hT.aemeasurable_pacPoint hT.map_pacPoint

end AdditiveCoalescentCoupling.BranchpointDensity
