module

public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.MassClockProduct
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding

/-!
# The deterministic bound in Lemma 3.2 (`lem:bounded`)

The proof bounds every finite partial sum of the Pac-Man value by the distance from the root to
its current position.  The induction carries the clock times the remaining appetite; this is the
weighted form of the telescoping argument in Lemma 3.2.
-/

public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees
open AdditiveCoalescentCoupling.RoutedTree
open AdditiveCoalescentCoupling.PacManCrossing
open AdditiveCoalescentCoupling.PacManExhaustion
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace PacValueBound

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- At an active state, the current appetite is at most the descendant mass at the next
crossing. -/
private theorem appetite_le_mass_descendants_firstCrossing {T : RoutedTree X} (hT : T.IsGood)
    {s : PacState X} (hs : PacGood T s) (hact : s.stopped = false) :
    s.H ≤ T.mass (descendants T.root (T.firstCrossing s.B s.L s.H)) := by
  have hmem := firstCrossing_mem_segment hT s.B s.L hs.hH0
  have hq := ((firstCrossing_eq_iff hT (hs.hactive hact).1 hmem hs.hH0
    (hs.hHle hact)).mp rfl).2
  by_cases hB : T.firstCrossing s.B s.L s.H = s.B
  · rw [hB, crossingUpper_of_eq] at hq
    have hsub : side s.B s.L ⊆ descendants T.root s.B :=
      side_subset_descendants hT.tree (hs.hactive hact).1
    have hmass : T.mass (side s.B s.L) ≤ T.mass (descendants T.root s.B) :=
      mass_mono T hsub
    simpa only [hB] using hq.trans hmass
  · simpa only [crossingUpper_of_ne hB] using hq

/-- The remaining appetite bounds the descendant mass needed in the clock increment estimate. -/
private theorem ofReal_appetite_le_mass_descendants_succ {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    ENNReal.ofReal (T.pacState h n).H ≤
      (T.ν : Measure X) (descendants T.root (T.pacState h (n + 1)).B) := by
  by_cases hstop : (T.pacState h n).stopped = true
  · rw [pacState_H_eq_zero_of_stopped (T := T) h hstop]
    simp
  · have hact : (T.pacState h n).stopped = false := Bool.eq_false_iff.mpr hstop
    have hle := appetite_le_mass_descendants_firstCrossing hT
      (pacState_good hT h0 h1 n) hact
    rw [pacState_succ_B hact]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

/-- The appetite at a state is the next meal plus the appetite at its successor. -/
private theorem ofReal_appetite_succ {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    ENNReal.ofReal (T.pacState h n).H =
      (T.pacState h (n + 1)).meal + ENNReal.ofReal (T.pacState h (n + 1)).H := by
  by_cases hstop : (T.pacState h n).stopped = true
  · have hsucc := T.pacState_succ_of_stopped h n hstop
    rw [hsucc]
    simp
  · have hact : (T.pacState h n).stopped = false := Bool.eq_false_iff.mpr hstop
    rw [pacState_succ_H hact, pacState_succ_meal hact]
    let a := (T.ν : Measure X) (side (T.firstCrossing (T.pacState h n).B
      (T.pacState h n).L (T.pacState h n).H) (T.pacState h n).L)
    have ha : a.toReal ≤ (T.pacState h n).H := by
      exact firstCrossing_mass_le hT _ _ (pacState_good hT h0 h1 n).hH0
    have hH0 := (pacState_good hT h0 h1 n).hH0
    change ENNReal.ofReal (T.pacState h n).H =
      a + ENNReal.ofReal ((T.pacState h n).H - a.toReal)
    have ha_eq : a = ENNReal.ofReal a.toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _ : a ≠ ⊤)).symm
    calc
      ENNReal.ofReal (T.pacState h n).H =
          ENNReal.ofReal (a.toReal + ((T.pacState h n).H - a.toReal)) := by
        congr 1
        linarith
      _ = ENNReal.ofReal a.toReal + ENNReal.ofReal ((T.pacState h n).H - a.toReal) :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr ha)
      _ = a + ENNReal.ofReal ((T.pacState h n).H - a.toReal) := by rw [← ha_eq]

/-- Rescaling the descendant-mass/clock estimate gives a clock increment estimate. -/
private theorem clock_le_add_div_mass {T : RoutedTree X} (hT : T.IsGood) {z x : X}
    (hzx : IsAncestor T.root z x) :
    T.τ x ≤ T.τ z + ENNReal.ofReal (dist z x) /
      (T.ν : Measure X) (descendants T.root x) := by
  by_cases hzx_eq : z = x
  · subst z
    simp
  by_cases hm : (T.ν : Measure X) (descendants T.root x) = 0
  · have hd : 0 < dist z x := dist_pos.mpr hzx_eq
    rw [hm, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hd), add_top]
    exact (le_top : T.τ x ≤ ⊤)
  calc
    T.τ x = ((T.ν : Measure X) (descendants T.root x))⁻¹ *
        ((T.ν : Measure X) (descendants T.root x) * T.τ x) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hm (measure_ne_top _ _), one_mul]
    _ ≤ ((T.ν : Measure X) (descendants T.root x))⁻¹ *
        ((T.ν : Measure X) (descendants T.root x) * T.τ z +
          ENNReal.ofReal (dist z x)) := by
      gcongr
      exact hT.mass_mul_clock_le_of_isAncestor hzx
    _ = T.τ z + ENNReal.ofReal (dist z x) /
        (T.ν : Measure X) (descendants T.root x) := by
      rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hm (measure_ne_top _ _), one_mul,
        div_eq_mul_inv, mul_comm]

/-- One weighted clock increment, with the remaining appetite as weight. -/
private theorem weighted_clock_step {T : RoutedTree X} (hT : T.IsGood) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    T.τ (T.pacState h (n + 1)).B * ENNReal.ofReal (T.pacState h n).H ≤
      T.τ (T.pacState h n).B * ENNReal.ofReal (T.pacState h n).H +
        ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B) := by
  let R := ENNReal.ofReal (T.pacState h n).H
  have hRdesc : R ≤ (T.ν : Measure X) (descendants T.root (T.pacState h (n + 1)).B) :=
    ofReal_appetite_le_mass_descendants_succ hT h0 h1 n
  have hclock : T.τ (T.pacState h (n + 1)).B ≤ T.τ (T.pacState h n).B +
      ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B) / R := by
    refine (clock_le_add_div_mass hT (pacState_B_mono_ancestor hT h0 h1 n)).trans ?_
    exact add_le_add_right (ENNReal.div_le_div_left hRdesc _) _
  change T.τ (T.pacState h (n + 1)).B * R ≤
    T.τ (T.pacState h n).B * R +
      ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B)
  by_cases hR : R = 0
  · rw [hR]
    simp
  calc
    T.τ (T.pacState h (n + 1)).B * R ≤
        (T.τ (T.pacState h n).B +
          ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B) / R) * R :=
      by gcongr
    _ = T.τ (T.pacState h n).B * R +
        ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B) := by
      rw [add_mul, ENNReal.div_mul_cancel hR ENNReal.ofReal_ne_top]

/-- The finite weighted telescoping inequality in Lemma 3.2. -/
private theorem partial_sum_add_clock_mul_appetite_le {T : RoutedTree X} (hT : T.IsGood)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) +
        T.τ (T.pacState h n).B * ENNReal.ofReal (T.pacState h n).H ≤
      ENNReal.ofReal (dist T.root (T.pacState h n).B) := by
  induction n with
  | zero =>
      change 0 + T.τ T.root * ENNReal.ofReal h ≤ ENNReal.ofReal (dist T.root T.root)
      rw [τ_root hT]
      simp
  | succ n ih =>
      have hstep := weighted_clock_step hT h0 h1 n
      have happ := ofReal_appetite_succ hT h0 h1 n
      have hdist := dist_pacState_B hT h0 h1 (Nat.le_succ n)
      have hdist' : dist T.root (T.pacState h (n + 1)).B =
          dist T.root (T.pacState h n).B +
            dist (T.pacState h n).B (T.pacState h (n + 1)).B := by
        linarith
      rw [Finset.sum_range_succ, hdist', ENNReal.ofReal_add dist_nonneg dist_nonneg]
      calc
        (∑ i ∈ Finset.range n,
              T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) +
              T.τ (T.pacState h (n + 1)).B * (T.pacState h (n + 1)).meal +
            T.τ (T.pacState h (n + 1)).B * ENNReal.ofReal (T.pacState h (n + 1)).H =
            (∑ i ∈ Finset.range n,
              T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) +
            T.τ (T.pacState h (n + 1)).B *
              ((T.pacState h (n + 1)).meal + ENNReal.ofReal (T.pacState h (n + 1)).H) := by
                rw [mul_add]
                ac_rfl
        _ = (∑ i ∈ Finset.range n,
              T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) +
            T.τ (T.pacState h (n + 1)).B * ENNReal.ofReal (T.pacState h n).H := by
              rw [happ]
        _ ≤ (∑ i ∈ Finset.range n,
              T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) +
            (T.τ (T.pacState h n).B * ENNReal.ofReal (T.pacState h n).H +
              ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B)) :=
          add_le_add_right hstep _
        _ = ((∑ i ∈ Finset.range n,
              T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) +
            T.τ (T.pacState h n).B * ENNReal.ofReal (T.pacState h n).H) +
              ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B) := by
          ac_rfl
        _ ≤ ENNReal.ofReal (dist T.root (T.pacState h n).B) +
              ENNReal.ofReal (dist (T.pacState h n).B (T.pacState h (n + 1)).B) :=
          add_le_add_left ih _

end PacValueBound

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Lemma 3.2 (`lem:bounded`), deterministic form.** -/
theorem IsGood.iSup_pacValueENN_le_treeHeight {T : RoutedTree X} (hT : T.IsGood) :
    ⨆ h : I, T.pacValueENN h ≤ treeHeight T.root := by
  apply iSup_le
  intro h
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  calc
    (∑ i ∈ Finset.range n,
        T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) ≤
        (∑ i ∈ Finset.range n,
          T.τ (T.pacState h (i + 1)).B * (T.pacState h (i + 1)).meal) +
          T.τ (T.pacState h n).B * ENNReal.ofReal (T.pacState h n).H := self_le_add_right _ _
    _ ≤ ENNReal.ofReal (dist T.root (T.pacState h n).B) :=
      PacValueBound.partial_sum_add_clock_mul_appetite_le hT h.property.1 h.property.2 n
    _ = edist T.root (T.pacState h n).B := by rw [edist_dist]
    _ ≤ treeHeight T.root := le_iSup (fun x : X => edist T.root x) _

end RoutedTree

end AdditiveCoalescentCoupling
