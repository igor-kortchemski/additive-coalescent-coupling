module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Nodes.ClockDecoder
public import AdditiveCoalescentCoupling.Nodes.CutTests
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.ArcCountIdentities
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.FineGrid
public import AdditiveCoalescentCoupling.Nodes.GridConsequences
public import AdditiveCoalescentCoupling.Nodes.TripleCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.SampledArcStrongLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Exact count recovery and the measurable decoder

This file defines the shortest-path count decoder on an arbitrary routed distance array and
proves its measurability (R1j), its deterministic exactness on a good event (R1g), and its
almost-sure identification with the source triple code (Theorem 4.2, R1k).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace CountRecovery

open ClockDecoder CutTests

/-! ## Definitions on an arbitrary routed array -/

/-- The one-step extension test `B_D(q,i,j)`: either `E_D(q,i,j)` holds directly, or the arc
splits at positive labels through a single-cut arc `A_D(q,a,b)`. -/
def Step (D : RoutedArray) (q : ℚ≥0) (i j : ℕ) : Prop :=
  Clean D q i j ∨
    ∃ a b : ℕ, Clean D q i (a + 1) ∧ OneCut D q a b ∧ Clean D q (b + 1) j

/-- The bounded-budget predicate: `Within D q n i j` holds iff `⟦U_i, U_j⟧` can be decomposed
into at most `n` clean or single-cut pieces. -/
def Within (D : RoutedArray) (q : ℚ≥0) : ℕ → ℕ → ℕ → Prop
  | 0, i, j => Clean D q i j
  | n + 1, i, j => ∃ k : ℕ, Step D q i k ∧ Within D q n k j

/-- The recovered rain count `N_D(i,j,q)`, as an infimum over all budgets. -/
noncomputable def recoveredCount (D : RoutedArray) (i j : ℕ) (q : ℚ≥0) : ℝ≥0∞ := by
  classical
  exact ⨅ n : ℕ, if Within D q n i j then (n : ℝ≥0∞) else ⊤

/-- The recovered distance `d_D(i,j)`: the limsup of normalized recovered counts at natural
horizons. -/
noncomputable def recoveredDist (D : RoutedArray) (i j : ℕ) : ℝ :=
  limsup (fun n : ℕ => (recoveredCount D i j (n : ℚ≥0)).toReal / (n : ℝ)) atTop

/-- The measurable decoder `Φ(D)`, returning the distance array and the count array. -/
noncomputable def recoverTriple (D : RoutedArray) : Observation :=
  (fun i j => recoveredDist D i j, fun i j q => recoveredCount D i j q)

/-! ## Measurability (R1j) -/

/-- The one-step predicate is measurable in the distance array. -/
theorem measurableSet_step (q : ℚ≥0) (i j : ℕ) :
    MeasurableSet {D : RoutedArray | Step D q i j} := by
  unfold Step
  refine (CutTests.measurableSet_clean q i j).union ?_
  show MeasurableSet {D : RoutedArray | ∃ a b : ℕ,
    Clean D q i (a + 1) ∧ OneCut D q a b ∧ Clean D q (b + 1) j}
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun a => ?_
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun b =>
    (CutTests.measurableSet_clean q i (a + 1)).inter
      ((CutTests.measurableSet_oneCut q a b).inter
        (CutTests.measurableSet_clean q (b + 1) j))

/-- The bounded-budget predicate is measurable in the distance array. -/
theorem measurableSet_within (q : ℚ≥0) (n i j : ℕ) :
    MeasurableSet {D : RoutedArray | Within D q n i j} := by
  induction n generalizing i j with
  | zero =>
      change MeasurableSet {D : RoutedArray | Clean D q i j}
      exact CutTests.measurableSet_clean q i j
  | succ n ih =>
      have hset : {D : RoutedArray | Within D q (n + 1) i j} =
          ⋃ k : ℕ, {D : RoutedArray | Step D q i k ∧ Within D q n k j} := by
        ext D
        simp only [Within, Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [hset]
      exact MeasurableSet.iUnion fun k =>
        (measurableSet_step q i k).inter (ih k j)

/-- The recovered count is measurable in the distance array. -/
theorem measurable_recoveredCount (i j : ℕ) (q : ℚ≥0) :
    Measurable (fun D : RoutedArray => recoveredCount D i j q) := by
  classical
  unfold recoveredCount
  exact Measurable.iInf fun n =>
    Measurable.ite (measurableSet_within q n i j) measurable_const measurable_const

/-- The recovered distance is measurable in the distance array. -/
theorem measurable_recoveredDist (i j : ℕ) :
    Measurable (fun D : RoutedArray => recoveredDist D i j) := by
  unfold recoveredDist
  exact Measurable.limsup fun n : ℕ =>
    (ENNReal.measurable_toReal.comp (measurable_recoveredCount i j (n : ℚ≥0))).div_const (n : ℝ)

/-- The decoder `recoverTriple` is measurable from the array product to the observation space. -/
theorem measurable_recoverTriple :
    Measurable (fun D : RoutedArray => recoverTriple D) := by
  unfold recoverTriple
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => measurable_recoveredDist i j
  · exact measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j =>
        measurable_pi_iff.mpr fun q => measurable_recoveredCount i j q

/-! ## Deterministic exactness (R1g) -/

section Deterministic

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "U" => crtMark f u
local notation "N" => ArcCountIdentities.N f u p
local notation "D" => routedCutCode f u p

/-- The good event for exact count recovery: the cut tests and a fine grid at every horizon. -/
structure CountRecoveryGood (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) : Prop where
  /-- The simultaneous zero-cut and one-cut tests (R1b, R1c). -/
  cut : CutTestsGood f u p
  /-- The fine grid of R1e: arbitrarily fine meshes have cell counts at most one. -/
  grid : ∀ i j n K : ℕ, ∃ m : ℕ, 0 < m ∧
    ∀ k : ℕ, k < K * m →
      ArcCountIdentities.N f u p (n : ℝ≥0)
        (FineGrid.gridPoint f u i j m k)
        (FineGrid.gridPoint f u i j m (k + 1)) ≤ 1

/-- Every rational horizon is bounded by a natural one. -/
private lemma exists_nat_ge_qnnreal (q : ℚ≥0) : ∃ n : ℕ, (q : ℝ≥0) ≤ (n : ℝ≥0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (q : ℝ)
  refine ⟨n, ?_⟩
  exact_mod_cast hn

/-- A `GridConsequences.Grid` on the sampled arc `⟦U_i, U_j⟧` through any horizon `n`, built
from the fine grid and the clean-segment conclusion of `ArcGood.near`. -/
private lemma exists_grid (h : CountRecoveryGood f u p) (i j n : ℕ) :
    Nonempty (GridConsequences.Grid f u p (U i) (U j) n) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (dist (U i) (U j))
  obtain ⟨m, hm, hcell⟩ := h.grid i j n K
  refine ⟨{
    M := K * m
    g := fun k => FineGrid.gridPoint f u i j m k
    left := FineGrid.gridPoint_zero f u i j m
    right := FineGrid.gridPoint_end f u i j m K hm hK
    step := fun k _ => (FineGrid.gridPoint_consecutive_mem_segment f u i j m k hm).2
    uncut := fun k _ => by
      obtain ⟨l, hdisj⟩ := GridConsequences.near_of_arcGood f u p
        (z := FineGrid.gridPoint f u i j m k) (n := n)
        (h.cut.arc.near i j (FineGrid.gridPoint f u i j m k)
          (FineGrid.gridPoint_mem_probeRange f u i j m k) n)
      intro hkg
      exact Set.disjoint_left.mp hdisj (RealTree.left_mem_segment _ _) hkg
    near := fun k _ => GridConsequences.near_of_arcGood f u p
      (z := FineGrid.gridPoint f u i j m k) (n := n)
      (h.cut.arc.near i j (FineGrid.gridPoint f u i j m k)
        (FineGrid.gridPoint_mem_probeRange f u i j m k) n)
    cell_le_one := fun k hk => hcell k hk
  }⟩

/-- The arc count at the marks is a natural number. -/
private lemma exists_count_nat (h : CountRecoveryGood f u p) (q : ℚ≥0) (i j : ℕ) :
    ∃ k : ℕ, N (q : ℝ≥0) (U i) (U j) = (k : ℝ≥0∞) := by
  obtain ⟨n, hn⟩ := exists_nat_ge_qnnreal q
  obtain ⟨G⟩ := exists_grid h i j n
  exact GridConsequences.count_nat f u p G hn

/-- R1.3, count form: the one-cut test is equivalent to count one on the positive-positive
arc. -/
theorem oneCut_iff_count_eq_one (h : CountRecoveryGood f u p) (q : ℚ≥0) (a b : ℕ) :
    OneCut D q a b ↔ N (q : ℝ≥0) (U (a + 1)) (U (b + 1)) = 1 := by
  rw [CutTests.oneCut_iff_single_location h.cut q a b]
  obtain ⟨n, hn⟩ := exists_nat_ge_qnnreal q
  obtain ⟨G⟩ := exists_grid h (a + 1) (b + 1) n
  exact (GridConsequences.count_eq_one_iff f u p G hn).symm

/-- R1.4: the one-step test is equivalent to the arc count being at most one. -/
theorem step_iff_count_le_one (h : CountRecoveryGood f u p) (q : ℚ≥0) (i j : ℕ) :
    Step D q i j ↔ N (q : ℝ≥0) (U i) (U j) ≤ 1 := by
  constructor
  · intro hstep
    rcases hstep with hclean | ⟨a, b, hia, hab, hbj⟩
    · rw [(CutTests.clean_iff_count_eq_zero h.cut q i j).mp hclean]
      exact zero_le
    · have hia0 : N (q : ℝ≥0) (U i) (U (a + 1)) = 0 :=
        (CutTests.clean_iff_count_eq_zero h.cut q i (a + 1)).mp hia
      have hbj0 : N (q : ℝ≥0) (U (b + 1)) (U j) = 0 :=
        (CutTests.clean_iff_count_eq_zero h.cut q (b + 1) j).mp hbj
      have hab1 : N (q : ℝ≥0) (U (a + 1)) (U (b + 1)) = 1 :=
        (oneCut_iff_count_eq_one h q a b).mp hab
      have htri1 : N (q : ℝ≥0) (U i) (U j) ≤
          N (q : ℝ≥0) (U i) (U (a + 1)) + N (q : ℝ≥0) (U (a + 1)) (U j) :=
        ArcCountIdentities.arcCount_triangle f u p (q : ℝ≥0) (U i) (U j) (U (a + 1))
      have htri2 : N (q : ℝ≥0) (U (a + 1)) (U j) ≤
          N (q : ℝ≥0) (U (a + 1)) (U (b + 1)) + N (q : ℝ≥0) (U (b + 1)) (U j) :=
        ArcCountIdentities.arcCount_triangle f u p (q : ℝ≥0) (U (a + 1)) (U j) (U (b + 1))
      calc N (q : ℝ≥0) (U i) (U j)
          ≤ N (q : ℝ≥0) (U i) (U (a + 1)) + N (q : ℝ≥0) (U (a + 1)) (U j) := htri1
        _ = N (q : ℝ≥0) (U (a + 1)) (U j) := by rw [hia0, zero_add]
        _ ≤ N (q : ℝ≥0) (U (a + 1)) (U (b + 1)) + N (q : ℝ≥0) (U (b + 1)) (U j) := htri2
        _ = 1 := by rw [hab1, hbj0, add_zero]
  · intro hle
    by_cases hzero : N (q : ℝ≥0) (U i) (U j) = 0
    · exact Or.inl ((CutTests.clean_iff_count_eq_zero h.cut q i j).mpr hzero)
    · have h1 : N (q : ℝ≥0) (U i) (U j) = 1 :=
        le_antisymm hle
          (GridConsequences.one_le_N_of_ne_zero f u p (q : ℝ≥0) (U i) (U j) hzero)
      obtain ⟨n, hn⟩ := exists_nat_ge_qnnreal q
      obtain ⟨a, ha_disj, -⟩ :=
        exists_positive_proxy h.cut.bridge h.cut.arc i n one_pos
      obtain ⟨b, hb_disj, -⟩ :=
        exists_positive_proxy h.cut.bridge h.cut.arc j n one_pos
      have hmono : (q : ℝ) ≤ (n : ℝ) := NNReal.coe_le_coe.mpr hn
      have ha_q : Disjoint (RealTree.segment (U i) (U (a + 1))) (cutSet f u p (q : ℝ)) :=
        Disjoint.mono_right (cutSet_mono f u p hmono) ha_disj
      have hb_q : Disjoint (RealTree.segment (U j) (U (b + 1))) (cutSet f u p (q : ℝ)) :=
        Disjoint.mono_right (cutSet_mono f u p hmono) hb_disj
      have ha0 : N (q : ℝ≥0) (U i) (U (a + 1)) = 0 :=
        (GridConsequences.N_eq_zero_iff_disjoint f u p (q : ℝ≥0) (U i) (U (a + 1))).mpr ha_q
      have hb0 : N (q : ℝ≥0) (U j) (U (b + 1)) = 0 :=
        (GridConsequences.N_eq_zero_iff_disjoint f u p (q : ℝ≥0) (U j) (U (b + 1))).mpr hb_q
      have hia : Clean D q i (a + 1) :=
        (CutTests.clean_iff_count_eq_zero h.cut q i (a + 1)).mpr ha0
      have hbj : Clean D q (b + 1) j := by
        refine (CutTests.clean_iff_count_eq_zero h.cut q (b + 1) j).mpr ?_
        rw [ArcCountIdentities.arcCount_symm f u p (q : ℝ≥0) (U (b + 1)) (U j)]
        exact hb0
      have hab1 : N (q : ℝ≥0) (U (a + 1)) (U (b + 1)) = 1 := by
        calc N (q : ℝ≥0) (U (a + 1)) (U (b + 1))
            = N (q : ℝ≥0) (U (a + 1)) (U j) :=
              (ArcCountIdentities.arcCount_congr_right f u p
                (x := U (a + 1)) (y := U j) (y' := U (b + 1)) hb0).symm
          _ = N (q : ℝ≥0) (U i) (U j) :=
              (ArcCountIdentities.arcCount_congr_left f u p
                (x := U i) (x' := U (a + 1)) (y := U j) ha0).symm
          _ = 1 := h1
      exact Or.inr ⟨a, b, hia, (oneCut_iff_count_eq_one h q a b).mpr hab1, hbj⟩

/-- R1.5: the bounded-budget predicate is equivalent to the arc count being at most the
budget. -/
theorem within_iff_count_le (h : CountRecoveryGood f u p) (q : ℚ≥0) (n i j : ℕ) :
    Within D q n i j ↔ N (q : ℝ≥0) (U i) (U j) ≤ (n : ℝ≥0∞) := by
  induction n generalizing i j with
  | zero =>
      simp only [Within, Nat.cast_zero]
      rw [CutTests.clean_iff_count_eq_zero h.cut q i j, le_zero_iff]
  | succ n ih =>
      constructor
      · rintro ⟨k, hstep, hwithin⟩
        have hstep_le : N (q : ℝ≥0) (U i) (U k) ≤ 1 :=
          (step_iff_count_le_one h q i k).mp hstep
        have hwithin_le : N (q : ℝ≥0) (U k) (U j) ≤ (n : ℝ≥0∞) :=
          (ih k j).mp hwithin
        calc N (q : ℝ≥0) (U i) (U j)
            ≤ N (q : ℝ≥0) (U i) (U k) + N (q : ℝ≥0) (U k) (U j) :=
              ArcCountIdentities.arcCount_triangle f u p (q : ℝ≥0) (U i) (U j) (U k)
          _ ≤ 1 + (n : ℝ≥0∞) := add_le_add hstep_le hwithin_le
          _ = ((n + 1 : ℕ) : ℝ≥0∞) := by
            rw [Nat.cast_add, Nat.cast_one, add_comm]
      · intro hle
        by_cases hzero : N (q : ℝ≥0) (U i) (U j) = 0
        · refine ⟨i, Or.inl ?_, ?_⟩
          · refine (CutTests.clean_iff_count_eq_zero h.cut q i i).mpr ?_
            exact GridConsequences.N_self_eq_zero f u p (q : ℝ≥0) (U i)
              (h.cut.arc.uncut i (q : ℝ))
          · exact (ih i j).mpr (by rw [hzero]; exact zero_le)
        · obtain ⟨n₀, hn₀⟩ := exists_nat_ge_qnnreal q
          obtain ⟨G⟩ := exists_grid h i j n₀
          obtain ⟨k, hk1, hsplit⟩ :=
            GridConsequences.exists_one_cut_prefix f u p G (q := (q : ℝ≥0)) hn₀ hzero
          have hstep : Step D q i (k + 1) :=
            (step_iff_count_le_one h q i (k + 1)).mpr (by rw [hk1])
          have hrem : N (q : ℝ≥0) (U (k + 1)) (U j) ≤ (n : ℝ≥0∞) := by
            have hle' : (1 : ℝ≥0∞) + N (q : ℝ≥0) (U (k + 1)) (U j) ≤
                1 + (n : ℝ≥0∞) := by
              calc (1 : ℝ≥0∞) + N (q : ℝ≥0) (U (k + 1)) (U j)
                  = N (q : ℝ≥0) (U i) (U j) := hsplit.symm
                _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) := hle
                _ = 1 + (n : ℝ≥0∞) := by
                  rw [Nat.cast_add, Nat.cast_one, add_comm]
            exact (add_le_add_iff_right_of_ne_top (a := (1 : ℝ≥0∞)) (by simp)).mp hle'
          exact ⟨k + 1, hstep, (ih (k + 1) j).mpr hrem⟩

/-- The source triple code's count coordinate is the arc count at the marks. -/
private lemma sourceTripleCode_snd_eq (i j : ℕ) (q : ℚ≥0) :
    (sourceTripleCode f u p).2 i j q = N (q : ℝ≥0) (U i) (U j) := by
  change rainMeasure f u p
      (Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ RealTree.segment (U i) (U j)) = _
  rw [TripleCodeMeasurable.rainMeasure_segment f u p i j q]
  exact ArcCountIdentities.arcCount_markTime_eq_N f u p i j q

/-- Exact count recovery: on a good event, the decoded count equals the source count. -/
theorem recoveredCount_eq (h : CountRecoveryGood f u p) (i j : ℕ) (q : ℚ≥0) :
    recoveredCount D i j q = (sourceTripleCode f u p).2 i j q := by
  classical
  rw [sourceTripleCode_snd_eq i j q]
  obtain ⟨k, hk⟩ := exists_count_nat h q i j
  unfold recoveredCount
  rw [hk]
  apply le_antisymm
  · calc (⨅ n : ℕ, if Within D q n i j then (n : ℝ≥0∞) else ⊤)
        ≤ (if Within D q k i j then (k : ℝ≥0∞) else ⊤) := iInf_le _ k
      _ = (k : ℝ≥0∞) := by
          have hwk : Within D q k i j :=
            (within_iff_count_le h q k i j).mpr (by rw [hk])
          rw [ite_eq_left hwk]
  · apply le_iInf
    intro n
    by_cases hwn : Within D q n i j
    · rw [ite_eq_left hwn]
      have hnk : N (q : ℝ≥0) (U i) (U j) ≤ (n : ℝ≥0∞) :=
        (within_iff_count_le h q n i j).mp hwn
      rw [hk] at hnk
      exact hnk
    · rw [ite_eq_right hwn]
      exact le_top

end Deterministic

/-! ## Almost-sure exactness (R1g and Theorem 4.2) -/

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Almost surely, the cut tests and the fine grid hold simultaneously. -/
theorem ae_countRecoveryGood (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), CountRecoveryGood (e ω) (v ω) (points ω) := by
  filter_upwards [CutTests.ae_cutTestsGood hP, FineGrid.ae_exists_fine_grid hP] with ω hcut hgrid
  exact ⟨hcut, hgrid⟩

/-- R1g, almost-sure form: the recovered count agrees with the source count in all
coordinates. -/
theorem ae_recoveredCount_eq (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (i j : ℕ) (q : ℚ≥0),
      recoveredCount (routedCutCode (e ω) (v ω) (points ω)) i j q =
        (sourceTripleCode (e ω) (v ω) (points ω)).2 i j q := by
  filter_upwards [ae_countRecoveryGood hP] with ω h
  intro i j q
  exact recoveredCount_eq h i j q

/-- R1k: the assembled decoder `recoverTriple` agrees almost surely with the source triple
code, using the sampled-arc strong law for the distance coordinate. -/
theorem ae_recoverTriple_eq (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      recoverTriple (routedCutCode (e ω) (v ω) (points ω)) =
        sourceTripleCode (e ω) (v ω) (points ω) := by
  filter_upwards [ae_recoveredCount_eq hP,
    SampledArcStrongLaw.ae_tendsto_sampled_arcCount hP] with ω hcount hlim
  refine Prod.ext ?_ ?_
  · funext i j
    change recoveredDist (routedCutCode (e ω) (v ω) (points ω)) i j =
      dist (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j)
    unfold recoveredDist
    have hlim' : Tendsto
        (fun n : ℕ =>
          (recoveredCount (routedCutCode (e ω) (v ω) (points ω)) i j (n : ℚ≥0)).toReal /
            (n : ℝ))
        atTop (𝓝 (dist (crtMark (e ω) (v ω) i) (crtMark (e ω) (v ω) j))) := by
      refine (hlim i j).congr' ?_
      filter_upwards with n
      rw [hcount i j (n : ℚ≥0)]
    exact hlim'.limsup_eq
  · funext i j q
    exact hcount i j q

end AlmostSurely

end CountRecovery

end AdditiveCoalescentCoupling
