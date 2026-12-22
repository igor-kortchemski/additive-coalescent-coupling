module

public import AdditiveCoalescentCoupling.Nodes.RecordOrientation
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.PacTarget
public import AdditiveCoalescentCoupling.Nodes.PacValueBound
public import AdditiveCoalescentCoupling.Nodes.OrientedSeparationsActual
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Empirical preceding mass and weight

The empirical part of Proposition 3.18. Positive-label empirical measures are
used on the realized tree. Finite record prefixes are continuity sets for the
weak limit, and the remaining side of the record controls the tail.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal BigOperators

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Fragmentation
open BGW.MetricMeasure
open scoped BGW.MetricMeasure.RootedArcCompletion BGW.MetricMeasure.RootedSampledReconstruction
open BGW.Fragmentation.BrownianCutDistanceLaw

namespace AdditiveCoalescentCoupling.EmpiricalPreceding

open RecordOrientation RecordConvergence PacManRecord PacManExhaustion

/-- A weighted contribution for strict predecessors, with zero elsewhere. -/
noncomputable def precedingContribution (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (i j : ℕ) (g : ℝ≥0∞) : ℝ := by
  classical
  exact if j ≠ i ∧ Earlier f u p j i then g.toReal else 0

/-- Average a weight function over the preceding labels in a finite prefix. -/
noncomputable def precedingAverage (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (i : ℕ) (g : ℕ → ℝ≥0∞) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range m, precedingContribution f u p i j (g j)) / m

/-- Average over labels `1,…,m`, using zero-based indices for the positive labels. -/
noncomputable def empiricalMass (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (i m : ℕ) : ℝ :=
  precedingAverage f u p i (fun _ => 1) m

/-- Average truncated separation time over the labels preceding `i + 1`. -/
noncomputable def empiricalWeight (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (i : ℕ) (H : ℝ≥0) (m : ℕ) : ℝ :=
  precedingAverage f u p i
    (fun j => min (separation f u p (i + 1) (j + 1)) (H : ℝ≥0∞)) m

/-- The truncated series of weighted record meals. -/
noncomputable def recordWeight {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : RoutedTree X) (x : X) (H : ℝ≥0) : ℝ :=
  (∑' k, min (mealTime T x k) (H : ℝ≥0∞) * (T.ν : Measure X) (mealSide T x k)).toReal

section Geometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {T : RoutedTree X} {x : X}

private noncomputable abbrev base (T : RoutedTree X) (x : X) (k : ℕ) := (T.recordState x k).B
private noncomputable abbrev target (T : RoutedTree X) (x : X) (k : ℕ) := (T.recordState x k).L
private noncomputable abbrev remaining (T : RoutedTree X) (x : X) (k : ℕ) :=
  side (base T x k) (target T x k)

private noncomputable def openMeal (T : RoutedTree X) (x : X) (k : ℕ) : Set X :=
  mealSide T x k \ {base T x (k + 1)}

private theorem root_ne (hT : T.IsGood) (htop : T.recordLength x = ⊤) : x ≠ T.root :=
  (recordState_zero_B_ne_of_recordLength_eq_top hT htop).symm

private theorem target_above_meal (hT : T.IsGood) (htop : T.recordLength x = ⊤) (k : ℕ) :
    IsStrictAncestor T.root (base T x (k + 1)) (target T x k) := by
  have inv := recordState_inv_of_recordLength_eq_top hT htop k
  have hB := recordState_succ_B_of_not_stopped T x
    (recordState_stopped_eq_false_of_recordLength_eq_top htop k)
  refine ⟨?_, ?_⟩
  · dsimp only [base, target]
    rw [hB, meet_rebase hT.tree inv.hBx inv.hBL]
    exact meet_le_right hT.tree _ _ _
  · intro he
    dsimp only [base, target] at he
    have hb := (recordState_inv_of_recordLength_eq_top hT htop (k + 1)).hBbranch
      (Nat.succ_ne_zero k)
    exact isLeaf_not_isBranchpoint hT inv.hLleaf (he ▸ hb)

private theorem side_frontier_subset (hT : T.IsGood) {b y : X}
    (hy : IsStrictAncestor T.root b y) : frontier (side b y) ⊆ {b} := by
  rw [frontier, (side_closed hT.tree hy).closure_eq]
  intro z hz
  by_contra hn
  exact hz.2 (interior_maximal sdiff_subset (strict_side_open hT.tree hy) ⟨hz.1, hn⟩)

private theorem openMeal_frontier_null (hT : T.IsGood) (htop : T.recordLength x = ⊤) (k : ℕ) :
    (T.ν : Measure X) (frontier (openMeal T x k)) = 0 := by
  have ht := target_above_meal hT htop k
  apply measure_mono_null _ (hT.no_atoms (base T x (k + 1)))
  intro z hz
  have hclosed := side_closed hT.tree ht
  have hopen := strict_side_open hT.tree ht
  change z ∈ frontier (side (base T x (k + 1)) (target T x k) \
    {base T x (k + 1)}) at hz
  rw [frontier, hopen.interior_eq] at hz
  by_contra hn
  exact hz.2 ⟨closure_minimal sdiff_subset hclosed hz.1, hn⟩

private theorem measure_openMeal (hT : T.IsGood) (k : ℕ) :
    (T.ν : Measure X) (openMeal T x k) = (T.ν : Measure X) (mealSide T x k) :=
  measure_sdiff_null (hT.no_atoms (base T x (k + 1)))

private theorem side_step (hT : T.IsGood) (htop : T.recordLength x = ⊤) (k : ℕ) :
    remaining T x (k + 1) ⊆ remaining T x k ∧
    mealSide T x k ⊆ remaining T x k ∧
    mealSide T x k ∩ remaining T x (k + 1) ⊆ {base T x (k + 1)} := by
  have hstep := recordState_leaf_side_step hT (isLeaf_of_recordLength_eq_top hT htop)
    (root_ne hT htop) k
  rcases hstep with hstop | hstep
  · rw [recordState_stopped_eq_false_of_recordLength_eq_top htop k] at hstop
    cases hstop.1
  · exact hstep.2.2

private theorem openMeal_disjoint (hT : T.IsGood) (htop : T.recordLength x = ⊤) :
    Pairwise (fun k l => Disjoint (openMeal T x k) (openMeal T x l)) := by
  have hanti : Antitone (remaining T x) :=
    antitone_nat_of_succ_le fun k => (side_step hT htop k).1
  have hlt : ∀ k l, k < l → Disjoint (openMeal T x k) (openMeal T x l) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun z hk hl => hk.2 ?_
    exact (side_step hT htop k).2.2
      ⟨hk.1, hanti hkl ((side_step hT htop l).2.1 hl.1)⟩
  intro k l hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

private theorem not_mem_openMeal_self (hT : T.IsGood) (htop : T.recordLength x = ⊤) (k : ℕ) :
    x ∉ openMeal T x k := by
  intro hx
  exact hx.2 ((side_step hT htop k).2.2
    ⟨hx.1, (recordState_inv_of_recordLength_eq_top hT htop (k + 1)).hxside⟩)

private theorem remaining_mass_tendsto_zero (hT : T.IsGood) (htop : T.recordLength x = ⊤) :
    Tendsto (fun n => (T.ν : Measure X) (remaining T x (n + 1))) atTop (𝓝 0) := by
  have hbase := (tendsto_recordState_B_of_recordLength_eq_top hT htop).comp
    (tendsto_add_atTop_nat 1)
  have hc := (hT.tendsto_descendants_mass_of_isLeaf
    (isLeaf_of_recordLength_eq_top hT htop) (root_ne hT htop)).comp hbase
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le) ?_
  intro n
  exact measure_mono (side_subset_descendants hT.tree
    (recordState_inv_of_recordLength_eq_top hT htop (n + 1)).hBL)

private theorem remaining_frontier_null (hT : T.IsGood) (htop : T.recordLength x = ⊤)
    (n : ℕ) : (T.ν : Measure X) (frontier (remaining T x (n + 1))) = 0 :=
  measure_mono_null (side_frontier_subset hT
    ((recordState_inv_of_recordLength_eq_top hT htop (n + 1)).hBLstrict (Nat.succ_ne_zero n)))
    (hT.no_atoms _)

private theorem openMeal_isOpen (hT : T.IsGood) (htop : T.recordLength x = ⊤) (k : ℕ) :
    IsOpen (openMeal T x k) :=
  strict_side_open hT.tree (target_above_meal hT htop k)

private theorem sum_openMeal_le {ι : Type*} [Countable ι]
    (hT : T.IsGood) (htop : T.recordLength x = ⊤)
    (μ : Measure X) (c : ℕ → ℝ≥0∞) {C : ℝ≥0∞} (hc : ∀ k, c k ≤ C)
    (f : ι → ℕ) (hf : Function.Injective f) {S : Set X} (hS : ∀ k, openMeal T x (f k) ⊆ S) :
    (∑' k, c (f k) * μ (openMeal T x (f k))) ≤ C * μ S := by
  calc
    _ ≤ ∑' k, C * μ (openMeal T x (f k)) :=
      ENNReal.tsum_le_tsum fun k => mul_le_mul_left (hc (f k)) _
    _ = C * μ (⋃ k, openMeal T x (f k)) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion]
      · intro a b hab
        exact openMeal_disjoint hT htop (hf.ne hab)
      · exact fun k => (openMeal_isOpen hT htop (f k)).measurableSet
    _ ≤ C * μ S := mul_le_mul_right (measure_mono (μ := μ) (iUnion_subset hS)) C

private theorem sum_openMeal_ne_top (hT : T.IsGood) (htop : T.recordLength x = ⊤)
    (μ : Measure X) [IsFiniteMeasure μ] (c : ℕ → ℝ≥0∞) {C : ℝ≥0∞}
    (hc : ∀ k, c k ≤ C) (hC : C ≠ ⊤) :
    (∑' k, c k * μ (openMeal T x k)) ≠ ⊤ := by
  have h := sum_openMeal_le hT htop μ c hc id Function.injective_id (S := univ) (fun _ => subset_univ _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (measure_ne_top _ _)) (by simpa using h)

private theorem tendsto_weighted_meals (hT : T.IsGood) (htop : T.recordLength x = ⊤)
    {μ : ℕ → ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 T.ν))
    (c : ℕ → ℝ≥0∞) {C : ℝ≥0∞} (hc : ∀ k, c k ≤ C) (hC : C ≠ ⊤) :
    Tendsto (fun m => (∑' k, c k * (μ m : Measure X) (openMeal T x k)).toReal)
      atTop (𝓝 (∑' k, c k * (T.ν : Measure X) (mealSide T x k)).toReal) := by
  simp_rw [← measure_openMeal hT]
  let w (ν : Measure X) (k : ℕ) := c k * ν (openMeal T x k)
  let partialSum (ν : Measure X) (n : ℕ) := (∑ k ∈ Finset.range (n + 1), w ν k).toReal
  let total (ν : Measure X) := (∑' k, w ν k).toReal
  let bound (ν : Measure X) (n : ℕ) := (C * ν (remaining T x (n + 1))).toReal
  have hfin (ν : Measure X) [IsFiniteMeasure ν] : (∑' k, w ν k) ≠ ⊤ :=
    sum_openMeal_ne_top hT htop ν c hc hC
  have hdist (ν : Measure X) [IsFiniteMeasure ν] (n : ℕ) :
      dist (total ν) (partialSum ν n) ≤ bound ν n := by
    let s := Finset.range (n + 1)
    let tail := ∑' k : ↥(s : Set ℕ)ᶜ, w ν k
    have he : (∑ k ∈ s, w ν k) + tail = ∑' k, w ν k :=
      ENNReal.sum_add_tsum_compl s (w ν)
    have hne : (∑ k ∈ s, w ν k) + tail ≠ ⊤ := by rw [he]; exact hfin ν
    have hsum : total ν = partialSum ν n + tail.toReal := by
      exact (congrArg ENNReal.toReal he).symm.trans
        (ENNReal.toReal_add (ENNReal.add_ne_top.mp hne).1 (ENNReal.add_ne_top.mp hne).2)
    rw [hsum, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top hC (measure_ne_top ν _))
    apply sum_openMeal_le hT htop ν c hc Subtype.val Subtype.val_injective
    intro k
    have hk : n + 1 ≤ k.val := by simpa [s] using k.property
    have hanti : Antitone (remaining T x) :=
      antitone_nat_of_succ_le fun i => (side_step hT htop i).1
    exact sdiff_subset.trans ((side_step hT htop _).2.1.trans (hanti hk))
  have hprefix (n : ℕ) :
      Tendsto (fun m => partialSum (μ m : Measure X) n) atTop (𝓝 (partialSum T.ν n)) := by
    have hw (k : ℕ) : Tendsto (fun m => w (μ m : Measure X) k) atTop (𝓝 (w T.ν k)) :=
      ENNReal.Tendsto.const_mul (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        hμ (openMeal_frontier_null hT htop k)) (Or.inr (ne_top_of_le_ne_top hC (hc k)))
    exact (ENNReal.tendsto_toReal
      (ne_top_of_le_ne_top (hfin T.ν) (ENNReal.sum_le_tsum _))).comp
      (tendsto_finsetSum _ fun k _ => hw k)
  have hbound (n : ℕ) :
      Tendsto (fun m => bound (μ m : Measure X) n) atTop (𝓝 (bound T.ν n)) :=
    (ENNReal.tendsto_toReal (ENNReal.mul_ne_top hC (measure_ne_top _ _))).comp
      (ENNReal.Tendsto.const_mul (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        hμ (remaining_frontier_null hT htop n)) (Or.inr hC))
  have hbzero : Tendsto (bound T.ν) atTop (𝓝 0) := by
    have hb := ENNReal.Tendsto.const_mul (remaining_mass_tendsto_zero hT htop) (a := C) (Or.inr hC)
    rw [mul_zero] at hb
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
  change Tendsto (fun m => total (μ m : Measure X)) atTop (𝓝 (total T.ν))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hbzero.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  have hn' : bound T.ν n < ε / 4 := hn
  filter_upwards [(hprefix n).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity)),
    (hbound n).eventually (gt_mem_nhds (show bound T.ν n < ε / 2 by linarith))]
    with m hm hbm
  have htriangle := dist_triangle (total (μ m : Measure X)) (partialSum (μ m : Measure X) n) (total T.ν)
  have htriangle' := dist_triangle (partialSum (μ m : Measure X) n) (partialSum T.ν n) (total T.ν)
  have hleft := hdist (μ m : Measure X) n
  have hright := hdist (T.ν : Measure X) n
  rw [dist_comm] at hright
  have hm' : dist (partialSum (μ m : Measure X) n) (partialSum T.ν n) < ε / 4 := hm
  have hbm' : bound (μ m : Measure X) n < ε / 2 := hbm
  linarith only [htriangle, htriangle', hleft, hright, hm', hbm', hn']

/-- For an infinite record, removing the clock truncation recovers the Pac-Man value
at its total appetite. -/
theorem tendsto_recordWeight_pacValue (hT : T.IsGood) (htop : T.recordLength x = ⊤) :
    Tendsto (fun n : ℕ => recordWeight T x n) atTop
      (𝓝 (T.pacValue ⟨T.h₁ x, h₁_mem_Icc_of_isLeaf hT
        (isLeaf_of_recordLength_eq_top hT htop)⟩)) := by
  let h : I := ⟨T.h₁ x, h₁_mem_Icc_of_isLeaf hT (isLeaf_of_recordLength_eq_top hT htop)⟩
  let w (n k : ℕ) := min (mealTime T x k) (n : ℝ≥0∞) *
    (T.ν : Measure X) (mealSide T x k)
  let a (k : ℕ) := mealTime T x k * (T.ν : Measure X) (mealSide T x k)
  have hvalue : T.pacValueENN h = ∑' k, a k := by
    unfold RoutedTree.pacValueENN
    apply tsum_congr
    intro k
    have htraj := PacTarget.pacState_at_h₁_eq_recordState_of_recordLength_eq_top hT htop
    have hact := (htraj k).2.2.1
    have hmeal := PacManCrossing.pacState_succ_meal hact
    rw [← PacManCrossing.pacState_succ_B hact, (htraj (k + 1)).1, (htraj k).2.1] at hmeal
    change T.τ (T.pacState (T.h₁ x) (k + 1)).B * (T.pacState (T.h₁ x) (k + 1)).meal = _
    rw [(htraj (k + 1)).1, hmeal]
    rfl
  have hfinite : T.pacValueENN h ≠ ⊤ := by
    obtain ⟨D, hD⟩ := (Metric.isBounded_iff_subset_closedBall T.root).mp hT.compact.isBounded
    have hheight : treeHeight T.root ≤ ENNReal.ofReal D := by
      apply iSup_le
      intro y
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by simpa [Metric.mem_closedBall, dist_comm] using hD (mem_univ y))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((le_iSup T.pacValueENN h).trans (hT.iSup_pacValueENN_le_treeHeight.trans hheight))
  have hlim (k : ℕ) : Tendsto (fun n => w n k) atTop (𝓝 (a k)) := by
    have hb := (recordState_inv_of_recordLength_eq_top hT htop (k + 1)).hBbranch
      (Nat.succ_ne_zero k)
    have hne : mealTime T x k ≠ ⊤ :=
      hT.finite_clock _ fun hl => isLeaf_not_isBranchpoint hT hl hb
    have hev : ∀ᶠ n : ℕ in atTop, mealTime T x k ≤ (n : ℝ≥0∞) := by
      lift mealTime T x k to ℝ≥0 using hne with t
      obtain ⟨N, hN⟩ := exists_nat_ge t
      filter_upwards [eventually_ge_atTop N] with n hn
      exact_mod_cast hN.trans (Nat.cast_le.mpr hn)
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => by simp [w, a, min_eq_left hn])
  have hmono : Monotone (fun n => ∑' k, w n k) := by
    intro m n hmn
    apply ENNReal.tsum_le_tsum
    intro k
    dsimp [w]
    gcongr
  have hsup : (⨆ n, ∑' k, w n k) = ∑' k, a k := by
    apply le_antisymm
    · refine iSup_le fun n => ENNReal.tsum_le_tsum fun k => ?_
      dsimp [w, a]
      gcongr
      exact min_le_left _ _
    · apply ENNReal.tsum_le_of_sum_range_le
      intro N
      exact le_of_tendsto (tendsto_finsetSum _ fun k _ => hlim k)
        (Eventually.of_forall fun n => (ENNReal.sum_le_tsum _).trans (le_iSup (fun n => ∑' k, w n k) n))
  have ht := tendsto_atTop_iSup hmono
  rw [hsup, ← hvalue] at ht
  change Tendsto (fun n : ℕ => recordWeight T x n) atTop (𝓝 (T.pacValue h))
  exact ((ENNReal.tendsto_toReal hfinite).comp ht).congr fun n => by
    simp [recordWeight, w]

end Geometry

section CutTree

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "L" => cutLabel f u p

private theorem label_mem_openMeal_iff (h : BridgeData f u p) (ha : ArcGood f u p)
    (hT : (T).IsGood) {i : ℕ} (htop : (T).recordLength (L (i + 1)) = ⊤) (j k : ℕ) :
    L (j + 1) ∈ openMeal T (L (i + 1)) k ↔ L (j + 1) ∈ mealSide T (L (i + 1)) k := by
  refine ⟨fun hj => hj.1, fun hj => ⟨hj, ?_⟩⟩
  intro he
  have hb := (recordState_inv_of_recordLength_eq_top hT htop (k + 1)).hBbranch
    (Nat.succ_ne_zero k)
  have he' : ((T).recordState (L (i + 1)) (k + 1)).B = L (j + 1) :=
    (Set.mem_singleton_iff.mp he).symm
  rw [he'] at hb
  exact isLeaf_not_isBranchpoint hT (isLeaf_positive_label h ha j) hb

private theorem empirical_average_tendsto
    (h : BridgeData f u p) (ha : ArcGood f u p) (hT : (T).IsGood)
    (hμ : Tendsto (rootedEmpiricalPrefix (cutArray f u p)) atTop (𝓝 (T).ν))
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (c g : ℕ → ℝ≥0∞)
    {C : ℝ≥0∞} (hc : ∀ k, c k ≤ C) (hC : C ≠ ⊤)
    (hg : ∀ j k, L (j + 1) ∈ mealSide T (L (i + 1)) k → i ≠ j → g j = c k) :
    Tendsto (precedingAverage f u p i g)
      atTop (𝓝 (∑' k, c k * ((T).ν : Measure Y) (mealSide T (L (i + 1)) k)).toReal) := by
  classical
  let x := L (i + 1)
  have htop : (T).recordLength x = ⊤ := CutRecords.recordLength_leaf_eq_top h ha i h0
  let A := openMeal T x
  let F (z : Y) := ∑' k, (A k).indicator (fun _ => c k) z
  have hF (j : ℕ) : F (L (j + 1)) =
      if j ≠ i ∧ Earlier f u p j i then g j else 0 := by
    by_cases hj : j ≠ i ∧ Earlier f u p j i
    · obtain ⟨k, hk⟩ := (earlier_iff_record_meal h ha h0 hj.1.symm).mp hj.2
      have hk' := (label_mem_openMeal_iff h ha hT htop j k).mpr hk
      rw [ite_eq_left hj, hg j k hk hj.1.symm]
      unfold F
      rw [tsum_eq_single k, indicator_of_mem hk']
      intro l hl
      exact indicator_of_notMem
        (fun hm => Set.disjoint_left.mp (openMeal_disjoint hT htop hl) hm hk') _
    · rw [ite_eq_right hj]
      unfold F
      apply ENNReal.tsum_eq_zero.mpr
      intro k
      apply indicator_of_notMem
      intro hk
      have hji : j ≠ i := by
        intro he
        subst j
        exact not_mem_openMeal_self hT htop k hk
      exact hj ⟨hji, (earlier_iff_record_meal h ha h0 hji.symm).mpr ⟨k, hk.1⟩⟩
  have hInt (μ : Measure Y) : (∫⁻ z, F z ∂μ) = ∑' k, c k * μ (A k) := by
    have hm (k : ℕ) := (openMeal_isOpen hT htop k).measurableSet
    unfold F
    rw [lintegral_tsum (fun k => (measurable_const.indicator (hm k)).aemeasurable)]
    exact tsum_congr fun k => lintegral_indicator_const (hm k) _
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (tendsto_weighted_meals hT htop hμ c hc hC).congr fun m => ?_
  let μ := rootedEmpiricalPrefix (cutArray f u p) m
  change (∑' k, c k * (μ : Measure Y) (A k)).toReal = _
  rw [← hInt, rootedEmpiricalPrefix_toMeasure, lintegral_smul_measure]
  have hsum : (∫⁻ z, F z ∂(∑ j : Fin (m + 1), Measure.dirac (L (j.val + 1)))) =
      ∑ j ∈ Finset.range (m + 1), F (L (j + 1)) := by
    rw [lintegral_finsetSum_measure]
    simp only [lintegral_dirac]
    exact Fin.sum_univ_eq_sum_range (fun j => F (L (j + 1))) _
  change (((((m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
    ∫⁻ z, F z ∂(∑ j : Fin (m + 1), Measure.dirac (L (j.val + 1)))).toReal) = _
  rw [precedingAverage, hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  congr 1
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hF]
    unfold precedingContribution
    split_ifs <;> simp
  · intro j _
    by_cases hj : j ≠ i ∧ Earlier f u p j i
    · obtain ⟨k, hk⟩ := (earlier_iff_record_meal h ha h0 hj.1.symm).mp hj.2
      rw [hF, ite_eq_left hj, hg j k hk hj.1.symm]
      exact ne_top_of_le_ne_top hC (hc k)
    · rw [hF, ite_eq_right hj]
      exact ENNReal.zero_ne_top

/-- The probability mass of the eaten sides gives the record appetite. -/
theorem record_mass_eq_h₁ (h : BridgeData f u p) (ha : ArcGood f u p)
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) :
    (∑' k, ((T).ν : Measure Y) (mealSide T (L (i + 1)) k)).toReal = (T).h₁ (L (i + 1)) := by
  unfold RoutedTree.h₁
  simp_rw [record_meal_eq_measure_mealSide h ha h0]

/-- Pathwise convergence of the fraction of preceding labels. -/
theorem empirical_preceding_mass (h : BridgeData f u p) (ha : ArcGood f u p) (hT : (T).IsGood)
    (hμ : Tendsto (rootedEmpiricalPrefix (cutArray f u p)) atTop (𝓝 (T).ν))
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) :
    Tendsto (empiricalMass f u p i) atTop (𝓝 ((T).h₁ (L (i + 1)))) := by
  rw [← record_mass_eq_h₁ h ha h0]
  unfold empiricalMass
  simpa only [one_mul] using
    (empirical_average_tendsto h ha hT hμ h0 (fun _ => 1) (fun _ => 1)
      (C := 1) (fun _ => le_rfl) ENNReal.one_ne_top (fun _ _ _ _ => rfl))

/-- Pathwise convergence of the average truncated separation weight. -/
theorem empirical_preceding_weight (h : BridgeData f u p) (ha : ArcGood f u p) (hT : (T).IsGood)
    (hμ : Tendsto (rootedEmpiricalPrefix (cutArray f u p)) atTop (𝓝 (T).ν))
    {i : ℕ} (h0 : L 0 ≠ L (i + 1)) (H : ℝ≥0) :
    Tendsto (empiricalWeight f u p i H) atTop (𝓝 (recordWeight T (L (i + 1)) H)) :=
  empirical_average_tendsto h ha hT hμ h0
    (fun k => min (mealTime T (L (i + 1)) k) (H : ℝ≥0∞))
    (fun j => min (separation f u p (i + 1) (j + 1)) (H : ℝ≥0∞))
    (fun _ => min_le_right _ _) ENNReal.coe_ne_top
    (fun _ _ hj hij => by rw [separation_eq_mealTime_of_mem h ha h0 hij hj])

end CutTree

/-- All positive labels and truncation horizons share one event of empirical convergence.
At each label the truncation limit is the Pac-Man value at the limiting rank. -/
theorem ae_empirical_preceding_limits
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      let T := routedCutTree (e ω) (v ω) (points ω)
      let x := cutLabel (e ω) (v ω) (points ω) (i + 1)
      ∃ hi : T.h₁ x ∈ Icc (0 : ℝ) 1,
        (∑' k, (T.ν : Measure _) (mealSide T x k)).toReal = T.h₁ x ∧
        Tendsto (empiricalMass (e ω) (v ω) (points ω) i) atTop (𝓝 (T.h₁ x)) ∧
        (∀ H : ℝ≥0, Tendsto (empiricalWeight (e ω) (v ω) (points ω) i H) atTop
          (𝓝 (recordWeight T x H))) ∧
        Tendsto (fun n : ℕ => recordWeight T x n) atTop (𝓝 (T.pacValue ⟨T.h₁ x, hi⟩)) := by
  filter_upwards [CutUniqueness.ae_bridgeData hP, ae_arcGood hP, CutTreeGood.ae_routedCutTree_isGood hP,
    CutRecords.ae_recordLength_leaf_eq_top hP, ae_brownianCutTree_reconstructionGood hP]
    with ω h ha hT hlen hgood i
  have h0 := fun he => CutRecords.recordLength_ne_top_of_initialTarget_eq h i he (hlen i)
  have hμ := tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good (e ω) (v ω) (points ω) hgood
  exact ⟨h₁_mem_Icc_of_isLeaf hT (isLeaf_of_recordLength_eq_top hT (hlen i)),
    record_mass_eq_h₁ h ha h0, empirical_preceding_mass h ha hT hμ h0,
    empirical_preceding_weight h ha hT hμ h0, tendsto_recordWeight_pacValue hT (hlen i)⟩

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem earlier_arc_hit {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (ha : ArcGood f u p) {i j : ℕ} (hj : Earlier f u p j i) :
    ∃ n : ℕ, (RealTree.segment (crtMark f u (i + 1)) (crtMark f u (j + 1)) ∩
      cutSet f u p (n : ℝ)).Nonempty := by
  obtain ⟨_, _, hc, hnc⟩ := hj
  have hne : crtMark f u (i + 1) ≠ crtMark f u (j + 1) := fun he => hnc (he ▸ hc)
  obtain ⟨n, c, hcseg, hcK⟩ := ha.hit (i + 1) (j + 1) _ _
    (RealTree.left_mem_segment _ _) (RealTree.right_mem_segment _ _) hne
  exact ⟨n, c, (RealTree.mem_openSegment_iff.mp hcseg).1, hcK⟩

private theorem earlier_iff_firstCutOnIArm {f : C(I, ℝ)} {u : ℕ → I}
    {p : RainSlab → FiniteSlab} (ha : ArcGood f u p) {m : ℕ} (i j : Fin m) :
    Earlier f u p j.val i.val ↔ Pattern.FirstCutOnIArm f u p i j := by
  have harm (c : CRT f) : c ∈ Pattern.iArm f u i j ↔
      c ∈ RealTree.segment (crtMark f u 0) (crtMark f u (i.val + 1)) \
        RealTree.segment (crtMark f u 0) (crtMark f u (j.val + 1)) := by
    rw [Pattern.mem_iArm_iff_contains]
    simp [Pattern.rootPathPattern, Pattern.sampleMarks, crtRoot]
  constructor
  · intro hj
    obtain ⟨n, hn⟩ := earlier_arc_hit ha hj
    obtain ⟨c, hc, hside⟩ := hj
    exact ⟨⟨n, hn⟩, c, (harm c).mpr hside, hc⟩
  · rintro ⟨_, c, hc, hfirst⟩
    exact ⟨c, hfirst, (harm c).mp hc⟩

/-- The pattern race gives measurable representatives of the preceding contributions. -/
theorem ae_patternRace_eq_preceding_contributions
    (hP : IsBrownianCutRainSource P e v points ξ)
    {m : ℕ} (q : Pattern.PairIndex m) (H : ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let a := q.1.1.val
      let b := q.1.2.val
      let r := Pattern.crtPatternRace m H (e ω) (v ω) (points ω) q
      r.1 = precedingContribution (e ω) (v ω) (points ω) a b 1 ∧
        r.1 * r.2 = precedingContribution (e ω) (v ω) (points ω) a b
          (min (separation (e ω) (v ω) (points ω) (a + 1) (b + 1)) (H : ℝ≥0∞)) := by
  classical
  let a := q.1.1
  let b := q.1.2
  have hba : b.val ≠ a.val := fun he => q.2 (Fin.ext he.symm)
  filter_upwards [Pattern.ae_crtPatternRace_eq_actualRace hP m H, ae_arcGood hP,
    CutUniqueness.ae_bridgeData hP] with ω hr ha h
  dsimp only
  rw [hr q]
  have ho := earlier_iff_firstCutOnIArm ha q.1.1 q.1.2
  simp only [Pattern.actualRace, Pattern.actualOrientation, Pattern.actualTruncatedSeparation]
  rw [← ho]
  unfold precedingContribution
  by_cases hj : Earlier (e ω) (v ω) (points ω) b.val a.val
  · have hs : separation (e ω) (v ω) (points ω) (a.val + 1) (b.val + 1) ≠ ⊤ := by
      obtain ⟨n, hn⟩ := earlier_arc_hit ha hj
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top
        ((h.first_sep (a.val + 1) (b.val + 1) (n : ℝ≥0)).mpr (Set.not_disjoint_iff.mpr hn))
    have ht : (min (separation (e ω) (v ω) (points ω) (a.val + 1) (b.val + 1))
        (H : ℝ≥0∞)).toReal =
        min (separation (e ω) (v ω) (points ω) (a.val + 1) (b.val + 1)).toReal (H : ℝ) := by
      let s := separation (e ω) (v ω) (points ω) (a.val + 1) (b.val + 1)
      change (min s (H : ℝ≥0∞)).toReal = min s.toReal (H : ℝ)
      rcases le_total s (H : ℝ≥0∞) with hle | hle
      · rw [min_eq_left hle, min_eq_left]
        exact ENNReal.toReal_mono ENNReal.coe_ne_top hle
      · have hreal : (H : ℝ) ≤ s.toReal := ENNReal.toReal_mono hs hle
        rw [min_eq_right hle, min_eq_right hreal, ENNReal.coe_toReal]
    dsimp only [a, b] at hj hba ht
    simp [hj, hba, ht]
  · dsimp only [a, b] at hj
    simp [hj]

private theorem aemeasurable_precedingContribution
    (hP : IsBrownianCutRainSource P e v points ξ) (i j : ℕ) (H : ℝ≥0) :
    AEMeasurable (fun ω => precedingContribution (e ω) (v ω) (points ω) i j 1)
      (P : Measure Ω) ∧
    AEMeasurable (fun ω => precedingContribution (e ω) (v ω) (points ω) i j
      (min (separation (e ω) (v ω) (points ω) (i + 1) (j + 1)) (H : ℝ≥0∞)))
      (P : Measure Ω) := by
  by_cases hji : j = i
  · simp [precedingContribution, hji, aemeasurable_const]
  · let N := max i j + 1
    let q : Pattern.PairIndex N :=
      ⟨(⟨i, by dsimp [N]; omega⟩, ⟨j, by dsimp [N]; omega⟩),
        fun he => hji (congrArg Fin.val he).symm⟩
    have hr : Measurable (fun ω => Pattern.crtPatternRace N H (e ω) (v ω) (points ω) q) :=
      (measurable_pi_apply q).comp (Pattern.measurable_crtPatternRace_source
        hP.measurable_excursion hP.measurable_times hP.measurable_points H)
    have hq := ae_patternRace_eq_preceding_contributions hP q H
    exact ⟨hr.fst.aemeasurable.congr (hq.mono fun _ hh => hh.1),
      (hr.fst.mul hr.snd).aemeasurable.congr (hq.mono fun _ hh => hh.2)⟩

/-- On a Brownian source each empirical mass has a measurable representative. -/
theorem aemeasurable_empiricalMass (hP : IsBrownianCutRainSource P e v points ξ) (i m : ℕ) :
    AEMeasurable (fun ω => empiricalMass (e ω) (v ω) (points ω) i m) (P : Measure Ω) := by
  unfold empiricalMass precedingAverage
  exact (Finset.aemeasurable_fun_sum _ fun j _ =>
    (aemeasurable_precedingContribution hP i j 0).1).div_const _

/-- On a Brownian source each empirical truncated weight has a measurable representative. -/
theorem aemeasurable_empiricalWeight (hP : IsBrownianCutRainSource P e v points ξ)
    (i : ℕ) (H : ℝ≥0) (m : ℕ) :
    AEMeasurable (fun ω => empiricalWeight (e ω) (v ω) (points ω) i H m) (P : Measure Ω) := by
  unfold empiricalWeight precedingAverage
  exact (Finset.aemeasurable_fun_sum _ fun j _ =>
    (aemeasurable_precedingContribution hP i j H).2).div_const _

/-- The limiting rank is almost-everywhere measurable. -/
theorem aemeasurable_precedingRank (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    AEMeasurable (fun ω => (routedCutTree (e ω) (v ω) (points ω)).h₁
      (cutLabel (e ω) (v ω) (points ω) (i + 1))) (P : Measure Ω) := by
  apply aemeasurable_of_tendsto_metrizable_ae' (aemeasurable_empiricalMass hP i)
  filter_upwards [ae_empirical_preceding_limits hP] with ω hω
  obtain ⟨_, _, hlim, _, _⟩ := hω i
  exact hlim

/-- The limiting truncated weight is almost-everywhere measurable. -/
theorem aemeasurable_recordWeight (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) (H : ℝ≥0) :
    AEMeasurable (fun ω => recordWeight (routedCutTree (e ω) (v ω) (points ω))
      (cutLabel (e ω) (v ω) (points ω) (i + 1)) H) (P : Measure Ω) := by
  apply aemeasurable_of_tendsto_metrizable_ae' (aemeasurable_empiricalWeight hP i H)
  filter_upwards [ae_empirical_preceding_limits hP] with ω hω
  obtain ⟨_, _, _, hlim, _⟩ := hω i
  exact hlim H

end Measurability

end AdditiveCoalescentCoupling.EmpiricalPreceding
