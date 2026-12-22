/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.PrimDiscoveryLaw
public import BGW.Probability.IndependentPartialSums
public import BGW.Probability.ExponentialRace
public import BGW.StableTrees.DiscreteBridgeBasic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform discovered clock counts

This module proves the uniform clock estimate for the finite Prim exploration (J4 of the route for
Proposition 3.18): the deterministic discrepancy `gridD` between child edge counts over contiguous
Prim intervals and their expectation tends to zero in probability, both as a function of the
Poisson excursion child-count vector and the i.i.d. exponential discovery clocks
(`primDiscoveryLaw`), and for the uniform Cayley tree clock model.

The proof has three parts:
* a deterministic identity expressing `childEdgeCount` on a contiguous Prim interval through the
  discovery slots of the cumulative child counts `blockStart`;
* a Doob maximal inequality for the centered Bernoulli partial sums of the discovery clocks;
* a bridge/Vervaat and Chernoff estimate controlling the maximal Prim walk.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace AdditiveCoalescentCoupling
namespace PrimClockCount

open AdditiveCoalescentCoupling.Prim
open AdditiveCoalescentCoupling.PrimDiscovery
open AdditiveCoalescentCoupling.PrimDiscoveryLaw
open BGW
open BGW.Combinatorics
open BGW.Fragmentation.CayleyCutCompensatorAuxClock
open BGW.Skorokhod
open BGW.StableTrees
open BGW.StableTrees.DiscreteBridge

noncomputable section

/-! ## Deterministic reduction to discovery slots -/

/-- Cumulative child counts for an abstract child-count vector. -/
noncomputable def blockStartK {N : ℕ} (K : Fin N → ℕ) (j : ℕ) : ℕ :=
  ∑ m ∈ Finset.range j, if h : m < N then K ⟨m, h⟩ else 0

theorem blockStart_eq_blockStartK {n : ℕ} (R : RootedTreeClock (V n)) (j : ℕ) :
    blockStart R j = blockStartK (primCounts R) j := by
  rfl

theorem blockStartK_zero {N : ℕ} (K : Fin N → ℕ) : blockStartK K 0 = 0 := by
  simp [blockStartK]

theorem blockStartK_succ {N : ℕ} (K : Fin N → ℕ) {j : ℕ} (hj : j < N) :
    blockStartK K (j + 1) = blockStartK K j + K ⟨j, hj⟩ := by
  unfold blockStartK
  rw [Finset.sum_range_succ, dite_eq_left hj]

theorem blockStartK_mono {N : ℕ} (K : Fin N → ℕ) : Monotone (blockStartK K) := by
  intro a b hab
  unfold blockStartK
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun m _ _ => Nat.zero_le _)

theorem blockStart_succ {n : ℕ} (R : RootedTreeClock (V n)) {j : ℕ} (hj : j < n + 1) :
    blockStart R (j + 1) = blockStart R j + primCounts R ⟨j, hj⟩ := by
  rw [blockStart_eq_blockStartK, blockStart_eq_blockStartK]
  exact blockStartK_succ (primCounts R) hj

theorem blockStart_mono {n : ℕ} (R : RootedTreeClock (V n)) : Monotone (blockStart R) := by
  intro a b hab
  rw [blockStart_eq_blockStartK, blockStart_eq_blockStartK]
  exact blockStartK_mono (primCounts R) hab

theorem blockStart_full {n : ℕ} (R : RootedTreeClock (V n)) : blockStart R (n + 1) = n := by
  rw [blockStart_eq_blockStartK]
  unfold blockStartK
  have hsum : (∑ m ∈ Finset.range (n + 1), if h : m < n + 1 then primCounts R ⟨m, h⟩ else 0) =
      ∑ i : Fin (n + 1), primCounts R i := by
    rw [← Fin.sum_univ_eq_sum_range (fun m =>
      if h : m < n + 1 then primCounts R ⟨m, h⟩ else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left i.2]
  rw [hsum]
  exact primCounts_sum R

theorem blockStart_le_full {n : ℕ} (R : RootedTreeClock (V n)) {j : ℕ} (hj : j ≤ n + 1) :
    blockStart R j ≤ n := by
  calc blockStart R j ≤ blockStart R (n + 1) := blockStart_mono R hj
    _ = n := blockStart_full R

/-- The Prim position of the parent of the vertex at discovery index `i`. -/
noncomputable def discoveryParentPos {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) (R : RootedTreeClock (V n))
    (hR : R.parent = treeParent T) (hroot : R.root = root n) (i : Fin n) : ℕ :=
  R.primPos (R.parent ((discoveryEquiv T ord R hR hroot i).val))

/-- For a nonroot vertex at discovery index `i`, its parent's Prim position `j` satisfies
`blockStart j ≤ i < blockStart (j + 1)`. -/
theorem blockStart_le_index_lt_blockStart_succ {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) (R : RootedTreeClock (V n))
    (hR : R.parent = treeParent T) (hroot : R.root = root n) (i : Fin n) :
    blockStart R (discoveryParentPos T ord R hR hroot i) ≤ i.1 ∧
      i.1 < blockStart R (discoveryParentPos T ord R hR hroot i + 1) := by
  classical
  set j := discoveryParentPos T ord R hR hroot i
  set e := discoveryEquiv T ord R hR hroot
  let c : V n := (e i).val
  have hc_ne : c ≠ root n := (e i).2
  have hc_discovery : (discoveryList T ord R)[i.1]'(by
      rw [discoveryList_length T ord R hR hroot]; exact i.2) = c := by
    simp [e, discoveryEquiv, c]
  have hc_mem_children : c ∈ childrenFinset T (treeParent T c) := by
    rw [mem_childrenFinset_iff]
    exact ⟨hc_ne, rfl⟩
  have hc_mem_childList : c ∈ childList T ord (treeParent T c) :=
    (mem_childList_iff T ord (treeParent T c) c).mpr hc_mem_children
  have hj_lt : j < n + 1 := by
    have hmem : R.parent c ∈ R.primList := R.mem_primList _
    have hlt := List.idxOf_lt_length_of_mem hmem
    rw [R.primList_length, Fintype.card_fin] at hlt
    simpa [j, discoveryParentPos, RootedTreeClock.primPos, c] using hlt
  have hprim : primVertexFin R ⟨j, hj_lt⟩ = R.parent c := by
    have h := R.primVertex_primPos (R.parent c)
    have h2 : primVertexFin R ⟨j, hj_lt⟩ =
        R.primVertex ⟨R.primPos (R.parent c),
          by rw [← R.primList_length]; exact R.primPos_lt_length _⟩ := by
      apply Fin.ext
      rfl
    rw [h2]
    exact h
  have hc_mem_childList_j : c ∈ childList T ord (primVertexFin R ⟨j, hj_lt⟩) := by
    rw [hprim, hR]
    exact hc_mem_childList
  have htake : c ∈ ((discoveryList T ord R).drop (blockStart R j)).take (primCounts R ⟨j, hj_lt⟩) := by
    rw [discoveryList_drop_take T ord R hR hroot ⟨j, hj_lt⟩]
    exact hc_mem_childList_j
  -- Locate `i.1` in the slice.
  rw [List.mem_iff_getElem] at htake
  obtain ⟨t, ht_lt, ht_eq⟩ := htake
  have hlen_dl : (discoveryList T ord R).length = n := discoveryList_length T ord R hR hroot
  have ht_lt_K : t < primCounts R ⟨j, hj_lt⟩ := by
    have h := ht_lt
    rw [List.length_take] at h
    exact (lt_min_iff.mp h).1
  have hB_le_n : blockStart R j ≤ n := blockStart_le_full R (Nat.le_of_lt hj_lt)
  have ht_lt_drop : t < ((discoveryList T ord R).drop (blockStart R j)).length := by
    have h := ht_lt
    rw [List.length_take] at h
    exact (lt_min_iff.mp h).2
  have hB_lt : blockStart R j + t < (discoveryList T ord R).length := by
    rw [List.length_drop, hlen_dl] at ht_lt_drop
    omega
  have hget : (discoveryList T ord R)[blockStart R j + t]'hB_lt = c := by
    rw [← ht_eq]
    rw [List.getElem_take, List.getElem_drop]
  have hnodup := discoveryList_nodup T ord R hR
  have hi_lt : i.1 < (discoveryList T ord R).length := by rw [hlen_dl]; exact i.2
  have heq : (discoveryList T ord R)[i.1]'hi_lt =
      (discoveryList T ord R)[blockStart R j + t]'hB_lt := by
    rw [hc_discovery, hget]
  have hidx : i.1 = blockStart R j + t := (hnodup.getElem_inj_iff).mp heq
  refine ⟨by omega, ?_⟩
  rw [blockStart_succ R hj_lt, hidx]
  omega

theorem discoveryParentPos_lt {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) (R : RootedTreeClock (V n))
    (hR : R.parent = treeParent T) (hroot : R.root = root n) (i : Fin n) :
    discoveryParentPos T ord R hR hroot i < n + 1 := by
  classical
  have hmem : R.parent ((discoveryEquiv T ord R hR hroot i).val) ∈ R.primList :=
    R.mem_primList _
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [R.primList_length, Fintype.card_fin] at hlt
  simpa [discoveryParentPos, RootedTreeClock.primPos] using hlt

/-- The discovery slot of a vertex lies between the cumulative child counts of its parent's Prim
position. -/
theorem blockStart_le_iff_primPos {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) (R : RootedTreeClock (V n))
    (hR : R.parent = treeParent T) (hroot : R.root = root n) (i : Fin n)
    {l r : ℕ} :
    (blockStart R l ≤ i.1 ∧ i.1 < blockStart R r) ↔
      (l ≤ discoveryParentPos T ord R hR hroot i ∧
        discoveryParentPos T ord R hR hroot i < r) := by
  have h := blockStart_le_index_lt_blockStart_succ T ord R hR hroot i
  set j := discoveryParentPos T ord R hR hroot i
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hlt
      have hjl : j + 1 ≤ l := by omega
      have := blockStart_mono R hjl
      omega
    · by_contra hge
      have hrj : r ≤ j := by omega
      have := blockStart_mono R hrj
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · have := blockStart_mono R h1
      omega
    · have hjr : j + 1 ≤ r := by omega
      have := blockStart_mono R hjr
      omega

/-- Cardinality of a contiguous Prim interval. -/
theorem card_primInterval {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTreeClock V) {l r : ℕ} (hr : r ≤ Fintype.card V) :
    (T.primInterval l r).card = r - l := by
  classical
  have himage : (T.primInterval l r).image T.primPos = Finset.Ico l r := by
    ext j
    simp only [RootedTreeClock.mem_primInterval_iff, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨v, ⟨hlv, hvr⟩, rfl⟩
      exact ⟨hlv, hvr⟩
    · rintro ⟨hlj, hjr⟩
      refine ⟨T.primVertex ⟨j, lt_of_lt_of_le hjr hr⟩, ?_, T.primPos_primVertex _⟩
      rw [T.primPos_primVertex]
      exact ⟨hlj, hjr⟩
  calc (T.primInterval l r).card
      = ((T.primInterval l r).image T.primPos).card :=
        (Finset.card_image_of_injective _ T.primPos_injective).symm
    _ = (Finset.Ico l r).card := by rw [himage]
    _ = r - l := Nat.card_Ico l r

/-- Number of discovery slots in `[a, b)` whose clock is at most `t`. -/
noncomputable def slotCount (N : ℕ) (D : Fin (N - 1) → ℝ) (a b : ℕ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (N - 1) =>
    a ≤ i.1 ∧ i.1 < b ∧ D i ≤ t)).card

/-- The child-edge count over a contiguous Prim interval equals the count of discovery slots
between the corresponding cumulative child counts. -/
theorem childEdgeCount_eq_slotCount {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) (R : RootedTreeClock (V n))
    (hR : R.parent = treeParent T) (hroot : R.root = root n) (l r : ℕ) (t : ℝ) :
    R.childEdgeCount (R.primInterval l r) t =
      slotCount (n + 1)
        (fun i : Fin n => R.clock ((discoveryEquiv T ord R hR hroot i).val))
        (blockStart R l) (blockStart R r) t := by
  classical
  unfold RootedTreeClock.childEdgeCount slotCount
  set e := discoveryEquiv T ord R hR hroot
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
    blockStart R l ≤ i.1 ∧ i.1 < blockStart R r ∧
      R.clock ((e i).val) ≤ t)
  let t' : Finset (V n) := Finset.univ.filter (fun c : V n =>
    c ≠ R.root ∧ R.parent c ∈ R.primInterval l r ∧ R.clock c ≤ t)
  have hcard : s.card = t'.card := by
    refine Finset.card_bij (fun i _ => (e i).val) ?_ ?_ ?_
    · intro i hi
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [t', Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : (e i).val ≠ R.root := by
        simpa [hroot] using (e i).2
      refine ⟨hne, ?_, hi.2.2⟩
      exact (RootedTreeClock.mem_primInterval_iff (T := R)).mpr
        ((blockStart_le_iff_primPos T ord R hR hroot i).mp ⟨hi.1, hi.2.1⟩)
    · intro i₁ _ i₂ _ h
      exact e.injective (Subtype.ext h)
    · intro c hc
      simp only [t', Finset.mem_filter, Finset.mem_univ, true_and] at hc
      let i : Fin n := e.symm ⟨c, by simpa [hroot] using hc.1⟩
      have hei : e i = ⟨c, by simpa [hroot] using hc.1⟩ := e.apply_symm_apply _
      refine ⟨i, ?_, congrArg Subtype.val hei⟩
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem := (RootedTreeClock.mem_primInterval_iff (T := R)).mp (hc.2.1)
      rw [hR] at hmem
      have hei_val : (e i).val = c := congrArg Subtype.val hei
      have hpos : discoveryParentPos T ord R hR hroot i = R.primPos (treeParent T c) := by
        rw [discoveryParentPos, hR, hei_val]
      have hiff := (blockStart_le_iff_primPos (l := l) (r := r) T ord R hR hroot i).mpr
        (by rw [hpos]; exact hmem)
      exact ⟨hiff.1, hiff.2, by rw [congrArg Subtype.val hei]; exact hc.2.2⟩
  have h_root : R.root = root n := hroot
  -- rewrite the left filter to use `root n`
  have hleft : (Finset.univ.filter (fun c : V n =>
      c ≠ R.root ∧ R.parent c ∈ R.primInterval l r ∧ R.clock c ≤ t)) = t' := by
    rfl
  rw [hleft]
  exact hcard.symm

/-- Normalized deviation of a single grid/interval entry, in terms of discovery slots. -/
noncomputable def gridValKD (n : ℕ) (K : Fin (n + 1) → ℕ) (D : Fin n → ℝ)
    (t : ℕ → ℝ) (q : ℕ)
    (idx : Fin (q + 1) × Fin (Fintype.card (V n) + 1) ×
      Fin (Fintype.card (V n) + 1)) : ℝ :=
  |(slotCount (n + 1) D (blockStartK K idx.2.1.1) (blockStartK K idx.2.2.1) (t idx.1.1) : ℝ) /
      Real.sqrt ((n + 1 : ℕ) : ℝ)
    - t idx.1.1 * ((idx.2.2.1 - idx.2.1.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)|

/-- The deterministic discrepancy `gridD` as a function of the child counts and discovery
clocks. -/
noncomputable def gridDFromKD (n : ℕ) (K : Fin (n + 1) → ℕ) (D : Fin n → ℝ)
    (t : ℕ → ℝ) (q : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (gridValKD n K D t (q := q))

theorem gridD_eq_gridDFromKD {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) (R : RootedTreeClock (V n))
    (hR : R.parent = treeParent T) (hroot : R.root = root n) (t : ℕ → ℝ) (q : ℕ) :
    R.gridD t q = gridDFromKD n (primCounts R)
      (fun i : Fin n => R.clock ((discoveryEquiv T ord R hR hroot i).val)) t q := by
  classical
  have hN : Fintype.card (V n) = n + 1 := Fintype.card_fin (n + 1)
  unfold RootedTreeClock.gridD gridDFromKD
  congr 1
  funext idx
  simp only [RootedTreeClock.gridVal, gridValKD]
  rw [childEdgeCount_eq_slotCount T ord R hR hroot idx.2.1.1 idx.2.2.1 (t idx.1.1),
    card_primInterval R (by omega)]
  simp only [blockStart_eq_blockStartK]
  have hcast : ((Fintype.card (V n) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by rw [hN]
  simp only [hcast]

/-! ## The discovery clock maximal inequality -/

/-- The exponential clock law at rate `1 / √(n+1)` is a probability measure. -/
local instance primClockCountExpMeasureIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (expMeasure (clockRate n)) :=
  isProbabilityMeasure_expMeasure (clockRate_pos n)

/-- The discovery-slot Bernoulli parameter at threshold `t`: `1 - exp(-t / √(n+1))`. -/
noncomputable def clockP (n : ℕ) (t : ℝ) : ℝ :=
  1 - Real.exp (-(t / Real.sqrt (n + 1)))

theorem clockP_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ clockP n t := by
  unfold clockP
  apply sub_nonneg.mpr
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ t / Real.sqrt (n + 1) := by positivity
  linarith

theorem clockP_le {n : ℕ} (t : ℝ) :
    clockP n t ≤ t / Real.sqrt (n + 1) := by
  unfold clockP
  have h := Real.add_one_le_exp (-(t / Real.sqrt (n + 1)))
  linarith

theorem clockP_le_one {n : ℕ} (t : ℝ) : clockP n t ≤ 1 := by
  unfold clockP
  have h : 0 ≤ Real.exp (-(t / Real.sqrt (n + 1))) := Real.exp_nonneg _
  linarith

/-- The real mass of `(-∞, t]` under the exponential clock law. -/
theorem expMeasure_real_Iic_clockRate {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure (clockRate n)).real (Iic t) = clockP n t := by
  have hr : 0 < clockRate n := clockRate_pos n
  have : IsProbabilityMeasure (expMeasure (clockRate n)) := isProbabilityMeasure_expMeasure hr
  have hIoi := BGW.Probability.expMeasure_Ioi_of_nonneg (r := clockRate n) (x := t) hr ht
  have hcompl : Iic t = (Ioi t)ᶜ := by ext x; simp
  rw [hcompl, measureReal_compl measurableSet_Ioi, probReal_univ, measureReal_def, hIoi]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  unfold clockP clockRate
  congr 1
  rw [one_div, inv_mul_eq_div]

/-- The centered Bernoulli variable attached to discovery slot `i` at threshold `t`. -/
noncomputable def clockDevAll (n : ℕ) (D : Fin n → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if h : i < n then (if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t else 0

/-- Centered Bernoulli partial sum over the first `k` discovery slots. -/
noncomputable def clockDevPrefix (n : ℕ) (D : Fin n → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, clockDevAll n D t i

/-- The maximal centered Bernoulli deviation over all discovery prefixes. -/
noncomputable def clockDevSup (n : ℕ) (D : Fin n → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) => |clockDevPrefix n D t k.1|)

/-- Measurability of the centered Bernoulli variable. -/
theorem measurable_clockDevAll (n : ℕ) (t : ℝ) (i : ℕ) :
    Measurable (fun D : Fin n → ℝ => clockDevAll n D t i) := by
  unfold clockDevAll
  by_cases h : i < n
  · have heq : (fun D : Fin n → ℝ =>
        (if h : i < n then (if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t else 0)) =
        fun D => (if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t := by
      funext D
      simp [h]
    rw [heq]
    exact ((measurable_const.ite
      (measurableSet_le (measurable_pi_apply (⟨i, h⟩ : Fin n)) measurable_const)
      measurable_const).sub measurable_const)
  · have heq : (fun D : Fin n → ℝ =>
        (if h : i < n then (if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t else 0)) =
        fun _ => (0 : ℝ) := by
      funext D
      simp [h]
    rw [heq]
    exact measurable_const

/-- Independence of the padded centered Bernoulli sequence on the product exponential space. -/
private theorem iIndepFun_pad {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hX : iIndepFun X P) :
    iIndepFun (fun (i : ℕ) (ω : Ω) => if h : i < n then X ⟨i, h⟩ ω else 0) P := by
  classical
  let Y : ℕ → Ω → ℝ := fun i ω => if h : i < n then X ⟨i, h⟩ ω else 0
  have hpre : ∀ (i : ℕ) (s : Set ℝ),
      Y i ⁻¹' s = if h : i < n then X ⟨i, h⟩ ⁻¹' s else (if (0 : ℝ) ∈ s then univ else ∅) := by
    intro i s
    ext ω
    by_cases h : i < n <;> simp [Y, h]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  let s₀ : Finset ℕ := s.filter (fun i => i < n)
  by_cases hzero : ∃ i ∈ s \ s₀, (0 : ℝ) ∉ sets i
  · obtain ⟨i, hi, h0⟩ := hzero
    have hni : ¬ i < n := by
      have h1 := (Finset.mem_sdiff.mp hi).1
      have h2 := (Finset.mem_sdiff.mp hi).2
      simp [s₀, h1] at h2
      exact not_lt.mpr h2
    have hempty : (⋂ j ∈ s, Y j ⁻¹' sets j) = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro ω hω
      have hmem := Set.mem_iInter₂.mp hω i (Finset.mem_sdiff.mp hi).1
      rw [hpre i, dite_eq_right hni] at hmem
      simp [h0] at hmem
    rw [hempty, measure_empty]
    symm
    apply Finset.prod_eq_zero (Finset.mem_sdiff.mp hi).1
    rw [hpre i, dite_eq_right hni]
    simp [h0]
  · have h0mem : ∀ i ∈ s \ s₀, (0 : ℝ) ∈ sets i := by
      intro i hi
      by_contra h0
      exact hzero ⟨i, hi, h0⟩
    have hinter : (⋂ i ∈ s, Y i ⁻¹' sets i) = ⋂ i ∈ s₀, Y i ⁻¹' sets i := by
      apply le_antisymm
      · exact Set.biInter_subset_biInter_left (Finset.filter_subset _ _)
      · intro ω hω
        simp only [Set.mem_iInter] at hω ⊢
        intro i hi
        by_cases hin : i < n
        · exact hω i (by simp [s₀, hi, hin])
        · have hmem : i ∈ s \ s₀ := by
            simp [s₀, hi, hin]
          rw [hpre i, dite_eq_right hin]
          simp [h0mem i hmem]
    have hprod : ∏ i ∈ s, P (Y i ⁻¹' sets i) = ∏ i ∈ s₀, P (Y i ⁻¹' sets i) := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro i his hnot
      have hin : ¬ i < n := by
        have h1 := his
        have h2 := hnot
        simp [h1] at h2
        exact not_lt.mpr h2
      have hmem : i ∈ s \ s₀ := Finset.mem_sdiff.mpr ⟨his, hnot⟩
      rw [hpre i, dite_eq_right hin]
      simp [h0mem i hmem]
    rw [hinter, hprod]
    -- Reindex `s₀` by a finite set `s₁` of `Fin n`.
    let toFin : {x // x ∈ s₀} → Fin n := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    let s₁ : Finset (Fin n) := s₀.attach.image toFin
    have hfin_mem : ∀ i : Fin n, i ∈ s₁ ↔ i.1 ∈ s₀ := by
      intro i
      simp only [s₁, Finset.mem_image, Finset.mem_attach]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact x.2
      · intro hi
        exact ⟨⟨i.1, hi⟩, by simp, by apply Fin.ext; rfl⟩
    have hmeas₁ : ∀ i ∈ s₁, MeasurableSet (sets i.1) := by
      intro i hi
      exact hsets i.1 (Finset.mem_filter.mp ((hfin_mem i).mp hi)).1
    have hXapp := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) s₁ hmeas₁
    have hL : (⋂ i ∈ s₀, Y i ⁻¹' sets i) = ⋂ i ∈ s₁, X i ⁻¹' sets i.1 := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h i hi
        have hi₀ : i.1 ∈ s₀ := (hfin_mem i).mp hi
        have hres := h i.1 hi₀
        rwa [hpre i.1, dite_eq_left i.2] at hres
      · intro h i hi
        have hin : i < n := (Finset.mem_filter.mp hi).2
        have hi₁ : (⟨i, hin⟩ : Fin n) ∈ s₁ := (hfin_mem _).mpr (by simpa using hi)
        have hres := h ⟨i, hin⟩ hi₁
        rwa [hpre i, dite_eq_left hin]
    have hR : ∏ i ∈ s₀, P (Y i ⁻¹' sets i) = ∏ j ∈ s₁, P (X j ⁻¹' sets j.1) := by
      refine Finset.prod_bij'
        (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin n))
        (fun j _ => j.1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        have hfi : (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin n) ∈ s₁ := by
          rw [hfin_mem]
          simpa using hi
        exact hfi
      · intro j hj
        exact (hfin_mem j).mp hj
      · intro i _
        rfl
      · intro j _
        apply Fin.ext
        rfl
      · intro i hi
        rw [hpre i, dite_eq_left (Finset.mem_filter.mp hi).2]
    rw [hL, hR]
    exact hXapp

/-- The vector of centered Bernoulli variables on the product exponential law is independent. -/
private theorem iIndepFun_clockDevAll {n : ℕ} (t : ℝ) :
    iIndepFun (fun (i : ℕ) (D : Fin n → ℝ) => clockDevAll n D t i)
      (Measure.pi fun _ : Fin n => expMeasure (clockRate n)) := by
  classical
  let P := Measure.pi fun _ : Fin n => expMeasure (clockRate n)
  have hX : iIndepFun (fun (i : Fin n) (D : Fin n → ℝ) =>
      (if D i ≤ t then (1 : ℝ) else 0) - clockP n t) P := by
    have hm : Measurable (fun x : ℝ => (if x ≤ t then (1 : ℝ) else 0) - clockP n t) :=
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).sub measurable_const
    have hcoord := iIndepFun_pi (μ := fun _ : Fin n => expMeasure (clockRate n))
      (X := fun (_ : Fin n) (x : ℝ) => (if x ≤ t then (1 : ℝ) else 0) - clockP n t)
      (fun _ => hm.aemeasurable)
    simpa [P] using hcoord
  exact iIndepFun_pad hX

/-- Integral of a single centered Bernoulli variable under the exponential clock law. -/
theorem integral_clockDevAll_coord {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ((if x ≤ t then (1 : ℝ) else 0) - clockP n t) ∂(expMeasure (clockRate n))) = 0 := by
  let μ := expMeasure (clockRate n)
  change (∫ x : ℝ, ((if x ≤ t then (1 : ℝ) else 0) - clockP n t) ∂μ) = 0
  have hI : (∫ x : ℝ, (if x ≤ t then (1 : ℝ) else 0) ∂μ) = clockP n t := by
    have hset : MeasurableSet (Iic t) := measurableSet_Iic
    have h1 : (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) = (Iic t).indicator (fun _ => (1 : ℝ)) := by
      ext x; simp [Set.indicator]
    rw [h1, integral_indicator_const (1 : ℝ) hset]
    simpa using expMeasure_real_Iic_clockRate (n := n) ht
  have hint : Integrable (fun x : ℝ => (if x ≤ t then (1 : ℝ) else 0)) μ := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
    · exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
    · by_cases h : x ≤ t <;> simp [h]
  rw [integral_sub hint (integrable_const _), hI]
  simp

/-- Second moment of a single centered Bernoulli variable under the exponential clock law. -/
theorem integral_clockDevAll_sq {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ((if x ≤ t then (1 : ℝ) else 0) - clockP n t) ^ 2
        ∂(expMeasure (clockRate n))) =
      clockP n t * (1 - clockP n t) := by
  let μ := expMeasure (clockRate n)
  let p := clockP n t
  change (∫ x : ℝ, ((if x ≤ t then (1 : ℝ) else 0) - p) ^ 2 ∂μ) = p * (1 - p)
  have hp02 := clockP_nonneg (n := n) ht
  have hp1 := clockP_le_one (n := n) t
  have hI : (∫ x : ℝ, (if x ≤ t then (1 : ℝ) else 0) ∂μ) = p := by
    have h1 : (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) =
        (Iic t).indicator (fun _ => (1 : ℝ)) := by
      ext x; simp [Set.indicator]
    rw [h1, integral_indicator_const (1 : ℝ) measurableSet_Iic]
    simpa using expMeasure_real_Iic_clockRate (n := n) ht
  have hI2 : (∫ x : ℝ, ((if x ≤ t then (1 : ℝ) else 0) : ℝ) ^ 2 ∂μ) = p := by
    have hsq : (fun x : ℝ => ((if x ≤ t then (1 : ℝ) else 0) : ℝ) ^ 2) =
        (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) := by
      ext x; by_cases h : x ≤ t <;> simp [h]
    rw [hsq, hI]
  have hint : Integrable (fun x : ℝ => (if x ≤ t then (1 : ℝ) else 0)) μ := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
    · exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
    · by_cases h : x ≤ t <;> simp [h]
  have hsqint : Integrable (fun x : ℝ => ((if x ≤ t then (1 : ℝ) else 0) : ℝ) ^ 2) μ := by
    have hsq : (fun x : ℝ => ((if x ≤ t then (1 : ℝ) else 0) : ℝ) ^ 2) =
        (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) := by
      ext x; by_cases h : x ≤ t <;> simp [h]
    rw [hsq]; exact hint
  have hexp : (fun x : ℝ => ((if x ≤ t then (1 : ℝ) else 0) - p) ^ 2) =
      fun x => ((if x ≤ t then (1 : ℝ) else 0) : ℝ) ^ 2 - 2 * p * (if x ≤ t then (1 : ℝ) else 0) + p ^ 2 := by
    ext x; ring
  have hlin : Integrable (fun x : ℝ => 2 * p * (if x ≤ t then (1 : ℝ) else 0)) μ :=
    hint.const_mul (2 * p)
  have hadd : (∫ x : ℝ, ((if x ≤ t then (1 : ℝ) else 0) ^ 2 -
        2 * p * (if x ≤ t then (1 : ℝ) else 0) + p ^ 2) ∂μ) =
      (∫ x : ℝ, ((if x ≤ t then (1 : ℝ) else 0) ^ 2 -
        2 * p * (if x ≤ t then (1 : ℝ) else 0)) ∂μ) + ∫ _ : ℝ, p ^ 2 ∂μ :=
    integral_add (hsqint.sub hlin) (integrable_const _)
  rw [hexp, hadd, integral_sub hsqint hlin, integral_const_mul, hI2, hI]
  simp
  ring

/-- The maximal inequality for the discovery-clock prefix sums. -/
theorem measure_clockDevSup_ge {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
        {D | r < clockDevSup n D t} ≤
      ENNReal.ofReal (4 * (n : ℝ) * clockP n t / r ^ 2) := by
  classical
  let P := Measure.pi fun _ : Fin n => expMeasure (clockRate n)
  let X : ℕ → (Fin n → ℝ) → ℝ := fun i D => clockDevAll n D t i
  have hmeas : ∀ i, StronglyMeasurable (X i) :=
    fun i => (measurable_clockDevAll n t i).stronglyMeasurable
  have hind : iIndepFun X P := iIndepFun_clockDevAll t
  have hmem : ∀ i, MemLp (X i) 2 P := by
    intro i
    refine MemLp.of_bound (hmeas i).aestronglyMeasurable 1 (Eventually.of_forall fun D => ?_)
    unfold X clockDevAll
    split_ifs with h hD
    · rw [Real.norm_eq_abs]
      have hp0 : 0 ≤ clockP n t := clockP_nonneg ht
      have hp1 : clockP n t ≤ 1 := clockP_le_one t
      rw [abs_le]
      constructor <;> linarith
    · rw [Real.norm_eq_abs]
      have hp0 : 0 ≤ clockP n t := clockP_nonneg ht
      have hp1 : clockP n t ≤ 1 := clockP_le_one t
      rw [abs_le]
      constructor <;> linarith
    · norm_num
  have hzero : ∀ i, ∫ D, X i D ∂P = 0 := by
    intro i
    by_cases h : i < n
    · have h1 : (fun D : Fin n → ℝ => X i D) =
          fun D => (if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t := by
        funext D; simp [X, clockDevAll, h]
      rw [h1]
      have hf : Measurable (fun x : ℝ => (if x ≤ t then (1 : ℝ) else 0) - clockP n t) :=
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).sub measurable_const
      have hcomp := integral_comp_eval (μ := fun _ : Fin n => expMeasure (clockRate n))
        (i := ⟨i, h⟩) (f := fun x : ℝ => (if x ≤ t then (1 : ℝ) else 0) - clockP n t)
        hf.aestronglyMeasurable
      rw [hcomp]
      exact integral_clockDevAll_coord ht
    · have h1 : (fun D : Fin n → ℝ => X i D) = fun _ => 0 := by
        funext D; simp [X, clockDevAll, h]
      rw [h1, integral_zero]
  have hvar : ∀ i, (∫ D, (X i D) ^ 2 ∂P) ≤ clockP n t := by
    intro i
    by_cases h : i < n
    · have h1 : (fun D : Fin n → ℝ => (X i D) ^ 2) =
          fun D => ((if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t) ^ 2 := by
        funext D; simp [X, clockDevAll, h]
      rw [h1]
      have hf : Measurable (fun x : ℝ => ((if x ≤ t then (1 : ℝ) else 0) - clockP n t) ^ 2) :=
        ((Measurable.ite measurableSet_Iic measurable_const measurable_const).sub measurable_const).pow_const 2
      have hcomp := integral_comp_eval (μ := fun _ : Fin n => expMeasure (clockRate n))
        (i := ⟨i, h⟩) (f := fun x : ℝ => ((if x ≤ t then (1 : ℝ) else 0) - clockP n t) ^ 2)
        hf.aestronglyMeasurable
      rw [hcomp, integral_clockDevAll_sq ht]
      have hp0 : 0 ≤ clockP n t := clockP_nonneg ht
      have hp1 : clockP n t ≤ 1 := clockP_le_one t
      nlinarith
    · have h1 : (fun D : Fin n → ℝ => (X i D) ^ 2) = fun _ => 0 := by
        funext D; simp [X, clockDevAll, h]
      rw [h1, integral_zero]
      exact clockP_nonneg ht
  have hDoob := BGW.Probability.measure_partialSum_maximal_le hmeas hind hmem hzero n hr
  have hsub : {D | r < clockDevSup n D t} ⊆
      {D | ∃ k ∈ Finset.range (n + 1), r < |∑ i ∈ Finset.range k, X i D|} := by
    intro D hD
    have hD' : r < clockDevSup n D t := hD
    unfold clockDevSup at hD'
    rw [Finset.lt_sup'_iff] at hD'
    obtain ⟨k, _, hk⟩ := hD'
    exact ⟨k.1, Finset.mem_range.mpr k.2, hk⟩
  refine (measure_mono hsub).trans (hDoob.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hlast : (∫ D, (X n D) ^ 2 ∂P) = 0 := by
    have h1 : (fun D : Fin n → ℝ => (X n D) ^ 2) = fun _ => 0 := by
      funext D
      simp [X, clockDevAll]
    rw [h1, integral_zero]
  have hsum : ∑ i ∈ Finset.range (n + 1), ∫ D, (X i D) ^ 2 ∂P ≤ (n : ℝ) * clockP n t := by
    rw [Finset.sum_range_succ, hlast, add_zero]
    calc ∑ i ∈ Finset.range n, ∫ D, (X i D) ^ 2 ∂P
        ≤ ∑ _i ∈ Finset.range n, clockP n t := Finset.sum_le_sum (fun i _ => hvar i)
      _ = (n : ℝ) * clockP n t := by simp
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h4 : 4 * (∑ i ∈ Finset.range (n + 1), ∫ D, (X i D) ^ 2 ∂P) / r ^ 2 ≤
      4 * (n : ℝ) * clockP n t / r ^ 2 := by
    have hnum : 4 * (∑ i ∈ Finset.range (n + 1), ∫ D, (X i D) ^ 2 ∂P) ≤
        4 * (n : ℝ) * clockP n t := by
      nlinarith [hsum]
    exact div_le_div_of_nonneg_right hnum hr2.le
  exact h4

/-- The normalized maximal discovery-clock deviation tends to zero in probability. -/
theorem tendsto_clockDevSup_div {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
      {D | ε ≤ clockDevSup n D t / Real.sqrt (n + 1)}) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
      {D | ε ≤ clockDevSup n D t / Real.sqrt (n + 1)} ≤
        ENNReal.ofReal (16 * t / (ε ^ 2 * Real.sqrt (n + 1))) := by
    intro n
    let r : ℝ := ε * Real.sqrt (n + 1) / 2
    have hsqrtpos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
    have hr : 0 < r := by positivity
    have hsub : {D : Fin n → ℝ | ε ≤ clockDevSup n D t / Real.sqrt (n + 1)} ⊆
        {D | r < clockDevSup n D t} := by
      intro D hD
      simp only [Set.mem_ofPred_eq] at hD
      have hD' : ε * Real.sqrt (n + 1) ≤ clockDevSup n D t := by
        rw [le_div_iff₀ hsqrtpos] at hD
        exact hD
      have hpos : 0 < ε * Real.sqrt (n + 1) := mul_pos hε hsqrtpos
      show r < clockDevSup n D t
      rw [show r = ε * Real.sqrt (n + 1) / 2 by rfl]
      linarith
    refine (measure_mono hsub).trans (measure_clockDevSup_ge ht hr) |>.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hr2 : r ^ 2 = ε ^ 2 * (n + 1) / 4 := by
      rw [show r = ε * Real.sqrt (n + 1) / 2 by rfl, div_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      norm_num
    rw [hr2]
    have h1 : 4 * (n : ℝ) * clockP n t ≤ 4 * (n : ℝ) * (t / Real.sqrt (n + 1)) := by
      gcongr
      exact clockP_le (n := n) t
    calc 4 * (n : ℝ) * clockP n t / (ε ^ 2 * (n + 1) / 4)
        ≤ 4 * (n : ℝ) * (t / Real.sqrt (n + 1)) / (ε ^ 2 * (n + 1) / 4) := by
          gcongr
      _ = 16 * (n : ℝ) * t / (ε ^ 2 * (n + 1) * Real.sqrt (n + 1)) := by
          field_simp
          ring
      _ ≤ 16 * t / (ε ^ 2 * Real.sqrt (n + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hs : (0 : ℝ) ≤ Real.sqrt (n + 1) := Real.sqrt_nonneg _
          have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
          have hn1 : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
          nlinarith [mul_nonneg (mul_nonneg hε2 hn1) hs]
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n + 1 : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    hsqrt.inv_tendsto_atTop
  have hlim : Tendsto (fun n : ℕ => 16 * t / (ε ^ 2 * Real.sqrt (n + 1 : ℝ))) atTop (𝓝 0) := by
    have h1 : (fun n : ℕ => 16 * t / (ε ^ 2 * Real.sqrt (n + 1 : ℝ))) =
        fun n : ℕ => (16 * t / ε ^ 2) * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
      funext n
      field_simp
    rw [h1]
    simpa using hinv.const_mul (16 * t / ε ^ 2)
  have hg : Tendsto (fun n : ℕ => ENNReal.ofReal (16 * t / (ε ^ 2 * Real.sqrt (n + 1 : ℝ))))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun _ => zero_le) hbound

/-! ## The Poisson excursion walk bound -/

/-- Real centered partial sum of an offspring vector. -/
noncomputable def walkSum (N : ℕ) (ω : Fin N → ℕ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, if h : j < N then (ω ⟨j, h⟩ : ℝ) - 1 else 0

/-- Maximal absolute centered partial sum over all prefixes. -/
noncomputable def walkSup (N : ℕ) (ω : Fin N → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) => |walkSum N ω k.1|)

theorem walkSum_eq_stepWord_sum {N : ℕ} (ω : Fin N → ℕ) {k : ℕ} (hk : k ≤ N) :
    walkSum N ω k = (((stepWord ω).take k).sum : ℝ) := by
  unfold walkSum stepWord
  have hofn : (List.ofFn (fun i : Fin N => (ω i : ℤ) - 1)).take k =
      List.ofFn (fun i : Fin k => ((ω ⟨i.1, lt_of_lt_of_le i.2 hk⟩ : ℤ) - 1)) := by
    apply List.ext_getElem (by simp [List.length_take, List.length_ofFn, min_eq_left hk])
    intro j hj₁ hj₂
    simp only [List.getElem_ofFn, List.getElem_take]
  rw [hofn, List.sum_ofFn, Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hjN : j.1 < N := lt_of_lt_of_le j.2 hk
  rw [dite_eq_left hjN]
  push_cast
  rfl

/-- The Vervaat index is the first index attaining the minimum of the prefix sums. -/
private theorem vervaatIndex_spec' {x : List ℤ} (hx : 0 < x.length) :
    1 ≤ vervaatIndex x ∧ vervaatIndex x ≤ x.length ∧
      ∀ j, 1 ≤ j → j ≤ x.length → (x.take (vervaatIndex x)).sum ≤ (x.take j).sum := by
  classical
  apply Nat.sInf_mem (s := {i | 1 ≤ i ∧ i ≤ x.length ∧
    ∀ j, 1 ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum})
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 x.length)
    (fun j => (x.take j).sum) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
  exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
    fun j hj hj' => hmin j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)⟩

/-- Supremum of absolute prefix sums of a list of length `N`. -/
noncomputable def listPrefixSup (N : ℕ) (x : List ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N + 1) => |((x.take j.1).sum : ℝ)|)

theorem listPrefixSup_nonneg (N : ℕ) (x : List ℤ) : 0 ≤ listPrefixSup N x := by
  unfold listPrefixSup
  have h := Finset.le_sup' (s := Finset.univ)
    (f := fun j : Fin (N + 1) => |((x.take j.1).sum : ℝ)|)
    (Finset.mem_univ (0 : Fin (N + 1)))
  linarith [abs_nonneg (((x.take (0 : Fin (N + 1)).1).sum : ℤ) : ℝ)]

/-- The Vervaat rotation of a bridge word has prefix sums bounded by twice the maximal prefix
sum of the bridge, plus one. -/
theorem abs_take_sum_rotate_vervaatIndex_le {N : ℕ} {x : List ℤ} (hx : x ∈ bridgeWords N)
    {k : ℕ} (hk : k ≤ N) :
    |(((x.rotate (vervaatIndex x)).take k).sum : ℝ)| ≤ 1 + 2 * listPrefixSup N x := by
  obtain ⟨hlen, hge, hsum⟩ := hx
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · have hx0 : x = [] := List.length_eq_zero_iff.mp hlen
      simp [hx0] at hsum
    · exact h
  obtain ⟨hi1, hiN, hmin⟩ := vervaatIndex_spec' (x := x) (by omega)
  set i := vervaatIndex x with hi_def
  set S : ℕ → ℤ := fun j => (x.take j).sum
  have hS0 : S 0 = 0 := by simp [S]
  have hSN : S N = -1 := by
    show (x.take N).sum = -1
    rw [← hlen, List.take_length]
    exact hsum
  have hmin_all : ∀ j ≤ N, S i ≤ S j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hS0]
      have hle : S i ≤ S N := hmin N (by omega) (by omega)
      rw [hSN] at hle
      omega
    · have hj' : j ≤ x.length := by omega
      exact hmin j hj0 hj'
  have hM_le : ∀ j ≤ N, |(S j : ℝ)| ≤ listPrefixSup N x := by
    intro j hj
    have hle := Finset.le_sup' (s := Finset.univ)
      (f := fun j : Fin (N + 1) => |((x.take j.1).sum : ℝ)|)
      (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (N + 1)))
    exact hle
  have hM0 : 0 ≤ listPrefixSup N x := listPrefixSup_nonneg N x
  have hle : i ≤ x.length := hiN
  have hiN' : i ≤ N := by rw [← hlen]; exact hiN
  have hklen : k ≤ x.length := by rw [hlen]; exact hk
  rw [sum_take_rotate x hle hklen]
  split_ifs with hcase
  · have hik : i + k ≤ N := by omega
    have hmin1 : S i ≤ S (i + k) := hmin_all (i + k) hik
    have h1 : |(S (i + k) : ℝ)| ≤ listPrefixSup N x := hM_le (i + k) hik
    have h2 : |(S i : ℝ)| ≤ listPrefixSup N x := hM_le i hiN'
    have hnn : (0 : ℝ) ≤ (S (i + k) : ℝ) - (S i : ℝ) := by
      have : (S i : ℝ) ≤ (S (i + k) : ℝ) := by exact_mod_cast hmin1
      linarith
    have hEq : (((x.take (i + k)).sum - (x.take i).sum : ℤ) : ℝ) =
        (S (i + k) : ℝ) - (S i : ℝ) := by simp [S]
    rw [hEq, abs_of_nonneg hnn]
    have := abs_le.mp h1
    have := abs_le.mp h2
    linarith
  · have hjle : k - (N - i) ≤ N := by omega
    have hmin2 : S i ≤ S (k - (N - i)) := hmin_all _ hjle
    have h1 : |(S (k - (N - i)) : ℝ)| ≤ listPrefixSup N x := hM_le _ hjle
    have h2 : |(S i : ℝ)| ≤ listPrefixSup N x := hM_le i hiN'
    have hEq : (((x.sum - (x.take i).sum + (x.take (k - (x.length - i))).sum : ℤ)) : ℝ) =
        -1 - (S i : ℝ) + (S (k - (N - i)) : ℝ) := by
      have hlen' : k - (x.length - i) = k - (N - i) := by rw [hlen]
      rw [hsum, hlen']
      simp only [S]
      push_cast
      ring
    rw [hEq]
    have hnn : (0 : ℝ) ≤ (S (k - (N - i)) : ℝ) - (S i : ℝ) := by
      have : (S i : ℝ) ≤ (S (k - (N - i)) : ℝ) := by exact_mod_cast hmin2
      linarith
    have := abs_le.mp h1
    have := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith

/-- Moment generating function of `Poisson(1)` at `lam`. -/
theorem integral_exp_poissonOne (lam : ℝ) :
    (∫ x : ℕ, Real.exp (lam * ((x : ℝ) - 1)) ∂(poissonMeasure 1)) =
      Real.exp (Real.exp lam - 1 - lam) := by
  rw [integral_poissonMeasure]
  have hterm : ∀ n : ℕ, Real.exp (-1) / (n.factorial : ℝ) *
      Real.exp (lam * ((n : ℝ) - 1)) =
      Real.exp (-1 - lam) * ((Real.exp lam) ^ n / (n.factorial : ℝ)) := by
    intro n
    have h1 : Real.exp (-1) * Real.exp (lam * ((n : ℝ) - 1)) =
        Real.exp (-1 - lam) * (Real.exp lam) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-1) / (n.factorial : ℝ) * Real.exp (lam * ((n : ℝ) - 1))
        = Real.exp (-1) * Real.exp (lam * ((n : ℝ) - 1)) / (n.factorial : ℝ) := by ring
      _ = Real.exp (-1 - lam) * (Real.exp lam) ^ n / (n.factorial : ℝ) := by rw [h1]
      _ = Real.exp (-1 - lam) * ((Real.exp lam) ^ n / (n.factorial : ℝ)) := by ring
  trans ∑' n : ℕ, Real.exp (-1 - lam) * ((Real.exp lam) ^ n / (n.factorial : ℝ))
  · refine tsum_congr fun n => ?_
    rw [smul_eq_mul]
    norm_num
    exact hterm n
  rw [tsum_mul_left]
  have hsum : (∑' n : ℕ, (Real.exp lam) ^ n / (n.factorial : ℝ)) = Real.exp (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hsum, ← Real.exp_add]
  congr 1
  ring

private theorem integrable_exp_shift_poissonOne (lam : ℝ) :
    Integrable (fun x : ℕ => Real.exp (lam * ((x : ℝ) - 1))) (poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  have hs : Summable (fun n : ℕ =>
      Real.exp (-1) * Real.exp (-lam) * (Real.exp lam) ^ n / (n.factorial : ℝ)) := by
    convert (Real.summable_pow_div_factorial (Real.exp lam)).mul_left
      (Real.exp (-1) * Real.exp (-lam)) using 1
    ext n
    ring
  refine hs.congr fun n => ?_
  have h1 : Real.exp (lam * ((n : ℝ) - 1)) = Real.exp (-lam) * (Real.exp lam) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), h1]
  norm_num
  ring

private theorem exp_walkSum_eq_prod (N : ℕ) {k : ℕ} (hk : k ≤ N) (lam : ℝ) (ω : Fin N → ℕ) :
    Real.exp (lam * walkSum N ω k) =
      ∏ j : Fin N, (if j.1 < k then Real.exp (lam * ((ω j : ℝ) - 1)) else 1) := by
  have hsum : walkSum N ω k = ∑ j : Fin k, ((ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ) - 1) := by
    unfold walkSum
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left (lt_of_lt_of_le j.2 hk)]
  rw [hsum, Finset.mul_sum, Real.exp_sum]
  let f : ℕ → ℝ := fun m =>
    if h : m < N then Real.exp (lam * ((ω ⟨m, h⟩ : ℝ) - 1)) else 1
  have hL : (∏ j : Fin k, Real.exp (lam * ((ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ) - 1))) =
      ∏ j ∈ Finset.range k, f j := by
    have h1 : (∏ j : Fin k, Real.exp (lam * ((ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ) - 1))) =
        ∏ j : Fin k, f j.1 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hjN : j.1 < N := lt_of_lt_of_le j.2 hk
      simp only [f, dite_eq_left hjN]
    rw [h1, Fin.prod_univ_eq_prod_range (fun j => f j) k]
  have hR : (∏ j : Fin N, (if j.1 < k then Real.exp (lam * ((ω j : ℝ) - 1)) else 1)) =
      ∏ j ∈ Finset.range N, (if j < k then f j else 1) := by
    have h1 : (∏ j : Fin N, (if j.1 < k then Real.exp (lam * ((ω j : ℝ) - 1)) else 1)) =
        ∏ j : Fin N, (if j.1 < k then f j.1 else 1) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceIte]
        have hjN : j.1 < N := lt_of_lt_of_le hjk hk
        simp only [f, dite_eq_left hjN]
      · simp only [hjk, ↓reduceIte]
    rw [h1, Fin.prod_univ_eq_prod_range (fun j => if j < k then f j else 1) N]
  rw [hL, hR, ← Finset.prod_subset (Finset.range_mono hk) ?_]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [ite_eq_left hjk]
  · intro j hj hjnot
    have hjk : ¬ j < k := by
      intro h
      exact hjnot (Finset.mem_range.mpr h)
    rw [ite_eq_right hjk]

private theorem integrable_exp_walkSum (N : ℕ) {k : ℕ} (hk : k ≤ N) (lam : ℝ) :
    Integrable (fun ω : Fin N → ℕ => Real.exp (lam * walkSum N ω k))
      (Measure.pi fun _ : Fin N => poissonMeasure 1) := by
  have hfun : (fun ω : Fin N → ℕ => Real.exp (lam * walkSum N ω k)) =
      fun ω => ∏ j : Fin N, (if j.1 < k then Real.exp (lam * ((ω j : ℝ) - 1)) else 1) := by
    funext ω
    exact exp_walkSum_eq_prod N hk lam ω
  rw [hfun]
  refine Integrable.fintype_prod (μ := fun _ : Fin N => poissonMeasure 1)
    (f := fun (j : Fin N) (x : ℕ) =>
      if j.1 < k then Real.exp (lam * ((x : ℝ) - 1)) else 1) ?_
  intro j
  by_cases hj : j.1 < k
  · have hfun : (fun (x : ℕ) => (if j.1 < k then Real.exp (lam * ((x : ℝ) - 1)) else 1)) =
        fun (x : ℕ) => Real.exp (lam * ((x : ℝ) - 1)) := by
      funext x; simp [hj]
    rw [hfun]
    exact integrable_exp_shift_poissonOne lam
  · have hfun : (fun (x : ℕ) => (if j.1 < k then Real.exp (lam * ((x : ℝ) - 1)) else 1)) =
        fun (_ : ℕ) => (1 : ℝ) := by
      funext x; simp [hj]
    rw [hfun]
    exact integrable_const _

/-- The exponential moment of a centered offspring partial sum is a power of the Poisson
moment generating function. -/
theorem integral_exp_walkSum (N : ℕ) {k : ℕ} (hk : k ≤ N) (lam : ℝ) :
    (∫ ω : Fin N → ℕ, Real.exp (lam * walkSum N ω k)
        ∂(Measure.pi fun _ : Fin N => poissonMeasure 1)) =
      (Real.exp (Real.exp lam - 1 - lam)) ^ k := by
  classical
  have hfun : (fun ω : Fin N → ℕ => Real.exp (lam * walkSum N ω k)) =
      fun ω => ∏ j : Fin N, (if j.1 < k then Real.exp (lam * ((ω j : ℝ) - 1)) else 1) := by
    funext ω
    exact exp_walkSum_eq_prod N hk lam ω
  rw [hfun, integral_fintype_prod_eq_prod (fun (j : Fin N) (x : ℕ) =>
    if j.1 < k then Real.exp (lam * ((x : ℝ) - 1)) else 1)]
  have hInt : ∀ j : Fin N,
      (∫ x : ℕ, (if j.1 < k then Real.exp (lam * ((x : ℝ) - 1)) else 1)
          ∂(poissonMeasure 1)) =
        if j.1 < k then Real.exp (Real.exp lam - 1 - lam) else 1 := by
    intro j
    by_cases hj : j.1 < k
    · have hfun : (fun (x : ℕ) => (if j.1 < k then Real.exp (lam * ((x : ℝ) - 1)) else 1)) =
          fun (x : ℕ) => Real.exp (lam * ((x : ℝ) - 1)) := by
        funext x; simp [hj]
      rw [hfun, integral_exp_poissonOne]
      simp [hj]
    · have hfun : (fun (x : ℕ) => (if j.1 < k then Real.exp (lam * ((x : ℝ) - 1)) else 1)) =
          fun (_ : ℕ) => (1 : ℝ) := by
        funext x; simp [hj]
      rw [hfun, integral_const, probReal_univ, one_smul]
      simp [hj]
  simp_rw [hInt]
  rw [← Finset.prod_filter]
  have hcard : (Finset.univ.filter (fun j : Fin N => j.1 < k)).card = k := by
    have himg : (Finset.univ.filter (fun j : Fin N => j.1 < k)).image Fin.val =
        Finset.range k := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hj
        exact ⟨⟨j, lt_of_lt_of_le hj hk⟩, hj, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  rw [Finset.prod_const, hcard]

/-- Upper tail of a centered offspring partial sum. -/
theorem measure_walkSum_ge_le (N : ℕ) {k : ℕ} (hk : k ≤ N) {lam r : ℝ} (hlam : 0 < lam) :
    (Measure.pi fun _ : Fin N => poissonMeasure 1) {ω | r ≤ walkSum N ω k} ≤
      ENNReal.ofReal (Real.exp (k * (Real.exp lam - 1 - lam) - lam * r)) := by
  classical
  let P := Measure.pi fun _ : Fin N => poissonMeasure 1
  let f : (Fin N → ℕ) → ℝ := fun ω => Real.exp (lam * walkSum N ω k)
  have hf_nonneg : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω => Real.exp_nonneg _
  have hf_int : Integrable f P := integrable_exp_walkSum N hk lam
  have hfint : (∫ ω, f ω ∂P) = Real.exp (k * (Real.exp lam - 1 - lam)) := by
    rw [integral_exp_walkSum N hk lam, ← Real.exp_nat_mul]
  have hsub : {ω | r ≤ walkSum N ω k} ⊆ {ω | Real.exp (lam * r) ≤ f ω} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam.le)
  have hpos : 0 < Real.exp (lam * r) := Real.exp_pos _
  have hmark := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (Real.exp (lam * r))
  have hreal : P.real {ω | r ≤ walkSum N ω k} ≤
      Real.exp (k * (Real.exp lam - 1 - lam) - lam * r) := by
    have h1 : Real.exp (lam * r) * P.real {ω | r ≤ walkSum N ω k} ≤
        Real.exp (k * (Real.exp lam - 1 - lam)) := by
      calc Real.exp (lam * r) * P.real {ω | r ≤ walkSum N ω k}
          ≤ Real.exp (lam * r) * P.real {ω | Real.exp (lam * r) ≤ f ω} := by
            gcongr
            exact measure_ne_top P _
        _ ≤ ∫ ω, f ω ∂P := hmark
        _ = Real.exp (k * (Real.exp lam - 1 - lam)) := hfint
    have h2 : Real.exp (k * (Real.exp lam - 1 - lam)) / Real.exp (lam * r) =
        Real.exp (k * (Real.exp lam - 1 - lam) - lam * r) := by
      rw [← Real.exp_sub]
    calc P.real {ω | r ≤ walkSum N ω k}
        ≤ (Real.exp (lam * r) * P.real {ω | r ≤ walkSum N ω k}) / Real.exp (lam * r) := by
          rw [mul_div_cancel_left₀ _ hpos.ne']
      _ ≤ Real.exp (k * (Real.exp lam - 1 - lam)) / Real.exp (lam * r) := by
          gcongr
      _ = Real.exp (k * (Real.exp lam - 1 - lam) - lam * r) := h2
  rw [← ofReal_measureReal (μ := P) (s := {ω | r ≤ walkSum N ω k})]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Lower tail of a centered offspring partial sum. -/
theorem measure_walkSum_le_neg_le (N : ℕ) {k : ℕ} (hk : k ≤ N) {lam r : ℝ} (hlam : 0 < lam) :
    (Measure.pi fun _ : Fin N => poissonMeasure 1) {ω | walkSum N ω k ≤ -r} ≤
      ENNReal.ofReal (Real.exp (k * (Real.exp (-lam) - 1 + lam) - lam * r)) := by
  classical
  let P := Measure.pi fun _ : Fin N => poissonMeasure 1
  let f : (Fin N → ℕ) → ℝ := fun ω => Real.exp ((-lam) * walkSum N ω k)
  have hf_nonneg : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω => Real.exp_nonneg _
  have hf_int : Integrable f P := integrable_exp_walkSum N hk (-lam)
  have hfint : (∫ ω, f ω ∂P) = Real.exp (k * (Real.exp (-lam) - 1 - (-lam))) := by
    rw [integral_exp_walkSum N hk (-lam), ← Real.exp_nat_mul]
  have hsub : {ω | walkSum N ω k ≤ -r} ⊆ {ω | Real.exp (lam * r) ≤ f ω} := by
    intro ω hω
    apply Real.exp_le_exp.mpr
    have hω' : walkSum N ω k ≤ -r := hω
    have h1 : (-lam) * (-r) ≤ (-lam) * walkSum N ω k :=
      mul_le_mul_of_nonpos_left hω' (by linarith)
    linarith
  have hpos : 0 < Real.exp (lam * r) := Real.exp_pos _
  have hmark := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (Real.exp (lam * r))
  have hreal : P.real {ω | walkSum N ω k ≤ -r} ≤
      Real.exp (k * (Real.exp (-lam) - 1 + lam) - lam * r) := by
    have h1 : Real.exp (lam * r) * P.real {ω | walkSum N ω k ≤ -r} ≤
        Real.exp (k * (Real.exp (-lam) - 1 + lam)) := by
      calc Real.exp (lam * r) * P.real {ω | walkSum N ω k ≤ -r}
          ≤ Real.exp (lam * r) * P.real {ω | Real.exp (lam * r) ≤ f ω} := by
            gcongr
            exact measure_ne_top P _
        _ ≤ ∫ ω, f ω ∂P := hmark
        _ = Real.exp (k * (Real.exp (-lam) - 1 + lam)) := by
            rw [hfint]
            congr 1
            ring
    have h2 : Real.exp (k * (Real.exp (-lam) - 1 + lam)) / Real.exp (lam * r) =
        Real.exp (k * (Real.exp (-lam) - 1 + lam) - lam * r) := by
      rw [← Real.exp_sub]
    calc P.real {ω | walkSum N ω k ≤ -r}
        ≤ (Real.exp (lam * r) * P.real {ω | walkSum N ω k ≤ -r}) / Real.exp (lam * r) := by
          rw [mul_div_cancel_left₀ _ hpos.ne']
      _ ≤ Real.exp (k * (Real.exp (-lam) - 1 + lam)) / Real.exp (lam * r) := by
          gcongr
      _ = Real.exp (k * (Real.exp (-lam) - 1 + lam) - lam * r) := h2
  rw [← ofReal_measureReal (μ := P) (s := {ω | walkSum N ω k ≤ -r})]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Two-sided tail of a centered offspring partial sum. -/
theorem measure_walkSum_abs_ge_le (N : ℕ) {k : ℕ} (hk : k ≤ N) {lam r : ℝ}
    (hlam : 0 < lam) :
    (Measure.pi fun _ : Fin N => poissonMeasure 1) {ω | r ≤ |walkSum N ω k|} ≤
      ENNReal.ofReal (Real.exp (k * (Real.exp lam - 1 - lam) - lam * r) +
        Real.exp (k * (Real.exp (-lam) - 1 + lam) - lam * r)) := by
  classical
  let P := Measure.pi fun _ : Fin N => poissonMeasure 1
  have hsub : {ω | r ≤ |walkSum N ω k|} ⊆
      {ω | r ≤ walkSum N ω k} ∪ {ω | walkSum N ω k ≤ -r} := by
    intro ω hω
    have hω' : r ≤ |walkSum N ω k| := hω
    rcases le_abs.mp hω' with h1 | h2
    · exact Or.inl h1
    · right
      show walkSum N ω k ≤ -r
      linarith
  calc P {ω | r ≤ |walkSum N ω k|}
      ≤ P ({ω | r ≤ walkSum N ω k} ∪ {ω | walkSum N ω k ≤ -r}) := measure_mono hsub
    _ ≤ P {ω | r ≤ walkSum N ω k} + P {ω | walkSum N ω k ≤ -r} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (k * (Real.exp lam - 1 - lam) - lam * r)) +
          ENNReal.ofReal (Real.exp (k * (Real.exp (-lam) - 1 + lam) - lam * r)) :=
        add_le_add (measure_walkSum_ge_le N hk hlam) (measure_walkSum_le_neg_le N hk hlam)
    _ = ENNReal.ofReal (Real.exp (k * (Real.exp lam - 1 - lam) - lam * r) +
          Real.exp (k * (Real.exp (-lam) - 1 + lam) - lam * r)) := by
        rw [ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]

/-- Maximal inequality for the centered offspring walk. -/
theorem measure_walkSup_ge_le (N : ℕ) {lam eps : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) (hlam_eps : lam ≤ eps / 4) :
    (Measure.pi fun _ : Fin N => poissonMeasure 1)
        {ω | eps * (N : ℝ) / 2 ≤ walkSup N ω} ≤
      ENNReal.ofReal (2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * N)) := by
  classical
  let P := Measure.pi fun _ : Fin N => poissonMeasure 1
  have hsub : {ω | eps * (N : ℝ) / 2 ≤ walkSup N ω} ⊆
      ⋃ k : Fin (N + 1), {ω | eps * (N : ℝ) / 2 ≤ |walkSum N ω k.1|} := by
    intro ω hω
    have hω' : eps * (N : ℝ) / 2 ≤ walkSup N ω := hω
    unfold walkSup at hω'
    rw [Finset.le_sup'_iff] at hω'
    obtain ⟨k, _, hk⟩ := hω'
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hlam_abs : |lam| ≤ 1 := by
    rw [abs_of_pos hlam0]
    linarith
  have hlam_abs' : |-lam| ≤ 1 := by
    rw [abs_neg, abs_of_pos hlam0]
    linarith
  have hexp1 : Real.exp lam - 1 - lam ≤ lam ^ 2 :=
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hlam_abs)).2
  have hexp1_nonneg : 0 ≤ Real.exp lam - 1 - lam := by
    linarith [Real.add_one_le_exp lam]
  have hexp2 : Real.exp (-lam) - 1 + lam ≤ lam ^ 2 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hlam_abs')).2
    linarith
  have hexp2_nonneg : 0 ≤ Real.exp (-lam) - 1 + lam := by
    linarith [Real.add_one_le_exp (-lam)]
  have hsingle : ∀ k : Fin (N + 1),
      P {ω | eps * (N : ℝ) / 2 ≤ |walkSum N ω k.1|} ≤
        ENNReal.ofReal (2 * Real.exp (-(lam ^ 2) * N)) := by
    intro k
    have hkN : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
    refine (measure_walkSum_abs_ge_le N hkN hlam0).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hkR : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (k.1 : ℝ) * (Real.exp lam - 1 - lam) - lam * (eps * (N : ℝ) / 2) ≤
        -(lam ^ 2) * N := by
      have hmul : (k.1 : ℝ) * (Real.exp lam - 1 - lam) ≤ (N : ℝ) * lam ^ 2 := by
        calc (k.1 : ℝ) * (Real.exp lam - 1 - lam)
            ≤ (N : ℝ) * (Real.exp lam - 1 - lam) := mul_le_mul_of_nonneg_right hkR hexp1_nonneg
          _ ≤ (N : ℝ) * lam ^ 2 := mul_le_mul_of_nonneg_left hexp1 hN0
      have hmul2 : 2 * lam ^ 2 * N ≤ lam * (eps * (N : ℝ) / 2) := by
        have hle : 4 * lam ≤ eps := by linarith
        have hnonneg : 0 ≤ lam * (N : ℝ) := mul_nonneg hlam0.le hN0
        have h := mul_le_mul_of_nonneg_left hle hnonneg
        nlinarith
      linarith
    have h2 : (k.1 : ℝ) * (Real.exp (-lam) - 1 + lam) - lam * (eps * (N : ℝ) / 2) ≤
        -(lam ^ 2) * N := by
      have hmul : (k.1 : ℝ) * (Real.exp (-lam) - 1 + lam) ≤ (N : ℝ) * lam ^ 2 := by
        calc (k.1 : ℝ) * (Real.exp (-lam) - 1 + lam)
            ≤ (N : ℝ) * (Real.exp (-lam) - 1 + lam) :=
              mul_le_mul_of_nonneg_right hkR hexp2_nonneg
          _ ≤ (N : ℝ) * lam ^ 2 := mul_le_mul_of_nonneg_left hexp2 hN0
      have hmul2 : 2 * lam ^ 2 * N ≤ lam * (eps * (N : ℝ) / 2) := by
        have hle : 4 * lam ≤ eps := by linarith
        have hnonneg : 0 ≤ lam * (N : ℝ) := mul_nonneg hlam0.le hN0
        have h := mul_le_mul_of_nonneg_left hle hnonneg
        nlinarith
      linarith
    calc Real.exp ((k.1 : ℝ) * (Real.exp lam - 1 - lam) - lam * (eps * (N : ℝ) / 2)) +
          Real.exp ((k.1 : ℝ) * (Real.exp (-lam) - 1 + lam) - lam * (eps * (N : ℝ) / 2))
        ≤ Real.exp (-(lam ^ 2) * N) + Real.exp (-(lam ^ 2) * N) :=
          add_le_add (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr h2)
      _ = 2 * Real.exp (-(lam ^ 2) * N) := by ring
  calc P {ω | eps * (N : ℝ) / 2 ≤ walkSup N ω}
      ≤ P (⋃ k : Fin (N + 1), {ω | eps * (N : ℝ) / 2 ≤ |walkSum N ω k.1|}) :=
        measure_mono hsub
    _ ≤ ∑ k : Fin (N + 1), P {ω | eps * (N : ℝ) / 2 ≤ |walkSum N ω k.1|} :=
        measure_iUnion_fintype_le P _
    _ ≤ ∑ _k : Fin (N + 1), ENNReal.ofReal (2 * Real.exp (-(lam ^ 2) * N)) :=
        Finset.sum_le_sum fun k _ => hsingle k
    _ = ENNReal.ofReal (2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * N)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring

/-- Upper Stirling bound with an explicit constant. -/
private theorem factorial_le_two_sqrt_mul (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ 2 * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have he : Real.exp 1 ≤ 2 * Real.sqrt 2 := by
    nlinarith [Real.exp_one_lt_d9, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg 2, Real.exp_pos 1]
  have hseq1 : Stirling.stirlingSeq 1 ≤ 2 := by
    rw [Stirling.stirlingSeq_one]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    exact he
  have hseq : Stirling.stirlingSeq m ≤ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at hanti
    have h := hanti.trans hseq1
    simpa [Nat.add_comm] using h
  rw [Stirling.stirlingSeq] at hseq
  have hpos : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    positivity
  rw [div_le_iff₀ hpos] at hseq
  linarith

/-- Sum of independent `Poisson(p)` variables is `Poisson(r * p)`. -/
private theorem map_sum_poisson (p : ℝ≥0) (r : ℕ) :
    (Measure.pi (fun _ : Fin r => poissonMeasure p)).map
      (fun ω : Fin r → ℕ => ∑ i, ω i) = poissonMeasure ((r : ℝ≥0) * p) := by
  induction r with
  | zero =>
    rw [Measure.pi_of_empty, Measure.map_dirac' (by fun_prop)]
    symm
    apply Measure.ext_of_singleton
    intro n
    cases n <;> simp [poissonMeasure_singleton]
  | succ r ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℕ) 0
    have hcomp : (fun ω : Fin (r + 1) → ℕ => ∑ i, ω i) =
        (fun z : ℕ × (Fin r → ℕ) => z.1 + ∑ i, z.2 i) ∘ e := by
      funext ω
      simp [e, Fin.sum_univ_succ, Fin.tail]
    rw [hcomp, ← Measure.map_map (by fun_prop) e.measurable,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => poissonMeasure p) 0).map_eq]
    have hadd : (fun z : ℕ × (Fin r → ℕ) => z.1 + ∑ i, z.2 i) =
        (fun z : ℕ × ℕ => z.1 + z.2) ∘ Prod.map id (fun ω => ∑ i, ω i) := rfl
    rw [hadd, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map]
    · simp only [ih, Measure.map_id, Nat.cast_succ, add_mul, one_mul]
      simpa [Measure.conv, add_comm] using
        (poissonMeasure_conv_poissonMeasure p ((r : ℝ≥0) * p))
    · exact measurable_id
    · fun_prop

/-- Mass of the bridge event under the `Poisson(1)` product law. -/
private theorem measure_countBridges (N : ℕ) (hN : 1 ≤ N) :
    (Measure.pi fun _ : Fin N => poissonMeasure 1) (countBridges N) =
      ENNReal.ofReal (Real.exp (-(N : ℝ)) * (N : ℝ) ^ (N - 1) / ((N - 1).factorial : ℝ)) := by
  have he : countBridges N = (fun ω : Fin N → ℕ => ∑ i, ω i) ⁻¹' {N - 1} := by
    ext ω
    simp only [countBridges, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> omega
  rw [he, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _), map_sum_poisson,
    poissonMeasure_singleton]
  congr 1
  simp

/-- Lower bound on the mass of the bridge event. -/
private theorem real_measure_countBridges_ge (N : ℕ) (hN : 2 ≤ N) :
    Real.exp (-1) / (2 * Real.sqrt (2 * (N : ℝ))) ≤
      (Measure.pi fun _ : Fin N => poissonMeasure 1).real (countBridges N) := by
  have hN1 : 1 ≤ N := by omega
  rw [measureReal_def, measure_countBridges N hN1, ENNReal.toReal_ofReal (by positivity)]
  set m := N - 1 with hm_def
  have hm : 1 ≤ m := by omega
  have hfac := factorial_le_two_sqrt_mul m hm
  have hexpN : Real.exp (-(N : ℝ)) = Real.exp (-1) * Real.exp (-(m : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    have hNm : (N : ℝ) = (m : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hN1).symm
    rw [hNm]
    ring
  have hratio : ((m : ℝ) / Real.exp 1) ^ m = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
    simp
  have hNm : (N : ℝ) ^ (N - 1) = (N : ℝ) ^ m := by
    simp [m]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfacpos : 0 < (m.factorial : ℝ) := by positivity
  have hdenpos : 0 < 2 * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    positivity
  have hpow : (1 : ℝ) ≤ ((N : ℝ) / (m : ℝ)) ^ m := by
    apply one_le_pow₀
    rw [le_div_iff₀ hmpos]
    have := (show (m : ℝ) ≤ (N : ℝ) by exact_mod_cast (show m ≤ N by omega))
    linarith
  have hstep1 : Real.exp (-1) / (2 * Real.sqrt (2 * (m : ℝ))) ≤
      Real.exp (-(N : ℝ)) * (N : ℝ) ^ (N - 1) /
        (2 * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    calc Real.exp (-1) / (2 * Real.sqrt (2 * (m : ℝ)))
        = Real.exp (-1) / (2 * Real.sqrt (2 * (m : ℝ))) * 1 := by ring
      _ ≤ Real.exp (-1) / (2 * Real.sqrt (2 * (m : ℝ))) * ((N : ℝ) / (m : ℝ)) ^ m := by
          gcongr
      _ = Real.exp (-(N : ℝ)) * (N : ℝ) ^ (N - 1) /
            (2 * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
          rw [hexpN, hratio, hNm, div_pow]
          have h2m : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hmpos.ne', h2m, (Real.exp_pos (-(m : ℝ))).ne', Real.exp_ne_zero]
  have hstep2 : Real.exp (-(N : ℝ)) * (N : ℝ) ^ (N - 1) /
        (2 * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) ≤
      Real.exp (-(N : ℝ)) * (N : ℝ) ^ (N - 1) / (m.factorial : ℝ) := by
    gcongr
  have hden : 2 * Real.sqrt (2 * (m : ℝ)) ≤ 2 * Real.sqrt (2 * (N : ℝ)) := by
    gcongr
    exact_mod_cast (show m ≤ N by omega)
  have hfirst : Real.exp (-1) / (2 * Real.sqrt (2 * (N : ℝ))) ≤
      Real.exp (-1) / (2 * Real.sqrt (2 * (m : ℝ))) := by
    gcongr
  calc Real.exp (-1) / (2 * Real.sqrt (2 * (N : ℝ)))
      ≤ Real.exp (-1) / (2 * Real.sqrt (2 * (m : ℝ))) := hfirst
    _ ≤ Real.exp (-(N : ℝ)) * (N : ℝ) ^ (N - 1) /
          (2 * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := hstep1
    _ ≤ Real.exp (-(N : ℝ)) * (N : ℝ) ^ (N - 1) / (m.factorial : ℝ) := hstep2

/-- Admissibility of the `Poisson(1)` offspring law at every positive size. -/
private theorem admissible_poissonOne (n : ℕ) :
    Admissible (poissonMeasure 1).toPMF (n + 1) := by
  have hex : ∃ t : PlaneTree, t.size = n + 1 := by
    induction n with
    | zero => exact ⟨PlaneTree.leaf, PlaneTree.size_leaf⟩
    | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨PlaneTree.node [t], by simp [ht, Nat.add_comm]⟩
  obtain ⟨t, ht⟩ := hex
  have hpos : LocallyFinite.bienaymeLaw (poissonMeasure 1) {t.toLocallyFinite} ≠ 0 := by
    rw [LocallyFinite.bienaymeLaw_toLocallyFinite, PlaneTree.weight_ne_zero_iff]
    intro j _
    rw [poissonMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hsub : {t.toLocallyFinite} ⊆ LocallyFinite.sizeEvent (n + 1) :=
    Set.singleton_subset_iff.mpr ((LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t _).2 ht)
  have he : LocallyFinite.bienaymeLaw (poissonMeasure 1) (LocallyFinite.sizeEvent (n + 1)) ≠ 0 :=
    fun h => hpos (measure_mono_null hsub h)
  simpa [Admissible] using he

/-- The Vervaat rotation of a bridge vector has maximal walk bounded by twice the maximal walk
of the bridge, plus one. -/
theorem walkSup_rotateVec_le {N : ℕ} {ω : Fin N → ℕ} (hω : ω ∈ countBridges N) :
    walkSup N (rotateVec ω) ≤ 1 + 2 * walkSup N ω := by
  classical
  have hx : stepWord ω ∈ bridgeWords N := (stepWord_mem_bridgeWords_iff ω).mpr hω
  have hstep : stepWord (rotateVec ω) =
      (stepWord ω).rotate (vervaatIndex (stepWord ω)) := by
    have hlen : ((stepWord ω).rotate (vervaatIndex (stepWord ω))).length = N := by
      rw [List.length_rotate, hx.1]
    have hge : ∀ a ∈ (stepWord ω).rotate (vervaatIndex (stepWord ω)), -1 ≤ a :=
      fun a ha => hx.2.1 a (List.mem_rotate.mp ha)
    exact stepWord_countsOfWord hlen hge
  have hsup_eq : listPrefixSup N (stepWord ω) = walkSup N ω := by
    unfold listPrefixSup walkSup
    refine Finset.sup'_congr Finset.univ_nonempty rfl ?_
    intro j _
    rw [← walkSum_eq_stepWord_sum ω (Nat.lt_succ_iff.mp j.2)]
  unfold walkSup
  refine Finset.sup'_le _ _ ?_
  intro k _
  have hk : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
  have hbound := abs_take_sum_rotate_vervaatIndex_le hx hk
  rw [← hstep, ← walkSum_eq_stepWord_sum (rotateVec ω) hk, hsup_eq] at hbound
  exact hbound

private theorem real_cond_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (A : Set α) :
    (μ[|s]).real A = μ.real (A ∩ s) / μ.real s := by
  rw [Measure.real, Measure.real, Measure.real, cond_apply hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Set.inter_comm, div_eq_mul_inv, mul_comm]

private theorem measurable_walkSup (N : ℕ) : Measurable (walkSup N) :=
  measurable_of_countable _

private theorem poissonExcursionLaw_eq_map_rotateVec (n : ℕ) :
    poissonExcursionLaw n =
      ((Measure.pi fun _ : Fin (n + 1) => poissonMeasure 1)[|countBridges (n + 1)]).map
        rotateVec := by
  have h := BGW.StableTrees.DiscreteBridge.map_rotateVec_cond_countBridges
    (μ := (poissonMeasure 1).toPMF) (admissible_poissonOne n)
  simp only [offspringVec, Measure.toPMF_toMeasure] at h
  exact h.symm

/-- Finite-size estimate for the excursion walk under the Poisson excursion law. -/
private theorem measure_poissonExcursion_walkSup_ge_le {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : max 2 (Nat.ceil (4 / ε)) ≤ n) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) (hlam_eps : lam ≤ (ε / 4) / 4) :
    poissonExcursionLaw n {K | ε ≤ walkSup (n + 1) K / (n + 1 : ℝ)} ≤
      ENNReal.ofReal (24 * (((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
        Real.exp (-(lam ^ 2) * ((n + 1 : ℕ) : ℝ))) := by
  classical
  let N := n + 1
  let P := Measure.pi fun _ : Fin N => poissonMeasure 1
  let A : Set (Fin N → ℕ) := {K | ε ≤ walkSup N K / (N : ℝ)}
  have hN2 : 2 ≤ N := by omega
  have hεN : 4 ≤ ε * (N : ℝ) := by
    have hceil : (4 / ε) ≤ (N : ℝ) := by
      have h1 : (4 / ε) ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 / ε) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show Nat.ceil (4 / ε) ≤ N by omega)
      linarith
    have := (div_le_iff₀ hε).mp hceil
    linarith
  have hmeasA : MeasurableSet A := by
    have hmeas : Measurable (fun K : Fin N → ℕ => walkSup N K / (N : ℝ)) :=
      (measurable_walkSup N).div_const _
    exact measurableSet_le measurable_const hmeas
  have hsub : rotateVec ⁻¹' A ∩ countBridges N ⊆
      {B : Fin N → ℕ | ε * (N : ℝ) / 4 ≤ walkSup N B} := by
    rintro B ⟨hBA, hBbridge⟩
    have hK : ε ≤ walkSup N (rotateVec B) / (N : ℝ) := hBA
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hK' : ε * (N : ℝ) ≤ walkSup N (rotateVec B) := by
      rw [le_div_iff₀ hNpos] at hK
      exact hK
    have hrot := walkSup_rotateVec_le hBbridge
    show ε * (N : ℝ) / 4 ≤ walkSup N B
    linarith
  have hlaw := poissonExcursionLaw_eq_map_rotateVec n
  have hs : MeasurableSet (countBridges N) := (Set.to_countable _).measurableSet
  have h2 : (P[|countBridges N]).real (rotateVec ⁻¹' A) ≤
      P.real {B : Fin N → ℕ | ε * (N : ℝ) / 4 ≤ walkSup N B} /
        P.real (countBridges N) := by
    rw [real_cond_apply P hs]
    exact div_le_div_of_nonneg_right (measureReal_mono (μ := P) hsub) measureReal_nonneg
  have h3 : P.real {B : Fin N → ℕ | ε * (N : ℝ) / 4 ≤ walkSup N B} ≤
      2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * (N : ℝ)) := by
    have h3' : P {B : Fin N → ℕ | ε * (N : ℝ) / 4 ≤ walkSup N B} ≤
        ENNReal.ofReal (2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * (N : ℝ))) := by
      refine (measure_mono ?_).trans
        (measure_walkSup_ge_le (N := N) (lam := lam) (eps := ε / 4) hlam0 hlam1 hlam_eps)
      intro B hB
      have hB' : ε * (N : ℝ) / 4 ≤ walkSup N B := hB
      calc (ε / 4) * (N : ℝ) / 2 = ε * (N : ℝ) / 8 := by ring
        _ ≤ ε * (N : ℝ) / 4 := by gcongr; linarith
        _ ≤ walkSup N B := hB'
    calc P.real {B : Fin N → ℕ | ε * (N : ℝ) / 4 ≤ walkSup N B}
        = (P {B : Fin N → ℕ | ε * (N : ℝ) / 4 ≤ walkSup N B}).toReal := by
            rw [measureReal_def]
      _ ≤ (ENNReal.ofReal (2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * (N : ℝ)))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h3'
      _ = 2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * (N : ℝ)) :=
            ENNReal.toReal_ofReal (by positivity)
  have hden_lb : Real.exp (-1) / (2 * Real.sqrt (2 * (N : ℝ))) ≤ P.real (countBridges N) :=
    real_measure_countBridges_ge N hN2
  have hden_pos : 0 < P.real (countBridges N) :=
    lt_of_lt_of_le (by positivity) hden_lb
  have hexp_ge : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1)
      (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
  have hsqrt_le : Real.sqrt (2 * (N : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hden_ge : (1 : ℝ) / (12 * Real.sqrt (N : ℝ)) ≤ P.real (countBridges N) := by
    calc (1 : ℝ) / (12 * Real.sqrt (N : ℝ))
        = (1 / 3) / (4 * Real.sqrt (N : ℝ)) := by
            rw [div_div]
            norm_num
            ring
      _ ≤ Real.exp (-1) / (2 * Real.sqrt (2 * (N : ℝ))) := by
            have hden1 : 2 * Real.sqrt (2 * (N : ℝ)) ≤ 4 * Real.sqrt (N : ℝ) := by
              linarith
            gcongr
      _ ≤ P.real (countBridges N) := hden_lb
  have hlinv : 1 / P.real (countBridges N) ≤ 12 * Real.sqrt (N : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have h12 : 0 < 12 * Real.sqrt (N : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hden_ge h12.le
    have h1 : (1 / (12 * Real.sqrt (N : ℝ))) * (12 * Real.sqrt (N : ℝ)) = 1 := by
      rw [one_div_mul_cancel h12.ne']
    rw [h1] at hmul
    simpa [mul_comm] using hmul
  have h4 : poissonExcursionLaw n A ≤
      ENNReal.ofReal (24 * ((N : ℝ) + 1) * Real.sqrt (N : ℝ) *
        Real.exp (-(lam ^ 2) * (N : ℝ))) := by
    rw [hlaw, ← ofReal_measureReal (μ := (P[|countBridges N]).map rotateVec) (s := A)]
    apply ENNReal.ofReal_le_ofReal
    rw [Measure.real, Measure.map_apply (measurable_rotateVec N) hmeasA]
    change (P[|countBridges N]).real (rotateVec ⁻¹' A) ≤ _
    calc (P[|countBridges N]).real (rotateVec ⁻¹' A)
        ≤ P.real {B : Fin N → ℕ | ε * (N : ℝ) / 4 ≤ walkSup N B} /
            P.real (countBridges N) := h2
      _ ≤ (2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * (N : ℝ))) /
            P.real (countBridges N) := by gcongr
      _ = (2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * (N : ℝ))) *
            (1 / P.real (countBridges N)) := by ring
      _ ≤ (2 * (N + 1 : ℝ) * Real.exp (-(lam ^ 2) * (N : ℝ))) *
            (12 * Real.sqrt (N : ℝ)) := by gcongr
      _ = 24 * ((N : ℝ) + 1) * Real.sqrt (N : ℝ) *
            Real.exp (-(lam ^ 2) * (N : ℝ)) := by ring
  simpa only [A, N, Nat.cast_add, Nat.cast_one] using h4

/-- **Uniform walk estimate for the Poisson excursion law.** The normalized maximal centered
offspring walk tends to zero in probability under `poissonExcursionLaw`. -/
theorem tendsto_poissonWalkSup_div {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => poissonExcursionLaw n
      {K | ε ≤ walkSup (n + 1) K / (n + 1 : ℝ)}) atTop (𝓝 0) := by
  classical
  let lam : ℝ := min (ε / 16) (1 / 2)
  have hlam0 : 0 < lam := lt_min (by positivity) (by norm_num)
  have hlam1 : lam ≤ 1 / 2 := min_le_right _ _
  have hlam_eps : lam ≤ (ε / 4) / 4 := by
    have := min_le_left (ε / 16) (1 / 2)
    linarith
  let N₀ : ℕ := max 2 (Nat.ceil (4 / ε))
  have hc : 0 < lam ^ 2 := sq_pos_of_pos hlam0
  have hsum : Summable (fun N : ℕ => (N : ℝ) ^ 2 * Real.exp (-(lam ^ 2 * (N : ℝ)))) := by
    simpa [neg_mul] using Real.summable_pow_mul_exp_neg_nat_mul 2 hc
  have hlim_real : Tendsto (fun N : ℕ =>
      24 * ((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-(lam ^ 2 * (N : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_)
      (hsum.mul_left (48 : ℝ)).tendsto_atTop_zero
    by_cases hN : N = 0
    · simp [hN]
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
      have hsqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_iff]
        constructor <;> nlinarith
      have h2 : ((N : ℝ) + 1) * Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
        have := mul_le_mul (by linarith : (N : ℝ) + 1 ≤ 2 * N) hsqrt
          (Real.sqrt_nonneg _) (by linarith)
        nlinarith
      calc 24 * ((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-(lam ^ 2 * (N : ℝ)))
          = 24 * (((N : ℝ) + 1) * Real.sqrt (N : ℝ)) * Real.exp (-(lam ^ 2 * (N : ℝ))) := by ring
        _ ≤ 24 * (2 * (N : ℝ) ^ 2) * Real.exp (-(lam ^ 2 * (N : ℝ))) := by gcongr
        _ = 48 * ((N : ℝ) ^ 2 * Real.exp (-(lam ^ 2 * (N : ℝ)))) := by ring
  have hlim_enn : Tendsto (fun N : ℕ => ENNReal.ofReal
      (24 * ((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-(lam ^ 2 * (N : ℝ)))))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim_real
  have hlim_comp : Tendsto (fun n : ℕ => ENNReal.ofReal
      (24 * (((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
        Real.exp (-(lam ^ 2) * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hlim_enn.comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_comp
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  exact measure_poissonExcursion_walkSup_ge_le hε hn hlam0 hlam1 hlam_eps

/-! ## The deterministic grid discrepancy bound -/

private theorem abs_one_sub_exp_neg_sub_self_le {x : ℝ} (hx : 0 ≤ x) :
    |1 - Real.exp (-x) - x| ≤ 2 * x ^ 2 := by
  by_cases hx1 : x ≤ 1
  · have h := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg, abs_of_nonneg hx]; exact hx1)
    rw [abs_le] at h ⊢
    constructor <;> nlinarith
  · have hx1' : 1 ≤ x := le_of_lt (not_le.mp hx1)
    have hexp_le_one : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos _
    rw [abs_le]
    constructor <;> nlinarith

private theorem walkSum_eq_blockStart_sub {N : ℕ} (K : Fin N → ℕ) {k : ℕ} (hk : k ≤ N) :
    walkSum N K k = (blockStartK K k : ℝ) - (k : ℝ) := by
  unfold walkSum blockStartK
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < N then (K ⟨j, h⟩ : ℝ) - 1 else 0) k]
  have hbs : ((∑ m ∈ Finset.range k, if h : m < N then K ⟨m, h⟩ else 0 : ℕ) : ℝ) =
      ∑ j : Fin k, ((if h : j.1 < N then K ⟨j.1, h⟩ else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
      (fun m => ((if h : m < N then K ⟨m, h⟩ else 0 : ℕ) : ℝ)) k]
  rw [hbs]
  have hkcast : (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
  rw [hkcast, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hjN : j.1 < N := lt_of_lt_of_le j.2 hk
  rw [dite_eq_left hjN, dite_eq_left hjN]

private theorem slotCount_eq_zero_of_le {N : ℕ} (D : Fin (N - 1) → ℝ) {a b : ℕ}
    (hba : b ≤ a) (t : ℝ) : slotCount N D a b t = 0 := by
  unfold slotCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  omega

private theorem slotCount_eq_Ico_sum {N : ℕ} (D : Fin (N - 1) → ℝ) {a b : ℕ}
    (hb : b ≤ N - 1) (t : ℝ) :
    (slotCount N D a b t : ℝ) =
      ∑ i ∈ Finset.Ico a b,
        (if h : i < N - 1 then (if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) else 0) := by
  classical
  unfold slotCount
  set P : Fin (N - 1) → Prop := fun i => a ≤ i.1 ∧ i.1 < b ∧ D i ≤ t
  let Q : ℕ → Prop := fun j => if h : j < N - 1 then D ⟨j, h⟩ ≤ t else False
  rw [Finset.natCast_card_filter (R := ℝ) (p := P) (s := Finset.univ)]
  have hR : (∑ i ∈ Finset.Ico a b,
      (if h : i < N - 1 then (if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) else 0)) =
      ∑ j ∈ Finset.Ico a b, (if Q j then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N - 1 := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb
    simp only [Q, dite_eq_left hjN]
  rw [hR]
  have hLcard : (∑ i : Fin (N - 1), (if P i then (1 : ℝ) else 0)) =
      ((Finset.univ.filter P).card : ℝ) := by
    rw [Finset.natCast_card_filter]
  have hRcard : (∑ j ∈ Finset.Ico a b, (if Q j then (1 : ℝ) else 0)) =
      (((Finset.Ico a b).filter Q).card : ℝ) := by
    rw [Finset.natCast_card_filter]
  rw [hLcard, hRcard]
  congr 1
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Q]
    refine ⟨⟨hi.1, hi.2.1⟩, ?_⟩
    rw [dite_eq_left (lt_of_lt_of_le hi.2.1 hb)]
    exact hi.2.2
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico, Q] at hj
    have hjN : j < N - 1 := lt_of_lt_of_le hj.1.2 hb
    refine ⟨⟨j, hjN⟩, ?_, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj.1.1, hj.1.2, by simpa [dite_eq_left hjN] using hj.2⟩

private theorem clockDevPrefix_eq_range_sum {n : ℕ} (D : Fin n → ℝ) (t : ℝ) {k : ℕ} (hk : k ≤ n) :
    clockDevPrefix n D t k =
      ∑ i ∈ Finset.range k,
        (if h : i < n then ((if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t) else 0) := by
  unfold clockDevPrefix clockDevAll
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  rw [dite_eq_left hin]

private theorem clockDevPrefix_sub_eq_Ico_sum {n : ℕ} (D : Fin n → ℝ) (t : ℝ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n) :
    clockDevPrefix n D t b - clockDevPrefix n D t a =
      ∑ i ∈ Finset.Ico a b,
        (if h : i < n then ((if D ⟨i, h⟩ ≤ t then (1 : ℝ) else 0) - clockP n t) else 0) := by
  rw [clockDevPrefix_eq_range_sum D t hb, clockDevPrefix_eq_range_sum D t (le_trans hab hb),
    ← Finset.sum_Ico_eq_sub _ hab]

/-- Deterministic comparison of the grid discrepancy with the discovery-clock and Prim-walk
maxima. -/
theorem gridDFromKD_le {n : ℕ} (K : Fin (n + 1) → ℕ) (D : Fin n → ℝ) (t : ℕ → ℝ) (q : ℕ)
    {T : ℝ} (ht0 : ∀ j ≤ q, 0 ≤ t j) (htT : ∀ j ≤ q, t j ≤ T)
    (hKsum : ∑ i, K i = n) :
    gridDFromKD n K D t q ≤
      2 * (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) / Real.sqrt ((n + 1 : ℕ) : ℝ) +
        2 * T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) +
        2 * T * walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsqrtpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
  have hT0 : 0 ≤ T := le_trans (ht0 0 (Nat.zero_le q)) (htT 0 (Nat.zero_le q))
  have hblock_sum : blockStartK K (n + 1) = n := by
    unfold blockStartK
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < n + 1 then K ⟨j, h⟩ else 0) (n + 1)]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hKsum
    rw [dite_eq_left j.2]
  have hblock_le : ∀ {j : ℕ}, j ≤ n + 1 → blockStartK K j ≤ n := by
    intro j hj
    calc blockStartK K j ≤ blockStartK K (n + 1) := blockStartK_mono K hj
      _ = n := hblock_sum
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (q + 1) => clockDevSup n D (t j.1)) := by
    have hle := Finset.le_sup' (s := Finset.univ)
      (f := fun j : Fin (q + 1) => clockDevSup n D (t j.1))
      (Finset.mem_univ (0 : Fin (q + 1)))
    have h0 : 0 ≤ clockDevSup n D (t 0) := by
      unfold clockDevSup
      exact le_trans (abs_nonneg (clockDevPrefix n D (t 0) 0))
        (Finset.le_sup' (s := Finset.univ)
          (f := fun k : Fin (n + 1) => |clockDevPrefix n D (t 0) k.1|)
          (Finset.mem_univ (0 : Fin (n + 1))))
    exact le_trans h0 hle
  have hwalk_nonneg : 0 ≤ walkSup (n + 1) K := by
    unfold walkSup
    exact le_trans (abs_nonneg (walkSum (n + 1) K 0))
      (Finset.le_sup' (s := Finset.univ)
        (f := fun k : Fin (n + 2) => |walkSum (n + 1) K k.1|)
        (Finset.mem_univ (0 : Fin (n + 2))))
  unfold gridDFromKD
  refine Finset.sup'_le _ _ ?_
  intro idx _
  simp only [gridValKD]
  set j := idx.1.1
  set l := idx.2.1.1
  set r := idx.2.2.1
  have hjq : j ≤ q := Nat.lt_succ_iff.mp idx.1.2
  have hcardV : Fintype.card (V n) = n + 1 := Fintype.card_fin (n + 1)
  have hlN : l ≤ n + 1 := by
    have h := idx.2.1.2
    omega
  have hrN : r ≤ n + 1 := by
    have h := idx.2.2.2
    omega
  have htj0 : 0 ≤ t j := ht0 j hjq
  have htjT : t j ≤ T := htT j hjq
  by_cases hlr : l ≤ r
  · have ha_le_b : blockStartK K l ≤ blockStartK K r := blockStartK_mono K hlr
    have hb_le_n : blockStartK K r ≤ n := hblock_le hrN
    have ha_le_n : blockStartK K l ≤ n := hblock_le hlN
    have hb_le_N : blockStartK K r ≤ n + 1 := le_trans hb_le_n (Nat.le_succ n)
    set a := blockStartK K l
    set b := blockStartK K r
    have hslot : (slotCount (n + 1) D a b (t j) : ℝ) =
        clockDevPrefix n D (t j) b - clockDevPrefix n D (t j) a +
          clockP n (t j) * ((b - a : ℕ) : ℝ) := by
      rw [slotCount_eq_Ico_sum (N := n + 1) D (a := a) (b := b) (by simpa using hb_le_n) (t j),
        clockDevPrefix_sub_eq_Ico_sum D (t j) ha_le_b (by simpa using hb_le_n)]
      have hcard : ((b - a : ℕ) : ℝ) = ∑ _i ∈ Finset.Ico a b, (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < n := by
        have := (Finset.mem_Ico.mp hi).2
        omega
      have hiN' : i < n + 1 - 1 := by simpa using hiN
      rw [dite_eq_left hiN', dite_eq_left hiN]
      ring
    have hwalk : walkSum (n + 1) K r - walkSum (n + 1) K l =
        ((b : ℝ) - (a : ℝ)) - ((r - l : ℕ) : ℝ) := by
      rw [walkSum_eq_blockStart_sub K hrN, walkSum_eq_blockStart_sub K hlN,
        Nat.cast_sub hlr]
      ring
    have hkey : (slotCount (n + 1) D a b (t j) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) -
          t j * ((r - l : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
        (clockDevPrefix n D (t j) b - clockDevPrefix n D (t j) a) /
            Real.sqrt ((n + 1 : ℕ) : ℝ) +
          (clockP n (t j) / Real.sqrt ((n + 1 : ℕ) : ℝ) - t j / ((n + 1 : ℕ) : ℝ)) *
            ((b : ℝ) - (a : ℝ)) +
          t j / ((n + 1 : ℕ) : ℝ) * (walkSum (n + 1) K r - walkSum (n + 1) K l) := by
      rw [hslot, hwalk, Nat.cast_sub ha_le_b]
      field_simp [hNpos.ne', hsqrtpos.ne']
      ring
    rw [hkey]
    have hS_bound : |clockDevPrefix n D (t j) b - clockDevPrefix n D (t j) a| ≤
        2 * clockDevSup n D (t j) := by
      have hSb : |clockDevPrefix n D (t j) b| ≤ clockDevSup n D (t j) := by
        unfold clockDevSup
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun k : Fin (n + 1) => |clockDevPrefix n D (t j) k.1|)
          (Finset.mem_univ (⟨b, Nat.lt_succ_of_le hb_le_n⟩ : Fin (n + 1)))
      have hSa : |clockDevPrefix n D (t j) a| ≤ clockDevSup n D (t j) := by
        unfold clockDevSup
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun k : Fin (n + 1) => |clockDevPrefix n D (t j) k.1|)
          (Finset.mem_univ (⟨a, Nat.lt_succ_of_le ha_le_n⟩ : Fin (n + 1)))
      calc |clockDevPrefix n D (t j) b - clockDevPrefix n D (t j) a|
          ≤ |clockDevPrefix n D (t j) b| + |clockDevPrefix n D (t j) a| := abs_sub _ _
        _ ≤ 2 * clockDevSup n D (t j) := by linarith
    have hW_bound : |walkSum (n + 1) K r - walkSum (n + 1) K l| ≤
        2 * walkSup (n + 1) K := by
      have hWb : |walkSum (n + 1) K r| ≤ walkSup (n + 1) K := by
        unfold walkSup
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun k : Fin (n + 2) => |walkSum (n + 1) K k.1|)
          (Finset.mem_univ (⟨r, Nat.lt_succ_of_le hrN⟩ : Fin (n + 2)))
      have hWa : |walkSum (n + 1) K l| ≤ walkSup (n + 1) K := by
        unfold walkSup
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun k : Fin (n + 2) => |walkSum (n + 1) K k.1|)
          (Finset.mem_univ (⟨l, Nat.lt_succ_of_le hlN⟩ : Fin (n + 2)))
      calc |walkSum (n + 1) K r - walkSum (n + 1) K l|
          ≤ |walkSum (n + 1) K r| + |walkSum (n + 1) K l| := abs_sub _ _
        _ ≤ 2 * walkSup (n + 1) K := by linarith
    have hba_nonneg : 0 ≤ (b : ℝ) - (a : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast ha_le_b)
    have hmiddle : |clockP n (t j) / Real.sqrt ((n + 1 : ℕ) : ℝ) - t j / ((n + 1 : ℕ) : ℝ)| *
          ((b : ℝ) - (a : ℝ)) ≤ 2 * T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      have hba : (b : ℝ) - (a : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        have hba' : b - a ≤ n + 1 := (Nat.sub_le b a).trans (by omega)
        rw [← Nat.cast_sub ha_le_b]
        exact_mod_cast hba'
      have hdiff : |clockP n (t j) / Real.sqrt ((n + 1 : ℕ) : ℝ) - t j / ((n + 1 : ℕ) : ℝ)| ≤
          2 * (t j) ^ 2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
        have hx : 0 ≤ t j / Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
        have hxeq : t j / ((n + 1 : ℕ) : ℝ) = (t j / Real.sqrt ((n + 1 : ℕ) : ℝ)) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          rw [div_div, Real.mul_self_sqrt hNpos.le]
        have h1 : clockP n (t j) / Real.sqrt ((n + 1 : ℕ) : ℝ) - t j / ((n + 1 : ℕ) : ℝ) =
            (1 - Real.exp (-(t j / Real.sqrt ((n + 1 : ℕ) : ℝ))) - t j / Real.sqrt ((n + 1 : ℕ) : ℝ)) /
              Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          unfold clockP
          simp only [Nat.cast_add, Nat.cast_one] at hxeq ⊢
          rw [hxeq]
          ring
        rw [h1, abs_div, abs_of_pos hsqrtpos]
        have hb := abs_one_sub_exp_neg_sub_self_le hx
        have h2 : |1 - Real.exp (-(t j / Real.sqrt ((n + 1 : ℕ) : ℝ))) - t j / Real.sqrt ((n + 1 : ℕ) : ℝ)| /
            Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * (t j / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          gcongr
        refine h2.trans_eq ?_
        field_simp [hNpos.ne', hsqrtpos.ne']
        rw [Real.sq_sqrt hNpos.le]
      calc |clockP n (t j) / Real.sqrt ((n + 1 : ℕ) : ℝ) - t j / ((n + 1 : ℕ) : ℝ)| *
            ((b : ℝ) - (a : ℝ))
          ≤ (2 * (t j) ^ 2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))) *
              ((n + 1 : ℕ) : ℝ) := by
              exact mul_le_mul hdiff hba hba_nonneg (by positivity)
        _ = 2 * (t j) ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
              field_simp [hNpos.ne', hsqrtpos.ne']
        _ ≤ 2 * T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
              gcongr
    have hlast : |t j / ((n + 1 : ℕ) : ℝ) * (walkSum (n + 1) K r - walkSum (n + 1) K l)|
        ≤ 2 * T * walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t j / ((n + 1 : ℕ) : ℝ))]
      have := mul_le_mul (by gcongr : t j / ((n + 1 : ℕ) : ℝ) ≤ T / ((n + 1 : ℕ) : ℝ))
        hW_bound (abs_nonneg _) (by positivity)
      calc t j / ((n + 1 : ℕ) : ℝ) * |walkSum (n + 1) K r - walkSum (n + 1) K l|
          ≤ T / ((n + 1 : ℕ) : ℝ) * (2 * walkSup (n + 1) K) := this
        _ = 2 * T * walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) := by ring
    have hsup_ge : clockDevSup n D (t j) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1)) :=
      Finset.le_sup' (s := Finset.univ)
        (f := fun j : Fin (q + 1) => clockDevSup n D (t j.1))
        (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hjq⟩ : Fin (q + 1)))
    refine (abs_add_three _ _ _).trans ?_
    have h1 : |(clockDevPrefix n D (t j) b - clockDevPrefix n D (t j) a) /
        Real.sqrt ((n + 1 : ℕ) : ℝ)| ≤
        (2 * clockDevSup n D (t j)) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hsqrtpos]
      gcongr
    have h2' : |(clockP n (t j) / Real.sqrt ((n + 1 : ℕ) : ℝ) -
        t j / ((n + 1 : ℕ) : ℝ)) * ((b : ℝ) - (a : ℝ))| ≤
        2 * T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg hba_nonneg]
      exact hmiddle
    have h3 : |(clockDevPrefix n D (t j) b - clockDevPrefix n D (t j) a) /
          Real.sqrt ((n + 1 : ℕ) : ℝ)| +
        |(clockP n (t j) / Real.sqrt ((n + 1 : ℕ) : ℝ) - t j / ((n + 1 : ℕ) : ℝ)) *
          ((b : ℝ) - (a : ℝ))| +
        |t j / ((n + 1 : ℕ) : ℝ) * (walkSum (n + 1) K r - walkSum (n + 1) K l)| ≤
        (2 * clockDevSup n D (t j)) / Real.sqrt ((n + 1 : ℕ) : ℝ) +
          2 * T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) +
          2 * T * walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) := by
      linarith
    refine h3.trans ?_
    gcongr
  · have hlt : r < l := lt_of_not_ge hlr
    have hba : blockStartK K r ≤ blockStartK K l := blockStartK_mono K hlt.le
    have hslot0 : slotCount (n + 1) D (blockStartK K l) (blockStartK K r) (t j) = 0 :=
      slotCount_eq_zero_of_le (N := n + 1) D hba (t j)
    have hsub0 : r - l = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [hslot0, hsub0]
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_div, abs_zero]
    have h1 : 0 ≤ 2 * (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ 2 * T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
    have h3 : 0 ≤ 2 * T * walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) := by
      apply div_nonneg
      · nlinarith [hT0, hwalk_nonneg]
      · positivity
    linarith

/-- Uniform grid bound for the discovery clocks: the supremum over a finite grid of maximal
discovery-clock deviations tends to zero in probability. -/
theorem tendsto_clockGridSup_div {q : ℕ} {t : ℕ → ℝ}
    (ht0 : ∀ j ≤ q, 0 ≤ t j) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
      {D | ε ≤ (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
            Real.sqrt ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0) := by
  classical
  have hsqrtpos : ∀ n : ℕ, 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := fun n =>
    Real.sqrt_pos.mpr (by positivity)
  have hsub : ∀ n : ℕ,
      {D : Fin n → ℝ | ε ≤ (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
            Real.sqrt ((n + 1 : ℕ) : ℝ)} ⊆
        ⋃ j : Fin (q + 1), {D : Fin n → ℝ | ε ≤ clockDevSup n D (t j.1) /
            Real.sqrt ((n + 1 : ℕ) : ℝ)} := by
    intro n D hD
    simp only [Set.mem_ofPred_eq] at hD
    have hD' : ε * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1)) := by
      rw [le_div_iff₀ (hsqrtpos n)] at hD
      exact hD
    rw [Finset.le_sup'_iff] at hD'
    obtain ⟨j, _, hj⟩ := hD'
    exact Set.mem_iUnion.mpr ⟨j, by
      show ε ≤ clockDevSup n D (t j.1) / Real.sqrt ((n + 1 : ℕ) : ℝ)
      rw [le_div_iff₀ (hsqrtpos n)]
      exact hj⟩
  have hbound : ∀ n : ℕ,
      (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
          {D | ε ≤ (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
              Real.sqrt ((n + 1 : ℕ) : ℝ)} ≤
        ∑ j : Fin (q + 1), (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
          {D | ε ≤ clockDevSup n D (t j.1) / Real.sqrt ((n + 1 : ℕ) : ℝ)} := by
    intro n
    let P := Measure.pi fun _ : Fin n => expMeasure (clockRate n)
    calc P {D | ε ≤ (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
              Real.sqrt ((n + 1 : ℕ) : ℝ)}
        ≤ P (⋃ j : Fin (q + 1), {D : Fin n → ℝ | ε ≤ clockDevSup n D (t j.1) /
              Real.sqrt ((n + 1 : ℕ) : ℝ)}) := measure_mono (hsub n)
      _ ≤ ∑ j : Fin (q + 1), P {D : Fin n → ℝ | ε ≤ clockDevSup n D (t j.1) /
              Real.sqrt ((n + 1 : ℕ) : ℝ)} := measure_iUnion_fintype_le P _
  have hsum : Tendsto (fun n : ℕ => ∑ j : Fin (q + 1),
      (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
        {D | ε ≤ clockDevSup n D (t j.1) / Real.sqrt ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0) := by
    have hterm : ∀ j : Fin (q + 1), Tendsto (fun n : ℕ =>
        (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
          {D | ε ≤ clockDevSup n D (t j.1) / Real.sqrt ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0) := by
      intro j
      have hbase := tendsto_clockDevSup_div (t := t j.1)
        (ht0 j.1 (Nat.lt_succ_iff.mp j.2)) hε
      simpa only [Nat.cast_add, Nat.cast_one] using hbase
    have h := tendsto_finsetSum (s := Finset.univ) (fun j _ => hterm j)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hbound

/-- Sum constraint for a Poisson excursion count vector. -/
theorem sum_eq_of_mem_countExcursions {n : ℕ} {K : Fin (n + 1) → ℕ}
    (hK : K ∈ countExcursions (n + 1)) : ∑ i, K i = n := by
  have hsum : (stepWord K).sum = ((∑ i, K i : ℕ) : ℤ) - (n + 1) := by
    rw [stepWord, List.sum_ofFn, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_sum]
    simp
  have hsum' : (stepWord K).sum = -1 := hK.2.1
  omega

private theorem poissonExcursionLaw_countExcursions (n : ℕ) :
    poissonExcursionLaw n (countExcursions (n + 1)) = 1 := by
  have hne : (Measure.pi fun _ : Fin (n + 1) => poissonMeasure 1)
      (countExcursions (n + 1)) ≠ 0 := by
    rw [pi_countExcursions]
    simpa [Admissible, Measure.toPMF_toMeasure] using admissible_poissonOne n
  unfold poissonExcursionLaw
  rw [cond_apply (Set.to_countable _).measurableSet, Set.inter_self,
    ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]

/-- The deterministic grid discrepancy tends to zero in probability under the joint Poisson
excursion and discovery-clock law `primDiscoveryLaw`. -/
theorem tendsto_gridDFromKD_inProb {q : ℕ} {t : ℕ → ℝ} {T : ℝ}
    (ht0 : ∀ j ≤ q, 0 ≤ t j) (htT : ∀ j ≤ q, t j ≤ T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => primDiscoveryLaw n {x | ε ≤ gridDFromKD n x.1 x.2 t q})
      atTop (𝓝 0) := by
  classical
  let δ : ℝ := min (ε / 6) (ε / (6 * (T + 1)))
  have hT0 : 0 ≤ T := le_trans (ht0 0 (Nat.zero_le q)) (htT 0 (Nat.zero_le q))
  have hδ0 : 0 < δ := by
    have h1 : 0 < ε / 6 := by positivity
    have h2 : 0 < ε / (6 * (T + 1)) := by
      have hT1 : 0 < T + 1 := by linarith
      positivity
    exact lt_min h1 h2
  have h2δ : 2 * δ ≤ ε / 3 := by
    have hle : δ ≤ ε / 6 := min_le_left _ _
    linarith
  have h2Tδ : 2 * T * δ ≤ ε / 3 := by
    have hδ2 : δ ≤ ε / (6 * (T + 1)) := min_le_right _ _
    have hT1 : 0 < T + 1 := by linarith
    calc 2 * T * δ ≤ 2 * T * (ε / (6 * (T + 1))) := by gcongr
      _ = (T / (T + 1)) * (ε / 3) := by
            field_simp
            ring
      _ ≤ 1 * (ε / 3) := by
            gcongr
            exact (div_le_one hT1).mpr (by linarith)
      _ = ε / 3 := by ring
  let N₀ : ℕ := Nat.ceil ((6 * T ^ 2 / ε) ^ 2) + 1
  have hmiddle_small : ∀ n : ℕ, N₀ ≤ n →
      2 * T ^ 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) < ε / 3 := by
    intro n hn
    have hsqrtpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hNge : (6 * T ^ 2 / ε) ^ 2 < ((n + 1 : ℕ) : ℝ) := by
      have hceil : (6 * T ^ 2 / ε) ^ 2 ≤ (Nat.ceil ((6 * T ^ 2 / ε) ^ 2) : ℝ) := by
        exact_mod_cast Nat.le_ceil _
      have hN₀ : (Nat.ceil ((6 * T ^ 2 / ε) ^ 2) : ℝ) + 1 = (N₀ : ℝ) := by
        unfold N₀
        push_cast
        ring
      have h2 : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show N₀ ≤ n + 1 by omega)
      linarith
    have hsqrt_lt : 6 * T ^ 2 / ε < Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      have hnonneg : 0 ≤ 6 * T ^ 2 / ε := by positivity
      calc 6 * T ^ 2 / ε = Real.sqrt ((6 * T ^ 2 / ε) ^ 2) := (Real.sqrt_sq hnonneg).symm
        _ < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hNge
    have h1 : 2 * T ^ 2 < (ε / 3) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < ε / 3)
      have h2 : (ε / 3) * (6 * T ^ 2 / ε) = 2 * T ^ 2 := by field_simp; ring
      linarith
    exact (div_lt_iff₀ hsqrtpos).mpr h1
  have hbound : ∀ n : ℕ, N₀ ≤ n →
      primDiscoveryLaw n {x | ε ≤ gridDFromKD n x.1 x.2 t q} ≤
        poissonExcursionLaw n {K | δ ≤ walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ)} +
          (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
            {D | δ ≤ (Finset.univ.sup' Finset.univ_nonempty
              (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
                Real.sqrt ((n + 1 : ℕ) : ℝ)} := by
    intro n hn
    let PK := poissonExcursionLaw n
    let PD := Measure.pi fun _ : Fin n => expMeasure (clockRate n)
    let S : Set ((Fin (n + 1) → ℕ) × (Fin n → ℝ)) :=
      {x | ε ≤ gridDFromKD n x.1 x.2 t q}
    let C : Set ((Fin (n + 1) → ℕ) × (Fin n → ℝ)) :=
      countExcursions (n + 1) ×ˢ (Set.univ : Set (Fin n → ℝ))
    let Wbad : Set (Fin (n + 1) → ℕ) :=
      {K | δ ≤ walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ)}
    let Sbad : Set (Fin n → ℝ) :=
      {D | δ ≤ (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
          Real.sqrt ((n + 1 : ℕ) : ℝ)}
    have hlaw : primDiscoveryLaw n = PK.prod PD := prim_counts_discoveryClocks_law n
    have hC : (PK.prod PD) C = 1 := by
      rw [Measure.prod_prod, poissonExcursionLaw_countExcursions n, measure_univ, mul_one]
    have hCcompl : (PK.prod PD) Cᶜ = 0 := by
      have hCmeas : MeasurableSet C :=
        MeasurableSet.prod (Set.to_countable _).measurableSet MeasurableSet.univ
      rw [measure_compl hCmeas (measure_ne_top _ _), hC]
      simp
    have hsub : S ∩ C ⊆ (Wbad ×ˢ (Set.univ : Set (Fin n → ℝ))) ∪
        ((Set.univ : Set (Fin (n + 1) → ℕ)) ×ˢ Sbad) := by
      rintro ⟨K, D⟩ ⟨hx, hKC⟩
      have hKmem : K ∈ countExcursions (n + 1) := hKC.1
      have hx' : ε ≤ gridDFromKD n K D t q := hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hnot
      obtain ⟨hKnot, hDnot⟩ := hnot
      have hKnot' : ¬ δ ≤ walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) := by simpa [Wbad] using hKnot
      have hDnot' : ¬ δ ≤ (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
            Real.sqrt ((n + 1 : ℕ) : ℝ) := by simpa [Sbad] using hDnot
      have hKsum : ∑ i, K i = n := sum_eq_of_mem_countExcursions hKmem
      have hle := gridDFromKD_le K D t q ht0 htT hKsum
      have hWlt : walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) < δ := lt_of_not_ge hKnot'
      have hSlt : (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
            Real.sqrt ((n + 1 : ℕ) : ℝ) < δ := lt_of_not_ge hDnot'
      have h1 : (2 * Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
            Real.sqrt ((n + 1 : ℕ) : ℝ) < 2 * δ := by
        have h := mul_lt_mul_of_pos_left hSlt (by norm_num : (0 : ℝ) < 2)
        calc (2 * Finset.univ.sup' Finset.univ_nonempty
              (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
                Real.sqrt ((n + 1 : ℕ) : ℝ)
            = 2 * ((Finset.univ.sup' Finset.univ_nonempty
                (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
                  Real.sqrt ((n + 1 : ℕ) : ℝ)) := by ring
          _ < 2 * δ := h
      have h2 : 2 * T * walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ) ≤ 2 * T * δ := by
        calc 2 * T * walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ)
            = 2 * T * (walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ)) := by ring
          _ ≤ 2 * T * δ := by gcongr
      have hmid := hmiddle_small n hn
      have hneg : gridDFromKD n K D t q < ε := by linarith
      exact absurd hx' (not_le.mpr hneg)
    have hS_eq : (PK.prod PD) S = (PK.prod PD) (S ∩ C) := by
      apply le_antisymm
      · have hSsub : S ⊆ (S ∩ C) ∪ Cᶜ := by
          intro x hx
          by_cases hxC : x ∈ C
          · exact Or.inl ⟨hx, hxC⟩
          · exact Or.inr hxC
        calc (PK.prod PD) S
            ≤ (PK.prod PD) ((S ∩ C) ∪ Cᶜ) := measure_mono hSsub
          _ ≤ (PK.prod PD) (S ∩ C) + (PK.prod PD) Cᶜ := measure_union_le _ _
          _ = (PK.prod PD) (S ∩ C) := by rw [hCcompl, add_zero]
      · exact measure_mono Set.inter_subset_left
    calc primDiscoveryLaw n S
        = (PK.prod PD) S := by rw [hlaw]
      _ = (PK.prod PD) (S ∩ C) := hS_eq
      _ ≤ (PK.prod PD) (Wbad ×ˢ (Set.univ : Set (Fin n → ℝ)) ∪
            ((Set.univ : Set (Fin (n + 1) → ℕ)) ×ˢ Sbad)) := measure_mono hsub
      _ ≤ (PK.prod PD) (Wbad ×ˢ (Set.univ : Set (Fin n → ℝ))) +
            (PK.prod PD) ((Set.univ : Set (Fin (n + 1) → ℕ)) ×ˢ Sbad) := measure_union_le _ _
      _ = PK Wbad + PD Sbad := by
            rw [Measure.prod_prod, Measure.prod_prod]
            simp
  have hlimW : Tendsto (fun n : ℕ => poissonExcursionLaw n
      {K | δ ≤ walkSup (n + 1) K / ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0) := by
    have h := tendsto_poissonWalkSup_div (ε := δ) hδ0
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hlimD : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => expMeasure (clockRate n))
      {D | δ ≤ (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (q + 1) => clockDevSup n D (t j.1))) /
            Real.sqrt ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 0) :=
    tendsto_clockGridSup_div ht0 hδ0
  have hlimSum := by simpa using hlimW.add hlimD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimSum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  simpa only [Nat.cast_add, Nat.cast_one] using hbound n hn

/-! ## The discrepancy for the uniform Cayley tree clock -/

/-- A canonical positive injective clock field on `E n`, used off the full-measure set of good
clocks. -/
noncomputable def defaultClock (n : ℕ) : E n → ℝ := fun e => ((e.1.1 : ℕ) + 1 : ℝ)

theorem defaultClock_pos (n : ℕ) (e : E n) : 0 < defaultClock n e := by
  unfold defaultClock
  positivity

theorem defaultClock_injective (n : ℕ) : Function.Injective (defaultClock n) := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Fin.ext
  simp [defaultClock] at h
  omega

/-- The rooted tree clock built from a labelled tree with child orders and a clock field,
falling back to `defaultClock` off the good set. -/
noncomputable def rootedTreeClockAt {n : ℕ}
    (x : Σ T : LabelledTree (n + 1), ChildOrders T) (τ : E n → ℝ) : RootedTreeClock (V n) := by
  classical
  exact if h : τ ∈ Good n then rootedTreeClockGood x.1 τ h.1 h.2
    else rootedTreeClockGood x.1 (defaultClock n) (defaultClock_pos n) (defaultClock_injective n)

private theorem gridD_rootedTreeClockGood_eq {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) (τ : E n → ℝ)
    (hpos : ∀ e : E n, 0 < τ e) (hinj : Function.Injective τ) (t : ℕ → ℝ) (q : ℕ) :
    (rootedTreeClockGood T τ hpos hinj).gridD t q =
      gridDFromKD n (primCounts (rootedTreeClockGood T τ hpos hinj))
        (fun i : Fin n =>
          τ (discoveryEquiv T ord (rootedTreeClockGood T τ hpos hinj) rfl rfl i)) t q := by
  have h := gridD_eq_gridDFromKD T ord (rootedTreeClockGood T τ hpos hinj) rfl rfl t q
  rw [h]
  congr 1
  funext i
  have hne : (discoveryEquiv T ord (rootedTreeClockGood T τ hpos hinj) rfl rfl i).val ≠
      root n :=
    (discoveryEquiv T ord (rootedTreeClockGood T τ hpos hinj) rfl rfl i).2
  show primClockExtension τ
      ((discoveryEquiv T ord (rootedTreeClockGood T τ hpos hinj) rfl rfl i).val) =
    τ (discoveryEquiv T ord (rootedTreeClockGood T τ hpos hinj) rfl rfl i)
  unfold primClockExtension
  rw [dite_eq_right hne]

private theorem gridD_rootedTreeClockAt_eq (n : ℕ)
    (x : Σ T : LabelledTree (n + 1), ChildOrders T) {τ : E n → ℝ} (hτ : τ ∈ Good n)
    (t : ℕ → ℝ) (q : ℕ) :
    (rootedTreeClockAt x τ).gridD t q =
      gridDFromKD n (primDiscoveryAt x.1 x.2 τ).1 (primDiscoveryAt x.1 x.2 τ).2 t q := by
  unfold rootedTreeClockAt
  rw [dite_eq_left hτ]
  rw [gridD_rootedTreeClockGood_eq x.1 x.2 τ hτ.1 hτ.2 t q]
  rw [primDiscoveryAt_of_mem_Good x.1 x.2 τ hτ]

private theorem measurable_prod_countable {α β γ : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun z : α × β => f z.1 z.2) := by
  intro s hs
  have hpre : (fun z : α × β => f z.1 z.2) ⁻¹' s = ⋃ a : α, {a} ×ˢ (f a ⁻¹' s) := by
    ext z
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hf a hs)

private theorem measurable_gridDFromKD_fixed (n : ℕ) (K : Fin (n + 1) → ℕ) (t : ℕ → ℝ) (q : ℕ) :
    Measurable (fun D : Fin n → ℝ => gridDFromKD n K D t q) := by
  classical
  have hslot : ∀ a b : ℕ, ∀ s : ℝ, Measurable (fun D : Fin n → ℝ =>
      (slotCount (n + 1) D a b s : ℝ)) := by
    intro a b s
    have heq : (fun D : Fin n → ℝ => (slotCount (n + 1) D a b s : ℝ)) =
        fun D => ∑ i : Fin n, (if a ≤ i.1 ∧ i.1 < b ∧ D i ≤ s then (1 : ℝ) else 0) := by
      funext D
      unfold slotCount
      rw [Finset.natCast_card_filter]
      simp
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hm : Measurable (fun D : Fin n → ℝ => D i) := measurable_pi_apply i
    by_cases hab : a ≤ i.1 ∧ i.1 < b
    · simp only [hab, true_and]
      exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const
    · have hfun : (fun D : Fin n → ℝ =>
          (if a ≤ i.1 ∧ i.1 < b ∧ D i ≤ s then (1 : ℝ) else 0)) = fun _ => (0 : ℝ) := by
        funext D
        have hnot : ¬ (a ≤ i.1 ∧ i.1 < b ∧ D i ≤ s) := fun h => hab ⟨h.1, h.2.1⟩
        simp [hnot]
      rw [hfun]
      exact measurable_const
  have hfun : (fun D : Fin n → ℝ => gridDFromKD n K D t q) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun idx : Fin (q + 1) × Fin (Fintype.card (V n) + 1) × Fin (Fintype.card (V n) + 1) =>
          fun D : Fin n → ℝ =>
            |(slotCount (n + 1) D (blockStartK K idx.2.1.1) (blockStartK K idx.2.2.1) (t idx.1.1) : ℝ) /
                Real.sqrt ((n + 1 : ℕ) : ℝ) -
              t idx.1.1 * ((idx.2.2.1 - idx.2.1.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)|) := by
    funext D
    unfold gridDFromKD gridValKD
    exact (Finset.sup'_apply Finset.univ_nonempty
      (fun idx : Fin (q + 1) × Fin (Fintype.card (V n) + 1) × Fin (Fintype.card (V n) + 1) =>
        fun D : Fin n → ℝ =>
          |(slotCount (n + 1) D (blockStartK K idx.2.1.1) (blockStartK K idx.2.2.1) (t idx.1.1) : ℝ) /
              Real.sqrt ((n + 1 : ℕ) : ℝ) -
            t idx.1.1 * ((idx.2.2.1 - idx.2.1.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)|) D).symm
  rw [hfun]
  refine Finset.measurable_sup' Finset.univ_nonempty ?_
  intro idx _
  have h1 := (hslot (blockStartK K idx.2.1.1) (blockStartK K idx.2.2.1) (t idx.1.1)).div_const
    (Real.sqrt ((n + 1 : ℕ) : ℝ))
  have h2 : Measurable (fun _ : Fin n → ℝ =>
      t idx.1.1 * ((idx.2.2.1 - idx.2.1.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    measurable_const
  exact continuous_abs.measurable.comp (h1.sub h2)

private theorem measurable_gridDFromKD_pair (n : ℕ) (t : ℕ → ℝ) (q : ℕ) :
    Measurable (fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => gridDFromKD n x.1 x.2 t q) :=
  measurable_prod_countable (fun K => measurable_gridDFromKD_fixed n K t q)

private theorem measurable_primDiscoveryAt_pair (n : ℕ) :
    Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      primDiscoveryAt z.1.1 z.1.2 z.2) := by
  classical
  let enc := fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
    encodingAt z.1.1 z.1.2 z.2
  have henc : Measurable enc := measurable_encoding_pair
  have hfst : Measurable (fun z => (enc z).1) :=
    (measurable_of_countable (fun p : (Fin (n + 1) → ℕ) × (Fin n ≃ E n) => p.1)).comp henc
  have hsnd : Measurable (fun z => (enc z).2) :=
    (measurable_of_countable (fun p : (Fin (n + 1) → ℕ) × (Fin n ≃ E n) => p.2)).comp henc
  have hcoord : ∀ i : Fin n, Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) ×
      (E n → ℝ) => z.2 ((enc z).2 i)) := by
    intro i
    have hsnd_fun : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) ×
        (E n → ℝ) => ((enc z).2 : Fin n → E n)) :=
      (measurable_of_countable (fun p : (Fin (n + 1) → ℕ) × (Fin n ≃ E n) =>
        (p.2 : Fin n → E n))).comp henc
    have hi : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) ×
        (E n → ℝ) => (enc z).2 i) :=
      (measurable_pi_apply (X := fun _ : Fin n => E n) i).comp hsnd_fun
    have heq : (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
          z.2 ((enc z).2 i)) =
        fun z => ∑ e : E n, (if (enc z).2 i = e then z.2 e else 0) := by
      funext z
      rw [Finset.sum_eq_single ((enc z).2 i)]
      · simp
      · intro e _ hne
        have hne' : (enc z).2 i ≠ e := fun h => hne h.symm
        simp [hne']
      · simp
    rw [heq]
    refine Finset.measurable_sum _ fun e _ => ?_
    exact Measurable.ite (measurableSet_eq_fun hi measurable_const)
      ((measurable_pi_apply (X := fun _ : E n => ℝ) e).comp measurable_snd) measurable_const
  have hpair : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      ((enc z).1, fun i : Fin n => z.2 ((enc z).2 i))) := by
    refine Measurable.prodMk hfst ?_
    exact measurable_pi_iff.mpr hcoord
  change Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
    ((enc z).1, fun i : Fin n => z.2 ((enc z).2 i)))
  exact hpair

/-- **Uniform clock estimate for the uniform Cayley tree clock.** The deterministic discrepancy
`gridD` tends to zero in probability under the law of a uniform labelled Cayley tree with
independent exponential clocks of rate `1 / √(n + 1)`. -/
theorem tendsto_gridD_source_inProb {q : ℕ} {t : ℕ → ℝ} {T : ℝ}
    (ht0 : ∀ j ≤ q, 0 ≤ t j) (htT : ∀ j ≤ q, t j ≤ T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
        (fun z => (rootedTreeClockAt z.1 z.2).gridD t q)) {x | ε ≤ x}) atTop (𝓝 0) := by
  classical
  have hmap : ∀ n : ℕ,
      (((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
        (fun z => (rootedTreeClockAt z.1 z.2).gridD t q)) =
      (((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
        (fun z => gridDFromKD n (primDiscoveryAt z.1.1 z.1.2 z.2).1
          (primDiscoveryAt z.1.1 z.1.2 z.2).2 t q)) := by
    intro n
    let src := (treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))
    have hc : clockLaw (E := E n) (clockRate n) (Good n) = 1 := by
      have hae : ∀ᵐ τ ∂(clockLaw (E := E n) (clockRate n)), τ ∈ Good n := by
        filter_upwards [ae_clock_pos (E := E n) (clockRate_pos n),
          ae_clock_injective (E := E n) (clockRate_pos n)] with τ hpos hinj
        exact ⟨hpos, hinj⟩
      exact ((ae_mem_iff_measure_eq (measurableSet_Good n).nullMeasurableSet).mp hae).trans
        measure_univ
    have hG : src {z | z.2 ∈ Good n} = 1 := by
      have hset : {z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) |
          z.2 ∈ Good n} = (Set.univ : Set (Σ T : LabelledTree (n + 1), ChildOrders T)) ×ˢ
            Good n := by
        ext z
        simp
      unfold src
      rw [hset, Measure.prod_prod, measure_univ, hc, one_mul]
    have hGae : ∀ᵐ z ∂src, z.2 ∈ Good n := by
      have hmeas : MeasurableSet {z : (Σ T : LabelledTree (n + 1), ChildOrders T) ×
          (E n → ℝ) | z.2 ∈ Good n} := (measurableSet_Good n).preimage measurable_snd
      have h : src {z | z.2 ∈ Good n} = src Set.univ := by
        rw [hG, measure_univ]
      have := (ae_mem_iff_measure_eq hmeas.nullMeasurableSet).mpr h
      simpa using this
    apply Measure.map_congr
    filter_upwards [hGae] with z hz
    exact gridD_rootedTreeClockAt_eq n z.1 hz t q
  have hmap' : ∀ n : ℕ,
      (((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
        (fun z => gridDFromKD n (primDiscoveryAt z.1.1 z.1.2 z.2).1
          (primDiscoveryAt z.1.1 z.1.2 z.2).2 t q)) =
      (primDiscoveryLaw n).map (fun x => gridDFromKD n x.1 x.2 t q) := by
    intro n
    unfold primDiscoveryLaw
    rw [Measure.map_map (measurable_gridDFromKD_pair n t q) (measurable_primDiscoveryAt_pair n)]
    rfl
  have heq : ∀ n : ℕ,
      (((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
        (fun z => (rootedTreeClockAt z.1 z.2).gridD t q)) =
      (primDiscoveryLaw n).map (fun x => gridDFromKD n x.1 x.2 t q) :=
    fun n => by rw [hmap n, hmap' n]
  simp_rw [heq]
  have hfun : (fun n : ℕ => (primDiscoveryLaw n).map
      (fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => gridDFromKD n x.1 x.2 t q) {x | ε ≤ x}) =
      fun n : ℕ => primDiscoveryLaw n {x | ε ≤ gridDFromKD n x.1 x.2 t q} := by
    funext n
    rw [Measure.map_apply (f := fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => gridDFromKD n x.1 x.2 t q)
      (measurable_gridDFromKD_pair n t q) (by exact measurableSet_Ici)]
    rfl
  rw [hfun]
  exact tendsto_gridDFromKD_inProb ht0 htT hε

end

end PrimClockCount
end AdditiveCoalescentCoupling
