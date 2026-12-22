/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.PrimDiscovery
public import BGW.Combinatorics.PoissonCayley
public import BGW.Combinatorics.PoissonCayleyAuxBorel
public import BGW.LocallyFinite.ExcursionLaw
public import BGW.Fragmentation.CayleyCutCompensatorAuxClock
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Law of Prim child counts and discovery clocks

This module states and proves the joint law of the Prim child-count vector `K` and the vector `D`
of edge clocks in discovery order for a uniform labelled Cayley tree on `Fin (n + 1)`, rooted at
`0`, with independent inverse-factorial child orders and independent exponential edge clocks of
rate `1 / √(n + 1)`.

The first step is the finite encoding identity at a fixed good clock field: the pushforward of the
uniform tree and uniform child orders under `(K, discovery permutation)` is the Poisson(1)
excursion law on `n + 1` coordinates, independent of the uniform permutation. The second step
integrates over the clock field and uses permutation invariance of i.i.d. exponential laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace AdditiveCoalescentCoupling
namespace PrimDiscoveryLaw

open AdditiveCoalescentCoupling.Prim
open AdditiveCoalescentCoupling.PrimDiscovery
open BGW
open BGW.Combinatorics
open BGW.Combinatorics.PoissonCayleyAux
open BGW.Fragmentation.CayleyCutCompensatorAuxClock
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

variable {n : ℕ}

/-! ### Measurable structures on the finite auxiliary spaces -/

/-- Discrete measurable structure on the child-order space. -/
instance primDiscoveryLawChildOrdersMeasurableSpace (T : LabelledTree (n + 1)) :
    MeasurableSpace (ChildOrders T) := ⊤

/-- Singleton measurability on the child-order space. -/
instance primDiscoveryLawChildOrdersMeasurableSingletonClass (T : LabelledTree (n + 1)) :
    MeasurableSingletonClass (ChildOrders T) := ⟨fun _ => trivial⟩

/-- Discrete measurable structure on a labelled tree together with a child order. -/
instance primDiscoveryLawTreeOrderMeasurableSpace (n : ℕ) :
    MeasurableSpace (Σ T : LabelledTree (n + 1), ChildOrders T) := ⊤

/-- Singleton measurability on labelled trees together with a child order. -/
instance primDiscoveryLawTreeOrderMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Σ T : LabelledTree (n + 1), ChildOrders T) :=
  ⟨fun _ => trivial⟩

/-- Discrete measurable structure on permutations of the nonroot labels. -/
instance primDiscoveryLawPermMeasurableSpace (n : ℕ) :
    MeasurableSpace (Fin n ≃ E n) := ⊤

/-- Singleton measurability on permutations of the nonroot labels. -/
instance primDiscoveryLawPermMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Fin n ≃ E n) := ⟨fun _ => trivial⟩

/-! ### The clock rate and good clock fields -/

/-- The exponential clock rate `1 / √(n + 1)`. -/
noncomputable def clockRate (n : ℕ) : ℝ := 1 / Real.sqrt (n + 1)

theorem clockRate_pos (n : ℕ) : 0 < clockRate n := by
  unfold clockRate
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- A clock field on the nonroot labels is good when all its values are positive and distinct. -/
def Good (n : ℕ) : Set (E n → ℝ) :=
  {τ | (∀ e : E n, 0 < τ e) ∧ Function.Injective τ}

theorem measurableSet_Good (n : ℕ) : MeasurableSet (Good n) := by
  classical
  have hpos : MeasurableSet {τ : E n → ℝ | ∀ e : E n, 0 < τ e} := by
    have h : {τ : E n → ℝ | ∀ e : E n, 0 < τ e} =
        ⋂ e : E n, {τ : E n → ℝ | 0 < τ e} := by
      ext τ
      simp
    rw [h]
    exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (measurable_pi_apply e)
  have hinj : MeasurableSet {τ : E n → ℝ | Function.Injective τ} := by
    have h : {τ : E n → ℝ | Function.Injective τ} =
        Set.iInter (fun e : E n => Set.iInter (fun f : E n =>
          {τ : E n → ℝ | e ≠ f → τ e ≠ τ f})) := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hτ e f hef hτeq
        exact hef (hτ hτeq)
      · intro hτ e f hτeq
        by_contra hef
        exact hτ e f hef hτeq
    rw [h]
    refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun f => ?_
    by_cases hef : e = f
    · have : {τ : E n → ℝ | e ≠ f → τ e ≠ τ f} = Set.univ := by simp [hef]
      rw [this]
      exact MeasurableSet.univ
    · have : {τ : E n → ℝ | e ≠ f → τ e ≠ τ f} = {τ : E n → ℝ | τ e ≠ τ f} := by
        ext τ
        simp [hef]
      rw [this]
      exact (measurableSet_eq_fun (measurable_pi_apply e) (measurable_pi_apply f)).compl
  exact hpos.inter hinj

/-- Extend a clock field on nonroot labels to all vertices by putting a strictly larger clock at
the root. The root clock does not affect the Prim exploration, but keeps the extension positive
and injective. -/
noncomputable def primClockExtension (τ : E n → ℝ) : V n → ℝ :=
  fun v => if h : v = root n then (∑ e : E n, τ e) + 1 else τ ⟨v, h⟩

theorem primClockExtension_pos (τ : E n → ℝ) (hpos : ∀ e : E n, 0 < τ e) :
    ∀ v : V n, 0 < primClockExtension τ v := by
  intro v
  by_cases hv : v = root n
  · simp [primClockExtension, hv]
    have hsum : 0 ≤ ∑ e : E n, τ e := Finset.sum_nonneg (fun e _ => (hpos e).le)
    linarith
  · simp [primClockExtension, hv]
    exact hpos ⟨v, hv⟩

theorem mem_range_lt_rootClock (τ : E n → ℝ) (hpos : ∀ e : E n, 0 < τ e) (e : E n) :
    τ e < (∑ e' : E n, τ e') + 1 := by
  have hle : τ e ≤ ∑ e' : E n, τ e' :=
    Finset.single_le_sum (fun e' _ => (hpos e').le) (Finset.mem_univ e)
  linarith

theorem primClockExtension_injective (τ : E n → ℝ) (hpos : ∀ e : E n, 0 < τ e)
    (hinj : Function.Injective τ) : Function.Injective (primClockExtension τ) := by
  intro u v h
  by_cases hu : u = root n <;> by_cases hv : v = root n
  · rw [hu, hv]
  · exfalso
    have h' : primClockExtension τ u = (∑ e : E n, τ e) + 1 := by simp [primClockExtension, hu]
    have h'' : primClockExtension τ v = τ ⟨v, hv⟩ := by simp [primClockExtension, hv]
    rw [h', h''] at h
    have := mem_range_lt_rootClock τ hpos ⟨v, hv⟩
    linarith
  · exfalso
    have h' : primClockExtension τ u = τ ⟨u, hu⟩ := by simp [primClockExtension, hu]
    have h'' : primClockExtension τ v = (∑ e : E n, τ e) + 1 := by simp [primClockExtension, hv]
    rw [h', h''] at h
    have := mem_range_lt_rootClock τ hpos ⟨u, hu⟩
    linarith
  · simp [primClockExtension, hu, hv] at h
    exact congrArg Subtype.val (hinj h)

/-- The rooted tree clock associated with a labelled tree and a good clock field. -/
noncomputable def rootedTreeClockGood (T : LabelledTree (n + 1)) (τ : E n → ℝ)
    (hpos : ∀ e : E n, 0 < τ e) (hinj : Function.Injective τ) :
    RootedTreeClock (V n) :=
  treeRootedClock T (primClockExtension τ)
    (fun v _ => primClockExtension_pos τ hpos v)
    (primClockExtension_injective τ hpos hinj)

/-- A default permutation `Fin n ≃ E n`, used off the full-measure set of good clocks. -/
noncomputable def eEquivFin (n : ℕ) : E n ≃ Fin n where
  toFun e := ⟨e.1.1 - 1, by
    have hne : e.1.1 ≠ 0 := by
      intro h
      exact e.2 (Fin.ext h)
    have hlt := e.1.isLt
    omega⟩
  invFun i := ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, by
    simp [root]⟩
  left_inv e := by
    apply Subtype.ext
    apply Fin.ext
    simp
    have hne : e.1.1 ≠ 0 := by
      intro h
      exact e.2 (Fin.ext h)
    omega
  right_inv i := by
    apply Fin.ext
    simp

noncomputable def defaultPerm (n : ℕ) : Fin n ≃ E n := (eEquivFin n).symm

theorem card_E (n : ℕ) : Fintype.card (E n) = n := by
  rw [Fintype.card_congr (eEquivFin n), Fintype.card_fin]

theorem card_perm_E (n : ℕ) : Fintype.card (Fin n ≃ E n) = n.factorial := by
  rw [Fintype.card_equiv (defaultPerm n), Fintype.card_fin]

/-! ### Clock order determines the Prim exploration -/

private theorem treeRootedClock_parent (T : LabelledTree (n + 1)) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk) :
    (treeRootedClock T clk hpos hinj).parent = treeParent T := rfl

private theorem treeRootedClock_root (T : LabelledTree (n + 1)) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk) :
    (treeRootedClock T clk hpos hinj).root = root n := rfl

private theorem primStep_eq_of_clockOrderIff
    (T : LabelledTree (n + 1)) {clk₁ clk₂ : V n → ℝ}
    (hpos₁ : ∀ v : V n, v ≠ root n → 0 < clk₁ v)
    (hpos₂ : ∀ v : V n, v ≠ root n → 0 < clk₂ v)
    (hinj₁ : Function.Injective clk₁) (hinj₂ : Function.Injective clk₂)
    (hord : ∀ u v : V n, clk₁ u < clk₁ v ↔ clk₂ u < clk₂ v)
    (l : List (V n)) :
    (treeRootedClock T clk₁ hpos₁ hinj₁).primStep l =
      (treeRootedClock T clk₂ hpos₂ hinj₂).primStep l := by
  let R₁ := treeRootedClock T clk₁ hpos₁ hinj₁
  let R₂ := treeRootedClock T clk₂ hpos₂ hinj₂
  have hfront : R₁.frontier l.toFinset = R₂.frontier l.toFinset := by
    ext v
    simp [RootedTreeClock.mem_frontier_iff, R₁, R₂, treeRootedClock_parent]
  by_cases hne : (R₁.frontier l.toFinset).Nonempty
  · have hne₂ : (R₂.frontier l.toFinset).Nonempty := by rwa [← hfront]
    rw [R₁.primStep_eq_append_of_nonempty hne, R₂.primStep_eq_append_of_nonempty hne₂]
    have hv_eq : R₁.maxClockVertex (R₁.frontier l.toFinset) hne =
        R₂.maxClockVertex (R₂.frontier l.toFinset) hne₂ := by
      let v := R₁.maxClockVertex (R₁.frontier l.toFinset) hne
      have hmem : v ∈ R₂.frontier l.toFinset := by
        rw [← hfront]
        exact R₁.maxClockVertex_mem hne
      have hmax : ∀ w ∈ R₂.frontier l.toFinset, R₂.clock w ≤ R₂.clock v := by
        intro w hw
        rw [← hfront] at hw
        have hle := R₁.clock_le_maxClockVertex hne hw
        exact le_of_not_gt fun hgt => not_lt_of_ge hle ((hord v w).mpr hgt)
      exact R₂.maxClockVertex_eq_of_mem_of_max hne₂ hmem hmax
    rw [hv_eq]
  · have hne₂ : ¬ (R₂.frontier l.toFinset).Nonempty := by rwa [← hfront]
    rw [R₁.primStep_eq_self_of_empty hne, R₂.primStep_eq_self_of_empty hne₂]

theorem primAux_eq_of_clockOrderIff
    (T : LabelledTree (n + 1)) {clk₁ clk₂ : V n → ℝ}
    (hpos₁ : ∀ v : V n, v ≠ root n → 0 < clk₁ v)
    (hpos₂ : ∀ v : V n, v ≠ root n → 0 < clk₂ v)
    (hinj₁ : Function.Injective clk₁) (hinj₂ : Function.Injective clk₂)
    (hord : ∀ u v : V n, clk₁ u < clk₁ v ↔ clk₂ u < clk₂ v) :
    let R₁ := treeRootedClock T clk₁ hpos₁ hinj₁
    let R₂ := treeRootedClock T clk₂ hpos₂ hinj₂
    ∀ k, R₁.primAux k = R₂.primAux k := by
  intro R₁ R₂ k
  induction k with
  | zero => simp [RootedTreeClock.primAux_zero, treeRootedClock_root, R₁, R₂]
  | succ k ih =>
    rw [R₁.primAux_succ, R₂.primAux_succ, ih]
    exact primStep_eq_of_clockOrderIff T hpos₁ hpos₂ hinj₁ hinj₂ hord (R₂.primAux k)

theorem primList_eq_of_clockOrderIff
    (T : LabelledTree (n + 1)) {clk₁ clk₂ : V n → ℝ}
    (hpos₁ : ∀ v : V n, v ≠ root n → 0 < clk₁ v)
    (hpos₂ : ∀ v : V n, v ≠ root n → 0 < clk₂ v)
    (hinj₁ : Function.Injective clk₁) (hinj₂ : Function.Injective clk₂)
    (hord : ∀ u v : V n, clk₁ u < clk₁ v ↔ clk₂ u < clk₂ v) :
    (treeRootedClock T clk₁ hpos₁ hinj₁).primList =
      (treeRootedClock T clk₂ hpos₂ hinj₂).primList := by
  exact primAux_eq_of_clockOrderIff T hpos₁ hpos₂ hinj₁ hinj₂ hord (Fintype.card (V n))

private theorem childCount_treeRootedClock_eq
    (T : LabelledTree (n + 1)) {clk₁ clk₂ : V n → ℝ}
    (hpos₁ : ∀ v : V n, v ≠ root n → 0 < clk₁ v)
    (hpos₂ : ∀ v : V n, v ≠ root n → 0 < clk₂ v)
    (hinj₁ : Function.Injective clk₁) (hinj₂ : Function.Injective clk₂) (w : V n) :
    (treeRootedClock T clk₁ hpos₁ hinj₁).childCount w =
      (treeRootedClock T clk₂ hpos₂ hinj₂).childCount w := by
  simp [RootedTreeClock.childCount, RootedTreeClock.childFinset, treeRootedClock]
  rfl

theorem primCounts_eq_of_clockOrderIff
    (T : LabelledTree (n + 1)) {clk₁ clk₂ : V n → ℝ}
    (hpos₁ : ∀ v : V n, v ≠ root n → 0 < clk₁ v)
    (hpos₂ : ∀ v : V n, v ≠ root n → 0 < clk₂ v)
    (hinj₁ : Function.Injective clk₁) (hinj₂ : Function.Injective clk₂)
    (hord : ∀ u v : V n, clk₁ u < clk₁ v ↔ clk₂ u < clk₂ v) :
    primCounts (treeRootedClock T clk₁ hpos₁ hinj₁) =
      primCounts (treeRootedClock T clk₂ hpos₂ hinj₂) := by
  let R₁ := treeRootedClock T clk₁ hpos₁ hinj₁
  let R₂ := treeRootedClock T clk₂ hpos₂ hinj₂
  have hlist : R₁.primList = R₂.primList :=
    primList_eq_of_clockOrderIff T hpos₁ hpos₂ hinj₁ hinj₂ hord
  funext i
  have hv : primVertexFin R₁ i = primVertexFin R₂ i := by
    simp [primVertexFin, RootedTreeClock.primVertex, hlist]
  change R₁.childCount (primVertexFin R₁ i) = R₂.childCount (primVertexFin R₂ i)
  rw [hv]
  exact childCount_treeRootedClock_eq T hpos₁ hpos₂ hinj₁ hinj₂ (primVertexFin R₂ i)

theorem discoveryList_eq_of_primList_eq
    (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    {R₁ R₂ : RootedTreeClock (V n)} (hlist : R₁.primList = R₂.primList) :
    discoveryList T ord R₁ = discoveryList T ord R₂ := by
  simp [discoveryList, hlist]

theorem discoveryEquiv_eq_of_clockOrderIff
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) {clk₁ clk₂ : V n → ℝ}
    (hpos₁ : ∀ v : V n, v ≠ root n → 0 < clk₁ v)
    (hpos₂ : ∀ v : V n, v ≠ root n → 0 < clk₂ v)
    (hinj₁ : Function.Injective clk₁) (hinj₂ : Function.Injective clk₂)
    (hord : ∀ u v : V n, clk₁ u < clk₁ v ↔ clk₂ u < clk₂ v) :
    discoveryEquiv T ord (treeRootedClock T clk₁ hpos₁ hinj₁) rfl rfl =
      discoveryEquiv T ord (treeRootedClock T clk₂ hpos₂ hinj₂) rfl rfl := by
  let R₁ := treeRootedClock T clk₁ hpos₁ hinj₁
  let R₂ := treeRootedClock T clk₂ hpos₂ hinj₂
  have hlist : R₁.primList = R₂.primList :=
    primList_eq_of_clockOrderIff T hpos₁ hpos₂ hinj₁ hinj₂ hord
  have hdisc : discoveryList T ord R₁ = discoveryList T ord R₂ :=
    discoveryList_eq_of_primList_eq T ord hlist
  apply Equiv.ext
  intro i
  apply Subtype.ext
  have hlen₁ : i.1 < (discoveryList T ord R₁).length := by
    rw [discoveryList_length T ord R₁ rfl rfl]; exact i.2
  have hlen₂ : i.1 < (discoveryList T ord R₂).length := by
    rw [discoveryList_length T ord R₂ rfl rfl]; exact i.2
  have hget : (discoveryList T ord R₁)[i.1]? = (discoveryList T ord R₂)[i.1]? := by
    rw [hdisc]
  rw [List.getElem?_eq_getElem hlen₁, List.getElem?_eq_getElem hlen₂] at hget
  exact Option.some.inj hget

/-! ### Finite measures entering the law -/

/-- Uniform law on the child orders of a fixed labelled tree. -/
noncomputable def childOrderLaw (T : LabelledTree (n + 1)) : Measure (ChildOrders T) :=
  Measure.uniformOfFinset Finset.univ

/-- The law of a uniform Cayley tree together with independent uniform child orders. -/
noncomputable def treeChildOrderLaw (n : ℕ) :
    Measure (Σ T : LabelledTree (n + 1), ChildOrders T) :=
  ∑ T : LabelledTree (n + 1),
    ((Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹) •
      (childOrderLaw T).map (fun ord => (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T))

/-- The Poisson(1) excursion law on `n + 1` coordinates. -/
noncomputable def poissonExcursionLaw (n : ℕ) : Measure (Fin (n + 1) → ℕ) :=
  (Measure.pi fun _ : Fin (n + 1) => poissonMeasure 1)[|countExcursions (n + 1)]

/-- The uniform law on permutations of the nonroot labels. -/
noncomputable def uniformPermLaw (n : ℕ) : Measure (Fin n ≃ E n) :=
  Measure.uniformOfFinset Finset.univ

theorem treeChildOrderLaw_apply_singleton (x : Σ T : LabelledTree (n + 1), ChildOrders T) :
    treeChildOrderLaw n {x} =
      (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ *
        (Fintype.card (ChildOrders x.1) : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨T0, ord0⟩ := x
  unfold treeChildOrderLaw
  rw [Measure.finsetSum_apply, Finset.sum_eq_single T0]
  · rw [Measure.smul_apply, smul_eq_mul]
    congr 1
    rw [Measure.map_apply measurable_from_top (measurableSet_singleton _)]
    have hpre : (fun ord : ChildOrders T0 =>
        (⟨T0, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)) ⁻¹'
        {(⟨T0, ord0⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)} = {ord0} := by
      ext ord
      simp [Sigma.ext_iff]
    rw [hpre, childOrderLaw,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ord0), Finset.card_univ]
  · intro T _ hT
    rw [Measure.smul_apply, smul_eq_mul]
    have h0 : (childOrderLaw T).map (fun ord : ChildOrders T =>
        (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T))
        {(⟨T0, ord0⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)} = 0 := by
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton _)]
      have hpre : (fun ord : ChildOrders T =>
          (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)) ⁻¹'
          {(⟨T0, ord0⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)} = ∅ := by
        ext ord
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hT (Sigma.mk.inj h).1
      rw [hpre, measure_empty]
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ T0) h

theorem uniformCayleyLaw_singleton (T : LabelledTree (n + 1)) :
    BGW.Combinatorics.CayleyPairDistance.uniformCayleyLaw (n + 1) {T} =
      (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ := by
  rw [BGW.Combinatorics.CayleyPairDistance.uniformCayleyLaw,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ T), Finset.card_univ]

/-- The tree and child-order law is the uniform Cayley law on `LabelledTree (n + 1)` bound with
the uniform law on child orders. -/
theorem treeChildOrderLaw_eq_uniformCayleyLaw :
    treeChildOrderLaw n =
      (BGW.Combinatorics.CayleyPairDistance.uniformCayleyLaw (n + 1)).bind
        (fun T : LabelledTree (n + 1) =>
          (childOrderLaw T).map (fun ord =>
            (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T))) := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨T0, ord0⟩
  rw [treeChildOrderLaw_apply_singleton]
  rw [Measure.bind_apply (measurableSet_singleton _) measurable_from_top.aemeasurable]
  have hker : ∀ T : LabelledTree (n + 1),
      (childOrderLaw T).map (fun ord =>
        (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T))
        {(⟨T0, ord0⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)} =
        if T = T0 then (Fintype.card (ChildOrders T0) : ℝ≥0∞)⁻¹ else 0 := by
    intro T
    by_cases hT : T = T0
    · subst hT
      rw [ite_eq_left rfl]
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton _)]
      have hpre : (fun ord : ChildOrders T =>
          (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)) ⁻¹'
          {(⟨T, ord0⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)} = {ord0} := by
        ext ord
        simp [Sigma.ext_iff]
      rw [hpre, childOrderLaw,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ord0),
        Finset.card_univ]
    · rw [ite_eq_right hT]
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton _)]
      have hpre : (fun ord : ChildOrders T =>
          (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)) ⁻¹'
          {(⟨T0, ord0⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)} = ∅ := by
        ext ord
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hT (Sigma.mk.inj h).1
      rw [hpre, measure_empty]
  simp_rw [hker]
  rw [BGW.Combinatorics.CayleyPairDistance.uniformCayleyLaw, Measure.uniformOfFinset]
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  rw [Finset.sum_eq_single T0]
  · simp
  · intro T _ hT
    simp [ite_eq_right hT]
  · intro h
    exact absurd (Finset.mem_univ T0) h

theorem nonempty_childOrders (T : LabelledTree (n + 1)) : Nonempty (ChildOrders T) := by
  classical
  refine ⟨fun v => Fintype.equivFinOfCardEq ?_⟩
  simp [childrenCount]

theorem card_labelledTree_pos (n : ℕ) :
    0 < Fintype.card (LabelledTree (n + 1)) := by
  rw [card_labelledTree (by omega)]
  exact pow_pos (Nat.succ_pos n) _

private theorem uniformOfFinset_univ_apply_univ {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (hpos : 0 < Fintype.card α) :
    (Measure.uniformOfFinset (Finset.univ : Finset α)) Set.univ = 1 := by
  rw [Measure.uniformOfFinset_apply]
  have hcard : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hpos.ne'
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

instance primDiscoveryLawChildOrderIsProbabilityMeasure (T : LabelledTree (n + 1)) :
    IsProbabilityMeasure (childOrderLaw T) := by
  classical
  exact ⟨uniformOfFinset_univ_apply_univ
    (Fintype.card_pos_iff.mpr (nonempty_childOrders T))⟩

instance primDiscoveryLawUniformPermIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformPermLaw n) := by
  classical
  exact ⟨uniformOfFinset_univ_apply_univ
    (Fintype.card_pos_iff.mpr ⟨defaultPerm n⟩)⟩

instance primDiscoveryLawTreeChildOrderIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (treeChildOrderLaw n) := by
  classical
  refine ⟨?_⟩
  unfold treeChildOrderLaw
  rw [Measure.finsetSum_apply]
  have hcard : (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_labelledTree_pos n).ne'
  have hne_top : (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hterm : ∀ T : LabelledTree (n + 1),
      (((((Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹) •
        ((childOrderLaw T).map (fun ord =>
          (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)))) Set.univ)) =
        (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ := by
    intro T
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_from_top MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hcard hne_top

private theorem sum_wt_size_mul_pred (n : ℕ) :
    (∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1) * (n.factorial : ℝ) =
      (((n + 1) ^ (n - 1) : ℕ) : ℝ) := by
  have h := sum_wt_size_mul (n + 1) (by omega)
  rw [show n + 1 - 1 = n by omega] at h
  have h' : (∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1) *
      (((n + 1).factorial : ℕ) : ℝ) = (((n + 1) ^ n : ℕ) : ℝ) := by
    simpa using h
  have hfac : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hpow : (((n + 1) ^ n : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (((n + 1) ^ (n - 1) : ℕ) : ℝ) := by
    rcases n with _ | n
    · simp
    · rw [show n + 1 - 1 = n by omega, pow_succ]
      push_cast
      ring
  have hcancel : ((∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1) * (n.factorial : ℝ)) *
      ((n + 1 : ℕ) : ℝ) = (((n + 1) ^ (n - 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    calc
      ((∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1) * (n.factorial : ℝ)) *
          ((n + 1 : ℕ) : ℝ)
          = (∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1) *
              (((n + 1).factorial : ℕ) : ℝ) := by rw [hfac]; ring
      _ = (((n + 1) ^ n : ℕ) : ℝ) := h' 
      _ = (((n + 1) ^ (n - 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by rw [hpow]; ring
  exact mul_right_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) hcancel

private theorem pi_countExcursions_succ_ne_zero (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) => poissonMeasure 1) (countExcursions (n + 1)) ≠ 0 := by
  rw [pi_countExcursions, poisson_sizeEvent, ENNReal.ofReal_ne_zero_iff]
  have hmul := sum_wt_size_mul (n + 1) (by omega)
  rw [show n + 1 - 1 = n by omega] at hmul
  have hmul' : (∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1) *
      (((n + 1).factorial : ℕ) : ℝ) = (((n + 1) ^ n : ℕ) : ℝ) := by
    simpa using hmul
  have hfac : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ) := by positivity
  have hpow : (0 : ℝ) < (((n + 1) ^ n : ℕ) : ℝ) := by positivity
  have hS : 0 < ∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1 := by
    nlinarith [hmul']
  positivity

instance primDiscoveryLawPoissonExcursionIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (poissonExcursionLaw n) := by
  have hne : LocallyFinite.bienaymeLaw (poissonMeasure 1) (LocallyFinite.sizeEvent (n + 1)) ≠ 0 :=
    (pi_countExcursions_ne_zero_iff (poissonMeasure 1) (n + 1)).mp
      (pi_countExcursions_succ_ne_zero n)
  exact isProbabilityMeasure_cond_pi_countExcursions (poissonMeasure 1) hne

/-- The exponential clock field of rate `1 / √(n + 1)` on the nonroot edges is a probability
measure. -/
instance primDiscoveryLawClockLawIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (clockLaw (E := E n) (clockRate n)) := by
  refine @Measure.pi.instIsProbabilityMeasure (E n) (fun _ : E n => ℝ) _ _ _
    (fun _ : E n => isProbabilityMeasure_expMeasure (clockRate_pos n))

/-- The i.i.d. exponential clock law in discovery order is a probability measure. -/
instance primDiscoveryLawExpMeasurePiIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin n => expMeasure (clockRate n)) := by
  refine @Measure.pi.instIsProbabilityMeasure (Fin n) (fun _ : Fin n => ℝ) _ _ _
    (fun _ : Fin n => isProbabilityMeasure_expMeasure (clockRate_pos n))

private theorem ennreal_inv_natCast_eq_ofReal_inv {m : ℕ} (hm : 0 < m) :
    ((m : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((m : ℝ)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hm), ENNReal.ofReal_natCast]

private theorem ennreal_inv_natCast_mul_prod_eq (n : ℕ) (N : ℕ) (hN : 0 < N)
    (f : Fin (n + 1) → ℕ) :
    (((N * ∏ j : Fin (n + 1), (f j).factorial : ℕ) : ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (((N : ℝ)⁻¹) *
        ∏ j : Fin (n + 1), (((f j).factorial : ℕ) : ℝ)⁻¹) := by
  rw [ennreal_inv_natCast_eq_ofReal_inv (by positivity)]
  congr 1
  push_cast
  rw [mul_inv]
  congr 1
  rw [Finset.prod_inv_distrib]

private theorem prod_poissonMeasure_singleton (m : ℕ) (k : Fin m → ℕ) :
    (∏ i : Fin m, poissonMeasure 1 {k i}) =
      ENNReal.ofReal (Real.exp (-1) ^ m / ((∏ i : Fin m, (k i).factorial : ℕ) : ℝ)) := by
  have hsingle : ∀ i : Fin m,
      poissonMeasure 1 {k i} = ENNReal.ofReal (Real.exp (-1) / ((k i).factorial : ℕ)) := by
    intro i
    rw [poissonMeasure_singleton]
    norm_num
  simp_rw [hsingle]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_prod]

private theorem poissonExcursionLaw_singleton_mul_inv_factorial {k : Fin (n + 1) → ℕ}
    (hk : k ∈ countExcursions (n + 1)) :
    poissonExcursionLaw n {k} * (n.factorial : ℝ≥0∞)⁻¹ =
      (((n + 1) ^ (n - 1) * ∏ j : Fin (n + 1), (k j).factorial : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set S : ℝ := ∑ t : {t : PlaneTree // t.size = n + 1}, wt t.1
  set Q : ℕ := ∏ j : Fin (n + 1), (k j).factorial
  have hS : S * (n.factorial : ℝ) = (((n + 1) ^ (n - 1) : ℕ) : ℝ) :=
    sum_wt_size_mul_pred n
  have hS0 : 0 < S := by
    have hmul := sum_wt_size_mul_pred n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hpow : (0 : ℝ) < (((n + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  have hQ0 : 0 < Q := by positivity
  have hExp0 : 0 < Real.exp (-1) ^ (n + 1) := by positivity
  have hfact0 : (0 : ℝ) < (n.factorial : ℕ) := by positivity
  have hpow0 : (0 : ℝ) < (((n + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  rw [poissonExcursionLaw]
  rw [cond_pi_countExcursions_singleton (poissonMeasure 1) k, Set.indicator_of_mem hk]
  rw [pi_countExcursions, poisson_sizeEvent]
  rw [prod_poissonMeasure_singleton]
  rw [← ENNReal.ofReal_div_of_pos (show 0 < Real.exp (-1) ^ (n + 1) * S by positivity)]
  have hfacinv : ((n.factorial : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n.factorial : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hfact0, ENNReal.ofReal_natCast]
  rw [hfacinv, ← ENNReal.ofReal_mul (by positivity)]
  have hrhs : (((n + 1) ^ (n - 1) * Q : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (((((n + 1) ^ (n - 1) * Q : ℕ)) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [hrhs]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hNcast : (((n + 1) ^ (n - 1) * Q : ℕ) : ℝ) =
      (((n + 1) ^ (n - 1) : ℕ) : ℝ) * (Q : ℝ) := by push_cast; rfl
  rw [hNcast]
  rw [show (((n + 1) ^ (n - 1) : ℕ) : ℝ) = S * (n.factorial : ℝ) from hS.symm]
  field_simp [hS0.ne', hQ0.ne', hfact0.ne']
  ring

private theorem inv_natCast_mul_inv_natCast {a b : ℕ} (ha : 0 < a) :
    ((a : ℝ≥0∞)⁻¹) * ((b : ℝ≥0∞)⁻¹) = (((a * b : ℕ) : ℝ≥0∞)⁻¹) := by
  rw [Nat.cast_mul, ENNReal.mul_inv]
  · left
    exact_mod_cast ha.ne'
  · left
    exact ENNReal.natCast_ne_top a

private theorem uniformPermLaw_singleton (n : ℕ) (σ : Fin n ≃ E n) :
    uniformPermLaw n {σ} = (n.factorial : ℝ≥0∞)⁻¹ := by
  rw [uniformPermLaw, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ σ),
    Finset.card_univ, card_perm_E]

private theorem product_perm_law_singleton {k : Fin (n + 1) → ℕ} {σ : Fin n ≃ E n}
    (hk : k ∈ countExcursions (n + 1)) :
    ((poissonExcursionLaw n).prod (uniformPermLaw n)) {(k, σ)} =
      (((n + 1) ^ (n - 1) * ∏ j : Fin (n + 1), (k j).factorial : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [show ({(k, σ)} : Set ((Fin (n + 1) → ℕ) × (Fin n ≃ E n))) = {k} ×ˢ {σ} by
    ext x
    simp [Prod.ext_iff]]
  rw [Measure.prod_prod, uniformPermLaw_singleton]
  exact poissonExcursionLaw_singleton_mul_inv_factorial hk

private theorem childOrderLaw_map_singleton
    (T : LabelledTree (n + 1))
    (f : ChildOrders T → (Fin (n + 1) → ℕ) × (Fin n ≃ E n))
    (hf : Function.Injective f) (a : (Fin (n + 1) → ℕ) × (Fin n ≃ E n)) :
    (childOrderLaw T) (f ⁻¹' {a}) =
      if ∃ x, f x = a then (Fintype.card (ChildOrders T) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [childOrderLaw, Measure.uniformOfFinset_apply]
  by_cases h : ∃ x, f x = a
  · obtain ⟨x0, hx0⟩ := h
    rw [ite_eq_left (show ∃ x, f x = a from ⟨x0, hx0⟩)]
    have hpre : {x ∈ (Finset.univ : Finset (ChildOrders T)) | x ∈ f ⁻¹' {a}} = {x0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_singleton]
      exact ⟨fun hx => hf (hx.trans hx0.symm), fun hx => by rw [hx]; exact hx0⟩
    rw [hpre, Finset.card_singleton, Finset.card_univ]
    simp
  · rw [ite_eq_right h]
    have hpre : f ⁻¹' {a} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    simp [hpre]

private theorem measure_le_of_singleton_le {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x, μ {x} ≤ ν {x}) : μ ≤ ν := by
  intro s
  calc
    μ s ≤ μ (toMeasurable ν s) := measure_mono (subset_toMeasurable ν s)
    _ ≤ ν (toMeasurable ν s) := by
      rw [← Measure.tsum_indicator_apply_singleton μ _ (measurableSet_toMeasurable ν s),
        ← Measure.tsum_indicator_apply_singleton ν _ (measurableSet_toMeasurable ν s)]
      exact ENNReal.tsum_le_tsum fun x => by
        by_cases hx : x ∈ toMeasurable ν s <;> simp [Set.indicator, hx, h x]
    _ = ν s := measure_toMeasurable s

/-! ### The encoding maps -/

/-- The encoding of a labelled tree with child orders by its Prim child counts and discovery
permutation, at a good clock field. -/
noncomputable def encodingGood (T : LabelledTree (n + 1)) (ord : ChildOrders T) (τ : E n → ℝ)
    (hpos : ∀ e : E n, 0 < τ e) (hinj : Function.Injective τ) :
    (Fin (n + 1) → ℕ) × (Fin n ≃ E n) :=
  let R := rootedTreeClockGood T τ hpos hinj
  (primCounts R, discoveryEquiv T ord R rfl rfl)

/-- Total version of the encoding: off the full-measure set of good clocks it takes a fixed
default value. -/
noncomputable def encodingAt (T : LabelledTree (n + 1)) (ord : ChildOrders T) (τ : E n → ℝ) :
    (Fin (n + 1) → ℕ) × (Fin n ≃ E n) := by
  classical
  exact if h : τ ∈ Good n then encodingGood T ord τ h.1 h.2 else (0, defaultPerm n)

/-- The Prim child counts and discovery clocks at a clock field. -/
noncomputable def primDiscoveryAt (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (τ : E n → ℝ) : (Fin (n + 1) → ℕ) × (Fin n → ℝ) :=
  let e := encodingAt T ord τ
  (e.1, fun i => τ (e.2 i))

/-- The joint law of the Prim child counts and the clocks in discovery order. -/
noncomputable def primDiscoveryLaw (n : ℕ) :
    Measure ((Fin (n + 1) → ℕ) × (Fin n → ℝ)) :=
  ((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
    (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      primDiscoveryAt z.1.1 z.1.2 z.2)

theorem encodingAt_of_mem_Good (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (τ : E n → ℝ) (hτ : τ ∈ Good n) :
    encodingAt T ord τ = encodingGood T ord τ hτ.1 hτ.2 := by
  classical
  simp [encodingAt, hτ]

theorem primDiscoveryAt_of_mem_Good (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (τ : E n → ℝ) (hτ : τ ∈ Good n) :
    primDiscoveryAt T ord τ =
      (primCounts (rootedTreeClockGood T τ hτ.1 hτ.2),
        fun i => τ (discoveryEquiv T ord (rootedTreeClockGood T τ hτ.1 hτ.2) rfl rfl i)) := by
  classical
  simp [primDiscoveryAt, encodingAt_of_mem_Good T ord τ hτ, encodingGood]

theorem encodingGood_injective (τ : E n → ℝ) (hpos : ∀ e : E n, 0 < τ e)
    (hinj : Function.Injective τ) :
    Function.Injective (fun x : (Σ T : LabelledTree (n + 1), ChildOrders T) =>
      encodingGood x.1 x.2 τ hpos hinj) := by
  intro x y hxy
  exact encoding_injective (primClockExtension τ) (primClockExtension_pos τ hpos)
    (primClockExtension_injective τ hpos hinj) hxy

theorem encodingGood_weight (τ : E n → ℝ) (hpos : ∀ e : E n, 0 < τ e)
    (hinj : Function.Injective τ)
    (x : Σ T : LabelledTree (n + 1), ChildOrders T) :
    (((Fintype.card (LabelledTree (n + 1)) * Fintype.card (ChildOrders x.1) : ℕ) : ℝ≥0∞)⁻¹) =
      (((n + 1) ^ (n - 1) *
        ∏ j : Fin (n + 1), (primCounts (rootedTreeClockGood x.1 τ hpos hinj) j).factorial :
          ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have h := encoding_weight (primClockExtension τ) (primClockExtension_pos τ hpos)
    (primClockExtension_injective τ hpos hinj) x
  simp only [rootedTreeClockGood]
  have hcard : 0 < Fintype.card (LabelledTree (n + 1)) * Fintype.card (ChildOrders x.1) :=
    Nat.mul_pos (card_labelledTree_pos n)
      (Fintype.card_pos_iff.mpr (nonempty_childOrders x.1))
  have hNpos : 0 < (n + 1) ^ (n - 1) := by positivity
  rw [ennreal_inv_natCast_eq_ofReal_inv hcard]
  rw [ennreal_inv_natCast_mul_prod_eq n ((n + 1) ^ (n - 1)) hNpos
    (fun j => primCounts (treeRootedClock x.1 (primClockExtension τ)
      (fun v _ => primClockExtension_pos τ hpos v)
      (primClockExtension_injective τ hpos hinj)) j)]
  congr 1


/-! ### Order regions and measurability of the encoding -/

/-- The region of clock fields whose strict increasing order is prescribed by `π`. -/
noncomputable def orderRegion (n : ℕ) (π : Fin n ≃ E n) : Set (E n → ℝ) :=
  {τ | ∀ i j : Fin n, i < j → τ (π i) < τ (π j)}

theorem measurableSet_orderRegion (n : ℕ) (π : Fin n ≃ E n) :
    MeasurableSet (orderRegion n π) := by
  classical
  have h : orderRegion n π = Set.iInter (fun i : Fin n => Set.iInter (fun j : Fin n =>
      {τ : E n → ℝ | i < j → τ (π i) < τ (π j)})) := by
    ext τ
    simp [orderRegion]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i < j
  · have : {τ : E n → ℝ | i < j → τ (π i) < τ (π j)} = {τ | τ (π i) < τ (π j)} := by
      ext τ
      simp [hij]
    rw [this]
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · have : {τ : E n → ℝ | i < j → τ (π i) < τ (π j)} = Set.univ := by
      ext τ
      simp [hij]
    rw [this]
    exact MeasurableSet.univ

/-- The set of clock values attained on the nonroot labels. -/
noncomputable def imageFinset (τ : E n → ℝ) : Finset ℝ :=
  Finset.univ.image τ

theorem card_imageFinset (τ : E n → ℝ) (hinj : Function.Injective τ) :
    (imageFinset τ).card = n := by
  classical
  rw [imageFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ, card_E]

/-- The inverse of an injective clock field, viewed as an equivalence from its image. -/
noncomputable def imageEquiv (τ : E n → ℝ) (hinj : Function.Injective τ) :
    imageFinset τ ≃ E n := by
  classical
  let e : imageFinset τ → E n := fun x => Classical.choose (Finset.mem_image.mp x.2)
  have he : ∀ x : imageFinset τ, τ (e x) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  refine
    { toFun := e
      invFun := fun x => ⟨τ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact he x
      right_inv := fun x => by
        apply hinj
        exact he ⟨τ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩ }

theorem tau_imageEquiv_apply (τ : E n → ℝ) (hinj : Function.Injective τ)
    (x : imageFinset τ) : τ (imageEquiv τ hinj x) = x.1 := by
  classical
  unfold imageEquiv
  dsimp only
  exact (Classical.choose_spec (Finset.mem_image.mp x.2)).2

/-- The permutation of the nonroot labels listing them in increasing clock order. -/
noncomputable def orderPermOfInjective (τ : E n → ℝ) (hinj : Function.Injective τ) :
    Fin n ≃ E n :=
  ((imageFinset τ).orderIsoOfFin (card_imageFinset τ hinj)).toEquiv.trans (imageEquiv τ hinj)

theorem tau_orderPermOfInjective_apply (τ : E n → ℝ) (hinj : Function.Injective τ) (i : Fin n) :
    τ (orderPermOfInjective τ hinj i) =
      ((imageFinset τ).orderIsoOfFin (card_imageFinset τ hinj) i).1 := by
  classical
  unfold orderPermOfInjective
  exact tau_imageEquiv_apply τ hinj _

theorem mem_orderRegion_orderPermOfInjective (τ : E n → ℝ) (hinj : Function.Injective τ) :
    τ ∈ orderRegion n (orderPermOfInjective τ hinj) := by
  classical
  intro i j hij
  rw [tau_orderPermOfInjective_apply (n := n) τ hinj,
    tau_orderPermOfInjective_apply (n := n) τ hinj]
  exact ((imageFinset τ).orderIsoOfFin (card_imageFinset τ hinj)).strictMono hij

theorem good_subset_iUnion_orderRegion :
    Good n ⊆ ⋃ π : Fin n ≃ E n, orderRegion n π := by
  classical
  intro τ hτ
  exact Set.mem_iUnion.mpr ⟨orderPermOfInjective τ hτ.2, mem_orderRegion_orderPermOfInjective τ hτ.2⟩

private theorem nonroot_lt_rootClock (τ : E n → ℝ) (hpos : ∀ e : E n, 0 < τ e)
    (v : V n) (hv : v ≠ root n) :
    primClockExtension τ v < primClockExtension τ (root n) := by
  have h1 : primClockExtension τ v = τ ⟨v, hv⟩ := by simp [primClockExtension, hv]
  have h2 : primClockExtension τ (root n) = (∑ e : E n, τ e) + 1 := by
    simp [primClockExtension, root]
  rw [h1, h2]
  exact mem_range_lt_rootClock τ hpos ⟨v, hv⟩

private theorem primClockExtension_orderIff_of_mem_orderRegion
    {τ τ' : E n → ℝ} {π : Fin n ≃ E n}
    (hτ : τ ∈ Good n) (hτ' : τ' ∈ Good n)
    (hreg : τ ∈ orderRegion n π) (hreg' : τ' ∈ orderRegion n π) :
    ∀ u v : V n,
      primClockExtension τ u < primClockExtension τ v ↔
        primClockExtension τ' u < primClockExtension τ' v := by
  intro u v
  by_cases huv : u = v
  · subst huv
    simp
  by_cases hu : u = root n
  · subst hu
    by_cases hv : v = root n
    · exact absurd (by rw [hv]) huv
    · have h1 : ¬ primClockExtension τ (root n) < primClockExtension τ v :=
        not_lt.mpr (le_of_lt (nonroot_lt_rootClock τ hτ.1 v hv))
      have h2 : ¬ primClockExtension τ' (root n) < primClockExtension τ' v :=
        not_lt.mpr (le_of_lt (nonroot_lt_rootClock τ' hτ'.1 v hv))
      simp [h1, h2]
  · by_cases hv : v = root n
    · subst hv
      have h1 : primClockExtension τ u < primClockExtension τ (root n) :=
        nonroot_lt_rootClock τ hτ.1 u hu
      have h2 : primClockExtension τ' u < primClockExtension τ' (root n) :=
        nonroot_lt_rootClock τ' hτ'.1 u hu
      simp [h1, h2]
    · obtain ⟨i, hi⟩ := π.surjective ⟨u, hu⟩
      obtain ⟨j, hj⟩ := π.surjective ⟨v, hv⟩
      have hu' : u = (π i).1 := (congrArg Subtype.val hi).symm
      have hv' : v = (π j).1 := (congrArg Subtype.val hj).symm
      have hij_ne : i ≠ j := by
        intro h
        apply huv
        rw [hu', hv', h]
      rw [hu', hv']
      simp only [primClockExtension, (π i).2, (π j).2, dite_eq_right (not_false)]
      by_cases hij : i < j
      · have h1 := hreg i j hij
        have h2 := hreg' i j hij
        simp [h1, h2]
      · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hij_ne)
        have h1 := hreg j i hji
        have h2 := hreg' j i hji
        have n1 : ¬ τ (π i) < τ (π j) := not_lt.mpr (le_of_lt h1)
        have n2 : ¬ τ' (π i) < τ' (π j) := not_lt.mpr (le_of_lt h2)
        simp [n1, n2]

theorem encodingAt_eq_of_orderRegion
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) {π : Fin n ≃ E n}
    {τ τ' : E n → ℝ} (hτ : τ ∈ Good n) (hτ' : τ' ∈ Good n)
    (hreg : τ ∈ orderRegion n π) (hreg' : τ' ∈ orderRegion n π) :
    encodingAt T ord τ = encodingAt T ord τ' := by
  rw [encodingAt_of_mem_Good T ord τ hτ, encodingAt_of_mem_Good T ord τ' hτ']
  have hord := primClockExtension_orderIff_of_mem_orderRegion hτ hτ' hreg hreg'
  have hK : primCounts (rootedTreeClockGood T τ hτ.1 hτ.2) =
      primCounts (rootedTreeClockGood T τ' hτ'.1 hτ'.2) :=
    primCounts_eq_of_clockOrderIff T
      (fun v _ => primClockExtension_pos τ hτ.1 v)
      (fun v _ => primClockExtension_pos τ' hτ'.1 v)
      (primClockExtension_injective τ hτ.1 hτ.2)
      (primClockExtension_injective τ' hτ'.1 hτ'.2) hord
  have hD : discoveryEquiv T ord (rootedTreeClockGood T τ hτ.1 hτ.2) rfl rfl =
      discoveryEquiv T ord (rootedTreeClockGood T τ' hτ'.1 hτ'.2) rfl rfl :=
    discoveryEquiv_eq_of_clockOrderIff T ord
      (fun v _ => primClockExtension_pos τ hτ.1 v)
      (fun v _ => primClockExtension_pos τ' hτ'.1 v)
      (primClockExtension_injective τ hτ.1 hτ.2)
      (primClockExtension_injective τ' hτ'.1 hτ'.2) hord
  simp [encodingGood, hK, hD]

private theorem measurable_of_measurable_fibers {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] (f : α → β)
    (hf : ∀ y : β, MeasurableSet (f ⁻¹' {y})) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ y : s, f ⁻¹' {y.1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨⟨f x, hx⟩, rfl⟩
    · rintro ⟨y, hy⟩
      rw [hy]
      exact y.2
  rw [hpre]
  exact MeasurableSet.iUnion fun y => hf y.1

private theorem measurable_of_countable_cover_const {α β ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Countable β] [Countable ι]
    (f : α → β) (V : ι → Set α)
    (hV : ∀ i, MeasurableSet (V i))
    (hcover : ∀ x, ∃ i, x ∈ V i)
    (hconst : ∀ i {x y}, x ∈ V i → y ∈ V i → f x = f y) : Measurable f := by
  classical
  apply measurable_of_measurable_fibers
  intro y
  have hpre : f ⁻¹' {y} =
      ⋃ i : ι, if h : (V i).Nonempty then (if f h.choose = y then V i else ∅) else ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · intro hfx
      obtain ⟨i, hx⟩ := hcover x
      refine ⟨i, ?_⟩
      have hne : (V i).Nonempty := ⟨x, hx⟩
      rw [dite_eq_left hne, ite_eq_left ?_]
      · exact hx
      · have hconst_i : f hne.choose = f x := hconst i hne.choose_spec hx
        rw [hconst_i, hfx]
    · rintro ⟨i, hi⟩
      by_cases hne : (V i).Nonempty
      · rw [dite_eq_left hne] at hi
        by_cases hfy : f hne.choose = y
        · rw [ite_eq_left hfy] at hi
          have hconst_i : f x = f hne.choose := hconst i hi hne.choose_spec
          rw [hconst_i, hfy]
        · rw [ite_eq_right hfy] at hi
          simp at hi
      · rw [dite_eq_right hne] at hi
        simp at hi
  rw [hpre]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hne : (V i).Nonempty
  · rw [dite_eq_left hne]
    by_cases hfy : f hne.choose = y
    · rw [ite_eq_left hfy]
      exact hV i
    · rw [ite_eq_right hfy]
      exact MeasurableSet.empty
  · rw [dite_eq_right hne]
    exact MeasurableSet.empty

theorem measurable_encodingAt (T : LabelledTree (n + 1)) (ord : ChildOrders T) :
    Measurable (fun τ : E n → ℝ => encodingAt T ord τ) := by
  classical
  let V : Option (Fin n ≃ E n) → Set (E n → ℝ)
    | none => (Good n)ᶜ
    | some π => Good n ∩ orderRegion n π
  refine measurable_of_countable_cover_const (fun τ => encodingAt T ord τ) V ?_ ?_ ?_
  · intro i
    cases i with
    | none => exact (measurableSet_Good n).compl
    | some π => exact (measurableSet_Good n).inter (measurableSet_orderRegion n π)
  · intro τ
    by_cases hτ : τ ∈ Good n
    · obtain ⟨π, hπ⟩ := Set.mem_iUnion.mp (good_subset_iUnion_orderRegion hτ)
      exact ⟨some π, hτ, hπ⟩
    · exact ⟨none, hτ⟩
  · intro i x y hx hy
    cases i with
    | none =>
      have hx' : x ∉ Good n := hx
      have hy' : y ∉ Good n := hy
      simp [encodingAt, hx', hy']
    | some π =>
      exact encodingAt_eq_of_orderRegion T ord hx.1 hy.1 hx.2 hy.2

private theorem measurable_prod_mk_of_forall_measurable {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [MeasurableSingletonClass α]
    (f : α → β → γ) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun z : α × β => f z.1 z.2) := by
  intro s hs
  have hpre : (fun z : α × β => f z.1 z.2) ⁻¹' s =
      ⋃ a : α, {a} ×ˢ (f a ⁻¹' s) := by
    ext z
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hf a hs)

theorem measurable_encoding_pair :
    Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      encodingAt z.1.1 z.1.2 z.2) :=
  measurable_prod_mk_of_forall_measurable
    (fun x : Σ T : LabelledTree (n + 1), ChildOrders T => fun τ => encodingAt x.1 x.2 τ)
    (fun x => measurable_encodingAt x.1 x.2)

private theorem prod_map_encoding_eq {X Ω Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (mX : Measure X) [IsProbabilityMeasure mX]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (GoodSet : Set Ω) (hGood : MeasurableSet GoodSet) (hPGood : P GoodSet = 1)
    (enc : X → Ω → Y)
    (henc : Measurable (fun z : X × Ω => enc z.1 z.2))
    (hconst : ∀ τ ∈ GoodSet, mX.map (fun x => enc x τ) = ν) :
    (mX.prod P).map (fun z : X × Ω => (enc z.1 z.2, z.2)) = ν.prod P := by
  classical
  have henc_left : ∀ τ : Ω, Measurable (fun x : X => enc x τ) := fun τ =>
    henc.comp (measurable_id.prodMk (measurable_const (a := τ)))
  have henc_right : ∀ x : X, Measurable (fun τ : Ω => enc x τ) := fun x =>
    henc.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hpair : Measurable (fun z : X × Ω => (enc z.1 z.2, z.2)) :=
    henc.prodMk measurable_snd
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.prod_prod, Measure.map_apply hpair (hA.prod hB)]
  have hset : (fun z : X × Ω => (enc z.1 z.2, z.2)) ⁻¹' (A ×ˢ B) =
      {z : X × Ω | enc z.1 z.2 ∈ A ∧ z.2 ∈ B} := by
    ext z
    simp
  rw [hset]
  have hmeasSet : MeasurableSet {z : X × Ω | enc z.1 z.2 ∈ A ∧ z.2 ∈ B} :=
    (hA.preimage henc).inter (hB.preimage measurable_snd)
  rw [Measure.prod_apply hmeasSet]
  have hsec : ∀ x : X, Prod.mk x ⁻¹' {z : X × Ω | enc z.1 z.2 ∈ A ∧ z.2 ∈ B} =
      {τ : Ω | enc x τ ∈ A ∧ τ ∈ B} := by
    intro x
    ext τ
    simp
  simp_rw [hsec]
  have hmeasSec : ∀ x : X, MeasurableSet {τ : Ω | enc x τ ∈ A ∧ τ ∈ B} := fun x =>
    (hA.preimage (henc_right x)).inter hB
  let F : X → Ω → ℝ≥0∞ := fun x τ =>
      (A.indicator (fun _ => (1 : ℝ≥0∞)) (enc x τ)) *
        (B.indicator (fun _ => (1 : ℝ≥0∞)) τ)
  have hrewrite : (fun x : X => P {τ : Ω | enc x τ ∈ A ∧ τ ∈ B}) =
      fun x : X => ∫⁻ τ, F x τ ∂P := by
    funext x
    rw [← lintegral_indicator_one (hmeasSec x)]
    congr 1
    funext τ
    by_cases h1 : enc x τ ∈ A <;> by_cases h2 : τ ∈ B <;>
      simp [F, Set.indicator, h1, h2]
  rw [hrewrite]
  have hF_meas : Measurable (Function.uncurry F) := by
    change Measurable (fun z : X × Ω =>
      (A.indicator (fun _ => (1 : ℝ≥0∞)) (enc z.1 z.2)) *
        (B.indicator (fun _ => (1 : ℝ≥0∞)) z.2))
    have h1 : Measurable (fun z : X × Ω =>
        A.indicator (fun _ => (1 : ℝ≥0∞)) (enc z.1 z.2)) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (hA.preimage henc)
    have h2 : Measurable (fun z : X × Ω =>
        B.indicator (fun _ => (1 : ℝ≥0∞)) z.2) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (hB.preimage measurable_snd)
    exact h1.mul h2
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  have haeGood : ∀ᵐ τ ∂P, τ ∈ GoodSet :=
    (ae_mem_iff_measure_eq hGood.nullMeasurableSet).mpr (by rw [hPGood, measure_univ])
  have hinner : (fun τ : Ω => ∫⁻ x, F x τ ∂mX) =ᵐ[P]
      fun τ : Ω => B.indicator (fun _ => ν A) τ := by
    filter_upwards [haeGood] with τ hτ
    by_cases hτB : τ ∈ B
    · have hfun : (fun x : X => F x τ) =
          fun x : X => A.indicator (fun _ => (1 : ℝ≥0∞)) (enc x τ) := by
        funext x
        simp [F, Set.indicator, hτB]
      rw [hfun]
      change (∫⁻ x, (((fun x : X => enc x τ) ⁻¹' A).indicator (1 : X → ℝ≥0∞)) x ∂mX) = _
      rw [lintegral_indicator_one (hA.preimage (henc_left τ))]
      have hmap := congrArg (fun ν' : Measure Y => ν' A) (hconst τ hτ)
      rw [Measure.map_apply (henc_left τ) hA] at hmap
      rw [hmap]
      simp [Set.indicator, hτB]
    · have hfun : (fun x : X => F x τ) = fun _ : X => 0 := by
        funext x
        simp [F, Set.indicator, hτB]
      rw [hfun, lintegral_zero, Set.indicator_of_notMem hτB]
  rw [lintegral_congr_ae hinner, lintegral_indicator_const hB (ν A)]

/-! ### Permutation invariance of the clock field -/

theorem map_comp_clockLaw (σ : Fin n ≃ E n) {rate : ℝ} (hrate : 0 < rate) :
    (clockLaw (E := E n) rate).map (fun τ : E n → ℝ => fun i : Fin n => τ (σ i)) =
      Measure.pi (fun _ : Fin n => expMeasure rate) := by
  classical
  let _ : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  unfold clockLaw
  let e : MeasurableEquiv (Fin n → ℝ) (E n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : E n => ℝ) σ
  have h := Measure.pi_map_piCongrLeft σ (fun _ : E n => expMeasure rate)
  have hcomp : (fun τ : E n → ℝ => fun i : Fin n => τ (σ i)) = e.symm := by
    funext τ i
    change τ (σ i) = (Equiv.piCongrLeft (fun _ : E n => ℝ) σ).symm τ i
    rw [Equiv.piCongrLeft_symm_apply]
  rw [hcomp, ← h, Measure.map_map e.symm.measurable e.measurable]
  simp

private theorem measurable_eval_comp_measurable {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [Countable B] [MeasurableSingletonClass B]
    (u : A → B) (hu : Measurable u) :
    Measurable (fun z : A × (B → C) => z.2 (u z.1)) := by
  intro s hs
  have hpre : (fun z : A × (B → C) => z.2 (u z.1)) ⁻¹' s =
      ⋃ b : B, ({z : A × (B → C) | u z.1 = b} ∩
        {z : A × (B → C) | z.2 b ∈ s}) := by
    ext z
    simp
  rw [hpre]
  refine MeasurableSet.iUnion fun b => ?_
  have h1 : MeasurableSet {z : A × (B → C) | u z.1 = b} :=
    (measurableSet_singleton b).preimage (hu.comp measurable_fst)
  have h2 : MeasurableSet {z : A × (B → C) | z.2 b ∈ s} :=
    hs.preimage ((measurable_pi_apply (X := fun _ : B => C) b).comp measurable_snd)
  exact h1.inter h2

private theorem measurable_join_perm_clock :
    Measurable (fun z : (Fin n ≃ E n) × (E n → ℝ) =>
      fun i : Fin n => z.2 (z.1 i)) := by
  apply Measurable.of_eval
  intro i
  exact measurable_eval_comp_measurable
    (fun σ : Fin n ≃ E n => σ i) measurable_from_top

private theorem map_prod_eq_of_fibers {S Ω T : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] [MeasurableSpace T]
    (mS : Measure S) [IsProbabilityMeasure mS]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure T)
    (g : S → Ω → T) (hg : Measurable (fun z : S × Ω => g z.1 z.2))
    (h : ∀ s, P.map (g s) = Q) :
    (mS.prod P).map (fun z : S × Ω => g z.1 z.2) = Q := by
  classical
  have hgσ : ∀ s : S, Measurable (g s) := fun s =>
    hg.comp (measurable_const.prodMk measurable_id)
  ext A hA
  rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
  have hsec : ∀ s : S, P (Prod.mk s ⁻¹' ((fun z : S × Ω => g z.1 z.2) ⁻¹' A)) = Q A := by
    intro s
    have hthis := congrArg (fun ν : Measure T => ν A) (h s)
    rw [Measure.map_apply (hgσ s) hA] at hthis
    exact hthis
  simp_rw [hsec]
  rw [lintegral_const, measure_univ, mul_one]

theorem uniformPerm_prod_clockLaw_comp :
    ((uniformPermLaw n).prod (clockLaw (E := E n) (clockRate n))).map
      (fun z : (Fin n ≃ E n) × (E n → ℝ) => fun i : Fin n => z.2 (z.1 i)) =
      Measure.pi (fun _ : Fin n => expMeasure (clockRate n)) := by
  classical
  let _ : IsProbabilityMeasure (clockLaw (E := E n) (clockRate n)) :=
    primDiscoveryLawClockLawIsProbabilityMeasure n
  exact map_prod_eq_of_fibers (uniformPermLaw n)
    (clockLaw (E := E n) (clockRate n))
    (Measure.pi (fun _ : Fin n => expMeasure (clockRate n)))
    (fun σ τ i => τ (σ i)) measurable_join_perm_clock
    (fun σ => map_comp_clockLaw σ (clockRate_pos n))

/-- At a fixed good clock field, the pushforward of the uniform labelled tree and uniform child
orders under `(K, discovery permutation)` is the Poisson(1) excursion law on `n + 1` coordinates
times the uniform law on permutations of the nonroot labels. -/
theorem fixedClock_encoding_law (τ : E n → ℝ) (hτ : τ ∈ Good n) :
    (treeChildOrderLaw n).map (fun x : Σ T : LabelledTree (n + 1), ChildOrders T =>
      encodingAt x.1 x.2 τ) =
      (poissonExcursionLaw n).prod (uniformPermLaw n) := by
  classical
  let f : (Σ T : LabelledTree (n + 1), ChildOrders T) →
      (Fin (n + 1) → ℕ) × (Fin n ≃ E n) :=
    fun x => encodingAt x.1 x.2 τ
  let fT : (T : LabelledTree (n + 1)) → ChildOrders T →
      (Fin (n + 1) → ℕ) × (Fin n ≃ E n) :=
    fun T ord => encodingGood T ord τ hτ.1 hτ.2
  have hfT_inj : ∀ T, Function.Injective (fT T) := by
    intro T
    have hbase := encodingGood_injective τ hτ.1 hτ.2
    intro ord1 ord2 h
    have h' : (⟨T, ord1⟩ : Σ T : LabelledTree (n + 1), ChildOrders T) =
        ⟨T, ord2⟩ := by
      apply hbase
      simpa [fT] using h
    exact eq_of_heq (Sigma.mk.inj h').2
  let μ : Measure ((Fin (n + 1) → ℕ) × (Fin n ≃ E n)) :=
    (treeChildOrderLaw n).map f
  let ν : Measure ((Fin (n + 1) → ℕ) × (Fin n ≃ E n)) :=
    (poissonExcursionLaw n).prod (uniformPermLaw n)
  change μ = ν
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hνprob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hμfin : IsFiniteMeasure μ :=
    ⟨by rw [hμprob.measure_univ]; exact ENNReal.one_lt_top⟩
  refine @Measure.eq_of_le_of_measure_univ_eq _ _ μ ν hμfin ?_ ?_
  · apply measure_le_of_singleton_le
    rintro ⟨k, σ⟩
    have hμatom : μ {(k, σ)} = (treeChildOrderLaw n) (f ⁻¹' {(k, σ)}) := by
      dsimp [μ]
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton _)]
    rw [hμatom]
    have hsum : (treeChildOrderLaw n) (f ⁻¹' {(k, σ)}) =
        ∑ T : LabelledTree (n + 1),
          (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ *
            (childOrderLaw T) (fT T ⁻¹' {(k, σ)}) := by
      rw [treeChildOrderLaw, Measure.finsetSum_apply]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      congr 1
      have hmeas : MeasurableSet (f ⁻¹' {(k, σ)}) := trivial
      rw [Measure.map_apply measurable_from_top hmeas]
      apply congrArg (childOrderLaw T)
      ext ord
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      change encodingAt T ord τ = (k, σ) ↔ encodingGood T ord τ hτ.1 hτ.2 = (k, σ)
      rw [encodingAt_of_mem_Good T ord τ hτ]
    rw [hsum]
    by_cases hall : ∃ x : Σ T : LabelledTree (n + 1), ChildOrders T, f x = (k, σ)
    · obtain ⟨⟨T0, ord0⟩, hx0⟩ := hall
      have hx0' : fT T0 ord0 = (k, σ) := by
        simpa [f, fT, encodingAt_of_mem_Good T0 ord0 τ hτ] using hx0
      have hsumT : (∑ T : LabelledTree (n + 1),
          (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ *
            (childOrderLaw T) (fT T ⁻¹' {(k, σ)})) =
          (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ *
            (Fintype.card (ChildOrders T0) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_eq_single T0]
        · rw [childOrderLaw_map_singleton T0 (fT T0) (hfT_inj T0) (k, σ),
              ite_eq_left (show ∃ ord, fT T0 ord = (k, σ) from ⟨ord0, hx0'⟩)]
        · intro T _ hTne
          have hno : ¬ ∃ ord, fT T ord = (k, σ) := by
            rintro ⟨ord, hord⟩
            apply hTne
            have hx : (⟨T, ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T) =
                ⟨T0, ord0⟩ := by
              exact encodingGood_injective τ hτ.1 hτ.2 (hord.trans hx0'.symm)
            exact (Sigma.mk.inj hx).1
          rw [childOrderLaw_map_singleton T (fT T) (hfT_inj T) (k, σ), ite_eq_right hno]
          simp
        · intro hmem
          exact absurd (Finset.mem_univ T0) hmem
      rw [hsumT]
      have hk : primCounts (rootedTreeClockGood T0 τ hτ.1 hτ.2) = k := by
        simpa [fT, encodingGood] using congrArg Prod.fst hx0'
      have hkexc : k ∈ countExcursions (n + 1) := by
        have := primCounts_mem_countExcursions (rootedTreeClockGood T0 τ hτ.1 hτ.2)
        rwa [hk] at this
      have hweight : (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ *
          (Fintype.card (ChildOrders T0) : ℝ≥0∞)⁻¹ =
          (((n + 1) ^ (n - 1) * ∏ j : Fin (n + 1), (k j).factorial : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [inv_natCast_mul_inv_natCast (card_labelledTree_pos n)]
        rw [encodingGood_weight τ hτ.1 hτ.2
          (⟨T0, ord0⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)]
        congr 1
        rw [hk]
      rw [hweight, product_perm_law_singleton hkexc]
    · have hzero : (∑ T : LabelledTree (n + 1),
          (Fintype.card (LabelledTree (n + 1)) : ℝ≥0∞)⁻¹ *
            (childOrderLaw T) (fT T ⁻¹' {(k, σ)})) = 0 := by
        refine Finset.sum_eq_zero fun T _ => ?_
        have hno : ¬ ∃ ord, fT T ord = (k, σ) := by
          rintro ⟨ord, hord⟩
          have hfx : f ⟨T, ord⟩ = (k, σ) := by
            simpa [f, fT, encodingAt_of_mem_Good T ord τ hτ] using hord
          exact hall ⟨⟨T, ord⟩, hfx⟩
        rw [childOrderLaw_map_singleton T (fT T) (hfT_inj T) (k, σ), ite_eq_right hno]
        simp
      rw [hzero]
      exact zero_le
  · rw [hμprob.measure_univ, hνprob.measure_univ]

/-- The joint law of the encoding `(K, discovery permutation)` and the clock field. -/
noncomputable def jointEncodingLaw (n : ℕ) :
    Measure (((Fin (n + 1) → ℕ) × (Fin n ≃ E n)) × (E n → ℝ)) :=
  ((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
    (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      (encodingAt z.1.1 z.1.2 z.2, z.2))

theorem jointEncodingLaw_eq :
    jointEncodingLaw n =
      ((poissonExcursionLaw n).prod (uniformPermLaw n)).prod
        (clockLaw (E := E n) (clockRate n)) := by
  classical
  let _ : IsProbabilityMeasure (clockLaw (E := E n) (clockRate n)) :=
    primDiscoveryLawClockLawIsProbabilityMeasure n
  let _ : IsProbabilityMeasure ((poissonExcursionLaw n).prod (uniformPermLaw n)) :=
    inferInstance
  unfold jointEncodingLaw
  have hpgood : (clockLaw (E := E n) (clockRate n)) (Good n) = 1 := by
    have hpos := ae_clock_pos (E := E n) (clockRate_pos n)
    have hinj := ae_clock_injective (E := E n) (clockRate_pos n)
    have hae : ∀ᵐ τ ∂(clockLaw (E := E n) (clockRate n)), τ ∈ Good n := by
      filter_upwards [hpos, hinj] with τ hτpos hτinj
      exact ⟨hτpos, hτinj⟩
    exact ((ae_mem_iff_measure_eq (measurableSet_Good n).nullMeasurableSet).mp hae).trans
      measure_univ
  exact prod_map_encoding_eq (treeChildOrderLaw n)
    (clockLaw (E := E n) (clockRate n))
    ((poissonExcursionLaw n).prod (uniformPermLaw n))
    (Good n) (measurableSet_Good n) hpgood
    (fun x τ => encodingAt x.1 x.2 τ) measurable_encoding_pair
    (fun τ hτ => fixedClock_encoding_law τ hτ)


private noncomputable def permClock (z : (Fin n ≃ E n) × (E n → ℝ)) : Fin n → ℝ :=
  fun i => z.2 (z.1 i)

private theorem measurable_permClock :
    Measurable (permClock (n := n)) :=
  measurable_join_perm_clock

private noncomputable def joinEncodingClocks
    (z : ((Fin (n + 1) → ℕ) × (Fin n ≃ E n)) × (E n → ℝ)) :
    (Fin (n + 1) → ℕ) × (Fin n → ℝ) :=
  (z.1.1, permClock (z.1.2, z.2))

private theorem measurable_joinEncodingClocks :
    Measurable (joinEncodingClocks (n := n)) := by
  classical
  apply Measurable.prodMk
  · exact measurable_fst.comp measurable_fst
  · apply Measurable.of_eval
    intro i
    have hσ : Measurable (fun σ : Fin n ≃ E n => σ i) := measurable_from_top
    exact measurable_eval_comp_measurable
      (fun y : (Fin (n + 1) → ℕ) × (Fin n ≃ E n) => y.2 i)
      (hσ.comp (measurable_snd : Measurable
        (fun y : (Fin (n + 1) → ℕ) × (Fin n ≃ E n) => y.2)))

private theorem primDiscoveryLaw_eq_map_joint :
    primDiscoveryLaw n = (jointEncodingLaw n).map (joinEncodingClocks (n := n)) := by
  classical
  unfold primDiscoveryLaw jointEncodingLaw
  rw [Measure.map_map measurable_joinEncodingClocks
    (measurable_encoding_pair.prodMk measurable_snd)]
  congr 1

/-- **Joint law of Prim child counts and discovery clocks.** For a uniform labelled Cayley tree
on `Fin (n + 1)` rooted at `0`, with independent uniform child orders and independent
exponential clocks of rate `1 / √(n + 1)` on the nonroot edges, the Prim child-count vector `K`
and the vector `D` of edge clocks in discovery order have joint law
`(Poisson(1)^{⊗(n+1)} | countExcursions (n+1)) ⊗ Exp(1/√(n+1))^{⊗n}`. -/
theorem prim_counts_discoveryClocks_law (n : ℕ) :
    primDiscoveryLaw n =
      (poissonExcursionLaw n).prod
        (Measure.pi fun _ : Fin n => expMeasure (clockRate n)) := by
  classical
  let _ : IsProbabilityMeasure (clockLaw (E := E n) (clockRate n)) :=
    primDiscoveryLawClockLawIsProbabilityMeasure n
  let permComp : (Fin n ≃ E n) × (E n → ℝ) → Fin n → ℝ := fun z i => z.2 (z.1 i)
  have hperm : Measurable permComp := measurable_permClock
  have hassoc : (((poissonExcursionLaw n).prod (uniformPermLaw n)).prod
      (clockLaw (E := E n) (clockRate n))).map MeasurableEquiv.prodAssoc =
      (poissonExcursionLaw n).prod ((uniformPermLaw n).prod
        (clockLaw (E := E n) (clockRate n))) :=
    Measure.prodAssoc_prod
  calc
    primDiscoveryLaw n = (jointEncodingLaw n).map joinEncodingClocks :=
      primDiscoveryLaw_eq_map_joint
    _ = (((((poissonExcursionLaw n).prod (uniformPermLaw n)).prod
          (clockLaw (E := E n) (clockRate n)))).map joinEncodingClocks) := by
      rw [jointEncodingLaw_eq]
    _ = (((((poissonExcursionLaw n).prod (uniformPermLaw n)).prod
          (clockLaw (E := E n) (clockRate n)))).map
          (Prod.map id permComp ∘ MeasurableEquiv.prodAssoc)) := by
      congr 1
    _ = (((((poissonExcursionLaw n).prod (uniformPermLaw n)).prod
          (clockLaw (E := E n) (clockRate n)))).map MeasurableEquiv.prodAssoc).map
          (Prod.map id permComp) := by
      rw [Measure.map_map (measurable_id.prodMap hperm) MeasurableEquiv.prodAssoc.measurable]
    _ = ((poissonExcursionLaw n).prod ((uniformPermLaw n).prod
          (clockLaw (E := E n) (clockRate n)))).map (Prod.map id permComp) := by
      rw [hassoc]
    _ = (poissonExcursionLaw n).prod
          (((uniformPermLaw n).prod (clockLaw (E := E n) (clockRate n))).map permComp) := by
      rw [← Measure.map_prod_map (poissonExcursionLaw n)
        ((uniformPermLaw n).prod (clockLaw (E := E n) (clockRate n))) measurable_id hperm,
        Measure.map_id]
    _ = (poissonExcursionLaw n).prod
          (Measure.pi fun _ : Fin n => expMeasure (clockRate n)) := by
      rw [uniformPerm_prod_clockLaw_comp]

instance primDiscoveryLawIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (primDiscoveryLaw n) := by
  classical
  rw [prim_counts_discoveryClocks_law]
  infer_instance

theorem primCounts_law (n : ℕ) :
    (primDiscoveryLaw n).map Prod.fst = poissonExcursionLaw n := by
  let _ : IsProbabilityMeasure (Measure.pi fun _ : Fin n => expMeasure (clockRate n)) :=
    primDiscoveryLawExpMeasurePiIsProbabilityMeasure n
  rw [prim_counts_discoveryClocks_law]
  simp

theorem discoveryClocks_law (n : ℕ) :
    (primDiscoveryLaw n).map Prod.snd =
      Measure.pi fun _ : Fin n => expMeasure (clockRate n) := by
  let _ : IsProbabilityMeasure (Measure.pi fun _ : Fin n => expMeasure (clockRate n)) :=
    primDiscoveryLawExpMeasurePiIsProbabilityMeasure n
  rw [prim_counts_discoveryClocks_law]
  simp

end
end PrimDiscoveryLaw
end AdditiveCoalescentCoupling
