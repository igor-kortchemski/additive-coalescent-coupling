module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Nodes.CountDecoder
public import AdditiveCoalescentCoupling.Nodes.CutRecords
public import AdditiveCoalescentCoupling.Nodes.CutRecordsLeaf
public import AdditiveCoalescentCoupling.Nodes.CutTreeGood
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.RecoveryGood
public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import AdditiveCoalescentCoupling.Nodes.PacManExhaustion
public import AdditiveCoalescentCoupling.Nodes.PacManRecord
public import AdditiveCoalescentCoupling.Nodes.PacManSkeleton
public import AdditiveCoalescentCoupling.Nodes.RecordOrientation
public import AdditiveCoalescentCoupling.Nodes.CutTreeClockLaw
public import AdditiveCoalescentCoupling.Nodes.CutUniqueness
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Order.LiminfLimsup

/-!
# Measurable backward-record recursion and decoded branchpoint graph (B10c, C4--C5)

This file implements C4 and C5 of the B10c decoder.

* C4 defines the observation-level next-record functions `nextClock` and `nextMeal` from the
  observation counts and the survivor test `Q_o`, and the totalized backward-record recursion
  `decodedState`. On the good event it reproduces the backward record sequence of every
  branchpoint `x = a_i ∧ a_j`.
* C5 sums the decoded meals and clocks to obtain measurable decoded branchpoint values
  `decodedH1 = h₁ x` and `decodedValue = F(h₁ x)`, and records their behaviour under finitely
  supported permutations of the positive labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace RecordDecoder

/-! ## Observation-level quantities -/

/-- The observable next-record clock `d_o(k) = min(s_o(k,i), s_o(k,j))`. -/
noncomputable def dObs (o : Observation) (i j k : ℕ) : ℝ≥0∞ :=
  min (CountDecoder.obsSep o k i) (CountDecoder.obsSep o k j)

/-- The observable next-record meal `m_o(k) = M_o(k, d_o(k))`. -/
noncomputable def mObs (o : Observation) (i j k : ℕ) : ℝ≥0∞ :=
  CountDecoder.sideMassObs o k (dObs o i j k)

/-- The restricted supremum over the observable survivor set `Q_o(i, s, n, ·)`, with value `0`
outside the set. -/
noncomputable def restrictedSup (o : Observation) (i : ℕ) (s : ℝ≥0∞) (n : ℕ)
    (f : Observation → ℕ → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ⨆ k : ℕ, if CountDecoder.obsSurvivorTest o i s n k then f o k else 0

/-- The observable next-record clock `D_o(i, j, s)`. -/
noncomputable def nextClock (o : Observation) (i j : ℕ) (s : ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun n : ℕ => restrictedSup o i s n (fun o k => dObs o i j k)) atTop

/-- The observable next-record meal `J_o(i, j, s)`. -/
noncomputable def nextMeal (o : Observation) (i j : ℕ) (s : ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun n : ℕ => restrictedSup o i s n (fun o k => mObs o i j k)) atTop

/-- A totalized state of the backward-record recursion: previous clock, previous meal, stopped. -/
abbrev DecodedState : Type := ℝ≥0∞ × ℝ≥0∞ × Bool

namespace DecodedState

/-- The clock field. -/
def clock (s : DecodedState) : ℝ≥0∞ := s.1

/-- The meal field. -/
def meal (s : DecodedState) : ℝ≥0∞ := s.2.1

/-- The stopped flag. -/
def stopped (s : DecodedState) : Bool := s.2.2

end DecodedState

/-- The totalized backward-record recursion driven by the observation. -/
noncomputable def decodedState (o : Observation) (i j : ℕ) : ℕ → DecodedState
  | 0 => (dObs o i j 0, mObs o i j 0,
      decide (dObs o i j 0 = CountDecoder.obsSep o i j))
  | n + 1 =>
      let s := decodedState o i j n
      if s.stopped then (s.clock, 0, true)
      else
        let c := nextClock o i j s.clock
        let m := nextMeal o i j s.clock
        (c, m, decide (c = CountDecoder.obsSep o i j))

/-- The decoded branchpoint mass `X_o(i, j)` in `ℝ≥0∞`. -/
noncomputable def decodedH1ENN (o : Observation) (i j : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, (decodedState o i j n).meal

/-- The decoded branchpoint mass `X_o(i, j) = h₁(x)` in `ℝ`. -/
noncomputable def decodedH1 (o : Observation) (i j : ℕ) : ℝ :=
  (decodedH1ENN o i j).toReal

/-- The decoded graph value `Y_o(i, j) = F(h₁(x))` in `ℝ≥0∞`. -/
noncomputable def decodedValueENN (o : Observation) (i j : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, (decodedState o i j n).clock * (decodedState o i j n).meal

/-- The decoded graph value `Y_o(i, j) = F(h₁(x))` in `ℝ`. -/
noncomputable def decodedValue (o : Observation) (i j : ℕ) : ℝ :=
  (decodedValueENN o i j).toReal

/-- The branchpoint `a_i ∧ a_j` of two labels in the routed cut-tree. -/
noncomputable def branchMeet (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (i j : ℕ) : CutTreeCarrier f u p :=
  meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p j)

/-! ## Measurability -/

theorem measurable_dObs (i j k : ℕ) :
    Measurable (fun o : Observation => dObs o i j k) :=
  (CountDecoder.measurable_obsSep k i).min (CountDecoder.measurable_obsSep k j)

theorem measurable_mObs (i j k : ℕ) :
    Measurable (fun o : Observation => mObs o i j k) := by
  unfold mObs
  have h1 : Measurable (fun o : Observation => (o, dObs o i j k)) :=
    Measurable.prodMk (measurable_id : Measurable fun o : Observation => o)
      (measurable_dObs i j k)
  exact (CountDecoder.measurable_sideMassObs_joint k).comp
    (f := fun o : Observation => (o, dObs o i j k)) h1

theorem measurable_restrictedSup (i : ℕ) (s : ℝ≥0∞) (n : ℕ)
    {f : Observation → ℕ → ℝ≥0∞} (hf : ∀ k : ℕ, Measurable (fun o => f o k)) :
    Measurable (fun o : Observation => restrictedSup o i s n f) := by
  unfold restrictedSup
  apply Measurable.iSup
  intro k
  exact Measurable.ite (CountDecoder.measurableSet_obsSurvivorTest i s n k)
    (hf k) measurable_const

theorem measurable_restrictedSup_joint (i : ℕ) (n : ℕ)
    {f : Observation → ℕ → ℝ≥0∞} (hf : ∀ k : ℕ, Measurable (fun o => f o k)) :
    Measurable (fun p : Observation × ℝ≥0∞ => restrictedSup p.1 i p.2 n f) := by
  unfold restrictedSup
  apply Measurable.iSup
  intro k
  exact Measurable.ite (CountDecoder.measurableSet_obsSurvivorTest_joint i n k)
    ((hf k).comp measurable_fst) measurable_const

theorem measurable_nextClock (i j : ℕ) (s : ℝ≥0∞) :
    Measurable (fun o : Observation => nextClock o i j s) :=
  Measurable.limsup (fun n =>
    measurable_restrictedSup i s n (fun k => measurable_dObs i j k))

theorem measurable_nextClock_joint (i j : ℕ) :
    Measurable (fun p : Observation × ℝ≥0∞ => nextClock p.1 i j p.2) :=
  Measurable.limsup (fun n =>
    measurable_restrictedSup_joint i n (fun k => measurable_dObs i j k))

theorem measurable_nextMeal (i j : ℕ) (s : ℝ≥0∞) :
    Measurable (fun o : Observation => nextMeal o i j s) :=
  Measurable.limsup (fun n =>
    measurable_restrictedSup i s n (fun k => measurable_mObs i j k))

theorem measurable_nextMeal_joint (i j : ℕ) :
    Measurable (fun p : Observation × ℝ≥0∞ => nextMeal p.1 i j p.2) :=
  Measurable.limsup (fun n =>
    measurable_restrictedSup_joint i n (fun k => measurable_mObs i j k))

theorem measurable_decide_eq {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun o => decide (f o = g o)) := by
  apply measurable_to_bool
  have h : (fun o => decide (f o = g o)) ⁻¹' {true} = {o | f o = g o} := by
    ext o
    simp
  rw [h]
  exact measurableSet_eq_fun hf hg

theorem decodedState_succ (o : Observation) (i j n : ℕ) :
    decodedState o i j (n + 1) =
      if (decodedState o i j n).stopped then
        ((decodedState o i j n).clock, (0 : ℝ≥0∞), true)
      else
        (nextClock o i j (decodedState o i j n).clock,
          nextMeal o i j (decodedState o i j n).clock,
          decide (nextClock o i j (decodedState o i j n).clock =
            CountDecoder.obsSep o i j)) := rfl

theorem measurable_decodedComponents (i j : ℕ) :
    ∀ n : ℕ,
      Measurable (fun o : Observation => (decodedState o i j n).clock) ∧
        Measurable (fun o : Observation => (decodedState o i j n).meal) ∧
          Measurable (fun o : Observation => (decodedState o i j n).stopped)
  | 0 => by
      refine ⟨measurable_dObs i j 0, measurable_mObs i j 0, ?_⟩
      exact measurable_decide_eq (measurable_dObs i j 0) (CountDecoder.measurable_obsSep i j)
  | n + 1 => by
      obtain ⟨ihc, ihm, ihs⟩ := measurable_decodedComponents i j n
      have hpair : Measurable (fun o : Observation =>
          (o, (decodedState o i j n).clock)) :=
        Measurable.prodMk (measurable_id : Measurable fun o : Observation => o) ihc
      have hnextC : Measurable (fun o : Observation =>
          nextClock o i j (decodedState o i j n).clock) :=
        Measurable.comp (f := fun o : Observation => (o, (decodedState o i j n).clock))
          (measurable_nextClock_joint i j) hpair
      have hnextM : Measurable (fun o : Observation =>
          nextMeal o i j (decodedState o i j n).clock) :=
        Measurable.comp (f := fun o : Observation => (o, (decodedState o i j n).clock))
          (measurable_nextMeal_joint i j) hpair
      have hset : MeasurableSet {o : Observation | (decodedState o i j n).stopped = true} :=
        measurableSet_eq_fun ihs measurable_const
      have hclock_fun : (fun o : Observation => (decodedState o i j (n + 1)).clock) =
          fun o : Observation =>
            if (decodedState o i j n).stopped then (decodedState o i j n).clock
            else nextClock o i j (decodedState o i j n).clock := by
        funext o
        rw [decodedState_succ]
        cases (decodedState o i j n).stopped <;> simp [DecodedState.clock]
      have hmeal_fun : (fun o : Observation => (decodedState o i j (n + 1)).meal) =
          fun o : Observation =>
            if (decodedState o i j n).stopped then (0 : ℝ≥0∞)
            else nextMeal o i j (decodedState o i j n).clock := by
        funext o
        rw [decodedState_succ]
        cases (decodedState o i j n).stopped <;> simp [DecodedState.meal]
      have hstop_fun : (fun o : Observation => (decodedState o i j (n + 1)).stopped) =
          fun o : Observation =>
            if (decodedState o i j n).stopped then true
            else decide (nextClock o i j (decodedState o i j n).clock =
              CountDecoder.obsSep o i j) := by
        funext o
        rw [decodedState_succ]
        cases (decodedState o i j n).stopped <;> simp [DecodedState.stopped]
      refine ⟨?_, ?_, ?_⟩
      · rw [hclock_fun]
        exact Measurable.ite hset ihc hnextC
      · rw [hmeal_fun]
        exact Measurable.ite hset measurable_const hnextM
      · rw [hstop_fun]
        exact Measurable.ite hset measurable_const
          (measurable_decide_eq hnextC (CountDecoder.measurable_obsSep i j))

theorem measurable_decodedClock (i j n : ℕ) :
    Measurable (fun o : Observation => (decodedState o i j n).clock) :=
  (measurable_decodedComponents i j n).1

theorem measurable_decodedMeal (i j n : ℕ) :
    Measurable (fun o : Observation => (decodedState o i j n).meal) :=
  (measurable_decodedComponents i j n).2.1

theorem measurable_decodedStopped (i j n : ℕ) :
    Measurable (fun o : Observation => (decodedState o i j n).stopped) :=
  (measurable_decodedComponents i j n).2.2

theorem measurable_decodedState (i j n : ℕ) :
    Measurable (fun o : Observation => decodedState o i j n) := by
  exact Measurable.prodMk (measurable_decodedClock i j n)
    (Measurable.prodMk (measurable_decodedMeal i j n) (measurable_decodedStopped i j n))

theorem measurable_tsum_nat {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n : ℕ, Measurable (f n)) :
    Measurable (fun x : α => ∑' n : ℕ, f n x) := by
  have h : (fun x : α => ∑' n : ℕ, f n x) =
      fun x : α => ⨆ n : ℕ, ∑ k ∈ Finset.range n, f k x := by
    funext x
    exact ENNReal.tsum_eq_iSup_nat
  rw [h]
  apply Measurable.iSup
  intro n
  exact Finset.measurable_sum (Finset.range n) (fun k _ => hf k)

theorem measurable_decodedH1ENN (i j : ℕ) :
    Measurable (fun o : Observation => decodedH1ENN o i j) := by
  unfold decodedH1ENN
  exact measurable_tsum_nat (fun n => measurable_decodedMeal i j n)

theorem measurable_decodedH1 (i j : ℕ) :
    Measurable (fun o : Observation => decodedH1 o i j) := by
  unfold decodedH1
  exact ENNReal.measurable_toReal.comp (measurable_decodedH1ENN i j)

theorem measurable_decodedValueENN (i j : ℕ) :
    Measurable (fun o : Observation => decodedValueENN o i j) := by
  unfold decodedValueENN
  exact measurable_tsum_nat (fun n =>
    (measurable_decodedClock i j n).mul (measurable_decodedMeal i j n))

theorem measurable_decodedValue (i j : ℕ) :
    Measurable (fun o : Observation => decodedValue o i j) := by
  unfold decodedValue
  exact ENNReal.measurable_toReal.comp (measurable_decodedValueENN i j)


/-! ## Behaviour under permutations of the positive labels -/

theorem dObs_permObservation (π : Equiv.Perm ℕ) (o : Observation) (i j k : ℕ) :
    dObs (CountDecoder.permObservation π o) i j k =
      dObs o (π i) (π j) (π k) := by
  unfold dObs
  rw [CountDecoder.obsSep_permObservation, CountDecoder.obsSep_permObservation]

theorem mObs_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j k : ℕ) :
    mObs (CountDecoder.permObservation π o) i j k =
      mObs o (π i) (π j) (π k) := by
  unfold mObs
  rw [dObs_permObservation, CountDecoder.sideMassObs_permObservation π hπ0 hfin]

theorem restrictedSup_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (o : Observation) (i : ℕ) (s : ℝ≥0∞) (n : ℕ)
    (f g : Observation → ℕ → ℝ≥0∞)
    (hfg : ∀ k : ℕ, f (CountDecoder.permObservation π o) k = g o (π k)) :
    restrictedSup (CountDecoder.permObservation π o) i s n f =
      restrictedSup o (π i) s n g := by
  classical
  unfold restrictedSup
  have hterm : ∀ k : ℕ,
      (if CountDecoder.obsSurvivorTest (CountDecoder.permObservation π o) i s n k
        then f (CountDecoder.permObservation π o) k else 0) =
      (if CountDecoder.obsSurvivorTest o (π i) s n (π k)
        then g o (π k) else 0) := by
    intro k
    rw [CountDecoder.obsSurvivorTest_permObservation π hπ0 o i s n k, hfg k]
  simp_rw [hterm]
  let G : ℕ → ℝ≥0∞ := fun k =>
    if CountDecoder.obsSurvivorTest o (π i) s n k then g o k else 0
  exact Equiv.iSup_comp (g := G) π

theorem restrictedSup_dObs_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (o : Observation) (i j : ℕ) (s : ℝ≥0∞) (n : ℕ) :
    restrictedSup (CountDecoder.permObservation π o) i s n
        (fun o k => dObs o i j k) =
      restrictedSup o (π i) s n (fun o k => dObs o (π i) (π j) k) :=
  restrictedSup_permObservation π hπ0 o i s n _ _
    (fun k => dObs_permObservation π o i j k)

theorem restrictedSup_mObs_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j : ℕ)
    (s : ℝ≥0∞) (n : ℕ) :
    restrictedSup (CountDecoder.permObservation π o) i s n
        (fun o k => mObs o i j k) =
      restrictedSup o (π i) s n (fun o k => mObs o (π i) (π j) k) :=
  restrictedSup_permObservation π hπ0 o i s n _ _
    (fun k => mObs_permObservation π hπ0 hfin o i j k)

theorem nextClock_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (o : Observation) (i j : ℕ) (s : ℝ≥0∞) :
    nextClock (CountDecoder.permObservation π o) i j s =
      nextClock o (π i) (π j) s := by
  unfold nextClock
  apply limsup_congr
  exact Filter.Eventually.of_forall (fun n =>
    restrictedSup_dObs_permObservation π hπ0 o i j s n)

theorem nextMeal_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j : ℕ)
    (s : ℝ≥0∞) :
    nextMeal (CountDecoder.permObservation π o) i j s =
      nextMeal o (π i) (π j) s := by
  unfold nextMeal
  apply limsup_congr
  exact Filter.Eventually.of_forall (fun n =>
    restrictedSup_mObs_permObservation π hπ0 hfin o i j s n)

theorem decodedState_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j : ℕ) :
    ∀ n : ℕ, decodedState (CountDecoder.permObservation π o) i j n =
      decodedState o (π i) (π j) n
  | 0 => by
      unfold decodedState
      have hd : dObs (CountDecoder.permObservation π o) i j 0 =
          dObs o (π i) (π j) 0 := by
        have h := dObs_permObservation π o i j 0
        simpa [hπ0] using h
      have hm : mObs (CountDecoder.permObservation π o) i j 0 =
          mObs o (π i) (π j) 0 := by
        have h := mObs_permObservation π hπ0 hfin o i j 0
        simpa [hπ0] using h
      have hs : CountDecoder.obsSep (CountDecoder.permObservation π o) i j =
          CountDecoder.obsSep o (π i) (π j) :=
        CountDecoder.obsSep_permObservation π o i j
      rw [hd, hm, hs]
  | n + 1 => by
      have ih := decodedState_permObservation π hπ0 hfin o i j n
      rw [decodedState_succ, decodedState_succ, ih]
      by_cases hst : (decodedState o (π i) (π j) n).stopped = true
      · simp [hst]
      · have hst' : (decodedState o (π i) (π j) n).stopped = false := by
          cases h : (decodedState o (π i) (π j) n).stopped <;> simp_all
        simp only [hst', Bool.false_eq_true, ite_false]
        rw [nextClock_permObservation π hπ0 o i j
              (decodedState o (π i) (π j) n).clock]
        rw [nextMeal_permObservation π hπ0 hfin o i j
              (decodedState o (π i) (π j) n).clock]
        rw [CountDecoder.obsSep_permObservation]

theorem decodedH1ENN_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j : ℕ) :
    decodedH1ENN (CountDecoder.permObservation π o) i j =
      decodedH1ENN o (π i) (π j) := by
  unfold decodedH1ENN
  exact tsum_congr (fun n => by
    rw [decodedState_permObservation π hπ0 hfin o i j n])

theorem decodedH1_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j : ℕ) :
    decodedH1 (CountDecoder.permObservation π o) i j =
      decodedH1 o (π i) (π j) := by
  unfold decodedH1
  rw [decodedH1ENN_permObservation π hπ0 hfin]

theorem decodedValueENN_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j : ℕ) :
    decodedValueENN (CountDecoder.permObservation π o) i j =
      decodedValueENN o (π i) (π j) := by
  unfold decodedValueENN
  exact tsum_congr (fun n => by
    rw [decodedState_permObservation π hπ0 hfin o i j n])

theorem decodedValue_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) (i j : ℕ) :
    decodedValue (CountDecoder.permObservation π o) i j =
      decodedValue o (π i) (π j) := by
  unfold decodedValue
  rw [decodedValueENN_permObservation π hπ0 hfin]



/-! ## Deterministic record geometry -/

/-- Local constancy of the meet with a fixed point `x` near a leaf `L ≠ x`: near `L`, the meet is
`x ∧ L` and the side at that meet is the same as the side containing `L`. -/
theorem exists_ball_meet_eq_side {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    {r x L : X} (hL : RealTree.IsLeaf L) (hLr : L ≠ r) (hxL : x ≠ L) :
    ∃ ε > 0, ∀ y : X, dist y L < ε →
      meet r x y = meet r x L ∧
        y ∈ side (meet r x L) L \ {meet r x L} ∧
        side (meet r x L) y = side (meet r x L) L := by
  classical
  let b := meet r x L
  have hbL : b ∈ RealTree.segment r L := meet_le_right ht r x L
  have hbx : b ∈ RealTree.segment r x := meet_le_left ht r x L
  have hb_ne_L : b ≠ L := by
    intro hEq
    have hLseg : L ∈ RealTree.segment r x := by simpa [hEq] using hbx
    rcases hL r x hLseg with h | h
    · exact hLr h
    · exact hxL h.symm
  have hb_strict : IsStrictAncestor r b L := ⟨hbL, hb_ne_L⟩
  have hopen : IsOpen (side b L \ {b}) := strict_side_open ht hb_strict
  have hL_mem : L ∈ side b L \ {b} := by
    refine ⟨?_, hb_ne_L.symm⟩
    exact Or.inr (mem_connectedComponentIn (by simpa using hb_ne_L.symm))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen L hL_mem
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hy_mem : y ∈ side b L \ {b} := hball (Metric.mem_ball.mpr hy)
  have hy_side : y ∈ side b L := hy_mem.1
  have hy_ne_b : y ≠ b := by simpa using hy_mem.2
  have hy_comp : y ∈ connectedComponentIn ({b}ᶜ) L := by
    have h := hy_side
    rw [side, mem_insert_iff] at h
    rcases h with h | h
    · exact (hy_ne_b h).elim
    · exact h
  have hy_desc : IsAncestor r b y :=
    side_subset_descendants ht hbL hy_side
  have hside_eq : side b y = side b L := by
    unfold side
    rw [← connectedComponentIn_eq hy_comp]
  have hmeet_eq : meet r x y = b := by
    have hspec : RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r b := by
      apply Subset.antisymm
      · intro z hz
        have hzx : z ∈ RealTree.segment r x := hz.1
        have hzy : z ∈ RealTree.segment r y := hz.2
        rcases isAncestor_total_of_ancestor ht hzx hbx with hzb | hbz
        · exact hzb
        · by_contra hz_not_b
          have hz_ne_b : z ≠ b := by
            intro hEq
            exact hz_not_b (hEq ▸ RealTree.right_mem_segment r b)
          have hzbx : z ∈ RealTree.segment b x := by
            have hsplit := segment_split ht hbx
            have hmem : z ∈ RealTree.segment r b ∪ RealTree.segment b x := by
              rw [← hsplit]
              exact hzx
            rcases hmem with h | h
            · exact (hz_ne_b (isAncestor_antisymm ht h hbz)).elim
            · exact h
          have hzby : z ∈ RealTree.segment b y := by
            have hsplit := segment_split ht hy_desc
            have hmem : z ∈ RealTree.segment r b ∪ RealTree.segment b y := by
              rw [← hsplit]
              exact hzy
            rcases hmem with h | h
            · exact (hz_ne_b (isAncestor_antisymm ht h hbz)).elim
            · exact h
          have hxcomp : x ∈ connectedComponentIn ({b}ᶜ) z := by
            rw [mem_component_iff ht z x b]
            intro hb_zx
            exact hz_ne_b (PacManCrossing.eq_of_mem_segment_swap hb_zx hzbx).symm
          have hycomp : y ∈ connectedComponentIn ({b}ᶜ) z := by
            rw [mem_component_iff ht z y b]
            intro hb_zy
            exact hz_ne_b (PacManCrossing.eq_of_mem_segment_swap hb_zy hzby).symm
          have hxcomp_L : x ∈ connectedComponentIn ({b}ᶜ) L := by
            rw [connectedComponentIn_eq hy_comp, ← connectedComponentIn_eq hycomp]
            exact hxcomp
          have hnot : b ∉ RealTree.segment L x := by
            rwa [← mem_component_iff ht L x b]
          exact hnot (by
            rw [RealTree.segment_comm]
            exact meet_mem_segment_xy ht r x L)
      · intro z hz
        exact ⟨segment_prefix ht hbx hz, segment_prefix ht hy_desc hz⟩
    exact (meet_unique ht hspec).symm
  exact ⟨hmeet_eq, by simpa [b] using hy_mem, by simpa [b] using hside_eq⟩

/-- The clock of `meet r (meet r a b) c` is the minimum of the clocks of `meet r a c` and
`meet r b c` (the two meets with `c` are comparable). -/
theorem meet_min_clock {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    (r a b c : X) (τ : X → ℝ≥0∞)
    (hmono : ∀ x y, IsAncestor r x y → τ x ≤ τ y) :
    τ (meet r (meet r a b) c) = min (τ (meet r a c)) (τ (meet r b c)) := by
  let x := meet r a b
  let u := meet r c a
  let v := meet r c b
  have huc : IsAncestor r u c := meet_le_left ht r c a
  have hvc : IsAncestor r v c := meet_le_left ht r c b
  rcases isAncestor_total_of_ancestor ht huc hvc with huv | hvu
  · have hux : IsAncestor r u x := by
      have hua : IsAncestor r u a := meet_le_right ht r c a
      have hub : IsAncestor r u b := isAncestor_trans ht huv (meet_le_right ht r c b)
      have hmem : u ∈ RealTree.segment r a ∩ RealTree.segment r b := ⟨hua, hub⟩
      rw [meet_spec ht r a b] at hmem
      exact hmem
    have hux_eq : meet r x c = u := by
      have hu_m : IsAncestor r u (meet r x c) := by
        have hmem : u ∈ RealTree.segment r x ∩ RealTree.segment r c := ⟨hux, huc⟩
        rw [meet_spec ht r x c] at hmem
        exact hmem
      have hm_u : IsAncestor r (meet r x c) u := by
        have hmx : IsAncestor r (meet r x c) x := meet_le_left ht r x c
        have hmc : IsAncestor r (meet r x c) c := meet_le_right ht r x c
        have hmx_a : IsAncestor r (meet r x c) a :=
          isAncestor_trans ht hmx (meet_le_left ht r a b)
        have hmem : meet r x c ∈ RealTree.segment r c ∩ RealTree.segment r a := ⟨hmc, hmx_a⟩
        rw [meet_spec ht r c a] at hmem
        exact hmem
      exact isAncestor_antisymm ht hm_u hu_m
    have hmin : min (τ u) (τ v) = min (τ (meet r a c)) (τ (meet r b c)) := by
      dsimp only [u, v]
      rw [meet_comm ht r c a, meet_comm ht r c b]
    rw [hux_eq, ← hmin]
    exact (min_eq_left (hmono u v huv)).symm
  · have hvx : IsAncestor r v x := by
      have hvb : IsAncestor r v b := meet_le_right ht r c b
      have hva : IsAncestor r v a := isAncestor_trans ht hvu (meet_le_right ht r c a)
      have hmem : v ∈ RealTree.segment r a ∩ RealTree.segment r b := ⟨hva, hvb⟩
      rw [meet_spec ht r a b] at hmem
      exact hmem
    have hvx_eq : meet r x c = v := by
      have hv_m : IsAncestor r v (meet r x c) := by
        have hmem : v ∈ RealTree.segment r x ∩ RealTree.segment r c := ⟨hvx, hvc⟩
        rw [meet_spec ht r x c] at hmem
        exact hmem
      have hm_v : IsAncestor r (meet r x c) v := by
        have hmx : IsAncestor r (meet r x c) x := meet_le_left ht r x c
        have hmc : IsAncestor r (meet r x c) c := meet_le_right ht r x c
        have hmx_b : IsAncestor r (meet r x c) b :=
          isAncestor_trans ht hmx (meet_le_right ht r a b)
        have hmem : meet r x c ∈ RealTree.segment r c ∩ RealTree.segment r b := ⟨hmc, hmx_b⟩
        rw [meet_spec ht r c b] at hmem
        exact hmem
      exact isAncestor_antisymm ht hm_v hv_m
    have hmin : min (τ u) (τ v) = min (τ (meet r a c)) (τ (meet r b c)) := by
      dsimp only [u, v]
      rw [meet_comm ht r c a, meet_comm ht r c b]
    rw [hvx_eq, ← hmin]
    exact (min_eq_right (hmono v u hvu)).symm

/-- On the good observation event, `d_o(k)` is the clock of the meet `x ∧ a_k`. -/
theorem dObs_eq_meet_clock {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : RoutedTree X) (o : Observation) (L : ℕ → X) (i j k : ℕ)
    (ht : RealTree.IsRealTree X)
    (hmono : ∀ x y, IsAncestor T.root x y → T.τ x ≤ T.τ y)
    (hobs : ∀ a b : ℕ, CountDecoder.obsSep o a b =
      T.τ (meet T.root (L a) (L b))) :
    dObs o i j k =
      T.τ (meet T.root (meet T.root (L i) (L j)) (L k)) := by
  unfold dObs
  rw [hobs k i, hobs k j]
  rw [meet_comm ht T.root (L k) (L i), meet_comm ht T.root (L k) (L j)]
  exact (meet_min_clock ht T.root (L i) (L j) (L k) T.τ hmono).symm



/-! ## Record-state helpers -/

theorem decide_congr_prop {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

theorem recordState_succ_stopped_eq_decide {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [DecidableEq X] {T : RoutedTree X} {x : X} {m : ℕ}
    (hact : (T.recordState x m).stopped = false) :
    (T.recordState x (m + 1)).stopped =
      decide ((T.recordState x (m + 1)).B = x) := by
  rw [RoutedTree.recordState_succ]
  simp [RoutedTree.recordStep, hact]

theorem recordState_stopped_false_of_succ {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : RoutedTree X} {x : X} {n : ℕ}
    (hn : (T.recordState x (n + 1)).stopped = false) :
    (T.recordState x n).stopped = false := by
  cases h : (T.recordState x n).stopped with
  | false => rfl
  | true =>
      have htrue := PacManRecord.recordState_succ_stopped_of_stopped T x h
      rw [hn] at htrue
      exact Bool.noConfusion htrue

theorem recordState_succ_B_eq_meet_root {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : RoutedTree X} (hT : T.IsGood) {x : X} {n : ℕ}
    (hact : (T.recordState x n).stopped = false) :
    (T.recordState x (n + 1)).B = meet T.root x (T.recordState x n).L := by
  rw [PacManRecord.recordState_succ_B_of_not_stopped T x hact]
  have inv := PacManRecord.recordState_inv_of_not_stopped hT x n hact
  exact meet_rebase hT.tree inv.hBx inv.hBL

/-- At an active record state `k ≥ 1`, the current target is the side image of the forward side
`side B_k x` containing `x`. -/
theorem recordState_L_eq_sideImage {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : RoutedTree X} (hT : T.IsGood) {x : X} {k : ℕ}
    (hk : 0 < k) (hact : (T.recordState x k).stopped = false) :
    (T.recordState x k).L = T.Λ (side (T.recordState x k).B x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hact_m : (T.recordState x m).stopped = false :=
    recordState_stopped_false_of_succ hact
  have inv_m := PacManRecord.recordState_inv_of_not_stopped hT x m hact_m
  have inv_k := PacManRecord.recordState_inv_of_not_stopped hT x (m + 1) hact
  set B := (T.recordState x m).B with hB
  set Lm := (T.recordState x m).L with hLm
  set Bk := (T.recordState x (m + 1)).B with hBk
  set Lk := (T.recordState x (m + 1)).L with hLk
  have hBk_eq : Bk = meet B x Lm := by
    rw [hBk, PacManRecord.recordState_succ_B_of_not_stopped T x hact_m, hB, hLm]
  have hBk_ne_x : Bk ≠ x := inv_k.hBne (Nat.succ_ne_zero m)
  have hb_branch : IsBranchpoint (meet B x Lm) := by
    have h := inv_k.hBbranch (Nat.succ_ne_zero m)
    rw [← hBk, hBk_eq] at h
    exact h
  have hLk_eq : Lk = T.Λ (oppSide T.root (meet B x Lm) Lm) := by
    have h := PacManRecord.recordState_succ_L_eq_Λ_of_isBranchpoint T x hact_m hb_branch
    rw [hLk, hB, hLm]
    exact h
  have hmeet_ne_root : meet B x Lm ≠ T.root := by
    intro hroot
    exact PacManExhaustion.root_not_isBranchpoint hT
      (by rw [← hroot]; exact hb_branch)
  have hLm_strict : IsStrictAncestor T.root (meet B x Lm) Lm := by
    refine ⟨?_, ?_⟩
    · exact PacManCrossing.mem_segment_of_mem_segment_right inv_m.hBL
        (meet_le_right hT.tree B x Lm)
    · intro hEq
      exact PacManRecord.isLeaf_not_isBranchpoint hT inv_m.hLleaf
        (by rw [hEq] at hb_branch; exact hb_branch)
  have hx_strict : IsStrictAncestor T.root (meet B x Lm) x := by
    refine ⟨?_, ?_⟩
    · have h := inv_k.hBx
      rw [← hBk, hBk_eq] at h
      exact h
    · have h := inv_k.hBne (Nat.succ_ne_zero m)
      rw [← hBk, hBk_eq] at h
      exact h
  have hsep : x ∉ side (meet B x Lm) Lm := by
    rw [mem_side_iff hT.tree (meet B x Lm) Lm x]
    rintro (hEq | hnot)
    · apply hBk_ne_x
      rw [hBk_eq]
      exact hEq.symm
    · exact hnot (meet_mem_segment_xy hT.tree B x Lm)
  have hside_opp : oppSide T.root (meet B x Lm) Lm = side (meet B x Lm) x :=
    oppSide_eq_side hT.tree hT.binary hmeet_ne_root hb_branch hLm_strict hx_strict hsep
  have hLk_eq'' : Lk = T.Λ (side Bk x) := by
    rw [hLk_eq, hBk_eq, hside_opp]
  exact hLk_eq''

/-- On a good tree, `τ x = τ y` iff `x = y` for ancestors `x ⪯ y` with `y` a non-leaf. -/
theorem decide_clock_eq_of_ancestor {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [DecidableEq X] {T : RoutedTree X} (hT : T.IsGood) {x y : X}
    (hxy : IsAncestor T.root x y) (hy : ¬ RealTree.IsLeaf y) :
    decide (T.τ x = T.τ y) = decide (x = y) := by
  classical
  by_cases hEq : x = y
  · subst hEq
    simp
  · have hstrict : IsStrictAncestor T.root x y := ⟨hxy, hEq⟩
    have hlt := hT.clock_strict x y hstrict hy
    have hne : ¬ (T.τ x = T.τ y) := ne_of_lt hlt
    simp only [hEq, decide_false]
    rw [decide_eq_false_iff_not]
    exact hne



/-! ## The almost-sure decoder facts -/

/-- The almost-sure deterministic facts used by the backward-record decoder. -/
structure DecoderGood (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) : Prop where
  isGood : (routedCutTree f u p).IsGood
  bridge : BridgeData f u p
  arcGood : ArcGood f u p
  obsSep_eq : ∀ i k : ℕ,
    CountDecoder.obsSep (sourceTripleCode f u p) i k =
      (routedCutTree f u p).τ
        (meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p k))
  sideMass_eq : ∀ (k : ℕ) (b : CutTreeCarrier f u p),
    IsStrictAncestor (cutTreeRoot f u p) b (cutLabel f u p k) →
    CountDecoder.sideMassObs (sourceTripleCode f u p) k ((routedCutTree f u p).τ b) =
      ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
        (side b (cutLabel f u p k))
  survivor_exists : ∀ (n : ℕ) (b : CutTreeCarrier f u p),
    IsBranchpoint b → ∀ (A : Set (CutTreeCarrier f u p)),
      GenuineSide f u p b A → ∀ {i j : ℕ}, 0 < i → 0 < j →
      cutLabel f u p i ∈ A \ {b} →
      cutLabel f u p j ∈ descendants (cutTreeRoot f u p) b \ A →
      ∃ k : ℕ, 0 < k ∧
        CountDecoder.obsSurvivorTest (sourceTripleCode f u p) i
          ((routedCutTree f u p).τ b) n k
  survivor_dist : ∀ (b : CutTreeCarrier f u p),
    IsBranchpoint b → ∀ (A : Set (CutTreeCarrier f u p)),
      GenuineSide f u p b A → ∀ {i j : ℕ}, 0 < i → 0 < j →
      cutLabel f u p i ∈ A \ {b} →
      cutLabel f u p j ∈ descendants (cutTreeRoot f u p) b \ A →
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 0 < k →
        CountDecoder.obsSurvivorTest (sourceTripleCode f u p) i
          ((routedCutTree f u p).τ b) n k →
        dist (cutLabel f u p k) ((routedCutTree f u p).Λ A) < ε
  meet_positive_labels : ∀ i j : ℕ, i ≠ j →
    cutLabel f u p (i + 1) ≠ cutLabel f u p (j + 1) →
    IsBranchpoint (meet (cutTreeRoot f u p)
        (cutLabel f u p (i + 1)) (cutLabel f u p (j + 1))) ∧
      IsStrictAncestor (cutTreeRoot f u p)
        (meet (cutTreeRoot f u p)
          (cutLabel f u p (i + 1)) (cutLabel f u p (j + 1)))
        (cutLabel f u p (i + 1)) ∧
      IsStrictAncestor (cutTreeRoot f u p)
        (meet (cutTreeRoot f u p)
          (cutLabel f u p (i + 1)) (cutLabel f u p (j + 1)))
        (cutLabel f u p (j + 1))
  positive_labels_distinct : ∀ i j : ℕ, i ≠ j →
    cutLabel f u p (i + 1) ≠ cutLabel f u p (j + 1)

theorem ae_decoderGood
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), DecoderGood (e ω) (v ω) (points ω) := by
  filter_upwards [CutTreeGood.ae_routedCutTree_isGood hP, CutUniqueness.ae_bridgeData hP,
    ae_arcGood hP, CountDecoder.ae_obsSep_eq_meet_clock hP,
    CountDecoder.ae_sideMassObs_eq hP, CountDecoder.ae_obsSurvivorTest_exists hP,
    CountDecoder.ae_obsSurvivorTest_dist hP,
    ae_cutTree_meet_positive_labels hP,
    CutTreeClock.ae_cutTree_positive_labels_distinct hP]
    with ω hg hb ha hsep hmass hex hdist hmeet hdistinct
  exact ⟨hg, hb, ha, hsep, hmass, hex, hdist,
    fun i j hij hne => ⟨(hmeet i j hij hne).1, (hmeet i j hij hne).2.1,
      (hmeet i j hij hne).2.2.1⟩, hdistinct⟩



/-! ## C4: correctness of the backward-record recursion -/

/-- On the good event, one step of the observable recursion at an active record state `m ≥ 1`
computes the next record clock and meal. -/
theorem nextClock_nextMeal_eq_recordState
    {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (h : DecoderGood f u p)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j)
    {x : CutTreeCarrier f u p}
    (hx : x = meet (cutTreeRoot f u p) (cutLabel f u p i) (cutLabel f u p j))
    (hxbranch : IsBranchpoint x)
    {m : ℕ} (hm : 0 < m)
    (hact : ((routedCutTree f u p).recordState x m).stopped = false) :
    nextClock (sourceTripleCode f u p) i j
        ((routedCutTree f u p).τ ((routedCutTree f u p).recordState x m).B) =
      (routedCutTree f u p).τ ((routedCutTree f u p).recordState x (m + 1)).B ∧
    nextMeal (sourceTripleCode f u p) i j
        ((routedCutTree f u p).τ ((routedCutTree f u p).recordState x m).B) =
      ((routedCutTree f u p).recordState x (m + 1)).meal := by
  classical
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  let r := T.root
  let L := cutLabel f u p
  have hT : T.IsGood := h.isGood
  have hx_nonleaf : ¬ RealTree.IsLeaf x :=
    fun hl => PacManRecord.isLeaf_not_isBranchpoint hT hl hxbranch
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hij0 : i0 ≠ j0 := by omega
  have hLi_ne_Lj : L (i0 + 1) ≠ L (j0 + 1) :=
    h.positive_labels_distinct i0 j0 hij0
  have hmb := h.meet_positive_labels i0 j0 hij0 hLi_ne_Lj
  have hx' : x = meet r (L (i0 + 1)) (L (j0 + 1)) := by
    simpa [T, r, L, routedCutTree] using hx
  have hx_li : IsStrictAncestor r x (L (i0 + 1)) := by
    have h' : IsStrictAncestor r (meet r (L (i0 + 1)) (L (j0 + 1))) (L (i0 + 1)) := by
      simpa [T, r, L, routedCutTree] using hmb.2.1
    rwa [← hx'] at h'
  have hx_lj : IsStrictAncestor r x (L (j0 + 1)) := by
    have h' : IsStrictAncestor r (meet r (L (i0 + 1)) (L (j0 + 1))) (L (j0 + 1)) := by
      simpa [T, r, L, routedCutTree] using hmb.2.2
    rwa [← hx'] at h'
  have inv_m := PacManRecord.recordState_inv_of_not_stopped hT x m hact
  let B := (T.recordState x m).B
  let Lm := (T.recordState x m).L
  have hmne : m ≠ 0 := Nat.ne_of_gt hm
  have hB_branch : IsBranchpoint B := inv_m.hBbranch hmne
  have hB_ne_x : B ≠ x := inv_m.hBne hmne
  have hB_strict_x : IsStrictAncestor r B x := ⟨inv_m.hBx, hB_ne_x⟩
  have hB_strict_Li : IsStrictAncestor r B (L (i0 + 1)) :=
    isStrictAncestor_trans hT.tree hB_strict_x hx_li
  have hLi_A : L (i0 + 1) ∈ side B x := by
    rw [same_side_iff hT.tree hB_strict_x hB_strict_Li]
    have hmeet : meet r x (L (i0 + 1)) = x :=
      (meet_eq_left_iff hT.tree r x (L (i0 + 1))).mpr hx_li.1
    rwa [hmeet]
  have hLi_ne_B : L (i0 + 1) ≠ B := by
    intro hEq
    exact hB_ne_x (isAncestor_antisymm hT.tree inv_m.hBx (by rw [← hEq]; exact hx_li.1))
  let A : Set (CutTreeCarrier f u p) := side B x
  have hA : GenuineSide f u p B A := ⟨hB_branch, x, hB_strict_x, Or.inl rfl⟩
  have hLi_mem : L (i0 + 1) ∈ A \ {B} := ⟨hLi_A, by simpa [Set.mem_singleton_iff] using hLi_ne_B⟩
  have hLm_eq : Lm = T.Λ A := by
    have := recordState_L_eq_sideImage hT hm hact
    simpa [B, Lm, A] using this
  obtain ⟨i', j', hcross⟩ := exists_crosses h.bridge h.arcGood hA
  have hjout_mem : L (j' + 1) ∈ descendants r B \ A := hcross.2
  have hB_ne_root : B ≠ T.root := by
    intro hEq
    apply PacManExhaustion.root_not_isBranchpoint hT
    rw [← hEq]
    exact hB_branch
  have hLm_ne_root : Lm ≠ r := by
    intro hEq
    have hmem : IsAncestor r B r := by
      have h' : IsAncestor r B Lm := by simpa [r] using (inv_m.hBLstrict hmne).1
      rwa [hEq] at h'
    exact hB_ne_root (isAncestor_antisymm hT.tree hmem (RealTree.left_mem_segment r B))
  have hx_ne_Lm : x ≠ Lm := by
    intro hEq
    exact PacManRecord.isLeaf_not_isBranchpoint hT (hEq ▸ inv_m.hLleaf) hxbranch
  obtain ⟨ε, hε, hball⟩ :=
    exists_ball_meet_eq_side hT.tree inv_m.hLleaf hLm_ne_root hx_ne_Lm
  obtain ⟨N, hN⟩ := h.survivor_dist B hB_branch A hA
    (by omega : 0 < i0 + 1) (by omega : 0 < j' + 1) hLi_mem hjout_mem ε hε
  have hB'_eq : (T.recordState x (m + 1)).B = meet r x Lm := by
    simpa [B, Lm, T, r, routedCutTree] using recordState_succ_B_eq_meet_root hT hact
  have hmeal_eq : (T.recordState x (m + 1)).meal = (T.ν : Measure _) (side (meet r x Lm) Lm) := by
    rw [PacManRecord.recordState_succ_meal_of_not_stopped T x hact]
    have hB'' : meet (T.recordState x m).B x (T.recordState x m).L = meet r x Lm := by
      rw [← PacManRecord.recordState_succ_B_of_not_stopped T x hact]
      exact hB'_eq
    rw [hB'']
  -- Supremum at every horizon `n ≥ N`
  have hclock_sup : ∀ n ≥ N,
      restrictedSup o (i0 + 1) (T.τ B) n (fun o k => dObs o (i0 + 1) (j0 + 1) k) =
        T.τ (meet r x Lm) := by
    intro n hn
    apply le_antisymm
    · unfold restrictedSup
      apply iSup_le
      intro k
      by_cases hQ : CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
      · rw [ite_eq_left hQ]
        dsimp only
        have hkpos : 0 < k := hQ.1
        have hdist : dist (L k) Lm < ε := by
          have h' := hN n hn k hkpos hQ
          rwa [← hLm_eq] at h'
        obtain ⟨hmeet_k, -, -⟩ := hball (L k) hdist
        rw [dObs_eq_meet_clock T o L (i0 + 1) (j0 + 1) k hT.tree h.bridge.clock_mono h.obsSep_eq]
        rw [← hx', hmeet_k]
      · rw [ite_eq_right hQ]
        exact zero_le
    · obtain ⟨k, hkpos, hQ⟩ :=
        h.survivor_exists n B hB_branch A hA (by omega : 0 < i0 + 1)
          (by omega : 0 < j' + 1) hLi_mem hjout_mem
      have hle : (if CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
            then dObs o (i0 + 1) (j0 + 1) k else 0) ≤
          restrictedSup o (i0 + 1) (T.τ B) n (fun o k => dObs o (i0 + 1) (j0 + 1) k) := by
        unfold restrictedSup
        exact le_iSup (fun k => if CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
          then dObs o (i0 + 1) (j0 + 1) k else 0) k
      have hdist : dist (L k) Lm < ε := by
        have h' := hN n hn k hkpos hQ
        rwa [← hLm_eq] at h'
      obtain ⟨hmeet_k, -, -⟩ := hball (L k) hdist
      have hval : (if CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
            then dObs o (i0 + 1) (j0 + 1) k else 0) = T.τ (meet r x Lm) := by
        rw [ite_eq_left hQ]
        rw [dObs_eq_meet_clock T o L (i0 + 1) (j0 + 1) k hT.tree h.bridge.clock_mono h.obsSep_eq]
        rw [← hx', hmeet_k]
      rwa [hval] at hle
  have hmeal_sup : ∀ n ≥ N,
      restrictedSup o (i0 + 1) (T.τ B) n (fun o k => mObs o (i0 + 1) (j0 + 1) k) =
        (T.ν : Measure _) (side (meet r x Lm) Lm) := by
    intro n hn
    apply le_antisymm
    · unfold restrictedSup
      apply iSup_le
      intro k
      by_cases hQ : CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
      · rw [ite_eq_left hQ]
        dsimp only
        have hkpos : 0 < k := hQ.1
        have hdist : dist (L k) Lm < ε := by
          have h' := hN n hn k hkpos hQ
          rwa [← hLm_eq] at h'
        obtain ⟨hmeet_k, hy_mem, hside_k⟩ := hball (L k) hdist
        have hd : dObs o (i0 + 1) (j0 + 1) k = T.τ (meet r x Lm) := by
          rw [dObs_eq_meet_clock T o L (i0 + 1) (j0 + 1) k hT.tree h.bridge.clock_mono h.obsSep_eq]
          rw [← hx', hmeet_k]
        have hstrict : IsStrictAncestor r (meet r x Lm) (L k) := by
          refine ⟨side_subset_descendants hT.tree (meet_le_right hT.tree r x Lm) hy_mem.1, ?_⟩
          intro hEq
          exact hy_mem.2 (by simpa using hEq.symm)
        unfold mObs
        rw [hd, h.sideMass_eq k (meet r x Lm) hstrict, hside_k]
      · rw [ite_eq_right hQ]
        exact zero_le
    · obtain ⟨k, hkpos, hQ⟩ :=
        h.survivor_exists n B hB_branch A hA (by omega : 0 < i0 + 1)
          (by omega : 0 < j' + 1) hLi_mem hjout_mem
      have hle : (if CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
            then mObs o (i0 + 1) (j0 + 1) k else 0) ≤
          restrictedSup o (i0 + 1) (T.τ B) n (fun o k => mObs o (i0 + 1) (j0 + 1) k) := by
        unfold restrictedSup
        exact le_iSup (fun k => if CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
          then mObs o (i0 + 1) (j0 + 1) k else 0) k
      have hdist : dist (L k) Lm < ε := by
        have h' := hN n hn k hkpos hQ
        rwa [← hLm_eq] at h'
      obtain ⟨hmeet_k, hy_mem, hside_k⟩ := hball (L k) hdist
      have hd : dObs o (i0 + 1) (j0 + 1) k = T.τ (meet r x Lm) := by
        rw [dObs_eq_meet_clock T o L (i0 + 1) (j0 + 1) k hT.tree h.bridge.clock_mono h.obsSep_eq]
        rw [← hx', hmeet_k]
      have hstrict : IsStrictAncestor r (meet r x Lm) (L k) := by
        refine ⟨side_subset_descendants hT.tree (meet_le_right hT.tree r x Lm) hy_mem.1, ?_⟩
        intro hEq
        exact hy_mem.2 (by simpa using hEq.symm)
      have hval : (if CountDecoder.obsSurvivorTest o (i0 + 1) (T.τ B) n k
            then mObs o (i0 + 1) (j0 + 1) k else 0) =
          (T.ν : Measure _) (side (meet r x Lm) Lm) := by
        rw [ite_eq_left hQ]
        unfold mObs
        rw [hd, h.sideMass_eq k (meet r x Lm) hstrict, hside_k]
      rwa [hval] at hle
  constructor
  · unfold nextClock
    rw [limsup_congr (Filter.eventually_atTop.mpr ⟨N, hclock_sup⟩), limsup_const]
    exact congrArg (fun z => T.τ z) hB'_eq.symm
  · unfold nextMeal
    rw [limsup_congr (Filter.eventually_atTop.mpr ⟨N, hmeal_sup⟩), limsup_const]
    exact hmeal_eq.symm



/-- On the good event, the totalized observable recursion reproduces the backward record
sequence of every branchpoint `x = a_i ∧ a_j` for distinct positive labels `i, j`. -/
theorem decodedState_eq_recordState
    {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : DecoderGood f u p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    ∀ n : ℕ,
      (decodedState (sourceTripleCode f u p) i j n).clock =
        (routedCutTree f u p).τ
          ((routedCutTree f u p).recordState (branchMeet f u p i j) (n + 1)).B ∧
      (decodedState (sourceTripleCode f u p) i j n).meal =
        ((routedCutTree f u p).recordState (branchMeet f u p i j) (n + 1)).meal ∧
      (decodedState (sourceTripleCode f u p) i j n).stopped =
        ((routedCutTree f u p).recordState (branchMeet f u p i j) (n + 1)).stopped := by
  classical
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  let L := cutLabel f u p
  let x := branchMeet f u p i j
  have hT : T.IsGood := hg.isGood
  have hx_def : x = meet T.root (L i) (L j) := rfl
  have hxbranch : IsBranchpoint x := by
    obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have h := hg.meet_positive_labels i0 j0 (by omega)
      (hg.positive_labels_distinct i0 j0 (by omega))
    simpa [x, branchMeet, T, L, routedCutTree] using h.1
  have hx_nonleaf : ¬ RealTree.IsLeaf x :=
    fun hl => PacManRecord.isLeaf_not_isBranchpoint hT hl hxbranch
  change ∀ n : ℕ,
    (decodedState o i j n).clock = T.τ (T.recordState x (n + 1)).B ∧
      (decodedState o i j n).meal = (T.recordState x (n + 1)).meal ∧
        (decodedState o i j n).stopped = (T.recordState x (n + 1)).stopped
  intro n
  induction n with
  | zero =>
      have hB1 : (T.recordState x 1).B = meet T.root x (L 0) := by
        have h := recordState_succ_B_eq_meet_root hT (x := x) (n := 0)
          (by rfl : (T.recordState x 0).stopped = false)
        simpa [L, T, routedCutTree] using h
      have h0clock : dObs o i j 0 = T.τ (T.recordState x 1).B := by
        rw [dObs_eq_meet_clock T o L i j 0 hT.tree hg.bridge.clock_mono hg.obsSep_eq]
        rw [← hx_def, hB1]
      have hL0_leaf : RealTree.IsLeaf (L 0) := by
        simpa [L, T, routedCutTree] using hT.initialTarget_leaf.1
      have hL0_ne_root : L 0 ≠ T.root := by
        simpa [L, T, routedCutTree] using hT.initialTarget_leaf.2
      have hx_ne_L0 : x ≠ L 0 :=
        fun hEq => PacManRecord.isLeaf_not_isBranchpoint hT (hEq ▸ hL0_leaf) hxbranch
      have hB1_ne_L0 : (T.recordState x 1).B ≠ L 0 := by
        intro hEq
        have hmeet : meet T.root x (L 0) = L 0 := by
          rw [← hB1]
          exact hEq
        have hanc : IsAncestor T.root (L 0) x :=
          (meet_eq_right_iff hT.tree T.root x (L 0)).mp hmeet
        rcases hL0_leaf T.root x hanc with hR | hX
        · exact hL0_ne_root hR
        · exact hx_ne_L0 hX.symm
      have hB1_strict : IsStrictAncestor T.root (T.recordState x 1).B (L 0) := by
        refine ⟨?_, hB1_ne_L0⟩
        rw [hB1]
        exact meet_le_right hT.tree T.root x (L 0)
      have h0meal : mObs o i j 0 = (T.recordState x 1).meal := by
        unfold mObs
        rw [h0clock, hg.sideMass_eq 0 (T.recordState x 1).B hB1_strict]
        rw [PacManRecord.recordState_succ_meal_of_not_stopped T x
          (by rfl : (T.recordState x 0).stopped = false)]
        have hraw : meet (T.recordState x 0).B x (T.recordState x 0).L =
            meet T.root x (L 0) := by
          rw [← PacManRecord.recordState_succ_B_of_not_stopped T x
              (by rfl : (T.recordState x 0).stopped = false),
            recordState_succ_B_eq_meet_root hT (x := x) (n := 0)
              (by rfl : (T.recordState x 0).stopped = false)]
          simp [T, L, routedCutTree]
        rw [hraw, ← hB1]
        simp [T, routedCutTree]
      have hsep_ij : CountDecoder.obsSep o i j = T.τ x := by
        rw [hg.obsSep_eq i j]
        simpa [T, L, routedCutTree] using congrArg T.τ hx_def.symm
      have h0stop : decide (dObs o i j 0 = CountDecoder.obsSep o i j) =
          (T.recordState x 1).stopped := by
        rw [recordState_succ_stopped_eq_decide (T := T) (x := x) (m := 0)
          (by rfl : (T.recordState x 0).stopped = false)]
        apply decide_congr_prop
        rw [h0clock, hsep_ij]
        change T.τ (T.recordState x 1).B = T.τ x ↔ (T.recordState x 1).B = x
        constructor
        · intro hEq
          by_contra hne
          have hanc : IsAncestor T.root (T.recordState x 1).B x := by
            rw [hB1]
            exact meet_le_left hT.tree T.root x (L 0)
          have hstrict : IsStrictAncestor T.root (T.recordState x 1).B x := ⟨hanc, hne⟩
          exact (ne_of_lt (hT.clock_strict _ _ hstrict hx_nonleaf)) hEq
        · intro hEq
          rw [hEq]
      refine ⟨?_, ?_, ?_⟩
      · change dObs o i j 0 = T.τ (T.recordState x 1).B
        exact h0clock
      · change mObs o i j 0 = (T.recordState x 1).meal
        exact h0meal
      · change decide (dObs o i j 0 = CountDecoder.obsSep o i j) =
          (T.recordState x 1).stopped
        exact h0stop
  | succ n ih =>
      obtain ⟨ihc, ihm, ihs⟩ := ih
      by_cases hstop : (T.recordState x (n + 1)).stopped = true
      · have hdec_stop : (decodedState o i j n).stopped = true := by
          rw [ihs]
          exact hstop
        have hrec_succ := PacManRecord.recordState_succ_of_stopped T x hstop
        have hdec_succ : decodedState o i j (n + 1) =
            ((decodedState o i j n).clock, (0 : ℝ≥0∞), true) := by
          rw [decodedState_succ, hdec_stop]
          simp
        refine ⟨?_, ?_, ?_⟩
        · change (decodedState o i j (n + 1)).clock = T.τ (T.recordState x (n + 2)).B
          rw [hdec_succ, hrec_succ]
          simpa [DecodedState.clock] using ihc
        · change (decodedState o i j (n + 1)).meal = (T.recordState x (n + 2)).meal
          rw [hdec_succ, hrec_succ]
          simp [DecodedState.meal]
        · change (decodedState o i j (n + 1)).stopped =
            (T.recordState x (n + 2)).stopped
          rw [hdec_succ, hrec_succ]
          change true = (T.recordState x (n + 1)).stopped
          rw [hstop]
      · have hstop_false : (T.recordState x (n + 1)).stopped = false := by
          cases h : (T.recordState x (n + 1)).stopped <;> simp_all
        have hdec_stop : (decodedState o i j n).stopped = false := by
          rw [ihs]
          exact hstop_false
        have hstep := nextClock_nextMeal_eq_recordState hg hi hj hij
          (x := x) (by rfl : x = meet (cutTreeRoot f u p)
            (cutLabel f u p i) (cutLabel f u p j))
          hxbranch (m := n + 1) (by omega) hstop_false
        have hdec_succ : decodedState o i j (n + 1) =
            (nextClock o i j (decodedState o i j n).clock,
              nextMeal o i j (decodedState o i j n).clock,
              decide (nextClock o i j (decodedState o i j n).clock =
                CountDecoder.obsSep o i j)) := by
          rw [decodedState_succ, hdec_stop]
          simp
        refine ⟨?_, ?_, ?_⟩
        · change (decodedState o i j (n + 1)).clock = T.τ (T.recordState x (n + 2)).B
          rw [hdec_succ]
          change nextClock o i j (decodedState o i j n).clock = T.τ (T.recordState x (n + 2)).B
          rw [ihc]
          exact hstep.1
        · change (decodedState o i j (n + 1)).meal = (T.recordState x (n + 2)).meal
          rw [hdec_succ]
          change nextMeal o i j (decodedState o i j n).clock = (T.recordState x (n + 2)).meal
          rw [ihc]
          exact hstep.2
        · change (decodedState o i j (n + 1)).stopped =
            (T.recordState x (n + 2)).stopped
          rw [hdec_succ]
          change decide (nextClock o i j (decodedState o i j n).clock =
            CountDecoder.obsSep o i j) = (T.recordState x (n + 2)).stopped
          rw [ihc]
          rw [recordState_succ_stopped_eq_decide (T := T) (x := x) (m := n + 1) hstop_false]
          apply decide_congr_prop
          have hsep_ij : CountDecoder.obsSep o i j = T.τ x := by
            rw [hg.obsSep_eq i j]
            simpa [T, L, routedCutTree] using congrArg T.τ hx_def.symm
          rw [hstep.1, hsep_ij]
          constructor
          · intro hEq
            by_contra hne
            have hanc : IsAncestor T.root (T.recordState x (n + 2)).B x := by
              have hB2 := recordState_succ_B_eq_meet_root hT (x := x) (n := n + 1) hstop_false
              rw [hB2]
              exact meet_le_left hT.tree T.root x (T.recordState x (n + 1)).L
            have hstrict : IsStrictAncestor T.root (T.recordState x (n + 2)).B x :=
              ⟨hanc, hne⟩
            exact (ne_of_lt (hT.clock_strict _ _ hstrict hx_nonleaf)) hEq
          · intro hEq
            rw [hEq]

/-- Almost surely, the decoded state reproduces the backward record sequence at every
branchpoint `x = a_i ∧ a_j` for distinct positive labels `i, j`. -/
theorem ae_decodedState_eq_recordState
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (i j : ℕ), 0 < i → 0 < j → i ≠ j → ∀ n : ℕ,
        (decodedState (sourceTripleCode (e ω) (v ω) (points ω)) i j n).clock =
          (routedCutTree (e ω) (v ω) (points ω)).τ
            ((routedCutTree (e ω) (v ω) (points ω)).recordState
              (branchMeet (e ω) (v ω) (points ω) i j) (n + 1)).B ∧
        (decodedState (sourceTripleCode (e ω) (v ω) (points ω)) i j n).meal =
          ((routedCutTree (e ω) (v ω) (points ω)).recordState
            (branchMeet (e ω) (v ω) (points ω) i j) (n + 1)).meal ∧
        (decodedState (sourceTripleCode (e ω) (v ω) (points ω)) i j n).stopped =
          ((routedCutTree (e ω) (v ω) (points ω)).recordState
            (branchMeet (e ω) (v ω) (points ω) i j) (n + 1)).stopped := by
  filter_upwards [ae_decoderGood hP] with ω hg
  intro i j hi hj hij
  exact decodedState_eq_recordState hg hi hj hij



/-! ## C5: decoded branchpoint graph -/

/-- Every branchpoint of the form `a_i ∧ a_j` for distinct positive labels `i, j` is a
branchpoint. -/
theorem branchMeet_isBranchpoint {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : DecoderGood f u p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    IsBranchpoint (branchMeet f u p i j) := by
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hij0 : i0 ≠ j0 := by omega
  have h := hg.meet_positive_labels i0 j0 hij0
    (hg.positive_labels_distinct i0 j0 hij0)
  simpa [branchMeet] using h.1

/-- The canonical proof that `h₁ x ∈ [0, 1]` at a branchpoint `x` of a good routed tree. -/
theorem h1MemI {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : RoutedTree X) {x : X} (hT : T.IsGood) (hxbranch : IsBranchpoint x) :
    T.h₁ x ∈ Icc (0 : ℝ) 1 :=
  PacManRecord.h₁_mem_I hT
    (PacManRecord.exists_recordStopsAt_of_isBranchpoint hT hxbranch).choose_spec hxbranch

/-- On the good event, the decoded mass `X_o(i, j)` is `h₁` at the branchpoint `a_i ∧ a_j`. -/
theorem decodedH1_eq {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : DecoderGood f u p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    decodedH1 (sourceTripleCode f u p) i j =
      (routedCutTree f u p).h₁ (branchMeet f u p i j) := by
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  let x := branchMeet f u p i j
  have hsum : decodedH1ENN o i j = ∑' n : ℕ, (T.recordState x (n + 1)).meal := by
    unfold decodedH1ENN
    exact tsum_congr (fun n => (decodedState_eq_recordState hg hi hj hij n).2.1)
  unfold decodedH1
  rw [hsum]
  rfl

/-- On the good event, the decoded graph value `Y_o(i, j)` in `ℝ≥0∞` is `F(h₁ x)` at the
branchpoint `x = a_i ∧ a_j`. -/
theorem decodedValueENN_eq_of_recordStopsAt
    {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : DecoderGood f u p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j)
    {N : ℕ}
    (hstops : PacManRecord.RecordStopsAt (routedCutTree f u p) (branchMeet f u p i j) N)
    (hxbranch : IsBranchpoint (branchMeet f u p i j))
    (hI : (routedCutTree f u p).h₁ (branchMeet f u p i j) ∈ Icc (0 : ℝ) 1) :
    decodedValueENN (sourceTripleCode f u p) i j =
      (routedCutTree f u p).pacValueENN
        ⟨(routedCutTree f u p).h₁ (branchMeet f u p i j), hI⟩ := by
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  let x := branchMeet f u p i j
  have hfun : ∀ n : ℕ,
      (decodedState o i j n).clock * (decodedState o i j n).meal =
        T.τ (T.recordState x (n + 1)).B * (T.recordState x (n + 1)).meal := by
    intro n
    have h := decodedState_eq_recordState hg hi hj hij n
    rw [h.1, h.2.1]
  unfold decodedValueENN
  rw [tsum_congr hfun]
  rw [PacManRecord.pacValueENN_h₁_eq_sum hg.isGood hstops hxbranch hI]
  apply tsum_eq_sum
  intro n hn
  have hNn : N ≤ n := by simpa [Finset.mem_range] using hn
  have hmeal0 : (T.recordState x (n + 1)).meal = 0 :=
    T.recordState_meal_eq_zero_of_stopped_of_lt x hstops.1 (by omega)
  rw [hmeal0, mul_zero]

/-- On the good event, the decoded graph value `Y_o(i, j)` is `pacValue (h₁ x)`. -/
theorem decodedValue_eq_of_recordStopsAt
    {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : DecoderGood f u p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j)
    {N : ℕ}
    (hstops : PacManRecord.RecordStopsAt (routedCutTree f u p) (branchMeet f u p i j) N)
    (hxbranch : IsBranchpoint (branchMeet f u p i j))
    (hI : (routedCutTree f u p).h₁ (branchMeet f u p i j) ∈ Icc (0 : ℝ) 1) :
    decodedValue (sourceTripleCode f u p) i j =
      (routedCutTree f u p).pacValue
        ⟨(routedCutTree f u p).h₁ (branchMeet f u p i j), hI⟩ := by
  unfold decodedValue
  rw [decodedValueENN_eq_of_recordStopsAt hg hi hj hij hstops hxbranch hI]
  rfl

/-- On the good event, the decoded graph value `Y_o(i, j)` is `pacValue (h₁ x)` (canonical
`[0,1]` membership proof). -/
theorem decodedValue_eq {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : DecoderGood f u p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    decodedValue (sourceTripleCode f u p) i j =
      (routedCutTree f u p).pacValue
        ⟨(routedCutTree f u p).h₁ (branchMeet f u p i j),
          h1MemI (routedCutTree f u p) hg.isGood (branchMeet_isBranchpoint (i := i) (j := j) hg hi hj hij)⟩ := by
  have hxbranch := branchMeet_isBranchpoint hg hi hj hij
  obtain ⟨N, hstops⟩ := PacManRecord.exists_recordStopsAt_of_isBranchpoint hg.isGood hxbranch
  exact decodedValue_eq_of_recordStopsAt hg hi hj hij hstops hxbranch
    (PacManRecord.h₁_mem_I hg.isGood hstops hxbranch)

/-- On the good event, the decoded graph value `Y_o(i, j)` is `pacPath (h₁ x)`. -/
theorem decodedValue_eq_pacPath {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : DecoderGood f u p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    decodedValue (sourceTripleCode f u p) i j =
      (routedCutTree f u p).pacPath
        ⟨(routedCutTree f u p).h₁ (branchMeet f u p i j),
          h1MemI (routedCutTree f u p) hg.isGood (branchMeet_isBranchpoint (i := i) (j := j) hg hi hj hij)⟩ := by
  rw [decodedValue_eq hg hi hj hij]
  exact (RoutedTree.pacPath_apply_of_continuous (routedCutTree f u p)
    (RoutedTree.IsGood.pacValue_continuous hg.isGood).2 _).symm

/-- Almost surely, the decoded mass is `h₁` at every branchpoint `a_i ∧ a_j` for distinct
positive labels `i, j`. -/
theorem ae_decodedH1_eq
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (i j : ℕ), 0 < i → 0 < j → i ≠ j →
        decodedH1 (sourceTripleCode (e ω) (v ω) (points ω)) i j =
          (routedCutTree (e ω) (v ω) (points ω)).h₁
            (branchMeet (e ω) (v ω) (points ω) i j) := by
  filter_upwards [ae_decoderGood hP] with ω hg
  intro i j hi hj hij
  exact decodedH1_eq hg hi hj hij


/-- Almost surely, the decoded graph value is `pacValue (h₁ x)` at every branchpoint
`a_i ∧ a_j` for distinct positive labels `i, j`. -/
theorem ae_decodedValue_eq
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (hg : DecoderGood (e ω) (v ω) (points ω)) (i j : ℕ)
        (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j),
        decodedValue (sourceTripleCode (e ω) (v ω) (points ω)) i j =
          (routedCutTree (e ω) (v ω) (points ω)).pacValue
            ⟨(routedCutTree (e ω) (v ω) (points ω)).h₁
                (branchMeet (e ω) (v ω) (points ω) i j),
              h1MemI (routedCutTree (e ω) (v ω) (points ω)) hg.isGood
                (branchMeet_isBranchpoint (i := i) (j := j) hg hi hj hij)⟩ := by
  filter_upwards [ae_decoderGood hP] with ω hg
  intro hg' i j hi hj hij
  exact decodedValue_eq hg' hi hj hij

/-- Almost surely, the decoded graph value is `pacPath (h₁ x)` at every branchpoint
`a_i ∧ a_j` for distinct positive labels `i, j`. -/
theorem ae_decodedValue_eq_pacPath
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (hg : DecoderGood (e ω) (v ω) (points ω)) (i j : ℕ)
        (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j),
        decodedValue (sourceTripleCode (e ω) (v ω) (points ω)) i j =
          (routedCutTree (e ω) (v ω) (points ω)).pacPath
            ⟨(routedCutTree (e ω) (v ω) (points ω)).h₁
                (branchMeet (e ω) (v ω) (points ω) i j),
              h1MemI (routedCutTree (e ω) (v ω) (points ω)) hg.isGood
                (branchMeet_isBranchpoint (i := i) (j := j) hg hi hj hij)⟩ := by
  filter_upwards [ae_decoderGood hP] with ω hg
  intro hg' i j hi hj hij
  exact decodedValue_eq_pacPath hg' hi hj hij


/-- Almost surely, every branchpoint is `a_i ∧ a_j` for distinct positive labels `i, j`. -/
theorem ae_exists_branchMeet_of_isBranchpoint
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ b : CutTreeCarrier (e ω) (v ω) (points ω), IsBranchpoint b →
        ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧
          branchMeet (e ω) (v ω) (points ω) i j = b := by
  filter_upwards [ae_cutTree_geometry hP] with ω hgeom
  intro b hb
  obtain ⟨⟨-, -⟩, -, -, -, -, hrep, -⟩ := hgeom
  obtain ⟨i0, j0, hij0, hb_eq⟩ := hrep b hb
  refine ⟨i0 + 1, j0 + 1, Nat.succ_pos i0, Nat.succ_pos j0, by omega, ?_⟩
  simpa [branchMeet, routedCutTree] using hb_eq.symm

/-- Almost surely, the decoded graph at every branchpoint agrees with `h₁` and `pacPath (h₁ ·)`. -/
theorem ae_branchpoint_decoded_graph
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ (hg : DecoderGood (e ω) (v ω) (points ω))
        (b : CutTreeCarrier (e ω) (v ω) (points ω)) (hb : IsBranchpoint b),
        ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧
          branchMeet (e ω) (v ω) (points ω) i j = b ∧
          decodedH1 (sourceTripleCode (e ω) (v ω) (points ω)) i j =
            (routedCutTree (e ω) (v ω) (points ω)).h₁ b ∧
          decodedValue (sourceTripleCode (e ω) (v ω) (points ω)) i j =
            (routedCutTree (e ω) (v ω) (points ω)).pacPath
              ⟨(routedCutTree (e ω) (v ω) (points ω)).h₁ b,
                h1MemI (routedCutTree (e ω) (v ω) (points ω)) hg.isGood hb⟩ := by
  filter_upwards [ae_decoderGood hP, ae_exists_branchMeet_of_isBranchpoint hP]
    with ω hg hrep
  intro hg' b hb
  obtain ⟨i, j, hi, hj, hij, hbeq⟩ := hrep b hb
  refine ⟨i, j, hi, hj, hij, hbeq, ?_, ?_⟩
  · rw [decodedH1_eq hg' hi hj hij, hbeq]
  · rw [decodedValue_eq_pacPath hg' hi hj hij]
    exact congrArg (routedCutTree (e ω) (v ω) (points ω)).pacPath
      (Subtype.ext (congrArg (routedCutTree (e ω) (v ω) (points ω)).h₁ hbeq))


end RecordDecoder

end AdditiveCoalescentCoupling
