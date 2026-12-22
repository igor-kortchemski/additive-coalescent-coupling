/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.RootPathPattern
public import BGW.Probability.ExponentialWinner
public import BGW.Probability.ExponentialSums
public import Mathlib.Data.Finset.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Oriented separations from root-path pattern races

Prototype for K2 of Proposition 3.18 (route B).

For `m` sampled indices, a nonempty pattern `A : NonemptyPattern m` is a nonempty finset of
`Fin m`. Given pattern lengths `lam : NonemptyPattern m → ℝ` and independent unit exponential
clocks `E : NonemptyPattern m → ℝ`, the pattern race maximises the inverse clock
`lam A / E A` over the patterns containing exactly one of a pair `i ≠ j`. The maximising side
gives the orientation indicator `1_{j ◁ i}` and the reciprocal maximum gives the first
separation time, truncated at `T`.

The main deterministic results are:
* `continuousAt_patternRace_of_uniqueMax`: continuity of the race output at a point where the
  eligible maximum is positive and attained by a unique pattern;
* `ae_hasUniqueMax`: for `E` with iid `Exp(1)` coordinates and `lam` nonnegative with a positive
  coordinate among the eligible patterns, this uniqueness holds almost surely.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace AdditiveCoalescentCoupling.Pattern

noncomputable section

/-! ## Patterns, eligible sets and side race values -/

/-- Nonempty patterns: nonempty finite sets of sample indices. -/
abbrev NonemptyPattern (m : ℕ) := {A : Finset (Fin m) // A.Nonempty}

/-- Pairs of distinct sample indices. -/
abbrev PairIndex (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

/-- Patterns containing exactly one of the two indices. -/
def eligiblePatterns {m : ℕ} (i j : Fin m) : Finset (NonemptyPattern m) := by
  classical
  exact Finset.univ.filter (fun A : NonemptyPattern m => (i ∈ A.1) ≠ (j ∈ A.1))

/-- Patterns containing `i` and not `j`. -/
def sidePatterns {m : ℕ} (i j : Fin m) : Finset (NonemptyPattern m) := by
  classical
  exact Finset.univ.filter (fun A : NonemptyPattern m => i ∈ A.1 ∧ j ∉ A.1)

@[simp] theorem mem_eligiblePatterns {m : ℕ} {i j : Fin m} {A : NonemptyPattern m} :
    A ∈ eligiblePatterns i j ↔ (i ∈ A.1) ≠ (j ∈ A.1) := by
  simp [eligiblePatterns]

@[simp] theorem mem_sidePatterns {m : ℕ} {i j : Fin m} {A : NonemptyPattern m} :
    A ∈ sidePatterns i j ↔ i ∈ A.1 ∧ j ∉ A.1 := by
  simp [sidePatterns]

theorem eligiblePatterns_eq_union {m : ℕ} (i j : Fin m) :
    eligiblePatterns i j = sidePatterns i j ∪ sidePatterns j i := by
  classical
  ext A
  simp only [mem_eligiblePatterns, Finset.mem_union, mem_sidePatterns]
  constructor
  · intro h
    by_cases hi : i ∈ A.1 <;> by_cases hj : j ∈ A.1
    · exact (h (by simp [hi, hj])).elim
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hj, hi⟩
    · exact (h (by simp [hi, hj])).elim
  · rintro (⟨hi, hj⟩ | ⟨hj, hi⟩)
    · simp [hi, hj]
    · simp [hi, hj]

theorem disjoint_sidePatterns {m : ℕ} (i j : Fin m) :
    Disjoint (sidePatterns i j) (sidePatterns j i) := by
  classical
  rw [Finset.disjoint_left]
  intro A hA hB
  simp only [mem_sidePatterns] at hA hB
  exact hA.2 hB.1

theorem sidePatterns_nonempty {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (sidePatterns i j).Nonempty := by
  classical
  refine ⟨⟨{i}, Finset.singleton_nonempty i⟩, ?_⟩
  simp [Ne.symm hij]

theorem eligiblePatterns_nonempty {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (eligiblePatterns i j).Nonempty := by
  classical
  refine ⟨⟨{i}, Finset.singleton_nonempty i⟩, ?_⟩
  simp [Ne.symm hij]

/-- The maximal inverse clock `lam A / E A` among the patterns containing `i` but not `j`. -/
def sideRaceValue {m : ℕ} (lam E : NonemptyPattern m → ℝ) (i j : Fin m) : ℝ :=
  (sidePatterns i j).fold max 0 (fun A => lam A / E A)

/-- The maximal inverse clock `lam A / E A` among the patterns containing exactly one of `i, j`. -/
def invClock {m : ℕ} (lam E : NonemptyPattern m → ℝ) (i j : Fin m) : ℝ :=
  (eligiblePatterns i j).fold max 0 (fun A => lam A / E A)

/-- The orientation indicator `1_{j ◁ i}`: `1` when the `i`-side wins the race. -/
def orientationIndicator {m : ℕ} (lam E : NonemptyPattern m → ℝ) (i j : Fin m) : ℝ :=
  if sideRaceValue lam E j i < sideRaceValue lam E i j then 1 else 0

/-- The reciprocal of the maximum inverse clock. -/
def separationTime {m : ℕ} (lam E : NonemptyPattern m → ℝ) (i j : Fin m) : ℝ :=
  (invClock lam E i j)⁻¹

/-- The first separation time truncated at `T`, with the value `T` when no eligible pattern has
positive rate. -/
def truncatedSeparation {m : ℕ} (T : ℝ) (lam E : NonemptyPattern m → ℝ) (i j : Fin m) : ℝ :=
  if 0 < invClock lam E i j then min (separationTime lam E i j) T else T

/-- The pattern race map: simultaneously for all pairs `i ≠ j`, the orientation indicator and
the truncated separation time. -/
def patternRace {m : ℕ} (T : ℝ) (lam E : NonemptyPattern m → ℝ) : PairIndex m → ℝ × ℝ :=
  fun p => (orientationIndicator lam E p.1.1 p.1.2, truncatedSeparation T lam E p.1.1 p.1.2)

/-! ## Algebraic identities for the finite maximum -/

private theorem fold_max_disjoint_union {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (h : Disjoint s t) (f : ι → ℝ) :
    (s ∪ t).fold max 0 f = max (s.fold max 0 f) (t.fold max 0 f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.empty_union, Finset.fold_empty]
      exact (max_eq_right ((Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl))).symm
  | @insert a s ha ih =>
      have hat : a ∉ t := fun hmem =>
        Finset.disjoint_left.mp h (Finset.mem_insert_self a s) hmem
      have hst : Disjoint s t := h.mono_left (Finset.subset_insert a s)
      rw [Finset.insert_union, Finset.fold_insert (by simp [ha, hat]), Finset.fold_insert ha,
        ih hst, max_assoc]

theorem invClock_eq_max_side {m : ℕ} (lam E : NonemptyPattern m → ℝ) (i j : Fin m) :
    invClock lam E i j = max (sideRaceValue lam E i j) (sideRaceValue lam E j i) := by
  unfold invClock sideRaceValue
  rw [eligiblePatterns_eq_union i j, fold_max_disjoint_union (disjoint_sidePatterns i j)]

private theorem sideRaceValue_le_of_le {m : ℕ} {lam E : NonemptyPattern m → ℝ} {i j : Fin m}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ B ∈ sidePatterns i j, lam B / E B ≤ c) :
    sideRaceValue lam E i j ≤ c :=
  (Finset.fold_max_le (c := c)).mpr ⟨hc, h⟩

private theorem sideRaceValue_lt_of_lt {m : ℕ} {lam E : NonemptyPattern m → ℝ} {i j : Fin m}
    {c : ℝ} (hc : 0 < c) (h : ∀ B ∈ sidePatterns i j, lam B / E B < c) :
    sideRaceValue lam E i j < c :=
  (Finset.fold_max_lt (c := c)).mpr ⟨hc, h⟩

private theorem sideRaceValue_ge_of_mem {m : ℕ} {lam E : NonemptyPattern m → ℝ} {i j : Fin m}
    {A : NonemptyPattern m} (hA : A ∈ sidePatterns i j) :
    lam A / E A ≤ sideRaceValue lam E i j :=
  (Finset.le_fold_max (c := _)).mpr (Or.inr ⟨A, hA, le_rfl⟩)

private theorem mem_eligible_of_mem_side {m : ℕ} {i j : Fin m} {B : NonemptyPattern m}
    (hB : B ∈ sidePatterns i j) : B ∈ eligiblePatterns i j := by
  simp only [mem_sidePatterns] at hB
  simp [mem_eligiblePatterns, hB.1, hB.2]

private theorem mem_eligible_of_mem_side_symm {m : ℕ} {i j : Fin m} {B : NonemptyPattern m}
    (hB : B ∈ sidePatterns j i) : B ∈ eligiblePatterns i j := by
  simp only [mem_sidePatterns] at hB
  simp [mem_eligiblePatterns, hB.1, hB.2]

/-! ## Continuity at unique positive maxima -/

private theorem continuousAt_finset_fold_max {ι β : Type*} [TopologicalSpace β]
    (s : Finset ι) (f : ι → β → ℝ) (p : β) (hf : ∀ i ∈ s, ContinuousAt (f i) p) :
    ContinuousAt (fun x => s.fold max 0 (fun i => f i x)) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
      have hfun : (fun x => (insert a s).fold max 0 (fun i => f i x)) =
          fun x => max (f a x) (s.fold max 0 (fun i => f i x)) := by
        funext x
        rw [Finset.fold_insert ha]
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_sideRaceValue {m : ℕ} (i j : Fin m)
    (lam E : NonemptyPattern m → ℝ) (hE : ∀ A, 0 < E A) :
    ContinuousAt (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      sideRaceValue p.1 p.2 i j) (lam, E) := by
  unfold sideRaceValue
  apply continuousAt_finset_fold_max
  intro A _
  exact (((continuous_apply A).comp continuous_fst).continuousAt).div
    (((continuous_apply A).comp continuous_snd).continuousAt) (ne_of_gt (hE A))

private theorem continuousAt_invClock {m : ℕ} (i j : Fin m)
    (lam E : NonemptyPattern m → ℝ) (hE : ∀ A, 0 < E A) :
    ContinuousAt (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      invClock p.1 p.2 i j) (lam, E) := by
  have hfun : (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      invClock p.1 p.2 i j) =
      fun p => max (sideRaceValue p.1 p.2 i j) (sideRaceValue p.1 p.2 j i) := by
    funext p
    exact invClock_eq_max_side p.1 p.2 i j
  rw [hfun]
  exact (continuousAt_sideRaceValue i j lam E hE).max
    (continuousAt_sideRaceValue j i lam E hE)

private theorem continuousAt_indicator_lt {β : Type*} [TopologicalSpace β] {f g : β → ℝ} {p : β}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hne : g p ≠ f p) :
    ContinuousAt (fun x => if g x < f x then (1 : ℝ) else 0) p := by
  by_cases hlt : g p < f p
  · refine ContinuousAt.congr (continuousAt_const (y := (1 : ℝ))) ?_
    filter_upwards [hg.eventually_lt hf hlt] with x hx
    simp [hx]
  · have hgt : f p < g p := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
    filter_upwards [hf.eventually_lt hg hgt] with x hx
    simp [not_lt.mpr hx.le]

/-- The property that the eligible maximum for the pair `i, j` is positive and attained at a
unique eligible pattern. -/
def HasUniqueMax {m : ℕ} (lam E : NonemptyPattern m → ℝ) (i j : Fin m) : Prop :=
  ∃ A : NonemptyPattern m, A ∈ eligiblePatterns i j ∧ 0 < lam A / E A ∧
    ∀ B ∈ eligiblePatterns i j, B ≠ A → lam B / E B < lam A / E A

/-- A unique positive maximiser puts the winning side in one of the two side races. -/
theorem uniqueMax_side_lt {m : ℕ} {lam E : NonemptyPattern m → ℝ} {i j : Fin m}
    {A : NonemptyPattern m} (hA : A ∈ eligiblePatterns i j) (hpos : 0 < lam A / E A)
    (huniq : ∀ B ∈ eligiblePatterns i j, B ≠ A → lam B / E B < lam A / E A) :
    (i ∈ A.1 ∧ sideRaceValue lam E i j = lam A / E A ∧
        sideRaceValue lam E j i < lam A / E A) ∨
      (j ∈ A.1 ∧ sideRaceValue lam E j i = lam A / E A ∧
        sideRaceValue lam E i j < lam A / E A) := by
  have hne := (mem_eligiblePatterns.mp hA)
  by_cases hi : i ∈ A.1
  · have hj : j ∉ A.1 := by
      intro hj
      exact hne (by simp [hi, hj])
    left
    refine ⟨hi, ?_, ?_⟩
    · apply le_antisymm
      · refine sideRaceValue_le_of_le hpos.le (fun B hB => ?_)
        by_cases hBA : B = A
        · subst hBA; exact le_rfl
        · exact (huniq B (mem_eligible_of_mem_side hB) hBA).le
      · exact sideRaceValue_ge_of_mem (by simp [hi, hj])
    · refine sideRaceValue_lt_of_lt hpos (fun B hB => ?_)
      have hB' := mem_sidePatterns.mp hB
      have hBA : B ≠ A := by
        intro hBA
        subst hBA
        exact hB'.2 hi
      exact huniq B (mem_eligible_of_mem_side_symm hB) hBA
  · have hj : j ∈ A.1 := by
      by_contra hj
      exact hne (by simp [hi, hj])
    right
    refine ⟨hj, ?_, ?_⟩
    · apply le_antisymm
      · refine sideRaceValue_le_of_le hpos.le (fun B hB => ?_)
        by_cases hBA : B = A
        · subst hBA; exact le_rfl
        · exact (huniq B (mem_eligible_of_mem_side_symm hB) hBA).le
      · exact sideRaceValue_ge_of_mem (by simp [hj, hi])
    · refine sideRaceValue_lt_of_lt hpos (fun B hB => ?_)
      have hB' := mem_sidePatterns.mp hB
      have hBA : B ≠ A := by
        intro hBA
        subst hBA
        exact hB'.2 hj
      exact huniq B (mem_eligible_of_mem_side hB) hBA

/-- Continuity of the pairwise race output at a point where the two side maxima differ and the
eligible maximum is positive. -/
theorem continuousAt_patternRace_pair {m : ℕ} (T : ℝ) (i j : Fin m)
    (lam E : NonemptyPattern m → ℝ) (hE : ∀ A, 0 < E A)
    (hside : sideRaceValue lam E j i ≠ sideRaceValue lam E i j)
    (hpos : 0 < invClock lam E i j) :
    ContinuousAt (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      (orientationIndicator p.1 p.2 i j, truncatedSeparation T p.1 p.2 i j)) (lam, E) := by
  have horient : ContinuousAt (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      orientationIndicator p.1 p.2 i j) (lam, E) := by
    unfold orientationIndicator
    exact continuousAt_indicator_lt (continuousAt_sideRaceValue i j lam E hE)
      (continuousAt_sideRaceValue j i lam E hE) hside
  have hinv := continuousAt_invClock i j lam E hE
  have hsep : ContinuousAt (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      truncatedSeparation T p.1 p.2 i j) (lam, E) := by
    have h1 : ContinuousAt (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
        min (separationTime p.1 p.2 i j) T) (lam, E) :=
      (hinv.inv₀ (ne_of_gt hpos)).min continuousAt_const
    refine ContinuousAt.congr h1 ?_
    filter_upwards [(continuousAt_const (y := (0 : ℝ))).eventually_lt hinv hpos] with p hp
    simp [truncatedSeparation, separationTime, hp]
  exact horient.prodMk hsep

/-- Joint continuity of the pattern race map at a point where every pair has a positive unique
eligible maximiser. -/
theorem continuousAt_patternRace_of_uniqueMax {m : ℕ} (T : ℝ)
    (lam E : NonemptyPattern m → ℝ) (hE : ∀ A, 0 < E A)
    (hgood : ∀ p : PairIndex m, HasUniqueMax lam E p.1.1 p.1.2) :
    ContinuousAt (fun p : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      patternRace T p.1 p.2) (lam, E) := by
  refine continuousAt_pi.mpr (fun p => ?_)
  obtain ⟨A, hA, hpos, huniq⟩ := hgood p
  have hlt := uniqueMax_side_lt hA hpos huniq
  have hdiff : sideRaceValue lam E p.1.2 p.1.1 ≠ sideRaceValue lam E p.1.1 p.1.2 := by
    rcases hlt with ⟨_, hside_eq, hside_lt⟩ | ⟨_, hside_eq, hside_lt⟩
    · rw [hside_eq]
      exact ne_of_lt hside_lt
    · rw [hside_eq]
      exact ne_of_gt hside_lt
  have hpos_inv : 0 < invClock lam E p.1.1 p.1.2 := by
    rw [invClock_eq_max_side]
    rcases hlt with ⟨_, hside_eq, hside_lt⟩ | ⟨_, hside_eq, hside_lt⟩
    · rw [hside_eq]
      exact lt_of_lt_of_le hpos (le_max_left _ _)
    · rw [hside_eq]
      exact lt_of_lt_of_le hpos (le_max_right _ _)
  have hcont := continuousAt_patternRace_pair T p.1.1 p.1.2 lam E hE hdiff hpos_inv
  simpa [patternRace] using hcont

/-! ## Full measure of the uniqueness set for iid unit exponentials -/

private theorem expMeasure_singleton_one (x : ℝ) : expMeasure (1 : ℝ) {x} = 0 := by
  have : NullSingletonClass (expMeasure (1 : ℝ)) := by
    change NullSingletonClass (volume.withDensity (exponentialPDF 1))
    infer_instance
  exact measure_singleton x

private theorem expMeasure_prod_linear_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ)))
      {z : ℝ × ℝ | a * z.2 = b * z.1} = 0 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsFiniteMeasure (expMeasure (1 : ℝ)) := ⟨by rw [measure_univ]; simp⟩
  have : NullSingletonClass (expMeasure (1 : ℝ)) := by
    change NullSingletonClass (volume.withDensity (exponentialPDF 1))
    infer_instance
  have hmeas : MeasurableSet {z : ℝ × ℝ | a * z.2 = b * z.1} :=
    measurableSet_eq_fun (measurable_const.mul measurable_snd)
      (measurable_const.mul measurable_fst)
  rw [Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, (expMeasure (1 : ℝ)) {y : ℝ | a * y = b * x} = 0 := by
    intro x
    have hset : {y : ℝ | a * y = b * x} = {b * x / a} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        field_simp [ne_of_gt ha]
        linarith
      · intro h
        rw [h]
        field_simp [ne_of_gt ha]
    rw [hset, expMeasure_singleton_one]
  simp [hslice]

private theorem measure_tie_eq_zero {m : ℕ} {lam : NonemptyPattern m → ℝ}
    {A B : NonemptyPattern m} (hAB : A ≠ B) (hA : 0 < lam A) (hB : 0 < lam B) :
    Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))
      {E : NonemptyPattern m → ℝ | lam A / E A = lam B / E B} = 0 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsFiniteMeasure (expMeasure (1 : ℝ)) := ⟨by rw [measure_univ]; simp⟩
  let P := Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))
  have hpair := BGW.Probability.independent_two_clock_law (fun _ : NonemptyPattern m => (1 : ℝ))
    (fun _ => one_pos) A B hAB.symm
  have hmeas_lin : MeasurableSet {z : ℝ × ℝ | lam A * z.2 = lam B * z.1} :=
    measurableSet_eq_fun (measurable_const.mul measurable_snd)
      (measurable_const.mul measurable_fst)
  have hpair_zero : P {E : NonemptyPattern m → ℝ | lam A * E B = lam B * E A} = 0 := by
    have hm : Measurable (fun E : NonemptyPattern m → ℝ => (E A, E B)) :=
      (measurable_pi_apply A).prodMk (measurable_pi_apply B)
    have h := congrArg (fun μ : Measure (ℝ × ℝ) =>
      μ {z | lam A * z.2 = lam B * z.1}) hpair
    rw [Measure.map_apply hm hmeas_lin, expMeasure_prod_linear_eq_zero hA hB] at h
    exact h
  have hA0 : P {E : NonemptyPattern m → ℝ | E A = 0} = 0 := by
    have h := Measure.pi_eval_preimage_null (μ := fun _ : NonemptyPattern m => expMeasure (1 : ℝ))
      (i := A) (s := {0}) (by rw [expMeasure_singleton_one])
    have hset : Function.eval A ⁻¹' ({0} : Set ℝ) = {E : NonemptyPattern m → ℝ | E A = 0} := by
      ext E; simp
    rw [hset] at h
    exact h
  have hB0 : P {E : NonemptyPattern m → ℝ | E B = 0} = 0 := by
    have h := Measure.pi_eval_preimage_null (μ := fun _ : NonemptyPattern m => expMeasure (1 : ℝ))
      (i := B) (s := {0}) (by rw [expMeasure_singleton_one])
    have hset : Function.eval B ⁻¹' ({0} : Set ℝ) = {E : NonemptyPattern m → ℝ | E B = 0} := by
      ext E; simp
    rw [hset] at h
    exact h
  have hsub : {E : NonemptyPattern m → ℝ | lam A / E A = lam B / E B} ⊆
      {E : NonemptyPattern m → ℝ | E A = 0} ∪ {E : NonemptyPattern m → ℝ | E B = 0} ∪
        {E : NonemptyPattern m → ℝ | lam A * E B = lam B * E A} := by
    intro E hE
    by_cases hEA : E A = 0
    · exact Or.inl (Or.inl hEA)
    · by_cases hEB : E B = 0
      · exact Or.inl (Or.inr hEB)
      · refine Or.inr ?_
        exact (div_eq_div_iff hEA hEB).mp hE
  have hle : P {E : NonemptyPattern m → ℝ | lam A / E A = lam B / E B} ≤ 0 := by
    calc P {E : NonemptyPattern m → ℝ | lam A / E A = lam B / E B}
        ≤ P ({E : NonemptyPattern m → ℝ | E A = 0} ∪ {E : NonemptyPattern m → ℝ | E B = 0} ∪
            {E : NonemptyPattern m → ℝ | lam A * E B = lam B * E A}) :=
          measure_mono hsub
      _ ≤ P ({E : NonemptyPattern m → ℝ | E A = 0} ∪ {E : NonemptyPattern m → ℝ | E B = 0}) +
            P {E : NonemptyPattern m → ℝ | lam A * E B = lam B * E A} :=
          measure_union_le _ _
      _ ≤ P {E : NonemptyPattern m → ℝ | E A = 0} + P {E : NonemptyPattern m → ℝ | E B = 0} +
            P {E : NonemptyPattern m → ℝ | lam A * E B = lam B * E A} := by
          gcongr
          exact measure_union_le _ _
      _ = 0 := by rw [hA0, hB0, hpair_zero]; simp
  exact le_antisymm hle (zero_le)

private theorem ae_no_ties {m : ℕ} {lam : NonemptyPattern m → ℝ} :
    ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))),
      ∀ A B : NonemptyPattern m, A ≠ B → 0 < lam A → 0 < lam B →
        lam A / E A ≠ lam B / E B := by
  rw [ae_all_iff]
  intro A
  rw [ae_all_iff]
  intro B
  by_cases hAB : A = B
  · exact Filter.Eventually.of_forall (fun E hne => (hne hAB).elim)
  · by_cases hA : 0 < lam A
    · by_cases hB : 0 < lam B
      · have hnull := measure_tie_eq_zero hAB hA hB
        have hset : {E : NonemptyPattern m → ℝ | ¬ (A ≠ B → 0 < lam A → 0 < lam B →
            lam A / E A ≠ lam B / E B)} = {E : NonemptyPattern m → ℝ | lam A / E A = lam B / E B} := by
          ext E
          simp [hAB, hA, hB]
        rw [ae_iff, hset]
        exact hnull
      · exact Filter.Eventually.of_forall (fun E hne hA' hB' => (hB hB').elim)
    · exact Filter.Eventually.of_forall (fun E hne hA' hB' => (hA hA').elim)

private theorem ae_pos_exp {m : ℕ} :
    ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))), ∀ A, 0 < E A := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  exact BGW.Probability.ae_forall_pos_of_exponential
    (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)))
    (fun (A : NonemptyPattern m) (E : NonemptyPattern m → ℝ) => E A) (fun _ => (1 : ℝ))
    (fun A => measurable_pi_apply A)
    (fun A => (measurePreserving_eval
      (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)) A).map_eq)

/-- Almost surely, for iid unit exponential clocks and nonnegative rates with at least one
positive eligible rate, the eligible maximum is positive and uniquely attained. -/
theorem ae_hasUniqueMax {m : ℕ} {lam : NonemptyPattern m → ℝ} (hlam : ∀ A, 0 ≤ lam A)
    {i j : Fin m} (hij : i ≠ j) (hex : ∃ A ∈ eligiblePatterns i j, 0 < lam A) :
    ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))),
      HasUniqueMax lam E i j := by
  obtain ⟨A0, hA0, hlamA0⟩ := hex
  filter_upwards [ae_pos_exp (m := m), ae_no_ties (m := m) (lam := lam)] with E hEpos hnotie
  have hpos_val : 0 < lam A0 / E A0 := div_pos hlamA0 (hEpos A0)
  have hpos_inv : 0 < invClock lam E i j := by
    unfold invClock
    exact lt_of_lt_of_le hpos_val (Finset.le_fold_max (c := _) |>.mpr (Or.inr ⟨A0, hA0, le_rfl⟩))
  have hsne := eligiblePatterns_nonempty hij
  obtain ⟨A, hA, hmax⟩ :=
    Finset.exists_max_image (eligiblePatterns i j) (fun B => lam B / E B) hsne
  have hfold_eq : invClock lam E i j = lam A / E A := by
    apply le_antisymm
    · exact (Finset.fold_max_le (c := lam A / E A)).mpr ⟨div_nonneg (hlam A) (hEpos A).le, fun B hB => hmax B hB⟩
    · exact Finset.le_fold_max (c := _) |>.mpr (Or.inr ⟨A, hA, le_rfl⟩)
  have hposA : 0 < lam A / E A := by
    rw [← hfold_eq]
    exact hpos_inv
  refine ⟨A, hA, hposA, ?_⟩
  intro B hB hBA
  have hle : lam B / E B ≤ lam A / E A := hmax B hB
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hApos : 0 < lam A := (div_pos_iff_of_pos_right (hEpos A)).mp hposA
  have hBpos : 0 < lam B := by
    have hBval : 0 < lam B / E B := by rw [heq]; exact hposA
    exact (div_pos_iff_of_pos_right (hEpos B)).mp hBval
  exact hnotie A B hBA.symm hApos hBpos heq.symm

/-- Simultaneous version of `ae_hasUniqueMax` for all pairs of distinct indices. -/
theorem ae_forall_hasUniqueMax {m : ℕ} {lam : NonemptyPattern m → ℝ} (hlam : ∀ A, 0 ≤ lam A)
    (hex : ∀ p : PairIndex m, ∃ A ∈ eligiblePatterns p.1.1 p.1.2, 0 < lam A) :
    ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))),
      ∀ p : PairIndex m, HasUniqueMax lam E p.1.1 p.1.2 := by
  rw [ae_all_iff]
  intro p
  exact ae_hasUniqueMax hlam p.2 (hex p)

end

noncomputable section

/-! ## Finite-tree pattern races and the block-minimum law -/

section FiniteTreeIdentity

open SimpleGraph

/-- The finite set of edges of `G` with a given nonempty pattern `A`. -/
def edgePatternBlock {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (A : NonemptyPattern m) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => finiteEdgePattern hG r x e = A.1)

/-- The number of edges in a pattern block is the pattern edge count of K1. -/
theorem card_edgePatternBlock {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α) (A : NonemptyPattern m) :
    (edgePatternBlock hG r x A).card = finiteEdgePatternCount hG r x A.1 := by
  classical
  rw [finiteEdgePatternCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [edgePatternBlock]

/-- The minimum of the edge clocks in a finset of edges, as an element of `WithTop ℝ`. -/
def minClockOfBlock {ι : Type*} (block : Finset ι) (c : ι → ℝ) : WithTop ℝ :=
  if h : block.Nonempty then ((block.inf' h c : ℝ) : WithTop ℝ) else ⊤

/-- The minimum clock in a pattern block. -/
def minPatternClock {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (c : G.edgeSet → ℝ) (A : NonemptyPattern m) : WithTop ℝ :=
  minClockOfBlock (edgePatternBlock hG r x A) c

/-- Truncation of a `WithTop ℝ` value at `T`, with `⊤` mapped to `T`. -/
def truncTop (T : ℝ) (z : WithTop ℝ) : ℝ :=
  min (z.untopD T) T

/-- The race output expressed in terms of per-pattern separation times in `WithTop ℝ`. -/
def raceOfMin {m : ℕ} (T : ℝ) (M : NonemptyPattern m → WithTop ℝ) : PairIndex m → ℝ × ℝ :=
  fun p =>
    let i := p.1.1
    let j := p.1.2
    (if (sidePatterns i j).fold min ⊤ (fun A => M A) <
        (sidePatterns j i).fold min ⊤ (fun A => M A) then 1 else 0,
      truncTop T ((eligiblePatterns i j).fold min ⊤ (fun A => M A)))

/-- The finite-tree oriented separation map computed directly from edge clocks. -/
def finiteTreeRace {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} (hG : G.IsTree)
    {m : ℕ} (r : α) (x : Fin m → α) (T : ℝ) (c : G.edgeSet → ℝ) : PairIndex m → ℝ × ℝ :=
  raceOfMin T (minPatternClock hG r x c)

private theorem fold_min_disjoint_union {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (h : Disjoint s t) (f : ι → WithTop ℝ) :
    (s ∪ t).fold min ⊤ f = min (s.fold min ⊤ f) (t.fold min ⊤ f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.empty_union, Finset.fold_empty]
      exact (min_eq_right (le_top : t.fold min ⊤ f ≤ ⊤)).symm
  | @insert a s ha ih =>
      have hat : a ∉ t := fun hmem =>
        Finset.disjoint_left.mp h (Finset.mem_insert_self a s) hmem
      have hst : Disjoint s t := h.mono_left (Finset.subset_insert a s)
      rw [Finset.insert_union, Finset.fold_insert (by simp [ha, hat]), Finset.fold_insert ha,
        ih hst, min_assoc]

theorem fold_eligible_min_eq_side_min {m : ℕ} (M : NonemptyPattern m → WithTop ℝ) (i j : Fin m) :
    (eligiblePatterns i j).fold min ⊤ (fun A => M A) =
      min ((sidePatterns i j).fold min ⊤ (fun A => M A))
        ((sidePatterns j i).fold min ⊤ (fun A => M A)) := by
  rw [eligiblePatterns_eq_union i j, fold_min_disjoint_union (disjoint_sidePatterns i j)]

/-- The per-pattern separation time in `WithTop ℝ` built from the inverse clock `lam A / E A`. -/
def sepFromInv {m : ℕ} (lam E : NonemptyPattern m → ℝ) : NonemptyPattern m → WithTop ℝ :=
  fun A => if 0 < lam A then ((E A / lam A : ℝ) : WithTop ℝ) else ⊤

private theorem sepFromInv_eq_top_iff {m : ℕ} {lam E : NonemptyPattern m → ℝ}
    (hlam : ∀ A, 0 ≤ lam A) (hE : ∀ A, 0 < E A) (A : NonemptyPattern m) :
    sepFromInv lam E A = ⊤ ↔ lam A / E A = 0 := by
  by_cases h : 0 < lam A
  · have hne : lam A / E A ≠ 0 := ne_of_gt (div_pos h (hE A))
    simp [sepFromInv, h, hne]
  · have h0 : lam A = 0 := le_antisymm (le_of_not_gt h) (hlam A)
    simp [sepFromInv, h0]

private theorem fold_max_eq_zero_iff_fold_min_eq_top {m : ℕ} {lam E : NonemptyPattern m → ℝ}
    (hlam : ∀ A, 0 ≤ lam A) (hE : ∀ A, 0 < E A) (s : Finset (NonemptyPattern m)) :
    s.fold min ⊤ (fun A => sepFromInv lam E A) = ⊤ ↔
      s.fold max 0 (fun A => lam A / E A) = 0 := by
  constructor
  · intro hm
    apply le_antisymm
    · rw [Finset.fold_max_le (c := 0)]
      refine ⟨le_rfl, fun A hA => ?_⟩
      have hle : (⊤ : WithTop ℝ) ≤ s.fold min ⊤ (fun A => sepFromInv lam E A) := by
        rw [hm]
      have hXA : (⊤ : WithTop ℝ) ≤ sepFromInv lam E A :=
        ((Finset.le_fold_min (c := (⊤ : WithTop ℝ))).mp hle).2 A hA
      have hXA' : sepFromInv lam E A = ⊤ := le_antisymm le_top hXA
      exact (le_antisymm (le_of_eq ((sepFromInv_eq_top_iff hlam hE A).mp hXA'))
        (div_nonneg (hlam A) (hE A).le)).le
    · exact (Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl)
  · intro hM
    have hMle : s.fold max 0 (fun A => lam A / E A) ≤ 0 := hM.le
    rw [Finset.fold_max_le (c := 0)] at hMle
    have hXA : ∀ A ∈ s, sepFromInv lam E A = ⊤ := fun A hA =>
      (sepFromInv_eq_top_iff hlam hE A).mpr
        (le_antisymm (hMle.2 A hA) (div_nonneg (hlam A) (hE A).le))
    apply eq_top_iff.mpr
    exact (Finset.le_fold_min (c := (⊤ : WithTop ℝ))).mpr
      ⟨le_rfl, fun A hA => by rw [hXA A hA]⟩

private theorem fold_min_eq_inv_of_fold_max_pos {m : ℕ} {lam E : NonemptyPattern m → ℝ}
    (hlam : ∀ A, 0 ≤ lam A) (hE : ∀ A, 0 < E A) {s : Finset (NonemptyPattern m)}
    (hM : 0 < s.fold max 0 (fun A => lam A / E A)) :
    s.fold min ⊤ (fun A => sepFromInv lam E A) =
      (((s.fold max 0 (fun A => lam A / E A))⁻¹ : ℝ) : WithTop ℝ) := by
  set M := s.fold max 0 (fun A => lam A / E A)
  set m := s.fold min ⊤ (fun A => sepFromInv lam E A)
  have hne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp [M] at hM
  obtain ⟨A0, hA0, hmax⟩ := Finset.exists_max_image s (fun A => lam A / E A) hne
  have hA0eq : lam A0 / E A0 = M := by
    apply le_antisymm
    · exact (Finset.le_fold_max (s := s) (b := 0) (f := fun A => lam A / E A)
        (c := lam A0 / E A0)).mpr (Or.inr ⟨A0, hA0, le_rfl⟩)
    · exact (Finset.fold_max_le (s := s) (b := 0) (f := fun A => lam A / E A)
        (c := lam A0 / E A0)).mpr
        ⟨div_nonneg (hlam A0) (hE A0).le, fun A hA => hmax A hA⟩
  have hA0pos : 0 < lam A0 / E A0 := by rw [hA0eq]; exact hM
  have hA0lam : 0 < lam A0 := (div_pos_iff_of_pos_right (hE A0)).mp hA0pos
  have hXA0 : sepFromInv lam E A0 = ((M⁻¹ : ℝ) : WithTop ℝ) := by
    simp only [sepFromInv, ite_eq_left hA0lam]
    have hinv : E A0 / lam A0 = M⁻¹ := by
      rw [← hA0eq]
      field_simp [ne_of_gt hA0lam, ne_of_gt (hE A0)]
    rw [hinv]
  have hle1 : m ≤ ((M⁻¹ : ℝ) : WithTop ℝ) := by
    rw [← hXA0]
    exact (Finset.fold_min_le (c := sepFromInv lam E A0)).mpr
      (Or.inr ⟨A0, hA0, le_rfl⟩)
  have hle2 : ((M⁻¹ : ℝ) : WithTop ℝ) ≤ m := by
    refine (Finset.le_fold_min (c := ((M⁻¹ : ℝ) : WithTop ℝ))).mpr ⟨le_top, fun A hA => ?_⟩
    have hA_le : lam A / E A ≤ M := ((Finset.fold_max_le (c := M)).mp le_rfl).2 A hA
    by_cases h0 : lam A = 0
    · simp [sepFromInv, h0]
    · have hpos : 0 < lam A := lt_of_le_of_ne (hlam A) (Ne.symm h0)
      simp only [sepFromInv, ite_eq_left hpos]
      have hApos : 0 < lam A / E A := div_pos hpos (hE A)
      have hinv : (M⁻¹ : ℝ) ≤ E A / lam A := by
        rw [← inv_div]
        exact inv_anti₀ hApos hA_le
      exact WithTop.coe_le_coe.mpr hinv
  exact le_antisymm hle1 hle2

private theorem fold_max_lt_iff_fold_min_gt {m : ℕ} {lam E : NonemptyPattern m → ℝ}
    (hlam : ∀ A, 0 ≤ lam A) (hE : ∀ A, 0 < E A)
    (s t : Finset (NonemptyPattern m)) :
    t.fold max 0 (fun A => lam A / E A) < s.fold max 0 (fun A => lam A / E A) ↔
      s.fold min ⊤ (fun A => sepFromInv lam E A) <
        t.fold min ⊤ (fun A => sepFromInv lam E A) := by
  set Ms := s.fold max 0 (fun A => lam A / E A)
  set Mt := t.fold max 0 (fun A => lam A / E A)
  set ms := s.fold min ⊤ (fun A => sepFromInv lam E A)
  set mt := t.fold min ⊤ (fun A => sepFromInv lam E A)
  have hMs_nonneg : 0 ≤ Ms := (Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl)
  have hMt_nonneg : 0 ≤ Mt := (Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl)
  by_cases hMs : Ms = 0
  · have hms_top : ms = ⊤ := (fold_max_eq_zero_iff_fold_min_eq_top hlam hE s).mpr hMs
    have hfalse : ¬ Mt < Ms := by rw [hMs]; exact not_lt.mpr hMt_nonneg
    have hfalse' : ¬ ms < mt := by rw [hms_top]; exact not_lt.mpr le_top
    simp [hfalse, hfalse']
  · have hMs_pos : 0 < Ms := lt_of_le_of_ne hMs_nonneg (Ne.symm hMs)
    have hms_inv : ms = ((Ms⁻¹ : ℝ) : WithTop ℝ) :=
      fold_min_eq_inv_of_fold_max_pos hlam hE hMs_pos
    by_cases hMt : Mt = 0
    · have hmt_top : mt = ⊤ := (fold_max_eq_zero_iff_fold_min_eq_top hlam hE t).mpr hMt
      have hms_ne_top : ms ≠ ⊤ := by
        have := (fold_max_eq_zero_iff_fold_min_eq_top hlam hE s).not.mp
        intro h
        exact hMs ((fold_max_eq_zero_iff_fold_min_eq_top hlam hE s).mp h)
      have htrue : Mt < Ms := by rw [hMt]; exact hMs_pos
      have htrue' : ms < mt := by rw [hmt_top]; exact lt_top_iff_ne_top.mpr hms_ne_top
      simp [htrue, htrue']
    · have hMt_pos : 0 < Mt := lt_of_le_of_ne hMt_nonneg (Ne.symm hMt)
      have hmt_inv : mt = ((Mt⁻¹ : ℝ) : WithTop ℝ) :=
        fold_min_eq_inv_of_fold_max_pos hlam hE hMt_pos
      rw [hms_inv, hmt_inv, WithTop.coe_lt_coe]
      exact (inv_lt_inv₀ hMs_pos hMt_pos).symm

/-- The pattern race described by minimum separation times agrees with the inverse-clock
formulation `patternRace` whenever all clocks are positive and rates are nonnegative. -/
theorem patternRace_eq_raceOfMin {m : ℕ} (T : ℝ) (lam E : NonemptyPattern m → ℝ)
    (hlam : ∀ A, 0 ≤ lam A) (hE : ∀ A, 0 < E A) :
    patternRace T lam E = raceOfMin T (sepFromInv lam E) := by
  funext p
  simp only [patternRace, raceOfMin]
  have hdiff : sideRaceValue lam E p.1.2 p.1.1 < sideRaceValue lam E p.1.1 p.1.2 ↔
      (sidePatterns p.1.1 p.1.2).fold min ⊤ (fun A => sepFromInv lam E A) <
        (sidePatterns p.1.2 p.1.1).fold min ⊤ (fun A => sepFromInv lam E A) :=
    fold_max_lt_iff_fold_min_gt hlam hE (sidePatterns p.1.1 p.1.2) (sidePatterns p.1.2 p.1.1)
  have horient : (if sideRaceValue lam E p.1.2 p.1.1 < sideRaceValue lam E p.1.1 p.1.2
      then (1 : ℝ) else 0) =
      (if (sidePatterns p.1.1 p.1.2).fold min ⊤ (fun A => sepFromInv lam E A) <
        (sidePatterns p.1.2 p.1.1).fold min ⊤ (fun A => sepFromInv lam E A) then 1 else 0) := by
    by_cases h : sideRaceValue lam E p.1.2 p.1.1 < sideRaceValue lam E p.1.1 p.1.2
    · simp [h, hdiff.mp h]
    · have hQ : ¬ (sidePatterns p.1.1 p.1.2).fold min ⊤ (fun A => sepFromInv lam E A) <
          (sidePatterns p.1.2 p.1.1).fold min ⊤ (fun A => sepFromInv lam E A) :=
        fun hQ => h (hdiff.mpr hQ)
      simp [h, hQ]
  refine Prod.ext horient ?_
  by_cases hM : invClock lam E p.1.1 p.1.2 = 0
  · have htop : (eligiblePatterns p.1.1 p.1.2).fold min ⊤ (fun A => sepFromInv lam E A) = ⊤ :=
      (fold_max_eq_zero_iff_fold_min_eq_top hlam hE (eligiblePatterns p.1.1 p.1.2)).mpr hM
    have hnot : ¬ 0 < invClock lam E p.1.1 p.1.2 := by rw [hM]; exact lt_irrefl 0
    rw [htop]
    simp [truncTop, truncatedSeparation, hnot]
  · have hMpos : 0 < invClock lam E p.1.1 p.1.2 :=
      lt_of_le_of_ne ((Finset.le_fold_max (c := 0)).mpr (Or.inl le_rfl)) (Ne.symm hM)
    have hinv : (eligiblePatterns p.1.1 p.1.2).fold min ⊤ (fun A => sepFromInv lam E A) =
        ((invClock lam E p.1.1 p.1.2)⁻¹ : ℝ) := by
      unfold invClock
      exact fold_min_eq_inv_of_fold_max_pos hlam hE hMpos
    have hsep : truncatedSeparation T lam E p.1.1 p.1.2 =
        min (invClock lam E p.1.1 p.1.2)⁻¹ T := by
      simp [truncatedSeparation, separationTime, hMpos]
    rw [hinv, hsep, truncTop]
    simp [WithTop.untopD_coe]


/-! ### Reindexing products by disjoint blocks -/

private def measurableEquivPiCurry (κ : Type*) (β : κ → Type*) :
    (∀ _ : Σ b, β b, ℝ) ≃ᵐ (∀ b, β b → ℝ) where
  toEquiv := Equiv.piCurry (fun _ _ => ℝ)
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro b
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply (⟨b, i⟩ : Σ b, β b)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private theorem measurePreserving_piCurry {κ : Type*} [Fintype κ] {β : κ → Type*}
    [∀ b, Fintype (β b)] (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (measurableEquivPiCurry κ β) (Measure.pi (fun _ : Σ b, β b => μ))
      (Measure.pi (fun b => Measure.pi (fun _ : β b => μ))) := by
  refine ⟨(measurableEquivPiCurry κ β).measurable, ?_⟩
  have hmap : (Measure.pi (fun b => Measure.pi (fun _ : β b => μ))).map
      (measurableEquivPiCurry κ β).symm = Measure.pi (fun _ : Σ b, β b => μ) := by
    apply (Measure.pi_eq (μ := fun _ : Σ b, β b => μ) ?_).symm
    intro s hs
    rw [Measure.map_apply (measurableEquivPiCurry κ β).symm.measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (measurableEquivPiCurry κ β).symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun b => Set.univ.pi (fun i : β b => s ⟨b, i⟩)) := by
      ext F
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · intro h b i
        exact h ⟨b, i⟩
      · intro h p
        rcases p with ⟨b, i⟩
        exact h b i
    rw [hpre, Measure.pi_pi]
    simp only [Measure.pi_pi]
    exact (Fintype.prod_sigma' (fun x i => μ (s ⟨x, i⟩))).symm
  have h2 := congrArg (fun ν : Measure ((Σ b : κ, β b) → ℝ) => ν.map (measurableEquivPiCurry κ β)) hmap
  simpa [Measure.map_map, (measurableEquivPiCurry κ β).measurable,
    (measurableEquivPiCurry κ β).symm.measurable] using h2.symm

private theorem inf'_eq_earliestClock {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    [Nonempty s] (c : ι → ℝ) :
    s.inf' ⟨(Classical.arbitrary s).1, (Classical.arbitrary s).2⟩ c =
      BGW.Probability.earliestClock (fun i : s => c i.1) := by
  apply le_antisymm
  · exact Finset.le_inf' Finset.univ_nonempty (fun i : s => c i.1) (fun i _ => Finset.inf'_le c i.2)
  · obtain ⟨i0, hi0, hmin⟩ :=
      Finset.exists_mem_eq_inf' ⟨(Classical.arbitrary s).1, (Classical.arbitrary s).2⟩ c
    have hle := Finset.inf'_le (f := fun i : s => c i.1) (Finset.mem_univ ⟨i0, hi0⟩)
    simpa [BGW.Probability.earliestClock, hmin] using hle

private noncomputable def blockEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (block : κ → Finset ι)
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (block b₁) (block b₂)) :
    ι ≃ (Σ b : κ, (block b : Finset ι)) ⊕ {x : ι // x ∉ Finset.univ.biUnion block} := by
  classical
  let U : Finset ι := Finset.univ.biUnion block
  refine
  { toFun := fun x =>
      if hx : x ∈ U then
        have hmem : ∃ b, x ∈ block b := by
          simpa [U, Finset.mem_biUnion] using hx
        Sum.inl ⟨Classical.choose hmem, ⟨x, Classical.choose_spec hmem⟩⟩
      else Sum.inr ⟨x, hx⟩
    invFun := fun z =>
      match z with
      | Sum.inl p => p.2.1
      | Sum.inr q => q.1
    left_inv := by
      intro x
      by_cases hx : x ∈ U
      · simp only [dite_eq_left hx]
      · simp only [dite_eq_right hx]
    right_inv := by
      intro z
      rcases z with ⟨b, ⟨x, hx⟩⟩ | ⟨x, hx⟩
      · have hxU : x ∈ U := by
          simp only [U, Finset.mem_biUnion]
          exact ⟨b, Finset.mem_univ b, hx⟩
        simp only [dite_eq_left hxU]
        have hmem : ∃ b', x ∈ block b' := by
          simpa [U, Finset.mem_biUnion] using hxU
        have hspec : x ∈ block (Classical.choose hmem) := Classical.choose_spec hmem
        have hb : Classical.choose hmem = b := by
          by_contra hne
          exact (Finset.disjoint_left.mp (hdisj _ _ hne) hspec) hx
        subst hb
        congr 1
      · exact dite_eq_right hx }

private theorem measurePreserving_blockEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (block : κ → Finset ι)
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (block b₁) (block b₂)) (μ : Measure ℝ)
    [SigmaFinite μ] :
    MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : ((Σ b : κ, (block b : Finset ι)) ⊕ {x : ι // x ∉ Finset.univ.biUnion block}) => ℝ)
        (blockEquiv block hdisj))
      (Measure.pi (fun _ : ι => μ))
      (Measure.pi (fun _ : ((Σ b : κ, (block b : Finset ι)) ⊕ {x : ι // x ∉ Finset.univ.biUnion block}) => μ)) := by
  let e := blockEquiv block hdisj
  let q := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm
  have h := measurePreserving_piCongrLeft (fun _ : ι => μ) e.symm
  have hs := MeasurePreserving.symm q h
  have heq : MeasurableEquiv.piCongrLeft
      (fun _ : ((Σ b : κ, (block b : Finset ι)) ⊕ {x : ι // x ∉ Finset.univ.biUnion block}) => ℝ)
      e = q.symm := by
    ext f p
    simp [q, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [heq]
  exact hs

private theorem prodCongr_apply {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ab : α ≃ᵐ β) (cd : γ ≃ᵐ δ) (x : α × γ) :
    ab.prodCongr cd x = (ab x.1, cd x.2) := rfl

private theorem map_pi_block_min_active {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (block : κ → Finset ι) (hne : ∀ b, (block b).Nonempty)
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (block b₁) (block b₂)) {ρ : ℝ} (hρ : 0 < ρ) :
    (Measure.pi (fun _ : ι => expMeasure ρ)).map
        (fun c b => minClockOfBlock (block b) c) =
      Measure.pi (fun b : κ =>
        (expMeasure ((block b).card * ρ)).map (fun x : ℝ => (x : WithTop ℝ))) := by
  classical
  have hprob : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ
  have hfin : IsFiniteMeasure (expMeasure ρ) := ⟨by rw [measure_univ]; simp⟩
  let U : Finset ι := Finset.univ.biUnion block
  let ι' := {x : ι // x ∉ U}
  let e : ι ≃ (Σ b : κ, (block b : Finset ι)) ⊕ ι' := blockEquiv block hdisj
  let e₁ : (ι → ℝ) ≃ᵐ (((Σ b : κ, (block b : Finset ι)) ⊕ ι') → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ((Σ b : κ, (block b : Finset ι)) ⊕ ι') => ℝ) e
  let e₂ : (((Σ b : κ, (block b : Finset ι)) ⊕ ι') → ℝ) ≃ᵐ
      ((Σ b : κ, (block b : Finset ι)) → ℝ) × (ι' → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : (Σ b : κ, (block b : Finset ι)) ⊕ ι' => ℝ)
  let e₃ : ((Σ b : κ, (block b : Finset ι)) → ℝ) × (ι' → ℝ) ≃ᵐ
      ((∀ b : κ, ↥(block b) → ℝ) × (ι' → ℝ)) :=
    (measurableEquivPiCurry κ (fun b : κ => ↥(block b))).prodCongr
      (MeasurableEquiv.refl _)
  let Φ : (ι → ℝ) → ((∀ b : κ, ↥(block b) → ℝ) × (ι' → ℝ)) := e₃ ∘ e₂ ∘ e₁
  -- Measure preservation of the reindexing.
  have h1 : MeasurePreserving e₁ (Measure.pi (fun _ : ι => expMeasure ρ))
      (Measure.pi (fun _ : ((Σ b : κ, (block b : Finset ι)) ⊕ ι') => expMeasure ρ)) := by
    let q : (∀ _ : ((Σ b : κ, (block b : Finset ι)) ⊕ ι'), ℝ) ≃ᵐ (ι → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm
    have h := measurePreserving_piCongrLeft (fun _ : ι => expMeasure ρ) e.symm
    have hq := MeasurePreserving.symm q h
    have heq : q.symm = e₁ := by
      ext f p
      simp [q, e₁, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rwa [heq] at hq
  have h2 : MeasurePreserving e₂
      (Measure.pi (fun _ : ((Σ b : κ, (block b : Finset ι)) ⊕ ι') => expMeasure ρ))
      ((Measure.pi (fun _ : (Σ b : κ, (block b : Finset ι)) => expMeasure ρ)).prod
        (Measure.pi (fun _ : ι' => expMeasure ρ))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : (Σ b : κ, (block b : Finset ι)) ⊕ ι' => expMeasure ρ)
  have h3 : MeasurePreserving e₃
      ((Measure.pi (fun _ : (Σ b : κ, (block b : Finset ι)) => expMeasure ρ)).prod
        (Measure.pi (fun _ : ι' => expMeasure ρ)))
      ((Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ))).prod
        (Measure.pi (fun _ : ι' => expMeasure ρ))) :=
    (measurePreserving_piCurry (κ := κ) (β := fun b : κ => ↥(block b))
      (μ := expMeasure ρ)).prod (MeasurePreserving.id _)
  have hΦ : MeasurePreserving Φ (Measure.pi (fun _ : ι => expMeasure ρ))
      ((Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ))).prod
        (Measure.pi (fun _ : ι' => expMeasure ρ))) :=
    h3.comp (h2.comp h1)
  -- The block-minimum map factors through the first coordinate.
  let Fb : ∀ b : κ, (↥(block b) → ℝ) → WithTop ℝ :=
    fun b g => if h : (block b).Nonempty then
      (((Finset.univ : Finset ↥(block b)).inf'
        (by obtain ⟨x, hx⟩ := h; exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩) g : ℝ) : WithTop ℝ)
    else ⊤
  have hFb_meas : ∀ b, Measurable (Fb b) := by
    intro b
    have hb := hne b
    have : Nonempty ↥(block b) := ⟨hb.choose, hb.choose_spec⟩
    have h1 : Measurable (fun g : ↥(block b) → ℝ => BGW.Probability.earliestClock g) :=
      BGW.Probability.measurable_earliestClock
    have h2 : Measurable (fun g : ↥(block b) → ℝ =>
        ((BGW.Probability.earliestClock g : ℝ) : WithTop ℝ)) :=
      WithTop.measurable_coe.comp h1
    have hFeq : Fb b = fun g : ↥(block b) → ℝ =>
        ((BGW.Probability.earliestClock g : ℝ) : WithTop ℝ) := by
      funext g
      simp only [Fb]
      exact dite_eq_left hb
    rw [hFeq]
    exact h2
  have hΦ_apply : ∀ (c : ι → ℝ) (b : κ) (i : ↥(block b)), (Φ c).1 b i = c i.1 := by
    intro c b i
    calc (Φ c).1 b i
        = (e₂ (e₁ c)).1 ⟨b, i⟩ := by
          simp only [Φ, Function.comp_apply, e₃, prodCongr_apply]
          rfl
      _ = e₁ c (Sum.inl ⟨b, i⟩) := by
          simp [e₂, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
      _ = c i.1 := by
          simp [e₁, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e, blockEquiv]
  have hF_law : (Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ))).map
      (fun G b => Fb b (G b)) =
      Measure.pi (fun b : κ =>
        (expMeasure ((block b).card * ρ)).map (fun x : ℝ => (x : WithTop ℝ))) := by
    rw [Measure.pi_map_pi (fun b => (hFb_meas b).aemeasurable)]
    congr 1
    funext b
    have hb := hne b
    have : Nonempty ↥(block b) := ⟨hb.choose, hb.choose_spec⟩
    have hFb_eq : Fb b = fun g : ↥(block b) → ℝ =>
        ((BGW.Probability.earliestClock g : ℝ) : WithTop ℝ) := by
      funext g
      simp only [Fb]
      exact dite_eq_left hb
    rw [hFb_eq]
    change (Measure.pi (fun _ : ↥(block b) => expMeasure ρ)).map
      ((fun x : ℝ => (x : WithTop ℝ)) ∘ BGW.Probability.earliestClock) = _
    rw [← Measure.map_map WithTop.measurable_coe BGW.Probability.measurable_earliestClock]
    rw [BGW.Probability.earliestClock_law (fun _ : ↥(block b) => ρ) (fun _ => hρ)]
    congr 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcomp : (fun c b => minClockOfBlock (block b) c) =
      (fun z : (∀ b : κ, ↥(block b) → ℝ) × (ι' → ℝ) => fun b => Fb b (z.1 b)) ∘ Φ := by
    funext c b
    simp only [Function.comp_apply]
    have hb := hne b
    have : Nonempty ↥(block b) := ⟨hb.choose, hb.choose_spec⟩
    have hmin : minClockOfBlock (block b) c =
        ((BGW.Probability.earliestClock (fun i : ↥(block b) => c i.1) : ℝ) : WithTop ℝ) := by
      simp only [minClockOfBlock, dite_eq_left hb]
      rw [inf'_eq_earliestClock]
    rw [hmin]
    simp only [Fb, dite_eq_left hb]
    congr 2
    funext i
    exact (hΦ_apply c b i).symm
  have hmeasG : Measurable (fun G : (∀ b : κ, ↥(block b) → ℝ) => fun b => Fb b (G b)) :=
    measurable_pi_iff.mpr (fun b => (hFb_meas b).comp (measurable_pi_apply b))
  have hmeasZ : Measurable (fun z : (∀ b : κ, ↥(block b) → ℝ) × (ι' → ℝ) =>
      fun b => Fb b (z.1 b)) :=
    measurable_pi_iff.mpr (fun b => (hFb_meas b).comp ((measurable_pi_apply b).comp measurable_fst))
  have hmap_prod : ((Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ))).prod
        (Measure.pi (fun _ : ι' => expMeasure ρ))).map (fun z b => Fb b (z.1 b)) =
      (Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ))).map
        (fun G b => Fb b (G b)) := by
    have hg_eq : (fun z : (∀ b : κ, ↥(block b) → ℝ) × (ι' → ℝ) => fun b => Fb b (z.1 b)) =
        (fun G : (∀ b : κ, ↥(block b) → ℝ) => fun b => Fb b (G b)) ∘ Prod.fst := rfl
    have hfst : ((Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ))).prod
        (Measure.pi (fun _ : ι' => expMeasure ρ))).map Prod.fst =
        Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ)) := by
      rw [Measure.map_fst_prod]
      have : IsProbabilityMeasure (Measure.pi (fun _ : ι' => expMeasure ρ)) := by
        have h' : ∀ _ : ι', IsProbabilityMeasure (expMeasure ρ) := fun _ => hprob
        infer_instance
      simp
    rw [hg_eq, ← Measure.map_map hmeasG measurable_fst, hfst]
  calc (Measure.pi (fun _ : ι => expMeasure ρ)).map (fun c b => minClockOfBlock (block b) c)
      = (Measure.pi (fun _ : ι => expMeasure ρ)).map
          ((fun z : (∀ b : κ, ↥(block b) → ℝ) × (ι' → ℝ) => fun b => Fb b (z.1 b)) ∘ Φ) := by
        rw [hcomp]
    _ = ((Measure.pi (fun _ : ι => expMeasure ρ)).map Φ).map
          (fun z : (∀ b : κ, ↥(block b) → ℝ) × (ι' → ℝ) => fun b => Fb b (z.1 b)) := by
        rw [Measure.map_map hmeasZ hΦ.measurable]
    _ = (((Measure.pi (fun b : κ => Measure.pi (fun _ : ↥(block b) => expMeasure ρ))).prod
          (Measure.pi (fun _ : ι' => expMeasure ρ))).map (fun z b => Fb b (z.1 b))) := by
        rw [hΦ.map_eq]
    _ = _ := by rw [hmap_prod, hF_law]


/-! ### Scaling of unit exponential laws and measurability -/

private theorem map_div_expMeasure_one {r : ℝ} (hr : 0 < r) :
    (expMeasure (1 : ℝ)).map (fun x : ℝ => x / r) = expMeasure r := by
  have hprob1 : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  have hprob2 : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  apply Measure.eq_of_cdf
  ext x
  have hmeas : Measurable (fun t : ℝ => t / r) := by fun_prop
  have hset : (fun t : ℝ => t / r) ⁻¹' Iic x = Iic (x * r) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [div_le_iff₀ hr]
  rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
    Measure.map_apply hmeas measurableSet_Iic, hset,
    ← Measure.real_def, ← Measure.real_def, ← cdf_eq_real, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, cdf_expMeasure_eq hr]
  by_cases hx : 0 ≤ x
  · have hxr : 0 ≤ x * r := mul_nonneg hx hr.le
    simp only [ite_eq_left hxr, ite_eq_left hx]
    congr 2
    ring
  · have hxr : ¬ 0 ≤ x * r := by
      have hneg : x * r < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hx) hr
      linarith
    simp only [ite_eq_right hxr, ite_eq_right hx]

private theorem measurable_fold_min {m : ℕ} (s : Finset (NonemptyPattern m)) :
    Measurable (fun M : NonemptyPattern m → WithTop ℝ => s.fold min ⊤ (fun A => M A)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfun : (fun M : NonemptyPattern m → WithTop ℝ =>
          (insert a s).fold min ⊤ (fun A => M A)) =
          fun M => min (M a) (s.fold min ⊤ (fun A => M A)) := by
        funext M
        rw [Finset.fold_insert ha]
      rw [hfun]
      exact (measurable_pi_apply a).min ih

private theorem measurable_raceOfMin {m : ℕ} (T : ℝ) :
    Measurable (raceOfMin (m := m) T) := by
  apply measurable_pi_iff.mpr
  intro p
  have hside1 := measurable_fold_min (sidePatterns p.1.1 p.1.2)
  have hside2 := measurable_fold_min (sidePatterns p.1.2 p.1.1)
  have helig := measurable_fold_min (eligiblePatterns p.1.1 p.1.2)
  have horient : Measurable (fun M : NonemptyPattern m → WithTop ℝ =>
      if (sidePatterns p.1.1 p.1.2).fold min ⊤ (fun A => M A) <
        (sidePatterns p.1.2 p.1.1).fold min ⊤ (fun A => M A) then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_lt hside1 hside2) measurable_const
  have hsep : Measurable (fun M : NonemptyPattern m → WithTop ℝ =>
      truncTop T ((eligiblePatterns p.1.1 p.1.2).fold min ⊤ (fun A => M A))) := by
    unfold truncTop
    exact (helig.untopD T).min measurable_const
  exact horient.prodMk hsep

private theorem measurable_sepFromInv {m : ℕ} (lam : NonemptyPattern m → ℝ) :
    Measurable (sepFromInv lam) := by
  apply measurable_pi_iff.mpr
  intro A
  by_cases h : 0 < lam A
  · have hfun : (fun E : NonemptyPattern m → ℝ => sepFromInv lam E A) =
        fun E => ((E A / lam A : ℝ) : WithTop ℝ) := by
      funext E
      simp only [sepFromInv, ite_eq_left h]
    rw [hfun]
    exact WithTop.measurable_coe.comp ((measurable_pi_apply A).div measurable_const)
  · have hfun : (fun E : NonemptyPattern m → ℝ => sepFromInv lam E A) = fun _ => ⊤ := by
      funext E
      simp only [sepFromInv, ite_eq_right h]
    rw [hfun]
    exact measurable_const

private theorem measurable_minPatternClock {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α) :
    Measurable (minPatternClock hG r x) := by
  apply measurable_pi_iff.mpr
  intro A
  by_cases hA : (edgePatternBlock hG r x A).Nonempty
  · have hfun : (fun c : G.edgeSet → ℝ => minPatternClock hG r x c A) =
        fun c => (((edgePatternBlock hG r x A).inf' hA c : ℝ) : WithTop ℝ) := by
      funext c
      simp only [minPatternClock, minClockOfBlock]
      exact dite_eq_left hA
    rw [hfun]
    have hcont : Continuous (fun c : G.edgeSet → ℝ => (edgePatternBlock hG r x A).inf' hA c) :=
      Continuous.finset_inf'_apply hA (fun i _ => continuous_apply i)
    exact WithTop.measurable_coe.comp hcont.measurable
  · have hfun : (fun c : G.edgeSet → ℝ => minPatternClock hG r x c A) = fun _ => ⊤ := by
      funext c
      simp only [minPatternClock, minClockOfBlock]
      exact dite_eq_right hA
    rw [hfun]
    exact measurable_const

/-! ### General block-minimum law -/

private theorem map_pi_block_min {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (block : κ → Finset ι)
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (block b₁) (block b₂)) {ρ : ℝ} (hρ : 0 < ρ) :
    (Measure.pi (fun _ : ι => expMeasure ρ)).map (fun c b => minClockOfBlock (block b) c) =
      Measure.pi (fun b : κ =>
        if _ : (block b).Nonempty then
          (expMeasure ((block b).card * ρ)).map (fun x : ℝ => (x : WithTop ℝ))
        else Measure.dirac ⊤) := by
  classical
  let ν : κ → Measure (WithTop ℝ) := fun b =>
    if _ : (block b).Nonempty then
      (expMeasure ((block b).card * ρ)).map (fun x : ℝ => (x : WithTop ℝ))
    else Measure.dirac ⊤
  let κ₁ := {b : κ // (block b).Nonempty}
  let extend : (κ₁ → WithTop ℝ) → (κ → WithTop ℝ) :=
    fun v b => if h : (block b).Nonempty then v (⟨b, h⟩ : κ₁) else ⊤
  have hcomp : (fun c b => minClockOfBlock (block b) c) =
      extend ∘ (fun c (b : κ₁) => minClockOfBlock (block b.1) c) := by
    funext c b
    by_cases h : (block b).Nonempty
    · simp [extend, h]
    · have hmin : minClockOfBlock (block b) c = (⊤ : WithTop ℝ) := by
        simp only [minClockOfBlock]
        exact dite_eq_right h
      rw [hmin]
      simp [extend, h]
  have hextend_meas : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro b
    by_cases h : (block b).Nonempty
    · have hfun : (fun v : κ₁ → WithTop ℝ => extend v b) = fun v => v (⟨b, h⟩ : κ₁) := by
        funext v
        simp [extend, h]
      rw [hfun]
      exact measurable_pi_apply (⟨b, h⟩ : κ₁)
    · have hfun : (fun v : κ₁ → WithTop ℝ => extend v b) = fun _ => (⊤ : WithTop ℝ) := by
        funext v
        simp [extend, h]
      rw [hfun]
      exact measurable_const
  have hactive_meas : Measurable (fun c : ι → ℝ => fun b : κ₁ => minClockOfBlock (block b.1) c) := by
    apply measurable_pi_iff.mpr
    intro b
    by_cases h : (block b.1).Nonempty
    · have hfun : (fun c : ι → ℝ => minClockOfBlock (block b.1) c) =
          fun c => (((block b.1).inf' h c : ℝ) : WithTop ℝ) := by
        funext c
        simp only [minClockOfBlock]; exact dite_eq_left h
      rw [hfun]
      have hcont : Continuous (fun c : ι → ℝ => (block b.1).inf' h c) :=
        Continuous.finset_inf'_apply h (fun i _ => continuous_apply i)
      exact WithTop.measurable_coe.comp hcont.measurable
    · have hfun : (fun c : ι → ℝ => minClockOfBlock (block b.1) c) = fun _ => ⊤ := by
        funext c
        simp only [minClockOfBlock]; exact dite_eq_right h
      rw [hfun]
      exact measurable_const
  have hactive : (Measure.pi (fun _ : ι => expMeasure ρ)).map
      (fun c (b : κ₁) => minClockOfBlock (block b.1) c) =
      Measure.pi (fun b : κ₁ => ν b.1) := by
    have h := map_pi_block_min_active (fun b : κ₁ => block b.1) (fun b => b.2)
      (fun b₁ b₂ hne => hdisj b₁.1 b₂.1 (fun h => hne (Subtype.ext h))) hρ
    rw [h]
    congr 1
    funext b
    have hb : (block b.1).Nonempty := b.2
    simp only [ν]
    rw [dite_eq_left hb]
  rw [hcomp, ← Measure.map_map hextend_meas hactive_meas, hactive]
  have hν_sigma : ∀ b : κ, SigmaFinite (ν b) := by
    intro b
    by_cases h : (block b).Nonempty
    · have hcard : 0 < (block b).card := Finset.card_pos.mpr h
      have hpos : 0 < ((block b).card : ℝ) * ρ :=
        mul_pos (Nat.cast_pos.mpr hcard) hρ
      have hprob' : IsProbabilityMeasure (expMeasure (((block b).card : ℝ) * ρ)) :=
        isProbabilityMeasure_expMeasure hpos
      have hfin' : IsFiniteMeasure (expMeasure (((block b).card : ℝ) * ρ)) :=
        ⟨by rw [measure_univ]; simp⟩
      have hsig : SigmaFinite ((expMeasure (((block b).card : ℝ) * ρ)).map
          (fun x : ℝ => (x : WithTop ℝ))) := inferInstance
      simp only [ν]
      rw [dite_eq_left h]
      exact hsig
    · have hsig : SigmaFinite (Measure.dirac (⊤ : WithTop ℝ)) := inferInstance
      simp only [ν]
      rw [dite_eq_right h]
      exact hsig
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hextend_meas (MeasurableSet.univ_pi hs)]
  by_cases hbad : ∃ b : κ, ¬ (block b).Nonempty ∧ ⊤ ∉ s b
  · obtain ⟨b0, hb0, hnot⟩ := hbad
    have hpre_empty : extend ⁻¹' (Set.univ.pi s) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Set.mem_preimage, Set.mem_pi] at hv
      exact hnot (by simpa [extend, hb0] using hv b0)
    rw [hpre_empty, measure_empty]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ b0)
    rw [dite_eq_right hb0, Measure.dirac_apply]
    simp [hnot]
  · have hgood : ∀ b : κ, ¬ (block b).Nonempty → ⊤ ∈ s b := by
      intro b hb
      by_contra hnot
      exact hbad ⟨b, hb, hnot⟩
    have hpre : extend ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun b : κ₁ => s b.1) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · intro h b
        simpa [extend, b.2] using h b.1
      · intro h b
        by_cases hb : (block b).Nonempty
        · simpa [extend, hb] using h ⟨b, hb⟩
        · simpa [extend, hb] using hgood b hb
    rw [hpre, Measure.pi_pi]
    -- split the product over κ into active and inactive indices
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun b : κ => (block b).Nonempty) (fun b => ν b (s b))]
    have hinactive : (∏ b : {b : κ // ¬ (block b).Nonempty}, ν b.1 (s b.1)) = 1 := by
      apply Finset.prod_eq_one
      intro b _
      have hb : ¬ (block b.1).Nonempty := b.2
      have hmem : (⊤ : WithTop ℝ) ∈ s b.1 := hgood b.1 hb
      simp [ν, hb, hmem]
    rw [hinactive, mul_one]


/-! ### The finite-tree identity -/

/-- For a fixed finite tree and sample, the joint law of the pairwise first-cut side and
truncated separation time under iid `Exp(1/√N)` edge clocks equals the law of the pattern race
with `λ_A = |E_A| / √N`. -/
theorem map_finiteTreeRace_eq_patternRace {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [Fintype G.edgeSet] (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α) (T : ℝ)
    {N : ℕ} (hN : 0 < N) :
    (Measure.pi (fun _ : G.edgeSet => expMeasure (1 / Real.sqrt N))).map
        (finiteTreeRace hG r x T) =
      (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
        (patternRace T (fun A => (finiteEdgePatternCount hG r x A.1 : ℝ) / Real.sqrt N)) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  let ρ : ℝ := 1 / Real.sqrt N
  have hρ : 0 < ρ := one_div_pos.mpr hsqrt_pos
  let block : NonemptyPattern m → Finset G.edgeSet := fun A => edgePatternBlock hG r x A
  let lam : NonemptyPattern m → ℝ := fun A =>
    (finiteEdgePatternCount hG r x A.1 : ℝ) / Real.sqrt N
  have hlam : ∀ A, 0 ≤ lam A := by
    intro A
    exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hdisj : ∀ A B : NonemptyPattern m, A ≠ B → Disjoint (block A) (block B) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro e heA heB
    have hA : finiteEdgePattern hG r x e = A.1 := (Finset.mem_filter.mp heA).2
    have hB : finiteEdgePattern hG r x e = B.1 := (Finset.mem_filter.mp heB).2
    exact hAB (Subtype.ext (hA.symm.trans hB))
  let ν : NonemptyPattern m → Measure (WithTop ℝ) := fun A =>
    if _ : (block A).Nonempty then
      (expMeasure ((block A).card * ρ)).map (fun x : ℝ => (x : WithTop ℝ))
    else Measure.dirac ⊤
  have hν_eq : ∀ A : NonemptyPattern m,
      ν A = if 0 < lam A then (expMeasure (lam A)).map (fun x : ℝ => (x : WithTop ℝ))
        else Measure.dirac ⊤ := by
    intro A
    by_cases hA : (block A).Nonempty
    · have hcard_pos : 0 < (block A).card := Finset.card_pos.mpr hA
      have hcount_pos : 0 < finiteEdgePatternCount hG r x A.1 := by
        rw [← card_edgePatternBlock hG r x A]
        exact hcard_pos
      have hlam_pos : 0 < lam A := by
        exact div_pos (Nat.cast_pos.mpr hcount_pos) hsqrt_pos
      have hcard_eq : (block A).card * ρ = lam A := by
        rw [card_edgePatternBlock]
        unfold lam ρ
        ring
      have hνA : ν A = (expMeasure ((block A).card * ρ)).map (fun x : ℝ => (x : WithTop ℝ)) := by
        simp only [ν]
        exact dite_eq_left hA
      rw [hνA, hcard_eq, ite_eq_left hlam_pos]
    · have hcount_zero : finiteEdgePatternCount hG r x A.1 = 0 := by
        rw [← card_edgePatternBlock hG r x A]
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
      have hlam_not : ¬ 0 < lam A := by
        unfold lam
        rw [hcount_zero]
        simp
      have hνA : ν A = Measure.dirac ⊤ := by
        simp only [ν]
        exact dite_eq_right hA
      rw [hνA, ite_eq_right hlam_not]
  have hblocklaw : (Measure.pi (fun _ : G.edgeSet => expMeasure ρ)).map
      (fun c A => minClockOfBlock (block A) c) = Measure.pi ν :=
    map_pi_block_min block hdisj hρ
  have hracelaw : (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
      (sepFromInv lam) = Measure.pi ν := by
    let g : ∀ A : NonemptyPattern m, ℝ → WithTop ℝ := fun A t =>
      if 0 < lam A then ((t / lam A : ℝ) : WithTop ℝ) else ⊤
    have hg_meas : ∀ A, Measurable (g A) := by
      intro A
      by_cases hA : 0 < lam A
      · have hfun : g A = fun t : ℝ => ((t / lam A : ℝ) : WithTop ℝ) := by
          funext t; simp [g, hA]
        rw [hfun]
        exact WithTop.measurable_coe.comp (measurable_id.div_const (lam A))
      · have hfun : g A = fun _ : ℝ => (⊤ : WithTop ℝ) := by
          funext t; simp [g, hA]
        rw [hfun]
        exact measurable_const
    have hsep_eq : sepFromInv lam = fun E A => g A (E A) := by
      funext E A
      simp [sepFromInv, g]
    have hg_sigma : ∀ A, SigmaFinite ((expMeasure (1 : ℝ)).map (g A)) := by
      intro A
      by_cases hA : 0 < lam A
      · have hfun : g A = (fun x : ℝ => (x : WithTop ℝ)) ∘ (fun t : ℝ => t / lam A) := by
          funext t; simp [g, hA]
        have hmeas_div : Measurable (fun t : ℝ => t / lam A) := by fun_prop
        rw [hfun, ← Measure.map_map WithTop.measurable_coe hmeas_div, map_div_expMeasure_one hA]
        have hprob : IsProbabilityMeasure (expMeasure (lam A)) := isProbabilityMeasure_expMeasure hA
        have hfin : IsFiniteMeasure (expMeasure (lam A)) := ⟨by rw [measure_univ]; simp⟩
        exact inferInstance
      · have hfun : g A = fun _ : ℝ => (⊤ : WithTop ℝ) := by
          funext t; simp [g, hA]
        rw [hfun, Measure.map_const]
        have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
        rw [measure_univ, one_smul]
        exact inferInstance
    rw [hsep_eq, Measure.pi_map_pi (fun A => (hg_meas A).aemeasurable)]
    congr 1
    funext A
    by_cases hA : 0 < lam A
    · have hνA : ν A = (expMeasure (lam A)).map (fun x : ℝ => (x : WithTop ℝ)) := by
        rw [hν_eq A, ite_eq_left hA]
      rw [hνA]
      have hfun : g A = (fun x : ℝ => (x : WithTop ℝ)) ∘ (fun t : ℝ => t / lam A) := by
        funext t; simp [g, hA]
      have hmeas_div : Measurable (fun t : ℝ => t / lam A) := by fun_prop
      rw [hfun, ← Measure.map_map WithTop.measurable_coe hmeas_div, map_div_expMeasure_one hA]
    · have hνA : ν A = Measure.dirac ⊤ := by
        rw [hν_eq A, ite_eq_right hA]
      rw [hνA]
      have hfun : g A = fun _ : ℝ => (⊤ : WithTop ℝ) := by
        funext t; simp [g, hA]
      rw [hfun]
      have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
      rw [Measure.map_const]
      have : (expMeasure (1 : ℝ)) Set.univ = 1 := measure_univ
      rw [this, one_smul]
  have hfinite : finiteTreeRace hG r x T = raceOfMin T ∘ minPatternClock hG r x := rfl
  calc (Measure.pi (fun _ : G.edgeSet => expMeasure ρ)).map (finiteTreeRace hG r x T)
      = ((Measure.pi (fun _ : G.edgeSet => expMeasure ρ)).map (minPatternClock hG r x)).map
          (raceOfMin T) := by
        rw [hfinite, Measure.map_map (measurable_raceOfMin T)
          (measurable_minPatternClock hG r x)]
    _ = (Measure.pi ν).map (raceOfMin T) := by
        have hmin : minPatternClock hG r x = fun c A => minClockOfBlock (block A) c := rfl
        rw [hmin, hblocklaw]
    _ = ((Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
          (sepFromInv lam)).map (raceOfMin T) := by rw [hracelaw]
    _ = (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
          (fun E => raceOfMin T (sepFromInv lam E)) := by
        rw [Measure.map_map (measurable_raceOfMin T) (measurable_sepFromInv lam)]
        rfl
    _ = (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
          (patternRace T lam) := by
        apply Measure.map_congr
        filter_upwards [ae_pos_exp (m := m)] with E hE
        exact (patternRace_eq_raceOfMin T lam E hlam hE).symm

end FiniteTreeIdentity


end

end AdditiveCoalescentCoupling.Pattern
