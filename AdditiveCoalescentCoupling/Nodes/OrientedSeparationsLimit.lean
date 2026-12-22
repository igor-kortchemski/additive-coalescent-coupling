/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.OrientedSeparations
public import AdditiveCoalescentCoupling.Nodes.RootPathPattern
public import BGW.ContinuumTrees.BrownianCRTGeometry
public import BGW.ContinuumTrees.CodingScaling
public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedRooted
public import BGW.Probability.WeakConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Convergence of the oriented separation races

This module completes K2 of Proposition 3.18 (route B) on top of the sealed pattern-race
prototype `OrientedSeparations` and the root-path length formula `RootPathPattern`.

The main objects are:
* the joint measurability of the pattern-race map `(λ, E) ↦ patternRace T λ E`;
* the pattern-length family `D ↦ (λ_A(D))_A` read from a rooted input matrix;
* almost-sure positivity of the eligible pattern lengths under the limiting Brownian
  input-matrix law;
* convergence in law of the oriented separation races from the uniform Cayley tree to the
  Brownian CRT.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace AdditiveCoalescentCoupling.Pattern

noncomputable section

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.ContinuumTrees.Coding
open BGW.Combinatorics.CayleyPairDistance
open BGW.Fragmentation
open BGW.MetricMeasure

/-! ## 1. Joint measurability of the pattern race map -/

private theorem measurable_finset_fold_max {ι β : Type*} [MeasurableSpace β]
    (s : Finset ι) (f : ι → β → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : β => s.fold max 0 (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfun : (fun x : β => (insert a s).fold max 0 (fun i => f i x)) =
          fun x => max (f a x) (s.fold max 0 (fun i => f i x)) := by
        funext x
        rw [Finset.fold_insert ha]
      rw [hfun]
      exact (hf a).max ih

private theorem measurable_finset_fold_min {ι β : Type*} [MeasurableSpace β]
    (s : Finset ι) (b : β → ℝ) (hb : Measurable b) (f : ι → β → ℝ)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : β => s.fold min (b x) (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
      have hfun : (fun x : β => (insert a s).fold min (b x) (fun i => f i x)) =
          fun x => min (f a x) (s.fold min (b x) (fun i => f i x)) := by
        funext x
        rw [Finset.fold_insert ha]
      rw [hfun]
      exact (hf a).min ih

/-- The side race value is jointly measurable in the rates and the exponential clocks. -/
theorem measurable_sideRaceValue {m : ℕ} (i j : Fin m) :
    Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      sideRaceValue q.1 q.2 i j) := by
  unfold sideRaceValue
  refine measurable_finset_fold_max _ _ ?_
  intro A
  have hlam : Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      q.1 A) := (measurable_pi_apply A).comp measurable_fst
  have hE : Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      q.2 A) := (measurable_pi_apply A).comp measurable_snd
  exact hlam.div hE

/-- The maximal inverse clock over eligible patterns is jointly measurable. -/
theorem measurable_invClock {m : ℕ} (i j : Fin m) :
    Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      invClock q.1 q.2 i j) := by
  unfold invClock
  refine measurable_finset_fold_max _ _ ?_
  intro A
  have hlam : Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      q.1 A) := (measurable_pi_apply A).comp measurable_fst
  have hE : Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      q.2 A) := (measurable_pi_apply A).comp measurable_snd
  exact hlam.div hE

/-- The orientation indicator is jointly measurable. -/
theorem measurable_orientationIndicator {m : ℕ} (i j : Fin m) :
    Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      orientationIndicator q.1 q.2 i j) := by
  unfold orientationIndicator
  exact Measurable.ite
    (measurableSet_lt (measurable_sideRaceValue j i) (measurable_sideRaceValue i j))
    measurable_const measurable_const

/-- The truncated separation time is jointly measurable. -/
theorem measurable_truncatedSeparation {m : ℕ} (T : ℝ) (i j : Fin m) :
    Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      truncatedSeparation T q.1 q.2 i j) := by
  unfold truncatedSeparation separationTime
  have hinv := measurable_invClock i j
  refine Measurable.ite (measurableSet_lt measurable_const hinv) ?_ measurable_const
  exact (hinv.inv).min measurable_const

/-- Joint measurability of the full pattern-race map `(λ, E) ↦ patternRace T λ E`. -/
theorem measurable_patternRace {m : ℕ} (T : ℝ) :
    Measurable (fun q : (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) =>
      patternRace T q.1 q.2) := by
  refine measurable_pi_iff.mpr (fun p => ?_)
  exact (measurable_orientationIndicator p.1.1 p.1.2).prodMk
    (measurable_truncatedSeparation T p.1.1 p.1.2)

/-! ## 2. Pattern-length families from rooted input matrices -/

/-- The pattern length attached to a nonempty pattern by choosing one of its indices. -/
def patternLength {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (A : NonemptyPattern m) : ℝ :=
  rootPathPatternLength D A.1 A.2.choose

/-- The pattern-length family `D ↦ (λ_A(D))_A` on rooted input matrices. -/
def patternLengthFamily {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    NonemptyPattern m → ℝ :=
  fun A => patternLength D A

@[simp] theorem patternLengthFamily_apply {m : ℕ}
    (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (A : NonemptyPattern m) :
    patternLengthFamily D A = patternLength D A := rfl

/-- Every pattern length is nonnegative. -/
theorem patternLength_nonneg {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (A : NonemptyPattern m) : 0 ≤ patternLength D A := by
  unfold patternLength rootPathPatternLength
  exact le_max_left 0 _

/-- For a fixed pattern, the length is measurable in the matrix entries. -/
theorem measurable_patternLength {m : ℕ} (A : NonemptyPattern m) :
    Measurable (fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => patternLength D A) :=
  (continuous_rootPathPatternLength A.1 A.2.choose).measurable

/-- The full pattern-length family `D ↦ (λ_A(D))_A` is measurable. -/
theorem measurable_patternLengthFamily {m : ℕ} :
    Measurable (fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => patternLengthFamily D) := by
  refine measurable_pi_iff.mpr (fun A => ?_)
  exact measurable_patternLength A

/-- General form of the measurability statement for any choice of witness `a ∈ A`. -/
theorem measurable_rootPathPatternLengthFamily {m : ℕ}
    (a : (A : NonemptyPattern m) → Fin m) (_ha : ∀ A, a A ∈ A.1) :
    Measurable (fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      fun A : NonemptyPattern m => rootPathPatternLength D A.1 (a A)) := by
  refine measurable_pi_iff.mpr (fun A => ?_)
  exact (continuous_rootPathPatternLength A.1 (a A)).measurable

/-! ## 3. Positivity of the limiting pattern lengths -/

/-- For a real tree, the matrix pattern length does not depend on the chosen witness `a ∈ A`. -/
theorem rootPathPatternLength_indep_of_realTree {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (ρ : X) (x : Fin m → X) {A : Finset (Fin m)} (hA : A.Nonempty)
    {a b : Fin m} (ha : a ∈ A) (hb : b ∈ A) :
    rootPathPatternLength (rootedDistanceMatrix ρ x) A a =
      rootPathPatternLength (rootedDistanceMatrix ρ x) A b := by
  have h1 := rootPathPattern_length_realTree h4 hseg ρ x A hA ha
  have h2 := rootPathPattern_length_realTree h4 hseg ρ x A hA hb
  have h12 : ENNReal.ofReal (rootPathPatternLength (rootedDistanceMatrix ρ x) A a) =
      ENNReal.ofReal (rootPathPatternLength (rootedDistanceMatrix ρ x) A b) := h1.symm.trans h2
  have hna : 0 ≤ rootPathPatternLength (rootedDistanceMatrix ρ x) A a := le_max_left 0 _
  have hnb : 0 ≤ rootPathPatternLength (rootedDistanceMatrix ρ x) A b := le_max_left 0 _
  exact (ENNReal.ofReal_eq_ofReal_iff hna hnb).mp h12

/-- In a rooted metric space, if the common root path of two distinct samples has length
strictly below the distance from the root to `a`, then the pattern immediately below `a`
is positive. -/
private theorem exists_pos_rootPathPatternLength_of_gromov_lt {X : Type*} [PseudoMetricSpace X]
    {m : ℕ} (ρ : X) (x : Fin m → X) {a b : Fin m} (_hab : a ≠ b)
    (ht : gromovProduct ρ (x a) (x b) < dist ρ (x a)) :
    ∃ (A : Finset (Fin m)) (_hA : A.Nonempty) (_ha : a ∈ A), b ∉ A ∧
      0 < rootPathPatternLength (rootedDistanceMatrix ρ x) A a := by
  classical
  let t := gromovProduct ρ (x a) (x b)
  let A : Finset (Fin m) := Finset.univ.filter (fun l => t < gromovProduct ρ (x a) (x l))
  have ha : a ∈ A := by
    simp [A, t, gromovProduct_self, ht]
  have hb : b ∉ A := by
    simp [A, t]
  have hA : A.Nonempty := ⟨a, ha⟩
  have ht0 : 0 ≤ t := gromovProduct_nonneg ρ (x a) (x b)
  let D := rootedDistanceMatrix ρ x
  have hg : ∀ l : Fin m, rootGromov D a l = gromovProduct ρ (x a) (x l) := by
    intro l
    simp [D]
  have hU : t < A.fold min (rootGromov D a a) (fun l => rootGromov D a l) := by
    rw [Finset.lt_fold_min]
    refine ⟨?_, ?_⟩
    · rw [hg a]
      simpa [t] using ht
    · intro l hl
      have hl' : t < gromovProduct ρ (x a) (x l) := (Finset.mem_filter.mp hl).2
      rwa [hg l]
  have hL : Finset.univ.fold max 0 (fun l => if l ∈ A then 0 else rootGromov D a l) ≤ t := by
    rw [Finset.fold_max_le]
    refine ⟨ht0, ?_⟩
    intro l _
    by_cases hl : l ∈ A
    · simp [hl, ht0]
    · simp only [hl, ite_false]
      rw [hg l]
      exact le_of_not_gt (by simpa [A] using hl)
  have hpos : 0 < rootPathPatternLength D A a := by
    unfold rootPathPatternLength
    exact lt_of_lt_of_le (sub_pos.mpr (hL.trans_lt hU)) (le_max_right 0 _)
  exact ⟨A, hA, ha, hb, hpos⟩

/-- Positive distance between two distinct samples in a rooted real tree produces an eligible
pattern of positive length. -/
theorem exists_pos_patternLength_of_dist_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : ℕ} (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (ρ : X) (x : Fin m → X) {i j : Fin m} (hij : i ≠ j) (hdist : 0 < dist (x i) (x j)) :
    ∃ A : NonemptyPattern m, A ∈ eligiblePatterns i j ∧
      0 < patternLength (rootedDistanceMatrix ρ x) A := by
  classical
  let t := gromovProduct ρ (x i) (x j)
  have htri : dist (x i) (x j) ≤ dist ρ (x i) + dist ρ (x j) :=
    dist_triangle_left (x i) (x j) ρ
  have hsplit : t < dist ρ (x i) ∨ t < dist ρ (x j) := by
    by_contra h
    push Not at h
    have hsum : dist ρ (x i) + dist ρ (x j) ≤ 2 * t := by linarith
    have ht2 : 2 * t = dist ρ (x i) + dist ρ (x j) - dist (x i) (x j) := by
      simp [t, gromovProduct_eq]
      ring
    linarith
  rcases hsplit with hlt | hlt
  · obtain ⟨A, hA, ha, hb, hpos⟩ :=
      exists_pos_rootPathPatternLength_of_gromov_lt ρ x hij hlt
    refine ⟨⟨A, hA⟩, ?_, ?_⟩
    · simp [mem_eligiblePatterns, ha, hb]
    · have hind := rootPathPatternLength_indep_of_realTree h4 hseg ρ x hA hA.choose_spec ha
      unfold patternLength
      rw [hind]
      exact hpos
  · have hcomm : gromovProduct ρ (x j) (x i) = t := gromovProduct_comm ρ (x j) (x i)
    obtain ⟨A, hA, hj, hi, hpos⟩ :=
      exists_pos_rootPathPatternLength_of_gromov_lt ρ x (Ne.symm hij) (by rwa [hcomm])
    refine ⟨⟨A, hA⟩, ?_, ?_⟩
    · simp [mem_eligiblePatterns, hi, hj]
    · have hind := rootPathPatternLength_indep_of_realTree h4 hseg ρ x hA hA.choose_spec hj
      unfold patternLength
      rw [hind]
      exact hpos

/-- The limiting Brownian input matrix is the rooted distance matrix of the coded CRT. -/
theorem brownianRootedInputMatrix_eq_rootedDistanceMatrix (m : ℕ)
    (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    brownianRootedInputMatrix m e v =
      rootedDistanceMatrix (codedMarks e v 0) (fun k : Fin m => codedMarks e v (k.val + 1)) := by
  have hcons : (fun i : Fin (m + 1) => codedMarks e v i.val) =
      Fin.cons (codedMarks e v 0) (fun k : Fin m => codedMarks e v (k.val + 1)) := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp
  rw [brownianRootedInputMatrix, rootedDistanceMatrix, hcons]

/-- Deterministic positivity of some eligible pattern under the Brownian rooted input matrix. -/
theorem exists_pos_patternLength_brownianRootedInputMatrix {m : ℕ}
    (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) {i j : Fin m} (hij : i ≠ j)
    (hdist : 0 < dist (codedMarks e v (i.val + 1)) (codedMarks e v (j.val + 1))) :
    ∃ A : NonemptyPattern m, A ∈ eligiblePatterns i j ∧
      0 < patternLength (brownianRootedInputMatrix m e v) A := by
  rw [brownianRootedInputMatrix_eq_rootedDistanceMatrix]
  exact exists_pos_patternLength_of_dist_pos
    (Coding.fourPoint (codedExcursion e))
    (fun a b => (Coding.isRealTree (codedExcursion e) a b).1)
    (codedMarks e v 0) (fun k : Fin m => codedMarks e v (k.val + 1)) hij hdist

/-! ### Distinctness of the sampled leaves -/

private theorem volume_prod_volume_diag :
    ((volume : Measure unitInterval).prod (volume : Measure unitInterval))
      {p : unitInterval × unitInterval | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : unitInterval × unitInterval | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hmeas]
  have hzero : ∀ x : unitInterval,
      (volume : Measure unitInterval)
        (Prod.mk x ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2}) = 0 := by
    intro x
    have hslice : Prod.mk x ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    rw [hslice]
    exact measure_singleton x
  simp

private theorem ae_eval_ne_infinitePi {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ v ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))),
      v i ≠ v j := by
  have hmeas : MeasurableSet {v : ℕ → unitInterval | v i = v j} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  have hdiag : MeasurableSet {p : unitInterval × unitInterval | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hz : (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))
      {v : ℕ → unitInterval | v i = v j} = 0 := by
    have hpre : {v : ℕ → unitInterval | v i = v j} =
        (fun v => (v i, v j)) ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2} := rfl
    rw [hpre, ← Measure.map_apply
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag,
      Measure.infinitePi_map_eval_prod hij, volume_prod_volume_diag]
  rw [ae_iff]
  simpa using hz

private theorem projection_codedExcursion_eq_iff (e : C(unitInterval, ℝ)) (s t : unitInterval) :
    Coding.projection (codedExcursion e) s = Coding.projection (codedExcursion e) t ↔
      Coding.projection e s = Coding.projection e t := by
  rw [Coding.projection_eq_iff, Coding.projection_eq_iff]
  unfold codedExcursion
  rw [Coding.codingDist_smul e 2 (by norm_num)]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro h
    rw [h, mul_zero]

private theorem ae_vervaatBridge_prod_coded_singleton_fibre :
    ∀ᵐ p ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)),
      ∀ s : unitInterval,
        Coding.projection (codedExcursion p.1) s =
          Coding.projection (codedExcursion p.1) p.2 → s = p.2 := by
  have hbase : ∀ᵐ p ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)),
      ∀ s : unitInterval, Coding.projection p.1 s = Coding.projection p.1 p.2 → s = p.2 := by
    filter_upwards [Coding.ae_degree_one_and_singleton_fibre_vervaatBridge] with z hz
    exact hz.2
  filter_upwards [hbase] with p hp s hs
  exact hp s ((projection_codedExcursion_eq_iff p.1 s p.2).mp hs)

private theorem map_brownianMarkCoordinatesLaw_eval (i : ℕ) :
    ((brownianMarkCoordinatesLaw : Measure (C(unitInterval, ℝ) × (ℕ → unitInterval)))).map
      (fun z => (z.1, z.2 i)) =
    (VervaatBridge.law : Measure C(unitInterval, ℝ)).prod (volume : Measure unitInterval) := by
  change (((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))).map
      (Prod.map id (fun v : ℕ → unitInterval => v i))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i)]
  simp [Measure.infinitePi_map_eval]

private theorem ae_brownianMarkCoordinatesLaw_singleton_fibre_eval (i : ℕ) :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(unitInterval, ℝ) × (ℕ → unitInterval))),
      ∀ s : unitInterval,
        Coding.projection (codedExcursion z.1) s =
          Coding.projection (codedExcursion z.1) (z.2 i) → s = z.2 i := by
  have hae : ∀ᵐ p ∂((brownianMarkCoordinatesLaw : Measure
      (C(unitInterval, ℝ) × (ℕ → unitInterval)))).map (fun z => (z.1, z.2 i)),
      ∀ s : unitInterval,
        Coding.projection (codedExcursion p.1) s =
          Coding.projection (codedExcursion p.1) p.2 → s = p.2 := by
    rw [map_brownianMarkCoordinatesLaw_eval i]
    exact ae_vervaatBridge_prod_coded_singleton_fibre
  exact ae_of_ae_map (((measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)).aemeasurable) hae

private theorem ae_brownianMarkCoordinatesLaw_singleton_fibre_all {m : ℕ} :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(unitInterval, ℝ) × (ℕ → unitInterval))),
      ∀ i : Fin m, ∀ s : unitInterval,
        Coding.projection (codedExcursion z.1) s =
          codedMarks z.1 z.2 (i.val + 1) → s = z.2 i.val := by
  rw [ae_all_iff]
  intro i
  filter_upwards [ae_brownianMarkCoordinatesLaw_singleton_fibre_eval i.val] with z hz s hs
  simpa [codedMarks_succ] using hz s hs

/-- Almost surely, distinct sampled leaves under the Brownian mark law are at positive distance. -/
theorem ae_codedMarks_dist_pos {m : ℕ} :
    ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure (C(unitInterval, ℝ) × (ℕ → unitInterval))),
      ∀ p : PairIndex m,
        0 < dist (codedMarks z.1 z.2 (p.1.1.val + 1))
          (codedMarks z.1 z.2 (p.1.2.val + 1)) := by
  have hv : ∀ᵐ v ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))),
      ∀ p : PairIndex m, v p.1.1.val ≠ v p.1.2.val := by
    rw [ae_all_iff]
    intro p
    exact ae_eval_ne_infinitePi (Fin.val_ne_of_ne p.2)
  have hv' : ∀ᵐ z ∂(brownianMarkCoordinatesLaw : Measure
      (C(unitInterval, ℝ) × (ℕ → unitInterval))),
      ∀ p : PairIndex m, z.2 p.1.1.val ≠ z.2 p.1.2.val := by
    change ∀ᵐ z ∂(((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))))),
      ∀ p : PairIndex m, z.2 p.1.1.val ≠ z.2 p.1.2.val
    have hmap : (((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))).map Prod.snd) =
        Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) := by
      rw [Measure.map_snd_prod]
      simp
    exact ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (by rw [hmap]; exact hv)
  filter_upwards [hv', ae_brownianMarkCoordinatesLaw_singleton_fibre_all (m := m)] with z hvz hfib
  intro p
  by_contra hnot
  have hzero : dist (codedMarks z.1 z.2 (p.1.1.val + 1))
      (codedMarks z.1 z.2 (p.1.2.val + 1)) = 0 :=
    le_antisymm (le_of_not_gt hnot) dist_nonneg
  have heq := dist_eq_zero.mp hzero
  have hproj : Coding.projection (codedExcursion z.1) (z.2 p.1.2.val) =
      codedMarks z.1 z.2 (p.1.1.val + 1) := by
    simpa [codedMarks_succ] using heq.symm
  have htime : z.2 p.1.2.val = z.2 p.1.1.val := hfib p.1.1 (z.2 p.1.2.val) hproj
  exact hvz p htime.symm

/-- Every pair of distinct indices has an eligible pattern of positive length. -/
def goodD {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  ∀ p : PairIndex m, ∃ A ∈ eligiblePatterns p.1.1 p.1.2, 0 < patternLength D A

private theorem measurableSet_goodD (m : ℕ) :
    MeasurableSet {D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | goodD D} := by
  have hset : {D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | goodD D} =
      ⋂ p : PairIndex m, ⋃ A ∈ (eligiblePatterns p.1.1 p.1.2 : Finset (NonemptyPattern m)),
        {D | 0 < patternLength D A} := by
    ext D
    simp [goodD]
  rw [hset]
  refine MeasurableSet.iInter (fun p => ?_)
  exact Finset.measurableSet_biUnion _ (fun A _ =>
    measurableSet_lt measurable_const (measurable_patternLength A))

/-- Under the Brownian input-matrix law, every pair of distinct samples has an eligible
pattern of positive length almost surely. -/
theorem ae_goodD_brownianInputPushforward (m : ℕ) :
    ∀ᵐ D ∂((brownianMarkCoordinatesLaw : Measure
      (C(unitInterval, ℝ) × (ℕ → unitInterval)))).map
      (fun z => brownianRootedInputMatrix m z.1 z.2), goodD D := by
  rw [ae_map_iff (measurable_brownianRootedInputMatrix m).aemeasurable (measurableSet_goodD m)]
  filter_upwards [ae_codedMarks_dist_pos (m := m)] with z hdist
  intro p
  exact exists_pos_patternLength_brownianRootedInputMatrix z.1 z.2 p.2 (hdist p)

/-! ## 4. Convergence of the oriented separation races -/

/-- The law of independent unit exponential clocks indexed by the nonempty patterns. -/
noncomputable def expLaw (m : ℕ) : ProbabilityMeasure (NonemptyPattern m → ℝ) :=
  ProbabilityMeasure.pi (fun _ : NonemptyPattern m =>
    ⟨expMeasure (1 : ℝ), isProbabilityMeasure_expMeasure one_pos⟩)

@[simp] theorem expLaw_toMeasure (m : ℕ) :
    (expLaw m : Measure (NonemptyPattern m → ℝ)) =
      Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)) := rfl

/-- The pattern-race map read from a rooted input matrix and independent exponential clocks. -/
def raceMap {m : ℕ} (T : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × (NonemptyPattern m → ℝ) →
      PairIndex m → ℝ × ℝ :=
  fun q => patternRace T (patternLengthFamily q.1) q.2

/-- The race map is measurable. -/
theorem measurable_raceMap {m : ℕ} (T : ℝ) : Measurable (raceMap (m := m) T) := by
  unfold raceMap
  exact (measurable_patternRace T).comp
    ((measurable_patternLengthFamily.comp measurable_fst).prodMk measurable_snd)

private theorem ae_expLaw_pos (m : ℕ) :
    ∀ᵐ E ∂(expLaw m : Measure (NonemptyPattern m → ℝ)), ∀ A, 0 < E A := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  change ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))), ∀ A, 0 < E A
  exact BGW.Probability.ae_forall_pos_of_exponential
    (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)))
    (fun (A : NonemptyPattern m) (E : NonemptyPattern m → ℝ) => E A) (fun _ => (1 : ℝ))
    (fun A => measurable_pi_apply A)
    (fun A => (measurePreserving_eval
      (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)) A).map_eq)

/-- Under the product of a law on input matrices and iid exponential pattern clocks, the race
map is continuous almost everywhere as soon as every pair has a positive eligible pattern
almost surely. -/
theorem ae_continuousAt_raceMap_of_ae_goodD {m : ℕ} (T : ℝ)
    {Q : ProbabilityMeasure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)}
    (hQ : ∀ᵐ D ∂(Q : Measure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)), goodD D) :
    ∀ᵐ q ∂((Q : Measure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).prod
      ((expLaw m : ProbabilityMeasure (NonemptyPattern m → ℝ)) : Measure
        (NonemptyPattern m → ℝ))),
      ContinuousAt (raceMap (m := m) T) q := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_of_continuousAt (raceMap (m := m) T))]
  filter_upwards [hQ] with D hD
  have hlam : ∀ A, 0 ≤ patternLengthFamily D A := fun A => patternLength_nonneg D A
  have hEuniq : ∀ᵐ E ∂(expLaw m : Measure (NonemptyPattern m → ℝ)),
      ∀ p : PairIndex m, HasUniqueMax (patternLengthFamily D) E p.1.1 p.1.2 := by
    change ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))), _
    exact ae_forall_hasUniqueMax hlam hD
  filter_upwards [hEuniq, ae_expLaw_pos m] with E hEun hEpos
  have hcont := continuousAt_patternRace_of_uniqueMax T (patternLengthFamily D) E hEpos hEun
  let inner : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × (NonemptyPattern m → ℝ) →
      (NonemptyPattern m → ℝ) × (NonemptyPattern m → ℝ) :=
    fun q => (patternLengthFamily q.1, q.2)
  have hinner : ContinuousAt inner (D, E) := by
    refine ContinuousAt.prodMk ?_ continuousAt_snd
    exact (continuous_pi (fun A : NonemptyPattern m =>
      continuous_rootPathPatternLength A.1 A.2.choose)).continuousAt.comp
      continuousAt_fst
  have hcomp : ContinuousAt (fun q => patternRace T (patternLengthFamily q.1) q.2) (D, E) :=
    hcont.comp (f := inner) (x := (D, E)) hinner
  unfold raceMap
  exact hcomp

local instance nodePseudoMetricSpaceMatrix (m : ℕ) :
    PseudoMetricSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
  inferInstanceAs (PseudoMetricSpace (Fin (m + 1) → Fin (m + 1) → ℝ))

local instance nodeSecondCountableMatrix (m : ℕ) :
    SecondCountableTopology (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin (m + 1) → Fin (m + 1) → ℝ))

/-- Abstract convergence theorem: weak convergence of input-matrix laws with a.e. positivity
of the eligible pattern lengths gives convergence of the oriented separation races. -/
theorem tendsto_patternRace_law_of_tendsto_inputLaw {m : ℕ} (T : ℝ)
    {P : ℕ → ProbabilityMeasure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)}
    {Q : ProbabilityMeasure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)}
    (hPQ : Tendsto P atTop (𝓝 Q))
    (hQ : ∀ᵐ D ∂(Q : Measure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)), goodD D) :
    Tendsto (fun n => ((P n).prod (expLaw m)).map (raceMap (m := m) T)) atTop
      (𝓝 (((Q.prod (expLaw m)).map (raceMap (m := m) T)))) := by
  have hprod : Tendsto (fun n => (P n).prod (expLaw m)) atTop (𝓝 (Q.prod (expLaw m))) := by
    have hcont : Continuous (fun q : ProbabilityMeasure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ×
        ProbabilityMeasure (NonemptyPattern m → ℝ) => q.1.prod q.2) :=
      ProbabilityMeasure.continuous_prod
    have hpair : Tendsto (fun n => (P n, expLaw m)) atTop (𝓝 (Q, expLaw m)) := by
      simpa only [nhds_prod_eq] using hPQ.prodMk (tendsto_const_nhds (x := expLaw m))
    exact (hcont.tendsto (Q, expLaw m)).comp hpair
  have hcont_ae := ae_continuousAt_raceMap_of_ae_goodD (m := m) T hQ
  have hmeas : ∀ n, AEMeasurable (raceMap (m := m) T)
      (((P n).prod (expLaw m) : ProbabilityMeasure _) : Measure _) :=
    fun n => (measurable_raceMap T).aemeasurable
  exact BGW.Probability.tendsto_map_of_ae_continuousAt hprod hmeas hcont_ae

/-- The normalized finite-tree pattern counts `λ_N(A) = |E_A| / √N` read from a Cayley rooted
input matrix. -/
noncomputable def cayleyPatternLength (m : ℕ) {n : ℕ} (hn : 0 < n)
    (z : CayleyMarkedInput n m) : NonemptyPattern m → ℝ :=
  fun A => (finiteEdgePatternCount z.1.2 (r := ⟨0, hn⟩) (x := z.2.1) A.1 : ℝ) / Real.sqrt n

/-- The bridge from the finite Cayley tree to its rooted input matrix: the pattern counts
`|E_A| / √N` are exactly the matrix pattern lengths of K1. -/
theorem cayleyPatternLength_eq_patternLength (m : ℕ) {n : ℕ} (hn : 0 < n)
    (z : CayleyMarkedInput n m) :
    cayleyPatternLength m hn z = patternLengthFamily (cayleyRootedInputMatrix hn z) := by
  funext A
  unfold cayleyPatternLength patternLengthFamily patternLength
  have hK1 := rootPathPattern_length_finiteTree (G := z.1.1) z.1.2 (r := ⟨0, hn⟩)
    (x := z.2.1) (A := A.1) A.2 (a := A.2.choose) A.2.choose_spec (N := n) hn
  let x : Fin (m + 1) → Fin n := Fin.cons (⟨0, hn⟩ : Fin n) z.2.1
  have hD : (fun i j : Fin (m + 1) =>
      (z.1.1.dist (x i) (x j) : ℝ) / Real.sqrt (n : ℝ)) =
      cayleyRootedInputMatrix hn z := by
    funext i j
    simp only [x, cayleyRootedInputMatrix, scaledCayleyDistance, cayleyRootedMarks]
    rfl
  rw [hD] at hK1
  exact hK1

/-- The law of the rooted input matrix of the uniform Cayley tree with iid uniform marks and
rate-`1/√n` edge clocks. -/
noncomputable def cayleyRootedInputLaw (m : ℕ) (n : ℕ) (hn : 0 < n) :
    ProbabilityMeasure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
  (cayleyMarkedInputLaw hn m).map (cayleyRootedInputMatrix hn)

/-- The limiting law of the oriented separation races on the Brownian CRT. -/
noncomputable def limitPatternRaceLaw (m : ℕ) (T : ℝ) :
    ProbabilityMeasure (PairIndex m → ℝ × ℝ) :=
  (((brownianMarkCoordinatesLaw.map
      (fun z => brownianRootedInputMatrix m z.1 z.2)).prod (expLaw m)).map (raceMap (m := m) T))

/-- The law of the oriented separation races on the finite Cayley tree, with the pattern rates
`λ_N(A) = |E_A| / √N` and independent unit exponential pattern clocks. -/
noncomputable def cayleyPatternRaceLaw (m : ℕ) (n : ℕ) (hn : 0 < n) (T : ℝ) :
    ProbabilityMeasure (PairIndex m → ℝ × ℝ) :=
  ((cayleyMarkedInputLaw hn m).prod (expLaw m)).map
    (fun q => patternRace T (cayleyPatternLength m hn q.1) q.2)

/-- The finite-tree race law agrees with the race map applied to the rooted input matrix. -/
theorem cayleyPatternRaceLaw_eq_map_raceMap (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyPatternRaceLaw m n hn T =
      (((cayleyRootedInputLaw m n hn).prod (expLaw m)).map (raceMap (m := m) T)) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [cayleyPatternRaceLaw, cayleyRootedInputLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  have hfun : (fun q : CayleyMarkedInput n m × (NonemptyPattern m → ℝ) =>
      patternRace T (cayleyPatternLength m hn q.1) q.2) =
      (fun q => raceMap (m := m) T (cayleyRootedInputMatrix hn q.1, q.2)) := by
    funext q
    simp [raceMap, cayleyPatternLength_eq_patternLength]
  rw [hfun]
  let μa : Measure (CayleyMarkedInput n m) := cayleyMarkedInputLaw hn m
  let μb : Measure (NonemptyPattern m → ℝ) := expLaw m
  have hprod : (μa.map (cayleyRootedInputMatrix hn)).prod μb =
      (μa.prod μb).map (Prod.map (cayleyRootedInputMatrix hn) id) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μa μb (measurable_cayleyRootedInputMatrix hn m) measurable_id)
  change (μa.prod μb).map (fun q => raceMap (m := m) T (cayleyRootedInputMatrix hn q.1, q.2)) =
    ((μa.map (cayleyRootedInputMatrix hn)).prod μb).map (raceMap (m := m) T)
  rw [hprod]
  rw [Measure.map_map (measurable_raceMap (m := m) T)
    ((measurable_cayleyRootedInputMatrix hn m).prodMap measurable_id)]
  rfl

/-- **Convergence of the oriented separation races.** The finite Cayley tree with rate-`1/√N`
edge clocks and `λ_N(A) = |E_A| / √N` gives, in law, the Brownian CRT pattern race. -/
theorem tendsto_cayley_patternRace_law (m : ℕ) (T : ℝ) :
    Tendsto (fun n : ℕ => cayleyPatternRaceLaw m (n + 1) (Nat.zero_lt_succ n) T) atTop
      (𝓝 (limitPatternRaceLaw m T)) := by
  have hQ : ∀ᵐ D ∂((brownianMarkCoordinatesLaw.map
      (fun z => brownianRootedInputMatrix m z.1 z.2) : ProbabilityMeasure
        (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) : Measure
          (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)),
      goodD D := by
    simpa only [ProbabilityMeasure.toMeasure_map] using ae_goodD_brownianInputPushforward m
  have hconv := tendsto_patternRace_law_of_tendsto_inputLaw (m := m) T
    (P := fun n : ℕ => cayleyRootedInputLaw m (n + 1) (Nat.zero_lt_succ n))
    (Q := brownianMarkCoordinatesLaw.map (fun z => brownianRootedInputMatrix m z.1 z.2))
    (tendsto_cayleyRootedInputMatrix_law m) hQ
  simpa only [cayleyPatternRaceLaw_eq_map_raceMap, limitPatternRaceLaw] using hconv

/-- Convergence in law stated directly for the rooted Cayley input-matrix law and the race map. -/
theorem tendsto_cayleyRootedInputLaw_patternRace (m : ℕ) (T : ℝ) :
    Tendsto (fun n : ℕ =>
      (((cayleyRootedInputLaw m (n + 1) (Nat.zero_lt_succ n)).prod (expLaw m)).map
        (raceMap (m := m) T))) atTop (𝓝 (limitPatternRaceLaw m T)) := by
  simpa only [← cayleyPatternRaceLaw_eq_map_raceMap] using tendsto_cayley_patternRace_law m T

/-- K2 convergence of the oriented separation races in the naming of the dependency graph. -/
theorem tendsto_oriented_separations (m : ℕ) (T : ℝ) :
    Tendsto (fun n : ℕ =>
      (((cayleyRootedInputLaw m (n + 1) (Nat.zero_lt_succ n)).prod (expLaw m)).map
        (raceMap (m := m) T))) atTop (𝓝 (limitPatternRaceLaw m T)) :=
  tendsto_cayleyRootedInputLaw_patternRace m T

end

end AdditiveCoalescentCoupling.Pattern
