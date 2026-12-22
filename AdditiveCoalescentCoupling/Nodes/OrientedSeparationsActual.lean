/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.OrientedSeparationsCRT
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.RootPathPattern
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The pattern-region race as the actual first separation

This module (K2e of Proposition 3.18) identifies the pattern-region race of K2b with the
actual first separation of two sampled marks of the CRT, including its orientation.

For `m` sampled indices and `i ≠ j`, write `x = U_{i+1}`, `y = U_{j+1}` and
`m₀ = x ∧ y` for the meet of `x` and `y` in the rooted CRT. The deterministic partition of
the arc `⟦x, y⟧` away from `m₀` into the eligible pattern regions is established first.
Almost surely, no rain atom falls on the finite exceptional set of endpoints and `m₀`, so
the first separation time is the minimum of the first arrivals in the eligible pattern
regions.

The orientation convention is that of `orientationIndicator`, `sidePatterns` and
`raceOfMin`: the value `1` (written `1_{j ◁ i}` in the pattern-race prototype) means that
the `i`-side wins, i.e. the first cut lies on the `i`-arm and its pattern contains `i` but
not `j`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal BigOperators

namespace AdditiveCoalescentCoupling.Pattern

local instance nodeCountableNNRat : Countable (ℚ≥0) :=
  Function.Injective.countable (f := fun q : ℚ≥0 => (q : ℚ)) (fun _ _ h => Subtype.ext h)

noncomputable section

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.ContinuumTrees.Coding
open BGW.Fragmentation BGW.Fragmentation.BrownianCutDistanceLaw
open BGW.Probability BGW.MetricMeasure

/-! ## 1. Marks, arms and the finite exceptional set -/

/-- The `m` sampled marks of the CRT, indexed by `Fin m` as `U_{i+1}`. -/
abbrev sampleMarks {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) : Fin m → CRT e :=
  fun i => crtMark e v (i.val + 1)

/-- The first arrival in a pattern region as an extended real, without the zero-rate
truncation used by `crtPatternArrival`. -/
noncomputable def rawPatternArrival {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) (A : NonemptyPattern m) : WithTop ℝ :=
  ennrealToWithTop (firstArrivalOfMeasure (rainMeasure e v points)
    (crtPatternRegion e v A.1))

/-- Eligible patterns are symmetric in the pair of indices. -/
private theorem eligiblePatterns_comm {m : ℕ} (i j : Fin m) :
    eligiblePatterns j i = eligiblePatterns i j := by
  ext A
  simp only [mem_eligiblePatterns]
  tauto

/-- The meet point `x ∧ y` of the two sampled marks in the rooted CRT. -/
def pairMeet {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (i j : Fin m) : CRT e :=
  meet (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)

/-- The `i`-arm of the arc between the two sampled marks: the segment from `U_{i+1}` to
the meet, with the meet removed. -/
def iArm {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (i j : Fin m) : Set (CRT e) :=
  RealTree.segment (sampleMarks e v i) (pairMeet e v i j) \ {pairMeet e v i j}

/-- The finite exceptional set: the two endpoints of the arc and the meet of their root
paths. -/
def arcExceptional {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (i j : Fin m) : Set (CRT e) :=
  ({sampleMarks e v i, sampleMarks e v j, pairMeet e v i j} : Set (CRT e))

/-- The finite exceptional set is finite. -/
theorem finite_arcExceptional {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (i j : Fin m) :
    (arcExceptional e v i j).Finite := by
  classical
  simp [arcExceptional]

private theorem segment_self_eq {X : Type*} [MetricSpace X] (x : X) :
    RealTree.segment x x = ({x} : Set X) := by
  ext w
  simp only [RealTree.mem_segment_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [dist_self] at h
    have h1 : dist x w = 0 := by
      linarith [dist_nonneg (x := x) (y := w), dist_nonneg (x := w) (y := x)]
    exact (dist_eq_zero.mp h1).symm
  · intro h
    subst h
    simp

/-- The length measure of a singleton in the coded CRT vanishes. -/
theorem lengthMeasure_singleton_crt (e : C(I, ℝ)) (z : CRT e) :
    RealTree.lengthMeasure (CRT e) ({z} : Set (CRT e)) = 0 := by
  have h7 := Coding.fourPoint (codedExcursion e)
  have hseg : ∀ a b : CRT e, ∃ γ : ℝ → CRT e, RealTree.IsSegment a b γ :=
    fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  rw [← segment_self_eq z, RealTree.lengthMeasure_segment h7 (hseg z z)]
  simp

/-- The length measure of a finite subset of the coded CRT vanishes. -/
theorem lengthMeasure_finite_crt {e : C(I, ℝ)} {s : Set (CRT e)} (hs : s.Finite) :
    RealTree.lengthMeasure (CRT e) s = 0 := by
  classical
  refine Set.Finite.induction_on s hs ?_ ?_
  · simp
  · intro a t _ _ ih
    rw [Set.insert_eq]
    exact measure_union_null (lengthMeasure_singleton_crt e a) ih

/-- The exceptional set has zero skeletal length. -/
theorem lengthMeasure_arcExceptional {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (i j : Fin m) :
    RealTree.lengthMeasure (CRT e) (arcExceptional e v i j) = 0 :=
  lengthMeasure_finite_crt (finite_arcExceptional e v i j)

/-! ## 2. Deterministic geometry of the arc and the pattern regions -/

section Deterministic

variable {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (i j : Fin m)

private theorem realTree_crt : RealTree.IsRealTree (CRT e) :=
  Coding.isRealTree (codedExcursion e)

@[simp] theorem crtPatternRegion_eq (A : Finset (Fin m)) :
    crtPatternRegion e v A =
      {z : CRT e | rootPathPattern (crtRoot e) (sampleMarks e v) z = A} := rfl

private theorem mem_pattern_iff (z : CRT e) (k : Fin m) :
    k ∈ rootPathPattern (crtRoot e) (sampleMarks e v) z ↔
      z ∈ RealTree.segment (crtRoot e) (sampleMarks e v k) := by
  simp [rootPathPattern]

private theorem segment_inter_meet_aux {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) (r x y : X) :
    RealTree.segment x (meet r x y) ∩ RealTree.segment r (meet r x y) = {meet r x y} := by
  have hmx : meet r x y ∈ RealTree.segment r x := meet_mem_left ht r x y
  by_cases hxm : x = meet r x y
  · have hmx' : meet r x y = x := hxm.symm
    rw [hmx']
    ext z
    simp only [segment_self_eq, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl, _⟩
      rfl
    · intro hz
      subst hz
      exact ⟨rfl, RealTree.right_mem_segment r z⟩
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzxm, hzrm⟩
      have hzmx : z ∈ RealTree.segment (meet r x y) x := by
        rwa [RealTree.segment_comm] at hzxm
      have hzrx : z ∈ RealTree.segment r x := segment_suffix ht hmx hzmx
      rw [RealTree.mem_segment_iff] at hzxm hzrm hzrx hmx
      have hdist : dist z (meet r x y) = 0 := by
        have h1 : dist x z = dist z x := dist_comm x z
        have h2 : dist (meet r x y) x = dist x (meet r x y) := dist_comm _ _
        nlinarith [dist_nonneg (x := z) (y := meet r x y)]
      exact dist_eq_zero.mp hdist
    · intro hz
      subst hz
      exact ⟨RealTree.right_mem_segment x (meet r x y),
        RealTree.right_mem_segment r (meet r x y)⟩

private theorem segment_inter_meet_left :
    RealTree.segment (sampleMarks e v i) (pairMeet e v i j) ∩
        RealTree.segment (crtRoot e) (pairMeet e v i j) = {pairMeet e v i j} :=
  segment_inter_meet_aux (realTree_crt e) (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)

private theorem segment_inter_meet_right :
    RealTree.segment (sampleMarks e v j) (pairMeet e v i j) ∩
        RealTree.segment (crtRoot e) (pairMeet e v i j) = {pairMeet e v i j} := by
  have ht := realTree_crt e
  unfold pairMeet
  rw [← meet_comm ht (crtRoot e) (sampleMarks e v j) (sampleMarks e v i)]
  exact segment_inter_meet_aux ht (crtRoot e) (sampleMarks e v j) (sampleMarks e v i)

/-- A point of the arc that is not the meet lies in exactly one of the two arms. -/
theorem mem_segment_iff_arm :
    ∀ z ∈ RealTree.segment (sampleMarks e v i) (sampleMarks e v j), z ≠ pairMeet e v i j →
      z ∈ RealTree.segment (sampleMarks e v i) (pairMeet e v i j) ∨
        z ∈ RealTree.segment (pairMeet e v i j) (sampleMarks e v j) := by
  intro z hz hne
  have ht := realTree_crt e
  have hmxy : pairMeet e v i j ∈
      RealTree.segment (sampleMarks e v i) (sampleMarks e v j) :=
    meet_mem_segment_xy ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
  have hsplit := segment_split ht hmxy
  have hz' : z ∈ RealTree.segment (sampleMarks e v i) (pairMeet e v i j) ∪
      RealTree.segment (pairMeet e v i j) (sampleMarks e v j) := by
    rw [← hsplit]
    exact hz
  rcases hz' with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The pattern region of an eligible pattern is contained in the arc between the two
marks. -/
theorem crtPatternRegion_subset_segment
    (A : NonemptyPattern m) (hA : A ∈ eligiblePatterns i j) :
    crtPatternRegion e v A.1 ⊆
      RealTree.segment (sampleMarks e v i) (sampleMarks e v j) := by
  have ht := realTree_crt e
  have hmxy : pairMeet e v i j ∈
      RealTree.segment (sampleMarks e v i) (sampleMarks e v j) :=
    meet_mem_segment_xy ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
  intro z hz
  simp only [crtPatternRegion_eq, Set.mem_ofPred_eq] at hz
  have hmA := mem_eligiblePatterns.mp hA
  by_cases hi : i ∈ A.1
  · have hj : j ∉ A.1 := by
      intro hj
      exact hmA (by simp [hi, hj])
    have hzrx : z ∈ RealTree.segment (crtRoot e) (sampleMarks e v i) := by
      have := (mem_pattern_iff e v z i).mp (by rw [hz]; exact hi)
      exact this
    have hznoty : z ∉ RealTree.segment (crtRoot e) (sampleMarks e v j) := by
      intro hzy
      have hmem : j ∈ rootPathPattern (crtRoot e) (sampleMarks e v) z :=
        (mem_pattern_iff e v z j).mpr hzy
      rw [hz] at hmem
      exact hj hmem
    have hmx : pairMeet e v i j ∈ RealTree.segment (crtRoot e) (sampleMarks e v i) :=
      meet_mem_left ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
    have hsplit := segment_split ht hmx
    have hzmem : z ∈ RealTree.segment (crtRoot e) (pairMeet e v i j) ∪
        RealTree.segment (pairMeet e v i j) (sampleMarks e v i) := by
      rw [← hsplit]
      exact hzrx
    rcases hzmem with hzr | hzx
    · exfalso
      apply hznoty
      have hmry : pairMeet e v i j ∈ RealTree.segment (crtRoot e) (sampleMarks e v j) :=
        meet_mem_right ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
      exact segment_prefix ht hmry hzr
    · have hsub : RealTree.segment (pairMeet e v i j) (sampleMarks e v i) ⊆
          RealTree.segment (sampleMarks e v i) (sampleMarks e v j) := by
        intro w hw
        have hw' : w ∈ RealTree.segment (sampleMarks e v i) (pairMeet e v i j) := by
          rwa [RealTree.segment_comm] at hw
        exact segment_prefix ht hmxy hw' 
      exact hsub hzx
  · have hj : j ∈ A.1 := by
      by_contra hj
      exact hmA (by simp [hi, hj])
    have hzry : z ∈ RealTree.segment (crtRoot e) (sampleMarks e v j) := by
      exact (mem_pattern_iff e v z j).mp (by rw [hz]; exact hj)
    have hznotx : z ∉ RealTree.segment (crtRoot e) (sampleMarks e v i) := by
      intro hzx
      have hmem : i ∈ rootPathPattern (crtRoot e) (sampleMarks e v) z :=
        (mem_pattern_iff e v z i).mpr hzx
      rw [hz] at hmem
      exact hi hmem
    have hmy : pairMeet e v i j ∈ RealTree.segment (crtRoot e) (sampleMarks e v j) :=
      meet_mem_right ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
    have hsplit := segment_split ht hmy
    have hzmem : z ∈ RealTree.segment (crtRoot e) (pairMeet e v i j) ∪
        RealTree.segment (pairMeet e v i j) (sampleMarks e v j) := by
      rw [← hsplit]
      exact hzry
    rcases hzmem with hzr | hzy
    · exfalso
      apply hznotx
      have hmrx : pairMeet e v i j ∈ RealTree.segment (crtRoot e) (sampleMarks e v i) :=
        meet_mem_left ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
      exact segment_prefix ht hmrx hzr
    · have hsub : RealTree.segment (pairMeet e v i j) (sampleMarks e v j) ⊆
          RealTree.segment (sampleMarks e v i) (sampleMarks e v j) := by
        intro w hw
        exact segment_suffix ht hmxy hw
      exact hsub hzy

/-- The meet of the two marks is symmetric. -/
theorem pairMeet_comm {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (i j : Fin m) :
    pairMeet e v j i = pairMeet e v i j := by
  unfold pairMeet
  exact meet_comm (realTree_crt e) (crtRoot e) (sampleMarks e v j) (sampleMarks e v i)

/-- The `i`-arm consists exactly of the points whose root-path pattern contains `i` but not
`j`. -/
theorem mem_iArm_iff_contains :
    ∀ z : CRT e, z ∈ iArm e v i j ↔
      i ∈ rootPathPattern (crtRoot e) (sampleMarks e v) z ∧
        j ∉ rootPathPattern (crtRoot e) (sampleMarks e v) z := by
  have ht := realTree_crt e
  intro z
  constructor
  · intro hz
    have hzm : z ≠ pairMeet e v i j := hz.2
    have hzxm : z ∈ RealTree.segment (sampleMarks e v i) (pairMeet e v i j) := hz.1
    have hmx : pairMeet e v i j ∈
        RealTree.segment (crtRoot e) (sampleMarks e v i) :=
      meet_mem_left ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
    have hzmx : z ∈ RealTree.segment (pairMeet e v i j) (sampleMarks e v i) := by
      rwa [RealTree.segment_comm] at hzxm
    have hzrx : z ∈ RealTree.segment (crtRoot e) (sampleMarks e v i) :=
      segment_suffix ht hmx hzmx
    refine ⟨(mem_pattern_iff e v z i).mpr hzrx, ?_⟩
    intro hzy
    have hzy' : z ∈ RealTree.segment (crtRoot e) (sampleMarks e v j) :=
      (mem_pattern_iff e v z j).mp hzy
    have hmem : z ∈ RealTree.segment (crtRoot e) (sampleMarks e v i) ∩
        RealTree.segment (crtRoot e) (sampleMarks e v j) := ⟨hzrx, hzy'⟩
    rw [meet_spec ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)] at hmem
    have hzint : z ∈ RealTree.segment (sampleMarks e v i) (pairMeet e v i j) ∩
        RealTree.segment (crtRoot e) (pairMeet e v i j) := ⟨hzxm, hmem⟩
    rw [segment_inter_meet_left e v i j] at hzint
    exact hzm hzint
  · rintro ⟨hi, hj⟩
    have hzrx : z ∈ RealTree.segment (crtRoot e) (sampleMarks e v i) :=
      (mem_pattern_iff e v z i).mp hi
    have hznoty : z ∉ RealTree.segment (crtRoot e) (sampleMarks e v j) :=
      fun h => hj ((mem_pattern_iff e v z j).mpr h)
    have hmx : pairMeet e v i j ∈
        RealTree.segment (crtRoot e) (sampleMarks e v i) :=
      meet_mem_left ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
    have hsplit := segment_split ht hmx
    have hzmem : z ∈ RealTree.segment (crtRoot e) (pairMeet e v i j) ∪
        RealTree.segment (pairMeet e v i j) (sampleMarks e v i) := by
      rw [← hsplit]
      exact hzrx
    rcases hzmem with hzr | hzx
    · exfalso
      apply hznoty
      have hmry : pairMeet e v i j ∈
          RealTree.segment (crtRoot e) (sampleMarks e v j) :=
        meet_mem_right ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
      exact segment_prefix ht hmry hzr
    · have hzneq : z ≠ pairMeet e v i j := by
        intro h
        subst h
        have hmy : pairMeet e v i j ∈
            RealTree.segment (crtRoot e) (sampleMarks e v j) :=
          meet_mem_right ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
        exact hznoty hmy
      refine ⟨?_, hzneq⟩
      have hcomm : z ∈ RealTree.segment (sampleMarks e v i) (pairMeet e v i j) := by
        rwa [RealTree.segment_comm] at hzx
      exact hcomm

/-- A point of the `j`-arm has pattern containing `j` but not `i`. -/
theorem mem_jArm_iff_contains :
    ∀ z : CRT e, z ∈ iArm e v j i ↔
      j ∈ rootPathPattern (crtRoot e) (sampleMarks e v) z ∧
        i ∉ rootPathPattern (crtRoot e) (sampleMarks e v) z := by
  intro z
  exact mem_iArm_iff_contains e v j i z

/-- The meet point itself has pattern containing both `i` and `j`. -/
theorem pairMeet_mem_pattern :
    i ∈ rootPathPattern (crtRoot e) (sampleMarks e v) (pairMeet e v i j) ∧
      j ∈ rootPathPattern (crtRoot e) (sampleMarks e v) (pairMeet e v i j) := by
  have ht := realTree_crt e
  refine ⟨(mem_pattern_iff e v _ i).mpr (meet_mem_left ht _ _ _),
    (mem_pattern_iff e v _ j).mpr (meet_mem_right ht _ _ _)⟩

/-- The meet point is not in any eligible pattern region. -/
theorem pairMeet_not_mem_eligible_region
    (A : NonemptyPattern m) (hA : A ∈ eligiblePatterns i j) :
    pairMeet e v i j ∉ crtPatternRegion e v A.1 := by
  intro hz
  simp only [crtPatternRegion_eq, Set.mem_ofPred_eq] at hz
  have hboth := pairMeet_mem_pattern e v i j
  have hiA : i ∈ A.1 := by rw [← hz]; exact hboth.1
  have hjA : j ∈ A.1 := by rw [← hz]; exact hboth.2
  exact (mem_eligiblePatterns.mp hA) (by simp [hiA, hjA])

/-- The arc between the two marks is the meet point together with the disjoint union of the
eligible pattern regions. -/
theorem segment_eq_meet_union_eligible :
    RealTree.segment (sampleMarks e v i) (sampleMarks e v j) =
      ({pairMeet e v i j} : Set (CRT e)) ∪
        ⋃ A ∈ eligiblePatterns i j, crtPatternRegion e v A.1 := by
  classical
  have ht := realTree_crt e
  ext z
  constructor
  · intro hz
    by_cases hzm : z = pairMeet e v i j
    · exact Or.inl hzm
    · have harm := mem_segment_iff_arm e v i j z hz hzm
      rcases harm with hzx | hzy
      · have hzarm : z ∈ iArm e v i j := ⟨hzx, hzm⟩
        have hpat := (mem_iArm_iff_contains e v i j z).mp hzarm
        let A : NonemptyPattern m :=
          ⟨rootPathPattern (crtRoot e) (sampleMarks e v) z, ⟨i, hpat.1⟩⟩
        have hA : A ∈ eligiblePatterns i j := by
          simp [A, mem_eligiblePatterns, hpat.1, hpat.2]
        refine Or.inr ?_
        simp only [Set.mem_iUnion]
        refine ⟨A, hA, ?_⟩
        simp [crtPatternRegion_eq, A]
      · have hzy' : z ∈ iArm e v j i := by
          unfold iArm
          rw [pairMeet_comm e v i j, RealTree.segment_comm]
          exact ⟨hzy, hzm⟩
        have hpat := (mem_jArm_iff_contains e v i j z).mp hzy'
        let A : NonemptyPattern m :=
          ⟨rootPathPattern (crtRoot e) (sampleMarks e v) z, ⟨j, hpat.1⟩⟩
        have hA : A ∈ eligiblePatterns i j := by
          simp [A, mem_eligiblePatterns, hpat.1, hpat.2]
        refine Or.inr ?_
        simp only [Set.mem_iUnion]
        refine ⟨A, hA, ?_⟩
        simp [crtPatternRegion_eq, A]
  · rintro (rfl | hz)
    · exact meet_mem_segment_xy ht (crtRoot e) (sampleMarks e v i) (sampleMarks e v j)
    · simp only [Set.mem_iUnion] at hz
      obtain ⟨A, hA, hzA⟩ := hz
      exact crtPatternRegion_subset_segment e v i j A hA hzA

/-- Every point of the arc outside the exceptional set lies in exactly one eligible pattern
region, and it lies on the `i`-arm if and only if its pattern contains `i` but not `j`. -/
theorem existsUnique_eligible_region_of_mem_segment_not_exceptional
    {z : CRT e} (hz : z ∈ RealTree.segment (sampleMarks e v i) (sampleMarks e v j))
    (hzN : z ∉ arcExceptional e v i j) :
    ∃! A : NonemptyPattern m, A ∈ eligiblePatterns i j ∧
        z ∈ crtPatternRegion e v A.1 := by
  classical
  have hzmeet : z ≠ pairMeet e v i j := by
    intro h
    exact hzN (by simp [arcExceptional, h])
  have hmem := segment_eq_meet_union_eligible e v i j
  have hz' : z ∈ ({pairMeet e v i j} : Set (CRT e)) ∪
      ⋃ A ∈ eligiblePatterns i j, crtPatternRegion e v A.1 := by
    rw [← hmem]
    exact hz
  have hznot : z ∉ ({pairMeet e v i j} : Set (CRT e)) := by
    simpa [Set.mem_singleton_iff] using hzmeet
  obtain ⟨A, hA, hzA⟩ := Set.mem_iUnion₂.mp (hz'.resolve_left hznot)
  refine ⟨A, ⟨hA, hzA⟩, ?_⟩
  intro B hB
  have hAB : z ∈ crtPatternRegion e v A.1 ∩ crtPatternRegion e v B.1 := ⟨hzA, hB.2⟩
  have hEq : rootPathPattern (crtRoot e) (sampleMarks e v) z = A.1 := hzA
  have hEqB : rootPathPattern (crtRoot e) (sampleMarks e v) z = B.1 := hB.2
  exact Subtype.ext (hEqB.symm.trans hEq)

/-- On the arc away from the exceptional set, belonging to the `i`-arm is equivalent to the
pattern containing `i` but not `j`. -/
theorem mem_iArm_iff_pattern_of_mem_segment_not_exceptional
    {z : CRT e} (_hz : z ∈ RealTree.segment (sampleMarks e v i) (sampleMarks e v j))
    (_hzN : z ∉ arcExceptional e v i j) :
    z ∈ iArm e v i j ↔
      i ∈ rootPathPattern (crtRoot e) (sampleMarks e v) z ∧
        j ∉ rootPathPattern (crtRoot e) (sampleMarks e v) z :=
  mem_iArm_iff_contains e v i j z


/-- The closed time slab over the arc is the initial slab over the whole segment. -/
private theorem arcStrip_eq_region_segment (q : ℝ≥0) :
    arcStrip (sampleMarks e v i) (sampleMarks e v j) (q : ℝ) =
      Poisson.region (RealTree.segment (sampleMarks e v i) (sampleMarks e v j)) q := by
  ext p
  simp [arcStrip, Poisson.region, Set.mem_prod, Set.mem_Icc]

/-- The initial slab over the arc is the union of the meet singleton slab and the eligible
pattern-region slabs. -/
private theorem region_segment_eq_meet_union_eligible (q : ℝ≥0) :
    Poisson.region (RealTree.segment (sampleMarks e v i) (sampleMarks e v j)) q =
      Poisson.region ({pairMeet e v i j} : Set (CRT e)) q ∪
        ⋃ A ∈ eligiblePatterns i j,
          Poisson.region (crtPatternRegion e v A.1) q := by
  classical
  ext p
  simp only [Poisson.region, Set.mem_prod, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion]
  constructor
  · rintro ⟨ht, hmem⟩
    have hmem' : p.2 ∈ ({pairMeet e v i j} : Set (CRT e)) ∪
        ⋃ A ∈ eligiblePatterns i j, crtPatternRegion e v A.1 := by
      rw [← segment_eq_meet_union_eligible e v i j]
      exact hmem
    rcases hmem' with h | h
    · exact Or.inl ⟨ht, h⟩
    · simp only [Set.mem_iUnion] at h
      obtain ⟨A, hA, hz⟩ := h
      exact Or.inr ⟨A, hA, ht, hz⟩
  · rintro (⟨ht, h⟩ | ⟨A, hA, ht, hz⟩)
    · refine ⟨ht, ?_⟩
      rw [segment_eq_meet_union_eligible e v i j]
      exact Or.inl h
    · refine ⟨ht, ?_⟩
      rw [segment_eq_meet_union_eligible e v i j]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨A, hA, hz⟩)

/-- The rain measure of the arc slab is the meet-singleton slab plus the sum over eligible
pattern regions. -/
private theorem rainMeasure_arcStrip_eq_meet_add_sum
    (points : RainSlab → FiniteSlab) (q : ℝ≥0) :
    rainMeasure e v points (arcStrip (sampleMarks e v i) (sampleMarks e v j) (q : ℝ)) =
      rainMeasure e v points (Poisson.region ({pairMeet e v i j} : Set (CRT e)) q) +
        ∑ A ∈ eligiblePatterns i j,
          rainMeasure e v points (Poisson.region (crtPatternRegion e v A.1) q) := by
  classical
  rw [arcStrip_eq_region_segment e v i j q, region_segment_eq_meet_union_eligible e v i j q]
  have hmeasA : ∀ A : NonemptyPattern m,
      MeasurableSet (Poisson.region (crtPatternRegion e v A.1) q) :=
    fun A => Poisson.measurableSet_region (measurableSet_crtPatternRegion e v A.1) q
  have hmeasU : MeasurableSet
      (⋃ A ∈ eligiblePatterns i j, Poisson.region (crtPatternRegion e v A.1) q) :=
    Finset.measurableSet_biUnion (eligiblePatterns i j) fun A _ => hmeasA A
  have hdisj : Disjoint (Poisson.region ({pairMeet e v i j} : Set (CRT e)) q)
      (⋃ A ∈ eligiblePatterns i j, Poisson.region (crtPatternRegion e v A.1) q) := by
    rw [Set.disjoint_left]
    intro p hp hU
    simp only [Poisson.region, Set.mem_prod, Set.mem_singleton_iff, Set.mem_iUnion] at hp hU
    obtain ⟨A, hA, hpA⟩ := hU
    have hmem : pairMeet e v i j ∈ crtPatternRegion e v A.1 := by
      simpa [hp.2] using hpA.2
    exact pairMeet_not_mem_eligible_region e v i j A hA hmem
  rw [measure_union hdisj hmeasU]
  congr 1
  refine measure_biUnion_finset (s := eligiblePatterns i j)
    (f := fun A => Poisson.region (crtPatternRegion e v A.1) q) ?_ ?_
  · intro A hA B hB hAB
    exact Set.disjoint_left.mpr fun p hp hq =>
      Set.disjoint_left.mp (pairwise_disjoint_crtPatternRegion e v hAB) hp.2 hq.2
  · intro A _
    exact hmeasA A


end Deterministic


/-! ## 3. Unique finite minima of pattern arrivals -/

/-- A nonempty set of eligible patterns has a unique finite minimiser. -/
def HasUniqueFiniteMin {m : ℕ} (M : NonemptyPattern m → WithTop ℝ) (i j : Fin m) : Prop :=
  ∃ A ∈ eligiblePatterns i j, M A < ⊤ ∧
    ∀ B ∈ eligiblePatterns i j, B ≠ A → M A < M B

/-- The property of having a unique finite eligible minimiser is measurable. -/
theorem measurableSet_hasUniqueFiniteMin {m : ℕ} (i j : Fin m) :
    MeasurableSet {M : NonemptyPattern m → WithTop ℝ | HasUniqueFiniteMin M i j} := by
  classical
  let s := eligiblePatterns i j
  have hset : {M : NonemptyPattern m → WithTop ℝ | HasUniqueFiniteMin M i j} =
      ⋃ A ∈ s, {M : NonemptyPattern m → WithTop ℝ | M A < ⊤} ∩
        ⋂ B ∈ s.filter (fun B => B ≠ A), {M : NonemptyPattern m → WithTop ℝ | M A < M B} := by
    ext M
    simp only [Set.mem_ofPred_eq, HasUniqueFiniteMin, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_filter]
    constructor
    · rintro ⟨A, hA, hfin, huniq⟩
      refine ⟨A, hA, hfin, ?_⟩
      intro B hB
      exact huniq B hB.1 hB.2
    · rintro ⟨A, hA, hfin, huniq⟩
      refine ⟨A, hA, hfin, ?_⟩
      intro B hB hBA
      exact huniq B ⟨hB, hBA⟩
  rw [hset]
  refine Finset.measurableSet_biUnion s ?_
  intro A _
  have hfin : MeasurableSet {M : NonemptyPattern m → WithTop ℝ | M A < ⊤} :=
    measurableSet_lt (measurable_pi_apply A) measurable_const
  have hlt : ∀ B : NonemptyPattern m,
      MeasurableSet {M : NonemptyPattern m → WithTop ℝ | M A < M B} :=
    fun B => measurableSet_lt (measurable_pi_apply A) (measurable_pi_apply B)
  exact hfin.inter (Finset.measurableSet_biInter _ fun B _ => hlt B)

/-- A unique positive maximum of the inverse clock gives a unique finite minimum of the
separation clocks. -/
private theorem hasUniqueFiniteMin_sepFromInv_of_hasUniqueMax {m : ℕ}
    {lam E : NonemptyPattern m → ℝ} (hlam : ∀ A, 0 ≤ lam A) (hE : ∀ A, 0 < E A)
    {i j : Fin m} (hmax : HasUniqueMax lam E i j) :
    HasUniqueFiniteMin (sepFromInv lam E) i j := by
  obtain ⟨A, hA, hpos, huniq⟩ := hmax
  have hlamA : 0 < lam A := by
    by_contra h
    have h0 : lam A = 0 := le_antisymm (le_of_not_gt h) (hlam A)
    simp [h0] at hpos
  have hsepA : sepFromInv lam E A = ((E A / lam A : ℝ) : WithTop ℝ) := by
    simp [sepFromInv, hlamA]
  refine ⟨A, hA, ?_, ?_⟩
  · rw [hsepA]
    exact WithTop.coe_lt_top _
  · intro B hB hBA
    have hlt : lam B / E B < lam A / E A := huniq B hB hBA
    by_cases hlamB : 0 < lam B
    · have hsepB : sepFromInv lam E B = ((E B / lam B : ℝ) : WithTop ℝ) := by
        simp [sepFromInv, hlamB]
      rw [hsepA, hsepB, WithTop.coe_lt_coe]
      have hb : 0 < lam B / E B := div_pos hlamB (hE B)
      have ha : 0 < lam A / E A := hpos
      have hinv : (lam A / E A)⁻¹ < (lam B / E B)⁻¹ := (inv_lt_inv₀ ha hb).mpr hlt
      simpa [inv_div] using hinv
    · have h0 : lam B = 0 := le_antisymm (le_of_not_gt hlamB) (hlam B)
      have hsepB : sepFromInv lam E B = ⊤ := by simp [sepFromInv, hlamB]
      rw [hsepA, hsepB]
      exact WithTop.coe_lt_top _


/-! ## 4. The actual first-cut orientation and truncated separation -/

section Actual

variable {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)

/-- The arc between the two marks is hit at some time and admits a first cut lying on the
`i`-arm. -/
def FirstCutOnIArm (i j : Fin m) : Prop :=
  (∃ s : ℝ, (RealTree.segment (sampleMarks e v i) (sampleMarks e v j) ∩
      cutSet e v points s).Nonempty) ∧
    ∃ c : CRT e, c ∈ iArm e v i j ∧
      IsFirstCut e v points (sampleMarks e v i) (sampleMarks e v j) c

/-- The actual orientation indicator, with the convention of `orientationIndicator`: `1` when
the first cut lies on the `i`-arm (`1_{j ◁ i}`), and `0` otherwise. -/
noncomputable def actualOrientation (i j : Fin m) : ℝ := by
  classical
  exact if FirstCutOnIArm e v points i j then 1 else 0

/-- The actual first separation time of the labels `i + 1` and `j + 1`, truncated at `T`. -/
noncomputable def actualTruncatedSeparation (T : ℝ) (i j : Fin m) : ℝ :=
  min (separation e v points (i.val + 1) (j.val + 1)).toReal T

/-- The actual oriented separation race, read from the first cut and the first separation
time. -/
noncomputable def actualRace (T : ℝ) : PairIndex m → ℝ × ℝ :=
  fun p => (actualOrientation e v points p.1.1 p.1.2,
    actualTruncatedSeparation e v points T p.1.1 p.1.2)

end Actual

/-! ## 5. Measure-theoretic helpers -/

section Probabilistic

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- The Poisson measure of rate zero is the Dirac mass at zero. -/
private theorem poissonMeasure_zero_eq_dirac :
    poissonMeasure (0 : ℝ≥0) = Measure.dirac (0 : ℕ) := by
  apply Measure.ext_iff_singleton.mpr
  intro n
  cases n <;> simp [poissonMeasure_singleton]

/-- A Poisson random measure has no mass on a measurable set of zero intensity. -/
private theorem ae_measure_eq_zero_of_intensity_zero
    {Ω' M : Type*} [MeasurableSpace Ω'] [MeasurableSpace M]
    {P' : Measure Ω'} {ξ' : Ω' → Measure M} {η : Measure M}
    (h : IsPoissonRandomMeasure P' ξ' η) {A : Set M} (hA : MeasurableSet A)
    (hη : η A = 0) :
    ∀ᵐ ω ∂P', ξ' ω A = 0 := by
  have hfin : η A < ⊤ := by simp [hη]
  have hfloor : Measurable (fun ω => ⌊(ξ' ω A).toNNReal⌋₊) :=
    (((Measure.measurable_coe hA).comp h.measurable).ennreal_toNNReal).nat_floor
  have hcount : ∀ᵐ ω ∂P', ⌊(ξ' ω A).toNNReal⌋₊ = 0 := by
    rw [ae_iff]
    have hpre : (fun ω => ⌊(ξ' ω A).toNNReal⌋₊) ⁻¹' ({0}ᶜ : Set ℕ) =
        {ω | ¬ (⌊(ξ' ω A).toNNReal⌋₊ = 0)} := by
      ext ω
      simp
    rw [← hpre, ← Measure.map_apply hfloor (measurableSet_singleton (0 : ℕ)).compl,
      h.poisson A hA hfin]
    simp [hη, poissonMeasure_zero_eq_dirac]
  filter_upwards [h.counting A hA hfin, hcount] with ω hlist hfloorω
  obtain ⟨L, hL⟩ := hlist
  have hlen : ξ' ω A = (L.length : ℝ≥0∞) := by
    rw [← Measure.restrict_apply_univ, hL]
    clear hL
    induction L with
    | nil => simp
    | cons a L ih => simp [Measure.add_apply, ih, add_comm]
  rw [hlen] at hfloorω ⊢
  have hlen0 : L.length = 0 := by simpa using hfloorω
  simp [hlen0]

/-- Transfer of an almost-sure statement from the conditional source kernel back to the
source. -/
private theorem ae_of_sourceKernel_ae
    (hP : IsBrownianCutRainSource P e v points ξ)
    {p : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    (h : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, p ω') :
    ∀ᵐ ω ∂(P : Measure Ω), p ω := by
  let μ : Measure Ω := P
  let m := excursionMarkMeasurableSpace e v
  let : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := (hP.measurable_excursion.prodMk hP.measurable_times).comap_le
  have hz : (fun ω => sourceKernel P e v ω {ω' | ¬ p ω'}) =ᵐ[μ] 0 :=
    h.mono fun _ hω => ae_iff.mp hω
  have hzt := ae_eq_trim_of_measurable hm ((sourceKernel P e v).measurable_coe hp.compl)
    measurable_const hz
  have ht : ∀ᵐ ω ∂μ.trim hm, ∀ᵐ ω' ∂sourceKernel P e v ω, p ω' :=
    hzt.mono fun _ hω => ae_iff.mpr hω
  have hcomp := Measure.ae_comp_of_ae_ae hp ht
  rwa [condExpKernel_comp_trim (μ := μ) hm] at hcomp

omit [StandardBorelSpace Ω] in
/-- The joint law of the excursion and the coding times of a Brownian cut-rain source. -/
private theorem markCoordinates_map_source
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (fun ω => (e ω, v ω)) =
      (brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))) := by
  rw [hP.independent_excursion_times.map_prod_eq_prod_map_map
    hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable,
    hP.excursion_law, hP.time_law]
  rfl

omit [StandardBorelSpace Ω] in

/-- Almost surely, the retained sampled marks are pairwise distinct in the CRT. -/
private theorem ae_crtMarks_dist_pos
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      0 < dist (crtMark (e ω) (v ω) (p.1.1.val + 1))
        (crtMark (e ω) (v ω) (p.1.2.val + 1)) := by
  let Z : Ω → C(I, ℝ) × (ℕ → I) := fun ω => (e ω, v ω)
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  let Q : Set (C(I, ℝ) × (ℕ → I)) :=
    {z | ∀ p : PairIndex m, 0 < dist (crtMark z.1 z.2 (p.1.1.val + 1))
      (crtMark z.1 z.2 (p.1.2.val + 1))}
  have hQ : MeasurableSet Q := by
    have hset : Q = ⋂ p : PairIndex m,
        {z : C(I, ℝ) × (ℕ → I) | 0 < dist (crtMark z.1 z.2 (p.1.1.val + 1))
          (crtMark z.1 z.2 (p.1.2.val + 1))} := by
      ext z
      simp [Q]
    rw [hset]
    refine MeasurableSet.iInter (fun p : PairIndex m => ?_)
    have hd : Measurable (fun z : C(I, ℝ) × (ℕ → I) =>
        dist (crtMark z.1 z.2 (p.1.1.val + 1))
          (crtMark z.1 z.2 (p.1.2.val + 1))) := by
      simp only [TripleCodeMeasurable.dist_crtMark]
      exact continuous_codingDistance.measurable.comp
        (((continuous_const_smul (2 : ℝ)).measurable.comp measurable_fst).prodMk
          (((measurable_markTime (p.1.1.val + 1)).comp measurable_snd).prodMk
            ((measurable_markTime (p.1.2.val + 1)).comp measurable_snd)))
    exact measurableSet_lt measurable_const hd
  rw [show (∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      0 < dist (crtMark (e ω) (v ω) (p.1.1.val + 1))
        (crtMark (e ω) (v ω) (p.1.2.val + 1))) ↔
      ∀ᵐ z ∂(P : Measure Ω).map Z, z ∈ Q from
      (ae_map_iff hZ.aemeasurable hQ).symm]
  rw [markCoordinates_map_source hP]
  simpa [Q, crtMark] using (ae_codedMarks_dist_pos (m := m))

/-- Under independent unit exponential clocks, all clocks are positive almost surely. -/
private theorem ae_pos_expLaw_actual (m : ℕ) :
    ∀ᵐ E ∂(expLaw m : Measure (NonemptyPattern m → ℝ)), ∀ A, 0 < E A := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  change ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))), ∀ A, 0 < E A
  exact BGW.Probability.ae_forall_pos_of_exponential
    (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)))
    (fun (A : NonemptyPattern m) (E : NonemptyPattern m → ℝ) => E A) (fun _ => (1 : ℝ))
    (fun A => measurable_pi_apply A)
    (fun A => (measurePreserving_eval
      (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)) A).map_eq)

omit [StandardBorelSpace Ω] in
/-- The rain measure of an arc strip is measurable in the source data. -/
private theorem measurable_arcStrip_rain {m : ℕ}
    (hP : IsBrownianCutRainSource P e v points ξ) (i j : Fin m) (q : ℝ≥0) :
    Measurable (fun ω => rainMeasure (e ω) (v ω) (points ω)
      (arcStrip (sampleMarks (e ω) (v ω) i) (sampleMarks (e ω) (v ω) j) (q : ℝ))) := by
  have hfun : (fun ω => rainMeasure (e ω) (v ω) (points ω)
      (arcStrip (sampleMarks (e ω) (v ω) i) (sampleMarks (e ω) (v ω) j) (q : ℝ))) =
      fun ω => arcCount (e ω) (v ω) (points ω) (markTime (v ω) (i.val + 1))
        (markTime (v ω) (j.val + 1)) (q : ℝ) := by
    funext ω
    simp only [arcCount, sampleMarks, crtMark, codedMarks_succ, markTime]
  rw [hfun]
  exact measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points
    ((measurable_markTime (i.val + 1)).comp hP.measurable_times)
    ((measurable_markTime (j.val + 1)).comp hP.measurable_times) measurable_const

omit [StandardBorelSpace Ω] in
/-- The sum of the rain measures of the eligible pattern slabs is measurable in the source
data. -/
private theorem measurable_eligiblePatternSum {m : ℕ}
    (hP : IsBrownianCutRainSource P e v points ξ) (i j : Fin m) (q : ℝ≥0) :
    Measurable (fun ω => ∑ A ∈ eligiblePatterns i j,
      rainMeasure (e ω) (v ω) (points ω)
        (Poisson.region (crtPatternRegion (e ω) (v ω) A.1) q)) := by
  classical
  refine Finset.measurable_sum _ ?_
  intro A _
  exact measurable_patternRegionCount hP.measurable_excursion hP.measurable_times
    hP.measurable_points A.1 q

/-- Almost surely, for a fixed pair of distinct indices and rational horizon, the rain measure
of the arc slab equals the sum of the rain measures of the eligible pattern slabs. -/
private theorem ae_arcStrip_eq_sum_eligible_single {m : ℕ}
    (hP : IsBrownianCutRainSource P e v points ξ) (i j : Fin m)
    (q : ℚ) (hq : 0 ≤ q) :
    ∀ᵐ ω ∂(P : Measure Ω),
      rainMeasure (e ω) (v ω) (points ω)
        (arcStrip (sampleMarks (e ω) (v ω) i) (sampleMarks (e ω) (v ω) j) (q : ℝ)) =
      ∑ A ∈ eligiblePatterns i j, rainMeasure (e ω) (v ω) (points ω)
        (Poisson.region (crtPatternRegion (e ω) (v ω) A.1) (Real.toNNReal (q : ℝ))) := by
  let t : ℝ≥0 := Real.toNNReal (q : ℝ)
  have htco : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq)
  let L : Ω → ℝ≥0∞ := fun ω => rainMeasure (e ω) (v ω) (points ω)
    (arcStrip (sampleMarks (e ω) (v ω) i) (sampleMarks (e ω) (v ω) j) (q : ℝ))
  let R : Ω → ℝ≥0∞ := fun ω => ∑ A ∈ eligiblePatterns i j,
    rainMeasure (e ω) (v ω) (points ω)
      (Poisson.region (crtPatternRegion (e ω) (v ω) A.1) t)
  have hL : Measurable L := by
    have h := measurable_arcStrip_rain hP i j t
    rwa [htco] at h
  have hR : Measurable R := measurable_eligiblePatternSum hP i j t
  refine ae_of_sourceKernel_ae hP (p := fun ω => L ω = R ω)
    (measurableSet_eq_fun hL hR) ?_
  filter_upwards [ae_sourceKernel_geometricRain_isPoissonRandomMeasure hP,
    BGW.Fragmentation.MarkedPoissonCuts.ae_condExpKernel_comap_eq (P : Measure Ω)
      (Z := fun ω => (e ω, v ω))
      (hP.measurable_excursion.prodMk hP.measurable_times)] with ω0 hprm0 hfib0
  let K := sourceKernel P e v ω0
  let m0 := pairMeet (e ω0) (v ω0) i j
  have : SigmaFinite (RealTree.lengthMeasure (CRT (e ω0))) :=
    RealTree.sigmaFinite_lengthMeasure (Coding.fourPoint (codedExcursion (e ω0)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
  have hzero : (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT (e ω0))))
      (Poisson.region ({m0} : Set (CRT (e ω0))) t) = 0 := by
    rw [AdditiveCoalescentCoupling.Poisson.intensity_region]
    simp [m0, lengthMeasure_singleton_crt]
  have hKm : ∀ᵐ ω' ∂K,
      geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω0)))
        (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
        (codedMarks (e ω0) (v ω0)) (points ω')
        (Poisson.region ({m0} : Set (CRT (e ω0))) t) = 0 :=
    ae_measure_eq_zero_of_intensity_zero hprm0
      (Poisson.measurableSet_region (measurableSet_singleton m0) t) hzero
  rw [ae_iff]
  have hsub : {ω' | ¬ (L ω' = R ω')} ⊆
      {ω' | ¬ ((e ω', v ω') = (e ω0, v ω0))} ∪
        {ω' | ¬ (geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω0)))
          (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
          (codedMarks (e ω0) (v ω0)) (points ω')
          (Poisson.region ({m0} : Set (CRT (e ω0))) t) = 0)} := by
    intro ω' hneq
    by_cases hfib : (e ω', v ω') = (e ω0, v ω0)
    · right
      intro hG
      apply hneq
      obtain ⟨he, hv⟩ := Prod.mk.inj hfib
      have hLω : L ω' = rainMeasure (e ω0) (v ω0) (points ω')
          (arcStrip (sampleMarks (e ω0) (v ω0) i)
            (sampleMarks (e ω0) (v ω0) j) (t : ℝ)) := by
        simp only [L]
        rw [he, hv, htco]
      have hRω : R ω' = ∑ A ∈ eligiblePatterns i j,
          rainMeasure (e ω0) (v ω0) (points ω')
            (Poisson.region (crtPatternRegion (e ω0) (v ω0) A.1) t) := by
        simp only [R]
        rw [he, hv]
      have hpart := rainMeasure_arcStrip_eq_meet_add_sum (e ω0) (v ω0) i j (points ω') t
      have hG' : rainMeasure (e ω0) (v ω0) (points ω')
          (Poisson.region ({pairMeet (e ω0) (v ω0) i j} : Set (CRT (e ω0))) t) = 0 := hG
      rw [hLω, hRω, hpart, hG', zero_add]
    · exact Or.inl hfib
  exact measure_mono_null hsub
    (measure_union_null (ae_iff.mp hfib0) (ae_iff.mp hKm))

/-- A first arrival is `⊤` when every finite time slab of the region has zero measure. -/
private theorem firstArrivalOfMeasure_eq_top_of_forall_zero {X : Type*} [MeasurableSpace X]
    {ξ : Measure (ℝ≥0 × X)} {A : Set X}
    (h : ∀ t : ℝ≥0, ξ (Poisson.region A t) = 0) :
    firstArrivalOfMeasure ξ A = ⊤ := by
  unfold firstArrivalOfMeasure AdditiveCoalescentCoupling.Poisson.firstArrival
  simp [h]

/-- A zero-length pattern region carries no rain almost surely. -/
private theorem ae_zero_pattern_region_eq_zero_single {m : ℕ}
    (hP : IsBrownianCutRainSource P e v points ξ) (A : NonemptyPattern m) (n : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      patternLengthFamily (brownianRootedInputMatrix m (e ω) (v ω)) A = 0 →
      rainMeasure (e ω) (v ω) (points ω)
        (Poisson.region (crtPatternRegion (e ω) (v ω) A.1) (n : ℝ≥0)) = 0 := by
  let lam : Ω → ℝ := fun ω =>
    patternLengthFamily (brownianRootedInputMatrix m (e ω) (v ω)) A
  let R : Ω → ℝ≥0∞ := fun ω =>
    rainMeasure (e ω) (v ω) (points ω)
      (Poisson.region (crtPatternRegion (e ω) (v ω) A.1) (n : ℝ≥0))
  have hD : Measurable (fun ω => brownianRootedInputMatrix m (e ω) (v ω)) :=
    (measurable_brownianRootedInputMatrix m).comp
      (hP.measurable_excursion.prodMk hP.measurable_times)
  have hlam : Measurable lam := (measurable_patternLength A).comp hD
  have hR : Measurable R := measurable_patternRegionCount hP.measurable_excursion
    hP.measurable_times hP.measurable_points A.1 (n : ℝ≥0)
  have hS : MeasurableSet {ω | lam ω = 0 → R ω = 0} := by
    have hset : {ω | lam ω = 0 → R ω = 0} =
        {ω | ¬ (lam ω = 0)} ∪ {ω | R ω = 0} := by
      ext ω
      simp [imp_iff_not_or]
    rw [hset]
    exact (measurableSet_eq_fun hlam measurable_const).compl.union
      (measurableSet_eq_fun hR measurable_const)
  refine ae_of_sourceKernel_ae hP (p := fun ω => lam ω = 0 → R ω = 0) hS ?_
  filter_upwards [ae_sourceKernel_geometricRain_isPoissonRandomMeasure hP,
    BGW.Fragmentation.MarkedPoissonCuts.ae_condExpKernel_comap_eq (P : Measure Ω)
      (Z := fun ω => (e ω, v ω))
      (hP.measurable_excursion.prodMk hP.measurable_times)] with ω0 hprm0 hfib0
  let K := sourceKernel P e v ω0
  have : SigmaFinite (RealTree.lengthMeasure (CRT (e ω0))) :=
    RealTree.sigmaFinite_lengthMeasure (Coding.fourPoint (codedExcursion (e ω0)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
  by_cases hlam0 : patternLengthFamily (brownianRootedInputMatrix m (e ω0) (v ω0)) A = 0
  · have hlam0' : patternLength (brownianRootedInputMatrix m (e ω0) (v ω0)) A = 0 := by
      simpa [patternLengthFamily_apply] using hlam0
    have hlen : RealTree.lengthMeasure (CRT (e ω0))
        (crtPatternRegion (e ω0) (v ω0) A.1) = 0 := by
      rw [lengthMeasure_crtPatternRegion_nonempty]
      simp [hlam0']
    have hzero : (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT (e ω0))))
        (Poisson.region (crtPatternRegion (e ω0) (v ω0) A.1) (n : ℝ≥0)) = 0 := by
      rw [AdditiveCoalescentCoupling.Poisson.intensity_region, hlen, mul_zero]
    have hKm : ∀ᵐ ω' ∂K,
        geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω0)))
          (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
          (codedMarks (e ω0) (v ω0)) (points ω')
          (Poisson.region (crtPatternRegion (e ω0) (v ω0) A.1) (n : ℝ≥0)) = 0 :=
      ae_measure_eq_zero_of_intensity_zero hprm0
        (Poisson.measurableSet_region (measurableSet_crtPatternRegion (e ω0) (v ω0) A.1)
          (n : ℝ≥0)) hzero
    rw [ae_iff]
    have hsub : {ω' | ¬ (lam ω' = 0 → R ω' = 0)} ⊆
        {ω' | ¬ ((e ω', v ω') = (e ω0, v ω0))} ∪
          {ω' | ¬ (geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω0)))
            (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
            (codedMarks (e ω0) (v ω0)) (points ω')
            (Poisson.region (crtPatternRegion (e ω0) (v ω0) A.1) (n : ℝ≥0)) = 0)} := by
      intro ω' hneq
      by_cases hfib : (e ω', v ω') = (e ω0, v ω0)
      · right
        intro hG
        apply hneq
        obtain ⟨he, hv⟩ := Prod.mk.inj hfib
        have hlam_eq : lam ω' =
            patternLengthFamily (brownianRootedInputMatrix m (e ω0) (v ω0)) A := by
          simp only [lam]
          rw [he, hv]
        have hL0 : lam ω' = 0 := hlam_eq.trans hlam0
        have hReq : R ω' = 0 := by
          have : R ω' = geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω0)))
              (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
              (codedMarks (e ω0) (v ω0)) (points ω')
              (Poisson.region (crtPatternRegion (e ω0) (v ω0) A.1) (n : ℝ≥0)) := by
            simp only [R, rainMeasure]
            rw [he, hv]
          rw [this]
          exact hG
        intro _
        exact hReq
      · exact Or.inl hfib
    exact measure_mono_null hsub
      (measure_union_null (ae_iff.mp hfib0) (ae_iff.mp hKm))
  · rw [ae_iff]
    have hsub : {ω' | ¬ (lam ω' = 0 → R ω' = 0)} ⊆
        {ω' | ¬ ((e ω', v ω') = (e ω0, v ω0))} := by
      intro ω' hneq hfib
      apply hneq
      obtain ⟨he, hv⟩ := Prod.mk.inj hfib
      have hlam_eq : lam ω' =
          patternLengthFamily (brownianRootedInputMatrix m (e ω0) (v ω0)) A := by
        simp only [lam]
        rw [he, hv]
      intro h0
      exact (hlam0 (by rw [← hlam_eq]; exact h0)).elim
    exact measure_mono_null hsub (ae_iff.mp hfib0)

/-- Almost surely, all zero-length pattern regions carry no rain in any integer time slab. -/
private theorem ae_zero_pattern_region_eq_zero
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ A : NonemptyPattern m, ∀ n : ℕ,
      patternLengthFamily (brownianRootedInputMatrix m (e ω) (v ω)) A = 0 →
      rainMeasure (e ω) (v ω) (points ω)
        (Poisson.region (crtPatternRegion (e ω) (v ω) A.1) (n : ℝ≥0)) = 0 := by
  rw [ae_all_iff]
  intro A
  rw [ae_all_iff]
  intro n
  exact ae_zero_pattern_region_eq_zero_single hP A n


/-- Almost surely, for each pair of distinct marks, the vector of pattern first arrivals has a
unique finite eligible minimiser. -/
private theorem ae_hasUniqueFiniteMin_single
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) (p : PairIndex m) :
    ∀ᵐ ω ∂(P : Measure Ω),
      0 < dist (crtMark (e ω) (v ω) (p.1.1.val + 1))
        (crtMark (e ω) (v ω) (p.1.2.val + 1)) →
      HasUniqueFiniteMin
        (fun A => crtPatternArrival m (e ω) (v ω) (points ω) A) p.1.1 p.1.2 := by
  let arr : Ω → NonemptyPattern m → WithTop ℝ := fun ω A =>
    crtPatternArrival m (e ω) (v ω) (points ω) A
  let S : Set (NonemptyPattern m → WithTop ℝ) :=
    {M | HasUniqueFiniteMin M p.1.1 p.1.2}
  have harr : Measurable arr :=
    measurable_pi_iff.mpr fun A =>
      measurable_crtPatternArrival_source hP.measurable_excursion hP.measurable_times
        hP.measurable_points A
  have hS : MeasurableSet S := measurableSet_hasUniqueFiniteMin p.1.1 p.1.2
  have hdmeas : Measurable (fun ω => dist
      (crtMark (e ω) (v ω) (p.1.1.val + 1))
      (crtMark (e ω) (v ω) (p.1.2.val + 1))) := by
    simp only [TripleCodeMeasurable.dist_crtMark]
    exact continuous_codingDistance.measurable.comp
      (((continuous_const_smul (2 : ℝ)).measurable.comp hP.measurable_excursion).prodMk
        (((measurable_markTime (p.1.1.val + 1)).comp hP.measurable_times).prodMk
          ((measurable_markTime (p.1.2.val + 1)).comp hP.measurable_times)))
  have hprop : MeasurableSet {ω | 0 < dist
        (crtMark (e ω) (v ω) (p.1.1.val + 1))
          (crtMark (e ω) (v ω) (p.1.2.val + 1)) →
      arr ω ∈ S} := by
    have hset : {ω | 0 < dist (crtMark (e ω) (v ω) (p.1.1.val + 1))
          (crtMark (e ω) (v ω) (p.1.2.val + 1)) → arr ω ∈ S} =
        {ω | ¬ (0 < dist (crtMark (e ω) (v ω) (p.1.1.val + 1))
          (crtMark (e ω) (v ω) (p.1.2.val + 1)))} ∪ {ω | arr ω ∈ S} := by
      ext ω
      simp [imp_iff_not_or]
    rw [hset]
    exact (measurableSet_lt measurable_const hdmeas).compl.union (hS.preimage harr)
  refine ae_of_sourceKernel_ae hP
    (p := fun ω => 0 < dist (crtMark (e ω) (v ω) (p.1.1.val + 1))
        (crtMark (e ω) (v ω) (p.1.2.val + 1)) → arr ω ∈ S) hprop ?_
  filter_upwards [ae_sourceKernel_crtPatternArrival_eq_pi hP m,
    ae_crtMarks_dist_pos hP m] with ω0 hlaw hdist0
  let K := sourceKernel P e v ω0
  let lam : NonemptyPattern m → ℝ :=
    patternLengthFamily (brownianRootedInputMatrix m (e ω0) (v ω0))
  have hlam : ∀ A, 0 ≤ lam A := fun A => patternLength_nonneg _ A
  have hdistp : 0 < dist (crtMark (e ω0) (v ω0) (p.1.1.val + 1))
      (crtMark (e ω0) (v ω0) (p.1.2.val + 1)) := hdist0 p
  have hex : ∃ A ∈ eligiblePatterns p.1.1 p.1.2, 0 < lam A := by
    obtain ⟨A, hA, hpos⟩ :=
      exists_pos_patternLength_brownianRootedInputMatrix (e ω0) (v ω0) p.2 hdistp
    exact ⟨A, hA, by simpa [lam, patternLengthFamily_apply] using hpos⟩
  have hlaw' : K.map arr =
      (expLaw m : Measure (NonemptyPattern m → ℝ)).map (sepFromInv lam) := by
    have hπ : K.map arr = Measure.pi (fun A : NonemptyPattern m =>
        if 0 < lam A then (expMeasure (lam A)).map (fun x : ℝ => (x : WithTop ℝ))
        else Measure.dirac ⊤) := by
      simpa [K, arr, lam] using hlaw
    rw [hπ, ← map_sepFromInv_eq_pi lam hlam]
    rfl
  have hae_exp : ∀ᵐ E ∂(expLaw m : Measure (NonemptyPattern m → ℝ)),
      sepFromInv lam E ∈ S := by
    filter_upwards [ae_pos_expLaw_actual m,
      ae_hasUniqueMax (m := m) hlam p.2 hex] with E hEpos hEmax
    exact hasUniqueFiniteMin_sepFromInv_of_hasUniqueMax hlam hEpos hEmax
  have hKS : K {ω' | arr ω' ∉ S} = 0 := by
    have hpre : arr ⁻¹' Sᶜ = {ω' | arr ω' ∉ S} := by
      ext ω'
      simp
    rw [← hpre, ← Measure.map_apply harr hS.compl, hlaw',
      Measure.map_apply (measurable_sepFromInv lam) hS.compl]
    simpa [Set.preimage, Set.mem_compl_iff] using ae_iff.mp hae_exp
  rw [ae_iff]
  have hsub : {ω' | ¬ (0 < dist (crtMark (e ω') (v ω') (p.1.1.val + 1))
        (crtMark (e ω') (v ω') (p.1.2.val + 1)) → arr ω' ∈ S)} ⊆
      {ω' | arr ω' ∉ S} := by
    intro ω' hω' hmem
    exact hω' (fun _ => hmem)
  exact measure_mono_null hsub hKS


/-- Almost surely, for every pair of marks and every rational horizon, the arc-slab rain
measure is the sum of the eligible pattern-slab rain measures. -/
theorem ae_rainMeasure_arcStrip_eq_sum_eligible
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (p : PairIndex m) (q : ℚ), 0 ≤ q →
      rainMeasure (e ω) (v ω) (points ω)
        (arcStrip (sampleMarks (e ω) (v ω) p.1.1)
          (sampleMarks (e ω) (v ω) p.1.2) (q : ℝ)) =
      ∑ A ∈ eligiblePatterns p.1.1 p.1.2,
        rainMeasure (e ω) (v ω) (points ω)
          (Poisson.region (crtPatternRegion (e ω) (v ω) A.1) (Real.toNNReal (q : ℝ))) := by
  rw [ae_all_iff (ι := PairIndex m)]
  intro p
  rw [ae_all_iff (ι := ℚ)]
  intro q
  by_cases hq : 0 ≤ q
  · filter_upwards [ae_arcStrip_eq_sum_eligible_single hP p.1.1 p.1.2 q hq] with ω hω
    exact fun _ => hω
  · exact Filter.Eventually.of_forall (fun ω h => absurd h hq)

/-- Almost surely, for every pair of distinct marks, the pattern first-arrival vector has a
unique finite eligible minimiser. -/
theorem ae_hasUniqueFiniteMin_crtPatternArrival
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      HasUniqueFiniteMin
        (fun A => crtPatternArrival m (e ω) (v ω) (points ω) A) p.1.1 p.1.2 := by
  filter_upwards [ae_crtMarks_dist_pos hP m,
    ae_all_iff.mpr (fun p => ae_hasUniqueFiniteMin_single hP m p)] with ω hdist huniq p
  exact huniq p (hdist p)

/-- Comparing an extended nonnegative real to a finite real. -/
private theorem ennrealToWithTop_lt_ofReal_iff (x : ℝ≥0∞) {q : ℝ} :
    ennrealToWithTop x < ((q : ℝ) : WithTop ℝ) ↔ x < ENNReal.ofReal q := by
  by_cases hx : x = ⊤
  · simp [ennrealToWithTop, hx]
  · rw [ennrealToWithTop_eq_coe hx]
    simp only [WithTop.coe_lt_coe]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hx).symm

/-- A finite fold minimum is strictly below a threshold exactly when one member is. -/
private theorem fold_min_lt_iff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → WithTop ℝ) (c : WithTop ℝ) :
    s.fold min ⊤ f < c ↔ ∃ A ∈ s, f A < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha, min_lt_iff, ih]
      simp only [Finset.mem_insert]
      constructor
      · rintro (hfa | ⟨A, hAs, hAc⟩)
        · exact ⟨a, Or.inl rfl, hfa⟩
        · exact ⟨A, Or.inr hAs, hAc⟩
      · rintro ⟨A, hA, hAc⟩
        rcases hA with rfl | hAs
        · exact Or.inl hAc
        · exact Or.inr ⟨A, hAs, hAc⟩

/-- The first arrival in a region is strictly below a finite threshold exactly when some
strictly smaller slab has positive measure. -/
private theorem firstArrivalOfMeasure_lt_ofReal_iff {X : Type*} [MeasurableSpace X]
    (ξ : Measure (ℝ≥0 × X)) (A : Set X) {q : ℝ} :
    firstArrivalOfMeasure ξ A < ENNReal.ofReal q ↔
      ∃ r : ℝ≥0, (r : ℝ) < q ∧ 0 < ξ (Poisson.region A r) := by
  constructor
  · intro h
    obtain ⟨x, ⟨r, rfl, hr⟩, hx⟩ := sInf_lt_iff.mp h
    rw [← ENNReal.ofReal_coe_nnreal] at hx
    have hrq : (r : ℝ) < q :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)).mp hx
    exact ⟨r, hrq, hr⟩
  · rintro ⟨r, hrq, hpos⟩
    have hle : firstArrivalOfMeasure ξ A ≤ (r : ℝ≥0∞) := sInf_le ⟨r, rfl, hpos⟩
    have hlt : (r : ℝ≥0∞) < ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)).mpr hrq
    exact lt_of_le_of_lt hle hlt

/-- Equal strict rational sublevel sets determine an extended nonnegative real. -/
private theorem withTop_eq_of_forall_rat_lt_iff {x y : WithTop ℝ}
    (hx0 : (0 : WithTop ℝ) ≤ x) (hy0 : (0 : WithTop ℝ) ≤ y)
    (h : ∀ q : ℚ≥0, x < (((q : ℝ) : WithTop ℝ)) ↔ y < (((q : ℝ) : WithTop ℝ))) :
    x = y := by
  rcases eq_or_ne x ⊤ with rfl | hxne
  · rcases eq_or_ne y ⊤ with rfl | hyne
    · rfl
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hyne
      obtain ⟨q, hbq⟩ := exists_rat_gt b
      have hb0 : 0 ≤ b := WithTop.coe_nonneg.mp (by simpa [hb] using hy0)
      have hq0 : (0 : ℚ) ≤ q := by
        exact_mod_cast (le_of_lt (lt_of_le_of_lt hb0 hbq) : (0 : ℝ) ≤ (q : ℝ))
      let q' : ℚ≥0 := ⟨q, hq0⟩
      have hy_lt : y < (((q' : ℝ) : WithTop ℝ)) := by
        rw [← hb]
        simpa [q'] using hbq
      have hx_not : ¬ ((⊤ : WithTop ℝ) < (((q' : ℝ) : WithTop ℝ))) := not_lt_of_ge le_top
      exact absurd ((h q').mpr hy_lt) hx_not
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hxne
    rcases eq_or_ne y ⊤ with rfl | hyne
    · obtain ⟨q, haq⟩ := exists_rat_gt a
      have ha0 : 0 ≤ a := WithTop.coe_nonneg.mp (by simpa [ha] using hx0)
      have hq0 : (0 : ℚ) ≤ q := by
        exact_mod_cast (le_of_lt (lt_of_le_of_lt ha0 haq) : (0 : ℝ) ≤ (q : ℝ))
      let q' : ℚ≥0 := ⟨q, hq0⟩
      have hx_lt : x < (((q' : ℝ) : WithTop ℝ)) := by
        rw [← ha]
        simpa [q'] using haq
      have hy_not : ¬ ((⊤ : WithTop ℝ) < (((q' : ℝ) : WithTop ℝ))) := not_lt_of_ge le_top
      exact absurd ((h q').mp hx_lt) hy_not
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hyne
      by_contra hab
      have hne : a ≠ b := by
        intro h
        apply hab
        rw [← ha, ← hb, h]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hlt
        have ha0 : 0 ≤ a := WithTop.coe_nonneg.mp (by simpa [ha] using hx0)
        have hq0 : (0 : ℚ) ≤ q := by
          exact_mod_cast (le_of_lt (lt_of_le_of_lt ha0 haq) : (0 : ℝ) ≤ (q : ℝ))
        let q' : ℚ≥0 := ⟨q, hq0⟩
        have hx_lt : x < (((q' : ℝ) : WithTop ℝ)) := by
          rw [← ha]
          simpa [q'] using haq
        have hy_not : ¬ (y < (((q' : ℝ) : WithTop ℝ))) := by
          rw [← hb]
          simp only [WithTop.coe_lt_coe]
          exact not_lt.mpr hqb.le
        exact hy_not ((h q').mp hx_lt)
      · obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn hgt
        have hb0 : 0 ≤ b := WithTop.coe_nonneg.mp (by simpa [hb] using hy0)
        have hq0 : (0 : ℚ) ≤ q := by
          exact_mod_cast (le_of_lt (lt_of_le_of_lt hb0 hbq) : (0 : ℝ) ≤ (q : ℝ))
        let q' : ℚ≥0 := ⟨q, hq0⟩
        have hy_lt : y < (((q' : ℝ) : WithTop ℝ)) := by
          rw [← hb]
          simpa [q'] using hbq
        have hx_not : ¬ (x < (((q' : ℝ) : WithTop ℝ))) := by
          rw [← ha]
          simp only [WithTop.coe_lt_coe]
          exact not_lt.mpr hqa.le
        exact hx_not ((h q').mpr hy_lt)

/-- Strict rational comparison of a first separation time: it is below a finite threshold
exactly when it is bounded by a strictly smaller nonnegative rational threshold. -/
private theorem separation_lt_ofReal_iff_exists_rational
    (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (a b : ℕ)
    {q : ℝ} (hq : 0 ≤ q) :
    separation e v points a b < ENNReal.ofReal q ↔
      ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) < q ∧
        separation e v points a b ≤ ENNReal.ofReal (r : ℝ) := by
  constructor
  · intro h
    have hne : separation e v points a b ≠ ⊤ :=
      lt_top_iff_ne_top.mp (lt_trans h ENNReal.ofReal_lt_top)
    have hsep : SeparatedEventually (cutSet e v points)
        (crtMark e v a) (crtMark e v b) :=
      (firstSeparation_ne_top_iff _ _ _).mp (by simpa [separation] using hne)
    have hto : (separation e v points a b).toReal < q := by
      have hlt := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr h
      rwa [ENNReal.toReal_ofReal hq] at hlt
    have hsInf : sInf (separationTimes (cutSet e v points)
        (crtMark e v a) (crtMark e v b)) < q := by
      have hEq : (separation e v points a b).toReal =
          sInf (separationTimes (cutSet e v points)
            (crtMark e v a) (crtMark e v b)) := by
        simpa [separation] using firstSeparation_toReal (P := cutSet e v points)
          (x := crtMark e v a) (y := crtMark e v b) hsep
      rw [hEq] at hto
      exact hto
    have hbdd : BddBelow (separationTimes (cutSet e v points)
        (crtMark e v a) (crtMark e v b)) :=
      ⟨0, fun t ht => ht.1⟩
    obtain ⟨s, hs, hsq⟩ := (csInf_lt_iff hbdd hsep).mp hsInf
    obtain ⟨r, hsr, hrq⟩ := exists_rat_btwn hsq
    have hr0 : (0 : ℚ) ≤ r := by
      have hr0' : (0 : ℝ) ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt hs.1 hsr)
      exact_mod_cast hr0'
    have hsle : separation e v points a b ≤ ENNReal.ofReal s := by
      change firstSeparation (cutSet e v points) (crtMark e v a) (crtMark e v b) ≤ ENNReal.ofReal s
      exact sInf_le ⟨s, hs, rfl⟩
    have hsrle : ENNReal.ofReal s ≤ ENNReal.ofReal (r : ℝ) :=
      ENNReal.ofReal_le_ofReal hsr.le
    exact ⟨r, hr0, hrq, hsle.trans hsrle⟩
  · rintro ⟨r, hr0, hrq, hle⟩
    have hrle : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal q := by
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by exact_mod_cast hr0)).mpr hrq
    exact lt_of_le_of_lt hle hrle

/-- A sum of nonnegative extended reals vanishes exactly when every term does. -/
private theorem finset_sum_ne_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ A ∈ s, f A) ≠ 0 ↔ ∃ A ∈ s, f A ≠ 0 := by
  classical
  rw [ne_eq, Finset.sum_eq_zero_iff]
  push Not
  rfl

/-- `ennrealToWithTop` of an extended nonnegative real is nonnegative. -/
private theorem zero_le_ennrealToWithTop (x : ℝ≥0∞) :
    (0 : WithTop ℝ) ≤ ennrealToWithTop x := by
  by_cases hx : x = ⊤
  · simp [ennrealToWithTop, hx]
  · rw [ennrealToWithTop_eq_coe hx]
    simp [ENNReal.toReal_nonneg]

/-- A truncated pattern arrival is nonnegative in `WithTop ℝ`. -/
private theorem zero_le_crtPatternArrival {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) (A : NonemptyPattern m) :
    (0 : WithTop ℝ) ≤ crtPatternArrival m e v points A := by
  by_cases h : 0 < patternLengthFamily (brownianRootedInputMatrix m e v) A
  · simp only [crtPatternArrival, arrivalSeparation, ite_eq_left h]
    exact zero_le_ennrealToWithTop _
  · simp only [crtPatternArrival, arrivalSeparation, ite_eq_right h]
    exact le_top

/-- A finite fold minimum of nonnegative clocks is nonnegative. -/
private theorem zero_le_fold_min {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ)
    (hf : ∀ A ∈ s, (0 : WithTop ℝ) ≤ f A) :
    (0 : WithTop ℝ) ≤ s.fold min ⊤ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_min (hf a (Finset.mem_insert_self a s))
        (ih fun B hB => hf B (Finset.mem_insert_of_mem hB))

/-- For a zero-length pattern region, the raw first arrival agrees with the truncated
`crtPatternArrival`, both being `⊤`. -/
private theorem crtPatternArrival_eq_rawPatternArrival_of_zero
    {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (A : NonemptyPattern m)
    (hzero : ∀ n : ℕ, rainMeasure e v points
      (Poisson.region (crtPatternRegion e v A.1) (n : ℝ≥0)) = 0) :
    crtPatternArrival m e v points A = rawPatternArrival e v points A := by
  by_cases h : 0 < patternLengthFamily (brownianRootedInputMatrix m e v) A
  · simp only [crtPatternArrival, arrivalSeparation, rawPatternArrival, ite_eq_left h]
  · have h0 : patternLengthFamily (brownianRootedInputMatrix m e v) A = 0 :=
      le_antisymm (le_of_not_gt h) (patternLength_nonneg _ A)
    have hall : ∀ t : ℝ≥0, rainMeasure e v points
        (Poisson.region (crtPatternRegion e v A.1) t) = 0 := by
      intro t
      let n : ℕ := ⌈(t : ℝ)⌉₊
      have htn : t ≤ (n : ℝ≥0) := by
        exact_mod_cast Nat.le_ceil (t : ℝ)
      exact measure_mono_null (Poisson.region_mono htn) (hzero n)
    have hfirst := firstArrivalOfMeasure_eq_top_of_forall_zero hall
    simp only [crtPatternArrival, arrivalSeparation, rawPatternArrival, ite_eq_right h]
    rw [hfirst, ennrealToWithTop_top]

/-- Almost surely, the extended separation time of any pair of distinct marks equals the
minimum of the truncated pattern first arrivals over the eligible patterns. -/
theorem ae_ennrealToWithTop_separation_eq_min_eligible_crtPatternArrival
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      ennrealToWithTop (separation (e ω) (v ω) (points ω)
          (p.1.1.val + 1) (p.1.2.val + 1)) =
        (eligiblePatterns p.1.1 p.1.2).fold min ⊤
          (fun A => crtPatternArrival m (e ω) (v ω) (points ω) A) := by
  classical
  filter_upwards [ae_rainMeasure_arcStrip_eq_sum_eligible hP m,
    BGW.Fragmentation.ae_brownianFirstSeparation_le_iff hP,
    ae_zero_pattern_region_eq_zero hP m] with ω hpart hsep hzero
  intro p
  let i := p.1.1
  let j := p.1.2
  let f := e ω
  let u := v ω
  let pts := points ω
  let S : ℝ≥0∞ := separation f u pts (i.val + 1) (j.val + 1)
  let M : WithTop ℝ := (eligiblePatterns i j).fold min ⊤
    (fun A => crtPatternArrival m f u pts A)
  have hsep_t : ∀ t : ℝ≥0,
      S ≤ (t : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (crtMark f u (i.val + 1)) (crtMark f u (j.val + 1)))
          (cutSet f u pts (t : ℝ)) := by
    intro t
    simpa [S, separation, cutSet, crtMark, sampleMarks] using hsep (i.val + 1) (j.val + 1) t
  have hfold : M = (eligiblePatterns i j).fold min ⊤
      (fun A => rawPatternArrival f u pts A) := by
    apply Finset.fold_congr
    intro A _
    by_cases hA : 0 < patternLengthFamily (brownianRootedInputMatrix m f u) A
    · simp only [crtPatternArrival, arrivalSeparation, rawPatternArrival, ite_eq_left hA]
    · have h0 : patternLengthFamily (brownianRootedInputMatrix m f u) A = 0 :=
        le_antisymm (le_of_not_gt hA) (patternLength_nonneg _ A)
      exact crtPatternArrival_eq_rawPatternArrival_of_zero f u pts A
        (fun n => hzero A n h0)
  apply withTop_eq_of_forall_rat_lt_iff
  · exact zero_le_ennrealToWithTop _
  · change (0 : WithTop ℝ) ≤ (eligiblePatterns i j).fold min ⊤
      (fun A => crtPatternArrival m f u pts A)
    exact zero_le_fold_min _ _ (fun A _ => zero_le_crtPatternArrival f u pts A)
  · intro q
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.coe_nonneg
    -- rewrite the left-hand side through the separation comparison
    have hleft : ennrealToWithTop S < (((q : ℝ) : WithTop ℝ)) ↔
        ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) < (q : ℝ) ∧ S ≤ ENNReal.ofReal (r : ℝ) := by
      rw [ennrealToWithTop_lt_ofReal_iff]
      exact separation_lt_ofReal_iff_exists_rational f u pts (i.val + 1) (j.val + 1) hq0
    -- rewrite the right-hand side into the existence of a positive eligible region
    have hright : M < (((q : ℝ) : WithTop ℝ)) ↔
        ∃ A ∈ eligiblePatterns i j,
          firstArrivalOfMeasure (rainMeasure f u pts) (crtPatternRegion f u A.1) <
            ENNReal.ofReal (q : ℝ) := by
      rw [hfold, fold_min_lt_iff]
      apply exists_congr
      intro A
      exact and_congr_right (fun _ => by
        simpa [rawPatternArrival] using
          (ennrealToWithTop_lt_ofReal_iff
            (firstArrivalOfMeasure (rainMeasure f u pts) (crtPatternRegion f u A.1))))
    -- rewrite the rational separation bound into a positive eligible region
    have hmid : (∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) < (q : ℝ) ∧ S ≤ ENNReal.ofReal (r : ℝ)) ↔
        ∃ A ∈ eligiblePatterns i j,
          firstArrivalOfMeasure (rainMeasure f u pts) (crtPatternRegion f u A.1) <
            ENNReal.ofReal (q : ℝ) := by
      constructor
      · rintro ⟨r, hr0, hrq, hle⟩
        let t : ℝ≥0 := Real.toNNReal (r : ℝ)
        have htco : (t : ℝ) = (r : ℝ) := Real.coe_toNNReal (r : ℝ) (by exact_mod_cast hr0)
        have hle' : S ≤ (t : ℝ≥0∞) := by
          have hEq : ENNReal.ofReal (r : ℝ) = (t : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal, htco]
          exact hEq ▸ hle
        have hhit : ¬ Disjoint
            (RealTree.segment (crtMark f u (i.val + 1)) (crtMark f u (j.val + 1)))
            (cutSet f u pts (t : ℝ)) := (hsep_t t).mp hle'
        have harc : rainMeasure f u pts
            (arcStrip (crtMark f u (i.val + 1)) (crtMark f u (j.val + 1)) (t : ℝ)) ≠ 0 := by
          intro hzero_arc
          apply hhit
          apply (geomMeasure_arcStrip_eq_zero_iff (Coding.fourPoint (codedExcursion f))
            (fun a b => (Coding.isRealTree (codedExcursion f) a b).1)
            (codedMarks f u) pts (crtMark f u (i.val + 1))
            (crtMark f u (j.val + 1)) (t : ℝ)).mp
          simpa [rainMeasure] using hzero_arc
        have hp := hpart p r hr0
        have hsum : (∑ A ∈ eligiblePatterns i j,
            rainMeasure f u pts (Poisson.region (crtPatternRegion f u A.1) t)) ≠ 0 := by
          rw [← hp]
          simpa [htco, sampleMarks, crtMark] using harc
        obtain ⟨A, hA, hAne⟩ := (finset_sum_ne_zero_iff _ _).mp hsum
        refine ⟨A, hA, ?_⟩
        rw [firstArrivalOfMeasure_lt_ofReal_iff]
        refine ⟨t, ?_, ?_⟩
        · simpa [htco] using hrq
        · exact pos_iff_ne_zero.mpr hAne
      · rintro ⟨A, hA, hltA⟩
        obtain ⟨r, hrq, hpos⟩ := (firstArrivalOfMeasure_lt_ofReal_iff _ _).mp hltA
        have hsub : Poisson.region (crtPatternRegion f u A.1) r ⊆
            arcStrip (crtMark f u (i.val + 1)) (crtMark f u (j.val + 1)) (r : ℝ) := by
          intro z hz
          exact ⟨hz.1.2, by
            have := crtPatternRegion_subset_segment f u i j A hA hz.2
            simpa [sampleMarks, crtMark] using this⟩
        have harc_le : rainMeasure f u pts (Poisson.region (crtPatternRegion f u A.1) r) ≤
            rainMeasure f u pts
              (arcStrip (crtMark f u (i.val + 1)) (crtMark f u (j.val + 1)) (r : ℝ)) :=
          measure_mono hsub
        have harc : rainMeasure f u pts
            (arcStrip (crtMark f u (i.val + 1)) (crtMark f u (j.val + 1)) (r : ℝ)) ≠ 0 := by
          intro h0
          exact hpos.ne' (le_antisymm (h0 ▸ harc_le) bot_le)
        have hhit : ¬ Disjoint
            (RealTree.segment (crtMark f u (i.val + 1)) (crtMark f u (j.val + 1)))
            (cutSet f u pts (r : ℝ)) := by
          intro hdis
          apply harc
          apply (geomMeasure_arcStrip_eq_zero_iff (Coding.fourPoint (codedExcursion f))
            (fun a b => (Coding.isRealTree (codedExcursion f) a b).1)
            (codedMarks f u) pts (crtMark f u (i.val + 1))
            (crtMark f u (j.val + 1)) (r : ℝ)).mpr
          simpa [cutSet, brownianCutLocations] using hdis
        have hSr : S ≤ (r : ℝ≥0∞) := (hsep_t r).mpr hhit
        obtain ⟨s, hrs, hsq⟩ := exists_rat_btwn (show (r : ℝ) < (q : ℝ) from hrq)
        have hs0 : (0 : ℚ) ≤ s := by
          have hs0' : (0 : ℝ) ≤ (s : ℝ) :=
            le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg r) hrs)
          exact_mod_cast hs0'
        have hSle : S ≤ ENNReal.ofReal (s : ℝ) := by
          have hSr' : S ≤ ENNReal.ofReal (r : ℝ) := by
            simpa [ENNReal.ofReal_coe_nnreal] using hSr
          exact hSr'.trans (ENNReal.ofReal_le_ofReal hrs.le)
        exact ⟨s, hs0, hsq, hSle⟩
    rw [hleft, hmid, hright]


/-- The arc count at coding times equals the rain measure of the corresponding arc strip. -/
private theorem arcCount_markTime_eq_rainMeasure (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) (i j : ℕ) (n : ℝ) :
    arcCount e v points (markTime v i) (markTime v j) n =
      rainMeasure e v points (arcStrip (crtMark e v i) (crtMark e v j) n) := by
  simp only [arcCount, rainMeasure, crtMark, projection_markTime]

/-- Conditional fibres preserve each coding time. -/
private theorem ae_sourceKernel_markTime_eq
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω,
      markTime (v ω') k = markTime (v ω) k := by
  filter_upwards [BGW.Fragmentation.MarkedPoissonCuts.ae_condExpKernel_comap_eq (P : Measure Ω)
    (Z := fun ω => (e ω, v ω))
    (hP.measurable_excursion.prodMk hP.measurable_times)] with ω hω
  exact hω.mono fun ω' heq => congrArg (fun z => markTime z.2 k) heq

/-- Almost surely, every sampled arc slab has finite rain measure. -/
private theorem ae_arcStrip_ne_top_single {m : ℕ}
    (hP : IsBrownianCutRainSource P e v points ξ) (i j : Fin m)
    (q : ℚ) (hq : 0 ≤ q) :
    ∀ᵐ ω ∂(P : Measure Ω),
      rainMeasure (e ω) (v ω) (points ω)
        (arcStrip (sampleMarks (e ω) (v ω) i) (sampleMarks (e ω) (v ω) j) (q : ℝ)) ≠ ⊤ := by
  let t : ℝ≥0 := Real.toNNReal (q : ℝ)
  have htco : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq)
  have ha : Measurable (fun ω => markTime (v ω) (i.val + 1)) :=
    (measurable_markTime (i.val + 1)).comp hP.measurable_times
  have hb : Measurable (fun ω => markTime (v ω) (j.val + 1)) :=
    (measurable_markTime (j.val + 1)).comp hP.measurable_times
  have hfa := ae_sourceKernel_markTime_eq hP (i.val + 1)
  have hfb := ae_sourceKernel_markTime_eq hP (j.val + 1)
  filter_upwards [BGW.Fragmentation.BrownianCutDistanceLaw.ae_arcCount_ne_top hP ha hb hfa hfb t]
    with ω hω
  simpa [sampleMarks, crtMark, arcCount_markTime_eq_rainMeasure, htco] using hω

/-- Almost surely, every sampled arc slab for every pair of marks and every rational horizon
has finite rain measure. -/
theorem ae_arcStrip_ne_top (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (p : PairIndex m) (q : ℚ), 0 ≤ q →
      rainMeasure (e ω) (v ω) (points ω)
        (arcStrip (sampleMarks (e ω) (v ω) p.1.1)
          (sampleMarks (e ω) (v ω) p.1.2) (q : ℝ)) ≠ ⊤ := by
  rw [ae_all_iff (ι := PairIndex m)]
  intro p
  rw [ae_all_iff (ι := ℚ)]
  intro q
  by_cases hq : 0 ≤ q
  · filter_upwards [ae_arcStrip_ne_top_single hP p.1.1 p.1.2 q hq] with ω hω
    exact fun _ => hω
  · exact Filter.Eventually.of_forall (fun ω h => absurd h hq)

/-- Cancellation of a finite extended nonnegative summand. -/
private theorem add_eq_left_zero_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (h : a + b = a) :
    b = 0 := by
  by_cases hb : b = ⊤
  · subst hb
    simp at h
    exact (ha h.symm).elim
  · have h1 : a.toReal + b.toReal = a.toReal := by
      have := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add ha hb] at this
      exact this
    have hb0 : b.toReal = 0 := by linarith
    rcases (ENNReal.toReal_eq_zero_iff b).mp hb0 with h0 | htop
    · exact h0
    · exact (hb htop).elim


/-- A finite fold minimum is attained at any member below all others. -/
private theorem fold_min_eq_of_mem_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → WithTop ℝ) {A : ι} (hA : A ∈ s) (hmin : ∀ B ∈ s, f A ≤ f B) :
    s.fold min ⊤ f = f A := by
  apply le_antisymm
  · exact (Finset.fold_min_le (s := s) (b := ⊤) (f := f) (c := f A)).mpr
      (Or.inr ⟨A, hA, le_rfl⟩)
  · exact (Finset.le_fold_min (s := s) (b := ⊤) (f := f) (c := f A)).mpr
      ⟨le_top, hmin⟩

/-- A finite fold minimum over a nonempty set is above a threshold if every member is. -/
private theorem fold_min_gt_of_forall_gt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → WithTop ℝ) {M : WithTop ℝ} (hne : s.Nonempty)
    (h : ∀ A ∈ s, M < f A) : M < s.fold min ⊤ f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      by_cases hs : s.Nonempty
      · exact lt_min (h a (Finset.mem_insert_self a s))
          (ih hs fun B hB => h B (Finset.mem_insert_of_mem hB))
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse
        simpa using h a (Finset.mem_singleton_self a)

/-- A first-hit time is the first separation time. -/
private theorem firstSeparation_eq_of_firstHit
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) (a b : ℕ)
    {E : Set (CRT f)}
    (hE : E = RealTree.segment (crtMark f u a) (crtMark f u b))
    (hsep : ∀ s : ℝ≥0,
      separation f u p a b ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (crtMark f u a) (crtMark f u b))
          (cutSet f u p (s : ℝ)))
    {t : ℝ} (hhit : FirstHit f u p E t) :
    separation f u p a b = ENNReal.ofReal t := by
  let rt : ℝ≥0 := Real.toNNReal t
  have hrtco : (rt : ℝ) = t := Real.coe_toNNReal t hhit.1
  have hnon : (E ∩ cutSet f u p t).Nonempty := (hhit.2 t).mpr le_rfl
  have hnd : ¬ Disjoint (RealTree.segment (crtMark f u a) (crtMark f u b))
      (cutSet f u p (rt : ℝ)) := by
    rw [hrtco, ← hE]
    exact Set.not_disjoint_iff.mpr hnon
  have hle1 : separation f u p a b ≤ ENNReal.ofReal t := by
    rw [← hrtco, ENNReal.ofReal_coe_nnreal]
    exact (hsep rt).mpr hnd
  have hle2 : ENNReal.ofReal t ≤ separation f u p a b := by
    by_contra hnot
    have hlt : separation f u p a b < ENNReal.ofReal t := lt_of_not_ge hnot
    obtain ⟨r, hr0, hrt, hle⟩ :=
      (separation_lt_ofReal_iff_exists_rational f u p a b hhit.1).mp hlt
    let rr : ℝ≥0 := Real.toNNReal (r : ℝ)
    have hrrco : (rr : ℝ) = (r : ℝ) := Real.coe_toNNReal (r : ℝ) (by exact_mod_cast hr0)
    have hle' : separation f u p a b ≤ (rr : ℝ≥0∞) := by
      have hEq : ENNReal.ofReal (r : ℝ) = (rr : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, hrrco]
      exact hEq ▸ hle
    have hndr : ¬ Disjoint (RealTree.segment (crtMark f u a) (crtMark f u b))
        (cutSet f u p (rr : ℝ)) := (hsep rr).mp hle'
    have hnonr : (E ∩ cutSet f u p (rr : ℝ)).Nonempty := by
      rw [hE]
      exact Set.not_disjoint_iff.mp hndr
    have htr : t ≤ (rr : ℝ) := (hhit.2 (rr : ℝ)).mp hnonr
    linarith
  exact le_antisymm hle1 hle2

/-- A point lying on the arc at a first-hit time is a first cut. -/
private theorem isFirstCut_of_firstHit
    (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) {x y : CRT f}
    {E : Set (CRT f)} {t : ℝ} {c : CRT f}
    (hE : E = RealTree.segment x y) (hhit : FirstHit f u p E t)
    (hc : c ∈ E ∩ cutSet f u p t) :
    IsFirstCut f u p x y c := by
  refine ⟨?_, ?_⟩
  · have := hc.1
    rwa [hE] at this
  · intro s hnon
    have hnonE : (E ∩ cutSet f u p s).Nonempty := by
      rwa [hE]
    exact cutSet_mono f u p ((hhit.2 s).mp hnonE) hc.2

/-- On a hit arc, there is a first cut. -/
private theorem exists_isFirstCut_of_hit
    (f : C(I, ℝ)) (u : ℕ → I) (pts : RainSlab → FiniteSlab) (a b : ℕ)
    (hfin : ∀ n : ℕ, (ArcAtoms f u pts a b n).Finite)
    (hh : ∃ s : ℝ, (RealTree.segment (crtMark f u a) (crtMark f u b) ∩
      cutSet f u pts s).Nonempty) :
    ∃ (t : ℝ) (c : CRT f),
      FirstHit f u pts (RealTree.segment (crtMark f u a) (crtMark f u b)) t ∧
        c ∈ RealTree.segment (crtMark f u a) (crtMark f u b) ∩ cutSet f u pts t ∧
          IsFirstCut f u pts (crtMark f u a) (crtMark f u b) c := by
  obtain ⟨t, hhit, c, hcE, hcK⟩ :=
    exists_firstHit_of_subset f u pts a b hfin (subset_rfl) hh
  exact ⟨t, c, hhit, ⟨hcE, hcK⟩, isFirstCut_of_firstHit f u pts rfl hhit ⟨hcE, hcK⟩⟩


/-- A first cut on the arc has an eligible pattern, and the first arrival in that pattern is
the unique eligible minimum. -/
theorem pattern_of_firstCut
    {m : ℕ} (f : C(I, ℝ)) (u : ℕ → I) (pts : RainSlab → FiniteSlab) (i j : Fin m)
    (hpart : ∀ q : ℚ, 0 ≤ q →
      rainMeasure f u pts (arcStrip (sampleMarks f u i) (sampleMarks f u j) (q : ℝ)) =
        ∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
          (Poisson.region (crtPatternRegion f u A.1) (Real.toNNReal (q : ℝ))))
    (hsep : ∀ s : ℝ≥0,
      separation f u pts (i.val + 1) (j.val + 1) ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (sampleMarks f u i) (sampleMarks f u j))
          (cutSet f u pts (s : ℝ)))
    (hzero : ∀ A : NonemptyPattern m, ∀ n : ℕ,
      patternLengthFamily (brownianRootedInputMatrix m f u) A = 0 →
      rainMeasure f u pts (Poisson.region (crtPatternRegion f u A.1) (n : ℝ≥0)) = 0)
    (harcfin : ∀ q : ℚ, 0 ≤ q →
      rainMeasure f u pts (arcStrip (sampleMarks f u i) (sampleMarks f u j) (q : ℝ)) ≠ ⊤)
    (huncut : ∀ k s, crtMark f u k ∉ cutSet f u pts s)
    (hhit : ∃ s : ℝ, (RealTree.segment (sampleMarks f u i) (sampleMarks f u j) ∩
      cutSet f u pts s).Nonempty)
    (hfinAtoms : ∀ n : ℕ, (ArcAtoms f u pts (i.val + 1) (j.val + 1) n).Finite)
    {c : CRT f}
    (hc : IsFirstCut f u pts (sampleMarks f u i) (sampleMarks f u j) c)
    (huniq : HasUniqueFiniteMin (fun A => crtPatternArrival m f u pts A) i j)
    (hmin_eq : ennrealToWithTop (separation f u pts (i.val + 1) (j.val + 1)) =
      (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A)) :
    ∃ A ∈ eligiblePatterns i j, c ∈ crtPatternRegion f u A.1 ∧
      crtPatternArrival m f u pts A =
        (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A) := by
  classical
  let x := sampleMarks f u i
  let y := sampleMarks f u j
  let E := RealTree.segment x y
  let K := cutSet f u pts
  obtain ⟨t0, c0, hFirst, hc0, hc0Cut⟩ :=
    exists_isFirstCut_of_hit f u pts (i.val + 1) (j.val + 1) hfinAtoms hhit
  have hc0E : c0 ∈ RealTree.segment x y := by simpa [x, y] using hc0.1
  have hc0K : c0 ∈ K t0 := hc0.2
  have hcE : c ∈ E := by simpa [E, x, y] using hc.1
  have hcK0 : c ∈ K t0 := hc.2 t0 ⟨c0, hc0E, hc0K⟩
  have hcK0_atom := (mem_cutSet_iff_atom f u pts t0 c).mp hcK0
  have hcx : c ≠ x := by
    intro h
    subst h
    exact huncut (i.val + 1) t0 hcK0
  have hcy : c ≠ y := by
    intro h
    subst h
    exact huncut (j.val + 1) t0 hcK0
  have hcneet : c ≠ pairMeet f u i j := by
    intro hcmeet
    obtain ⟨u0, hu0t0, hu0atom⟩ := hcK0_atom
    obtain ⟨q, hqgt⟩ := exists_rat_gt (max t0 (0 : ℝ))
    have hq0 : (0 : ℚ) ≤ q := by
      have hqreal : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqgt
      exact le_of_lt (by exact_mod_cast hqreal)
    have ht0q : t0 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hqgt
    let t : ℝ≥0 := Real.toNNReal (q : ℝ)
    have htco : (t : ℝ) = (q : ℝ) :=
      Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq0)
    have hposMeet : 0 < rainMeasure f u pts
        (Poisson.region ({pairMeet f u i j} : Set (CRT f)) t) := by
      have hsub : ({(u0, c)} : Set (ℝ≥0 × CRT f)) ⊆
          Poisson.region ({pairMeet f u i j} : Set (CRT f)) t := by
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨⟨zero_le, ?_⟩, ?_⟩
        · change (u0 : ℝ) ≤ (t : ℝ)
          rw [htco]
          linarith
        · exact hcmeet
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hu0atom) (measure_mono hsub)
    have hdet := rainMeasure_arcStrip_eq_meet_add_sum f u i j pts t
    have hpart_t : rainMeasure f u pts
        (arcStrip (sampleMarks f u i) (sampleMarks f u j) (t : ℝ)) =
        ∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
          (Poisson.region (crtPatternRegion f u A.1) t) := by
      rw [show (t : ℝ) = (q : ℝ) from htco]
      exact hpart q hq0
    have hsum_ne_top : (∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
        (Poisson.region (crtPatternRegion f u A.1) t)) ≠ ⊤ := by
      rw [← hpart_t, htco]
      exact harcfin q hq0
    have hmeet_zero : rainMeasure f u pts
        (Poisson.region ({pairMeet f u i j} : Set (CRT f)) t) = 0 := by
      apply add_eq_left_zero_of_ne_top (a := ∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
        (Poisson.region (crtPatternRegion f u A.1) t))
      · exact hsum_ne_top
      · rw [add_comm]
        exact hdet.symm.trans hpart_t
    exact hposMeet.ne' hmeet_zero
  -- the pattern of the first cut is eligible
  have harm := mem_segment_iff_arm f u i j c (by simpa [E, x, y] using hcE) hcneet
  have hpat_side : (i ∈ rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c ∧
        j ∉ rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c) ∨
      (j ∈ rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c ∧
        i ∉ rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c) := by
    rcases harm with hxarm | hyarm
    · left
      exact (mem_iArm_iff_contains f u i j c).mp ⟨hxarm, hcneet⟩
    · right
      have hy' : c ∈ iArm f u j i := by
        unfold iArm
        rw [pairMeet_comm f u i j, RealTree.segment_comm]
        exact ⟨hyarm, hcneet⟩
      exact (mem_jArm_iff_contains f u i j c).mp hy'
  let pat := rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c
  have hpat_ne : pat.Nonempty := by
    rcases hpat_side with ⟨hi, _⟩ | ⟨hj, _⟩
    · exact ⟨i, hi⟩
    · exact ⟨j, hj⟩
  let A : NonemptyPattern m := ⟨pat, hpat_ne⟩
  have hcA : c ∈ crtPatternRegion f u A.1 := by
    simp only [crtPatternRegion_eq, Set.mem_ofPred_eq]
    rfl
  have hA_elig : A ∈ eligiblePatterns i j := by
    rcases hpat_side with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · simp [A, pat, mem_eligiblePatterns, hi, hj]
    · simp [A, pat, mem_eligiblePatterns, hi, hj]
  have hsep_t0 : separation f u pts (i.val + 1) (j.val + 1) = ENNReal.ofReal t0 :=
    firstSeparation_eq_of_firstHit f u pts (i.val + 1) (j.val + 1) rfl hsep hFirst
  have hM : (eligiblePatterns i j).fold min ⊤ (fun B => crtPatternArrival m f u pts B) =
      ((t0 : ℝ) : WithTop ℝ) := by
    rw [← hmin_eq, hsep_t0, ennrealToWithTop_ofReal hFirst.1]
  let rt0 : ℝ≥0 := ⟨t0, hFirst.1⟩
  obtain ⟨u0, hu0t0, hu0atom⟩ := hcK0_atom
  have hposA_t0 : 0 < rainMeasure f u pts
      (Poisson.region (crtPatternRegion f u A.1) rt0) := by
    have hsub : ({(u0, c)} : Set (ℝ≥0 × CRT f)) ⊆
        Poisson.region (crtPatternRegion f u A.1) rt0 := by
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨⟨zero_le, ?_⟩, hcA⟩
      change (u0 : ℝ) ≤ t0
      exact hu0t0
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hu0atom) (measure_mono hsub)
  have hfirst_le : firstArrivalOfMeasure (rainMeasure f u pts) (crtPatternRegion f u A.1) ≤
      (rt0 : ℝ≥0∞) := sInf_le ⟨rt0, rfl, hposA_t0⟩
  have hfirst_ge : ENNReal.ofReal t0 ≤
      firstArrivalOfMeasure (rainMeasure f u pts) (crtPatternRegion f u A.1) := by
    by_contra hnot
    have hlt : firstArrivalOfMeasure (rainMeasure f u pts) (crtPatternRegion f u A.1) <
        ENNReal.ofReal t0 := lt_of_not_ge hnot
    obtain ⟨r, hrt0, hposr⟩ :=
      (firstArrivalOfMeasure_lt_ofReal_iff (rainMeasure f u pts)
        (crtPatternRegion f u A.1)).mp hlt
    have hsub : Poisson.region (crtPatternRegion f u A.1) r ⊆
        arcStrip (sampleMarks f u i) (sampleMarks f u j) (r : ℝ) := by
      intro z hz
      exact ⟨hz.1.2, crtPatternRegion_subset_segment f u i j A hA_elig hz.2⟩
    have harcpos : 0 < rainMeasure f u pts
        (arcStrip (sampleMarks f u i) (sampleMarks f u j) (r : ℝ)) :=
      lt_of_lt_of_le hposr (measure_mono hsub)
    have hnd : ¬ Disjoint (RealTree.segment (sampleMarks f u i) (sampleMarks f u j))
        (cutSet f u pts (r : ℝ)) := by
      intro hdis
      have hzero_arc : rainMeasure f u pts
          (arcStrip (sampleMarks f u i) (sampleMarks f u j) (r : ℝ)) = 0 := by
        apply (geomMeasure_arcStrip_eq_zero_iff (Coding.fourPoint (codedExcursion f))
          (fun a b => (Coding.isRealTree (codedExcursion f) a b).1)
          (codedMarks f u) pts (sampleMarks f u i) (sampleMarks f u j) (r : ℝ)).mpr
        simpa [cutSet, brownianCutLocations, sampleMarks, crtMark] using hdis
      exact harcpos.ne' hzero_arc
    have hnon : (RealTree.segment (sampleMarks f u i) (sampleMarks f u j) ∩
        cutSet f u pts (r : ℝ)).Nonempty := Set.not_disjoint_iff.mp hnd
    have htr : t0 ≤ (r : ℝ) := (hFirst.2 (r : ℝ)).mp (by simpa [x, y] using hnon)
    linarith
  have hfirst_eq : firstArrivalOfMeasure (rainMeasure f u pts) (crtPatternRegion f u A.1) =
      ENNReal.ofReal t0 := by
    apply le_antisymm
    · have hEq : (rt0 : ℝ≥0∞) = ENNReal.ofReal t0 := by
        rw [← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal t0 = ENNReal.ofReal t0
        rfl
      simpa [hEq] using hfirst_le
    · exact hfirst_ge
  have hlamA_ne0 : patternLengthFamily (brownianRootedInputMatrix m f u) A ≠ 0 := by
    intro h0
    let n : ℕ := ⌈t0⌉₊
    have ht0n : t0 ≤ (n : ℝ) := Nat.le_ceil t0
    have hposAn : 0 < rainMeasure f u pts
        (Poisson.region (crtPatternRegion f u A.1) (n : ℝ≥0)) := by
      have hsub : ({(u0, c)} : Set (ℝ≥0 × CRT f)) ⊆
          Poisson.region (crtPatternRegion f u A.1) (n : ℝ≥0) := by
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨⟨zero_le, ?_⟩, hcA⟩
        change (u0 : ℝ) ≤ (n : ℝ)
        exact le_trans hu0t0 (by exact_mod_cast ht0n)
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hu0atom) (measure_mono hsub)
    exact hposAn.ne' (hzero A n h0)
  have hlamA_pos : 0 < patternLengthFamily (brownianRootedInputMatrix m f u) A :=
    lt_of_le_of_ne (patternLength_nonneg _ A) (Ne.symm hlamA_ne0)
  have hcrtA : crtPatternArrival m f u pts A = ((t0 : ℝ) : WithTop ℝ) := by
    have hlamA_pos' : 0 < patternLength (brownianRootedInputMatrix m f u) A := by
      simpa [patternLengthFamily_apply] using hlamA_pos
    simp only [crtPatternArrival, arrivalSeparation, patternLengthFamily_apply, hfirst_eq]
    rw [ite_eq_left hlamA_pos', ennrealToWithTop_ofReal hFirst.1]
  obtain ⟨A0, hA0, hfin0, huniq0⟩ := huniq
  have hA_eq : A = A0 := by
    by_contra hne
    have hlt : crtPatternArrival m f u pts A0 < crtPatternArrival m f u pts A :=
      huniq0 A hA_elig hne
    have hfold_le : (eligiblePatterns i j).fold min ⊤
        (fun B => crtPatternArrival m f u pts B) ≤ crtPatternArrival m f u pts A0 :=
      (Finset.fold_min_le (s := eligiblePatterns i j) (b := ⊤)
        (f := fun B => crtPatternArrival m f u pts B)
        (c := crtPatternArrival m f u pts A0)).mpr (Or.inr ⟨A0, hA0, le_rfl⟩)
    rw [hcrtA, ← hM] at hlt
    exact not_lt_of_ge hfold_le hlt
  refine ⟨A, hA_elig, hcA, ?_⟩
  rw [hcrtA, hM]


/-- Side patterns are eligible. -/
private theorem mem_eligible_of_mem_side_actual {m : ℕ} {i j : Fin m}
    {A : NonemptyPattern m} (hA : A ∈ sidePatterns i j) :
    A ∈ eligiblePatterns i j := by
  simp only [mem_sidePatterns] at hA
  simp [mem_eligiblePatterns, hA.1, hA.2]

/-- On the good event, the first cut lies on the `i`-arm exactly when the unique minimiser
of the eligible pattern arrivals belongs to `sidePatterns i j`. -/
theorem firstCutOnIArm_iff_side
    {m : ℕ} (f : C(I, ℝ)) (u : ℕ → I) (pts : RainSlab → FiniteSlab) (i j : Fin m)
    (hpart : ∀ q : ℚ, 0 ≤ q →
      rainMeasure f u pts (arcStrip (sampleMarks f u i) (sampleMarks f u j) (q : ℝ)) =
        ∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
          (Poisson.region (crtPatternRegion f u A.1) (Real.toNNReal (q : ℝ))))
    (hsep : ∀ s : ℝ≥0,
      separation f u pts (i.val + 1) (j.val + 1) ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (sampleMarks f u i) (sampleMarks f u j))
          (cutSet f u pts (s : ℝ)))
    (hzero : ∀ A : NonemptyPattern m, ∀ n : ℕ,
      patternLengthFamily (brownianRootedInputMatrix m f u) A = 0 →
      rainMeasure f u pts (Poisson.region (crtPatternRegion f u A.1) (n : ℝ≥0)) = 0)
    (harcfin : ∀ q : ℚ, 0 ≤ q →
      rainMeasure f u pts (arcStrip (sampleMarks f u i) (sampleMarks f u j) (q : ℝ)) ≠ ⊤)
    (huncut : ∀ k s, crtMark f u k ∉ cutSet f u pts s)
    (hhit : ∃ s : ℝ, (RealTree.segment (sampleMarks f u i) (sampleMarks f u j) ∩
      cutSet f u pts s).Nonempty)
    (hfinAtoms : ∀ n : ℕ, (ArcAtoms f u pts (i.val + 1) (j.val + 1) n).Finite)
    (huniq : HasUniqueFiniteMin (fun A => crtPatternArrival m f u pts A) i j)
    (hmin_eq : ennrealToWithTop (separation f u pts (i.val + 1) (j.val + 1)) =
      (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A)) :
    FirstCutOnIArm f u pts i j ↔
      ∃ A0 ∈ sidePatterns i j,
        crtPatternArrival m f u pts A0 =
          (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A) := by
  constructor
  · rintro ⟨_, c, hcArm, hcCut⟩
    obtain ⟨A, hA_elig, hcA, hA_fold⟩ :=
      pattern_of_firstCut f u pts i j hpart hsep hzero harcfin huncut hhit hfinAtoms
        hcCut huniq hmin_eq
    have hpat := (mem_iArm_iff_contains f u i j c).mp hcArm
    have hA_side : A ∈ sidePatterns i j := by
      have hcpat : rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c = A.1 := hcA
      simp only [mem_sidePatterns]
      constructor
      · rw [← hcpat]; exact hpat.1
      · rw [← hcpat]; exact hpat.2
    exact ⟨A, hA_side, hA_fold⟩
  · rintro ⟨A0, hA0_side, hA0_fold⟩
    obtain ⟨t0, c, hFirst, hc0, hcCut⟩ :=
      exists_isFirstCut_of_hit f u pts (i.val + 1) (j.val + 1) hfinAtoms hhit
    obtain ⟨A, hA_elig, hcA, hA_fold⟩ :=
      pattern_of_firstCut f u pts i j hpart hsep hzero harcfin huncut hhit hfinAtoms
        hcCut huniq hmin_eq
    obtain ⟨Aun, hAun, hfinun, hminun⟩ := huniq
    have hAun_lt : ∀ B ∈ eligiblePatterns i j, B ≠ Aun →
        crtPatternArrival m f u pts Aun < crtPatternArrival m f u pts B := hminun
    have hfold_le_Aun : (eligiblePatterns i j).fold min ⊤
        (fun B => crtPatternArrival m f u pts B) ≤ crtPatternArrival m f u pts Aun :=
      (Finset.fold_min_le (s := eligiblePatterns i j) (b := ⊤)
        (f := fun B => crtPatternArrival m f u pts B)
        (c := crtPatternArrival m f u pts Aun)).mpr (Or.inr ⟨Aun, hAun, le_rfl⟩)
    have hA_eq : A = Aun := by
      by_contra hne
      have hlt := hAun_lt A hA_elig hne
      rw [hA_fold] at hlt
      exact not_lt_of_ge hfold_le_Aun hlt
    have hA0_elig : A0 ∈ eligiblePatterns i j := mem_eligible_of_mem_side_actual hA0_side
    have hA0_eq : A0 = Aun := by
      by_contra hne
      have hlt := hAun_lt A0 hA0_elig hne
      rw [hA0_fold] at hlt
      exact not_lt_of_ge hfold_le_Aun hlt
    have hcReg : c ∈ crtPatternRegion f u A.1 := hcA
    have hpat_c : rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c = A0.1 := by
      have h1 : rootPathPattern (m := m) (crtRoot f) (sampleMarks f u) c = A.1 := hcReg
      rw [h1, hA_eq, hA0_eq]
    have hmemA0 := mem_sidePatterns.mp hA0_side
    have hcArm : c ∈ iArm f u i j := by
      rw [mem_iArm_iff_contains]
      rw [hpat_c]
      exact ⟨hmemA0.1, hmemA0.2⟩
    exact ⟨hhit, c, hcArm, hcCut⟩


/-- The folding minimum over a side containing the unique minimiser equals that minimiser. -/
private theorem side_fold_eq_of_uniqueMin {m : ℕ} {M : NonemptyPattern m → WithTop ℝ}
    {i j : Fin m} {A0 : NonemptyPattern m}
    (hmin : ∀ B ∈ eligiblePatterns i j, B ≠ A0 → M A0 < M B)
    (hmem : A0 ∈ sidePatterns i j) :
    (sidePatterns i j).fold min ⊤ M = M A0 := by
  apply fold_min_eq_of_mem_le _ M hmem
  intro B hB
  by_cases hBA : B = A0
  · rw [hBA]
  · exact le_of_lt (hmin B (mem_eligible_of_mem_side_actual hB) hBA)

/-- The folding minimum over the opposite side is strictly above the unique minimiser. -/
private theorem side_fold_gt_of_uniqueMin {m : ℕ} {M : NonemptyPattern m → WithTop ℝ}
    {i j : Fin m} {A0 : NonemptyPattern m} (hij : i ≠ j)
    (hmin : ∀ B ∈ eligiblePatterns i j, B ≠ A0 → M A0 < M B)
    (hmem : A0 ∈ sidePatterns i j) :
    M A0 < (sidePatterns j i).fold min ⊤ M := by
  apply fold_min_gt_of_forall_gt _ M (sidePatterns_nonempty (Ne.symm hij))
  intro B hB
  have hBelig' := mem_eligible_of_mem_side_actual hB
  have hBelig : B ∈ eligiblePatterns i j := by
    simpa [eligiblePatterns_comm] using hBelig'
  have hBA : B ≠ A0 := by
    intro h
    exact (Finset.disjoint_left.mp (disjoint_sidePatterns i j) hmem) (h ▸ hB)
  exact hmin B hBelig hBA

/-- For a unique eligible minimiser, the `i`-side minimum is strictly below the `j`-side
minimum exactly when the minimiser lies in `sidePatterns i j`. -/
private theorem side_min_lt_iff_mem_of_uniqueMin {m : ℕ} {M : NonemptyPattern m → WithTop ℝ}
    {i j : Fin m} {A0 : NonemptyPattern m} (hij : i ≠ j)
    (hA0 : A0 ∈ eligiblePatterns i j)
    (hmin : ∀ B ∈ eligiblePatterns i j, B ≠ A0 → M A0 < M B) :
    (sidePatterns i j).fold min ⊤ M < (sidePatterns j i).fold min ⊤ M ↔
      A0 ∈ sidePatterns i j := by
  constructor
  · intro hlt
    by_contra hmem
    have hA0_j : A0 ∈ sidePatterns j i := by
      have hel := mem_eligiblePatterns.mp hA0
      by_cases hi : i ∈ A0.1
      · have hj : j ∉ A0.1 := by
          intro hj
          exact hel (by simp [hi, hj])
        exact absurd (by simp [mem_sidePatterns, hi, hj]) hmem
      · have hj : j ∈ A0.1 := by
          by_contra hj
          exact hel (by simp [hi, hj])
        simp [mem_sidePatterns, hj, hi]
    have hmin' : ∀ B ∈ eligiblePatterns j i, B ≠ A0 → M A0 < M B :=
      fun B hB => hmin B (by simpa [eligiblePatterns_comm] using hB)
    have heqj := side_fold_eq_of_uniqueMin (i := j) (j := i) hmin' hA0_j
    have hgt := side_fold_gt_of_uniqueMin (i := j) (j := i) (Ne.symm hij) hmin' hA0_j
    rw [heqj] at hlt
    exact not_lt_of_ge hgt.le hlt
  · intro hmem
    rw [side_fold_eq_of_uniqueMin hmin hmem]
    exact side_fold_gt_of_uniqueMin hij hmin hmem


/-- Truncating the `ennrealToWithTop` image of a finite extended nonnegative time gives the
minimum of its real value with `T`. -/
private theorem truncTop_ennrealToWithTop_eq_min {S : ℝ≥0∞} (hS : S ≠ ⊤) (T : ℝ) :
    truncTop T (ennrealToWithTop S) = min S.toReal T := by
  unfold truncTop
  rw [ennrealToWithTop_eq_coe hS]
  simp

/-- Almost surely, the pattern-region race equals the actual first-cut race for all pairs. -/
theorem ae_crtPatternRace_eq_actualRace
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) (T : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      crtPatternRace m T (e ω) (v ω) (points ω) p =
        actualRace (e ω) (v ω) (points ω) T p := by
  classical
  filter_upwards [ae_rainMeasure_arcStrip_eq_sum_eligible hP m,
    BGW.Fragmentation.ae_brownianFirstSeparation_le_iff hP,
    ae_zero_pattern_region_eq_zero hP m,
    ae_arcStrip_ne_top hP m,
    ae_marks_uncut hP,
    ae_arcGood hP,
    ae_hasUniqueFiniteMin_crtPatternArrival hP m,
    ae_ennrealToWithTop_separation_eq_min_eligible_crtPatternArrival hP m,
    ae_crtMarks_dist_pos hP m] with ω hpart hsep hzero harcfin huncut harcGood huniq hmin_eq hdist
  intro p
  let i := p.1.1
  let j := p.1.2
  let f := e ω
  let u := v ω
  let pts := points ω
  have hsep_t : ∀ s : ℝ≥0,
      separation f u pts (i.val + 1) (j.val + 1) ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (sampleMarks f u i) (sampleMarks f u j))
          (cutSet f u pts (s : ℝ)) := by
    intro s
    simpa [f, u, pts, separation, cutSet, crtMark, sampleMarks] using
      hsep (i.val + 1) (j.val + 1) s
  have hxy : sampleMarks f u i ≠ sampleMarks f u j := by
    have hpos : 0 < dist (sampleMarks f u i) (sampleMarks f u j) := by
      simpa [f, u, pts, sampleMarks, crtMark] using hdist p
    exact dist_pos.mp hpos
  have hhit : ∃ s : ℝ, (RealTree.segment (sampleMarks f u i) (sampleMarks f u j) ∩
      cutSet f u pts s).Nonempty := by
    obtain ⟨n, c, hc⟩ := harcGood.hit (i.val + 1) (j.val + 1)
      (sampleMarks f u i) (sampleMarks f u j)
      (RealTree.left_mem_segment _ _) (RealTree.right_mem_segment _ _) hxy
    have hcseg : c ∈ RealTree.segment (sampleMarks f u i) (sampleMarks f u j) :=
      (RealTree.mem_openSegment_iff.mp hc.1).1
    have hcK : c ∈ cutSet f u pts (n : ℝ) := by
      simpa [f, u, pts, cutSet, crtMark, sampleMarks] using hc.2
    exact ⟨(n : ℝ), c, hcseg, hcK⟩
  have hpart_p : ∀ q : ℚ, 0 ≤ q →
      rainMeasure f u pts (arcStrip (sampleMarks f u i) (sampleMarks f u j) (q : ℝ)) =
        ∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
          (Poisson.region (crtPatternRegion f u A.1) (Real.toNNReal (q : ℝ))) := by
    intro q hq
    simpa [f, u, pts] using hpart p q hq
  have harcfin_p : ∀ q : ℚ, 0 ≤ q →
      rainMeasure f u pts (arcStrip (sampleMarks f u i) (sampleMarks f u j) (q : ℝ)) ≠ ⊤ := by
    intro q hq
    simpa [f, u, pts] using harcfin p q hq
  have hfinAtoms : ∀ n : ℕ, (ArcAtoms f u pts (i.val + 1) (j.val + 1) n).Finite := by
    intro n
    simpa [f, u, pts] using harcGood.finite (i.val + 1) (j.val + 1) n
  have huniq_p : HasUniqueFiniteMin (fun A => crtPatternArrival m f u pts A) i j := by
    simpa [f, u, pts] using huniq p
  have hmin_eq_p : ennrealToWithTop (separation f u pts (i.val + 1) (j.val + 1)) =
      (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A) := by
    simpa [f, u, pts] using hmin_eq p
  have huncut_p : ∀ k s, crtMark f u k ∉ cutSet f u pts s := by
    intro k s
    simpa [f, u, pts] using huncut k s
  have huniq_p' := huniq_p
  obtain ⟨Aun, hAun, hfinun, hminun⟩ := huniq_p'
  have hAun_fold : crtPatternArrival m f u pts Aun =
      (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A) := by
    symm
    apply fold_min_eq_of_mem_le _ _ hAun
    intro B hB
    by_cases hBA : B = Aun
    · rw [hBA]
    · exact le_of_lt (hminun B hB hBA)
  have hFC_iff : FirstCutOnIArm f u pts i j ↔
      ∃ A0 ∈ sidePatterns i j,
        crtPatternArrival m f u pts A0 =
          (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A) :=
    firstCutOnIArm_iff_side f u pts i j hpart_p hsep_t hzero harcfin_p huncut_p hhit
      hfinAtoms huniq_p hmin_eq_p
  have hFC_iff_Aun : FirstCutOnIArm f u pts i j ↔ Aun ∈ sidePatterns i j := by
    rw [hFC_iff]
    constructor
    · rintro ⟨A0, hA0side, hA0fold⟩
      have hA0elig := mem_eligible_of_mem_side_actual hA0side
      have hfold_le : (eligiblePatterns i j).fold min ⊤
          (fun B => crtPatternArrival m f u pts B) ≤ crtPatternArrival m f u pts Aun :=
        (Finset.fold_min_le (s := eligiblePatterns i j) (b := ⊤)
          (f := fun B => crtPatternArrival m f u pts B)
          (c := crtPatternArrival m f u pts Aun)).mpr (Or.inr ⟨Aun, hAun, le_rfl⟩)
      have hA0eq : A0 = Aun := by
        by_contra hne
        have hlt : crtPatternArrival m f u pts Aun < crtPatternArrival m f u pts A0 :=
          hminun A0 hA0elig hne
        rw [hA0fold] at hlt
        exact not_lt_of_ge hfold_le hlt
      rwa [← hA0eq]
    · intro hAun_side
      exact ⟨Aun, hAun_side, hAun_fold⟩
  have hside_iff := side_min_lt_iff_mem_of_uniqueMin p.2 hAun hminun
  have horient : (if FirstCutOnIArm f u pts i j then (1 : ℝ) else 0) =
      (if (sidePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A) <
          (sidePatterns j i).fold min ⊤ (fun A => crtPatternArrival m f u pts A)
        then 1 else 0) := by
    have hiff : Aun ∈ sidePatterns i j ↔
        (sidePatterns i j).fold min ⊤ (fun A => crtPatternArrival m f u pts A) <
          (sidePatterns j i).fold min ⊤ (fun A => crtPatternArrival m f u pts A) := by
      simpa [i, j] using hside_iff.symm
    by_cases h : FirstCutOnIArm f u pts i j
    · have hmem := hFC_iff_Aun.mp h
      rw [ite_eq_left h, ite_eq_left (hiff.mp hmem)]
    · have hnot : ¬ Aun ∈ sidePatterns i j := fun hmem => h (hFC_iff_Aun.mpr hmem)
      rw [ite_eq_right h, ite_eq_right (fun hlt => hnot (hiff.mpr hlt))]
  have hS_ne_top : separation f u pts (i.val + 1) (j.val + 1) ≠ ⊤ := by
    intro htop
    have hfold_lt : (eligiblePatterns i j).fold min ⊤
        (fun A => crtPatternArrival m f u pts A) < ⊤ := by
      simpa [hAun_fold] using hfinun
    have htop_eq : (eligiblePatterns i j).fold min ⊤
        (fun A => crtPatternArrival m f u pts A) = ⊤ := by
      rw [← hmin_eq_p, htop]
      simp [ennrealToWithTop]
    rw [htop_eq] at hfold_lt
    exact lt_irrefl ⊤ hfold_lt
  have htime : truncTop T ((eligiblePatterns i j).fold min ⊤
      (fun A => crtPatternArrival m f u pts A)) =
      min (separation f u pts (i.val + 1) (j.val + 1)).toReal T := by
    rw [← hmin_eq_p]
    exact truncTop_ennrealToWithTop_eq_min hS_ne_top T
  simp only [crtPatternRace_apply, actualRace, actualOrientation, actualTruncatedSeparation]
  simp only [i, j, f, u, pts] at horient htime ⊢
  rw [horient, htime]

/-- Almost surely, the actual first-cut race has the limiting pattern-race law. -/
theorem map_actualRace_eq_limitPatternRaceLaw
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) (T : ℝ) :
    (P : Measure Ω).map (fun ω => actualRace (e ω) (v ω) (points ω) T) =
      (limitPatternRaceLaw m T : Measure (PairIndex m → ℝ × ℝ)) := by
  calc
    (P : Measure Ω).map (fun ω => actualRace (e ω) (v ω) (points ω) T) =
        (P : Measure Ω).map (fun ω => crtPatternRace m T (e ω) (v ω) (points ω)) := by
      apply Measure.map_congr
      filter_upwards [ae_crtPatternRace_eq_actualRace hP m T] with ω hω
      funext p
      exact (hω p).symm
    _ = (limitPatternRaceLaw m T : Measure (PairIndex m → ℝ × ℝ)) :=
      map_crtPatternRace_eq_limitPatternRaceLaw hP m T


/-- Almost surely, no rain point hits the finite exceptional set: neither endpoint of the arc
nor the meet of the two root paths. -/
theorem ae_no_cutSet_arcExceptional
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (p : PairIndex m) (s : ℝ),
      Disjoint (arcExceptional (e ω) (v ω) p.1.1 p.1.2)
        (cutSet (e ω) (v ω) (points ω) s) := by
  classical
  filter_upwards [ae_rainMeasure_arcStrip_eq_sum_eligible hP m,
    ae_arcStrip_ne_top hP m, ae_marks_uncut hP] with ω hpart harcfin huncut
  intro p s
  let i := p.1.1
  let j := p.1.2
  let f := e ω
  let u := v ω
  let pts := points ω
  rw [Set.disjoint_left]
  intro z hzN hzK
  simp only [arcExceptional, Set.mem_insert_iff, Set.mem_singleton_iff] at hzN
  rcases hzN with rfl | rfl | rfl
  · exact huncut (i.val + 1) s (by simpa [f, u, pts, sampleMarks, crtMark] using hzK)
  · exact huncut (j.val + 1) s (by simpa [f, u, pts, sampleMarks, crtMark] using hzK)
  · obtain ⟨u0, hu0s, hu0atom⟩ :=
      (mem_cutSet_iff_atom f u pts s (pairMeet f u i j)).mp hzK
    obtain ⟨q, hqgt⟩ := exists_rat_gt (max s (0 : ℝ))
    have hq0 : (0 : ℚ) ≤ q := by
      have hqreal : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqgt
      exact le_of_lt (by exact_mod_cast hqreal)
    have hsq : s < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hqgt
    let t : ℝ≥0 := Real.toNNReal (q : ℝ)
    have htco : (t : ℝ) = (q : ℝ) :=
      Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq0)
    have hposMeet : 0 < rainMeasure f u pts
        (Poisson.region ({pairMeet f u i j} : Set (CRT f)) t) := by
      have hsub : ({(u0, pairMeet f u i j)} : Set (ℝ≥0 × CRT f)) ⊆
          Poisson.region ({pairMeet f u i j} : Set (CRT f)) t := by
        intro w hw
        simp only [Set.mem_singleton_iff] at hw
        subst hw
        refine ⟨⟨zero_le, ?_⟩, rfl⟩
        change (u0 : ℝ) ≤ (t : ℝ)
        rw [htco]
        linarith
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hu0atom) (measure_mono hsub)
    have hdet := rainMeasure_arcStrip_eq_meet_add_sum f u i j pts t
    have hpart_t : rainMeasure f u pts
        (arcStrip (sampleMarks f u i) (sampleMarks f u j) (t : ℝ)) =
        ∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
          (Poisson.region (crtPatternRegion f u A.1) t) := by
      rw [show (t : ℝ) = (q : ℝ) from htco]
      simpa [i, j, f, u, pts] using hpart p q hq0
    have hsum_ne_top : (∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
        (Poisson.region (crtPatternRegion f u A.1) t)) ≠ ⊤ := by
      rw [← hpart_t, htco]
      simpa [i, j, f, u, pts] using harcfin p q hq0
    have hmeet_zero : rainMeasure f u pts
        (Poisson.region ({pairMeet f u i j} : Set (CRT f)) t) = 0 := by
      apply add_eq_left_zero_of_ne_top (a := ∑ A ∈ eligiblePatterns i j, rainMeasure f u pts
        (Poisson.region (crtPatternRegion f u A.1) t))
      · exact hsum_ne_top
      · rw [add_comm]
        exact hdet.symm.trans hpart_t
    exact hposMeet.ne' hmeet_zero

/-- The actual orientation indicator equals the orientation read from the pattern race, with
the convention `1_{j ◁ i}`: the value is `1` exactly when the `i`-side wins. -/
theorem ae_actualOrientation_eq_patternOrientation
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) (T : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      actualOrientation (e ω) (v ω) (points ω) p.1.1 p.1.2 =
        (if (sidePatterns p.1.1 p.1.2).fold min ⊤
              (fun A => crtPatternArrival m (e ω) (v ω) (points ω) A) <
            (sidePatterns p.1.2 p.1.1).fold min ⊤
              (fun A => crtPatternArrival m (e ω) (v ω) (points ω) A)
          then 1 else 0) := by
  filter_upwards [ae_crtPatternRace_eq_actualRace hP m T] with ω hω p
  have h := congrArg Prod.fst (hω p)
  simpa [crtPatternRace_apply, actualRace] using h.symm

/-- The actual truncated separation time equals the time coordinate of the pattern race. -/
theorem ae_actualTruncatedSeparation_eq_patternTime
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) (T : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      actualTruncatedSeparation (e ω) (v ω) (points ω) T p.1.1 p.1.2 =
        truncTop T ((eligiblePatterns p.1.1 p.1.2).fold min ⊤
          (fun A => crtPatternArrival m (e ω) (v ω) (points ω) A)) := by
  filter_upwards [ae_crtPatternRace_eq_actualRace hP m T] with ω hω p
  have h := congrArg Prod.snd (hω p)
  simpa [crtPatternRace_apply, actualRace] using h.symm


/-- `ennrealToWithTop` sends an extended nonnegative value to `⊤` exactly when it was `⊤`. -/
private theorem ennrealToWithTop_eq_top_iff (x : ℝ≥0∞) :
    ennrealToWithTop x = ⊤ ↔ x = ⊤ := by
  by_cases hx : x = ⊤
  · simp [ennrealToWithTop, hx]
  · simp [ennrealToWithTop, hx]

/-- In particular, the first separation time is infinite exactly when no eligible pattern
first arrival is finite. -/
theorem ae_separation_eq_top_iff_min_eligible_eq_top
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ p : PairIndex m,
      separation (e ω) (v ω) (points ω) (p.1.1.val + 1) (p.1.2.val + 1) = ⊤ ↔
        (eligiblePatterns p.1.1 p.1.2).fold min ⊤
          (fun A => crtPatternArrival m (e ω) (v ω) (points ω) A) = ⊤ := by
  filter_upwards [ae_ennrealToWithTop_separation_eq_min_eligible_crtPatternArrival hP m]
    with ω hω p
  rw [← hω p, ennrealToWithTop_eq_top_iff]


end Probabilistic


end

end AdditiveCoalescentCoupling.Pattern
