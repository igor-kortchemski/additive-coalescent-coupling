/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Nodes.PoissonFirstArrival
public import AdditiveCoalescentCoupling.Nodes.OrientedSeparationsLimit
public import AdditiveCoalescentCoupling.Nodes.RootPathPattern
public import BGW.Fragmentation.BrownianMarkedCuts
public import BGW.Fragmentation.BrownianMarkedCutsAux
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawConditional
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawArcs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Probability.Kernel.Condexp

/-!
# The CRT identity for oriented separations

This module completes the CRT side of K2b on top of the sealed nodes for pattern races,
first arrivals in Poisson random measures, and the root-path length formula.

The main statements are:
* the pattern regions on the coded CRT are measurable, pairwise disjoint, and have
  skeletal length equal to the matrix pattern length;
* conditionally on the excursion and its coding-time marks, the geometric cut rain is a
  Poisson random measure with intensity Lebesgue product skeletal length;
* first arrivals on disjoint pattern regions have the independent exponential product
  law, written in `WithTop ℝ` with zero rate sent to `⊤`;
* the race of these first arrivals agrees in law with the limiting pattern race.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal BigOperators Classical

namespace AdditiveCoalescentCoupling.Pattern

noncomputable section

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.ContinuumTrees.Coding
open BGW.Combinatorics.CayleyPairDistance
open BGW.Fragmentation BGW.Fragmentation.BrownianCutDistanceLaw BGW.Probability
open BGW.MetricMeasure

/-! ## 1. Pattern regions on the coded CRT -/

/-- The region of the coded CRT on which the set of root paths containing a point is exactly `A`. -/
def crtPatternRegion {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (A : Finset (Fin m)) : Set (CRT e) :=
  {z | rootPathPattern (crtRoot e) (fun i : Fin m => crtMark e v (i.val + 1)) z = A}

/-- Pattern regions are measurable. -/
theorem measurableSet_crtPatternRegion {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (A : Finset (Fin m)) : MeasurableSet (crtPatternRegion e v A) := by
  classical
  have hseg : ∀ i : Fin m,
      MeasurableSet (RealTree.segment (crtRoot e) (crtMark e v (i.val + 1))) :=
    fun i => RealTree.measurableSet_segment _ _
  have hset : crtPatternRegion e v A =
      (⋂ i ∈ A, RealTree.segment (crtRoot e) (crtMark e v (i.val + 1))) ∩
        (⋂ j ∈ Finset.univ.filter (fun j : Fin m => j ∉ A),
          (RealTree.segment (crtRoot e) (crtMark e v (j.val + 1)))ᶜ) := by
    ext z
    simp only [crtPatternRegion, mem_ofPred_eq, rootPathPattern, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter₂, Set.mem_compl_iff,
      Finset.ext_iff]
    constructor
    · intro h
      refine ⟨fun i hi => (h i).mpr hi, ?_⟩
      intro j hj hz
      exact hj ((h j).mp hz)
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ A
      · exact Iff.intro (fun _ => hi) (fun _ => h1 i hi)
      · exact Iff.intro (fun hz => (h2 i hi hz).elim) (fun hz => (hi hz).elim)
  rw [hset]
  exact (Finset.measurableSet_biInter A (fun i _ => hseg i)).inter
    (Finset.measurableSet_biInter _ (fun j _ => (hseg j).compl))

/-- Pattern regions of distinct finite patterns are disjoint. -/
theorem disjoint_crtPatternRegion {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    {A B : Finset (Fin m)} (hAB : A ≠ B) :
    Disjoint (crtPatternRegion e v A) (crtPatternRegion e v B) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  exact hAB (by simpa [crtPatternRegion] using hzA.symm.trans hzB)

/-- Distinct nonempty pattern regions are disjoint. -/
theorem pairwise_disjoint_crtPatternRegion {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) :
    Pairwise (fun A B : NonemptyPattern m =>
      Disjoint (crtPatternRegion e v A.1) (crtPatternRegion e v B.1)) := by
  intro A B hAB
  exact disjoint_crtPatternRegion e v (fun h => hAB (Subtype.ext h))

/-- The K1 bridge for the coded CRT: the length of a pattern region is the matrix pattern
length of the rooted input matrix of the marks. -/
theorem lengthMeasure_crtPatternRegion {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (A : Finset (Fin m)) (hA : A.Nonempty) {a : Fin m} (ha : a ∈ A) :
    RealTree.lengthMeasure (CRT e) (crtPatternRegion e v A) =
      ENNReal.ofReal (rootPathPatternLength (brownianRootedInputMatrix m e v) A a) := by
  rw [brownianRootedInputMatrix_eq_rootedDistanceMatrix]
  have h4 := Coding.fourPoint (codedExcursion e)
  have hseg : ∀ a b : CRT e, ∃ γ : ℝ → CRT e, IsSegment a b γ :=
    fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  exact rootPathPattern_length_realTree h4 hseg (crtRoot e)
    (fun i : Fin m => crtMark e v (i.val + 1)) A hA ha

/-- The K1 bridge for nonempty patterns, in the form used by the pattern race. -/
theorem lengthMeasure_crtPatternRegion_nonempty {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (A : NonemptyPattern m) :
    RealTree.lengthMeasure (CRT e) (crtPatternRegion e v A.1) =
      ENNReal.ofReal (patternLength (brownianRootedInputMatrix m e v) A) := by
  unfold patternLength
  exact lengthMeasure_crtPatternRegion e v A.1 A.2 A.2.choose_spec

/-! ## 2. The conditional Poisson random measure -/

/-- Conditionally on the excursion and its coding-time marks, the geometric Brownian cut rain is
a Poisson random measure with intensity Lebesgue product skeletal length. -/
theorem ae_sourceKernel_geometricRain_isPoissonRandomMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      IsPoissonRandomMeasure (sourceKernel P e v ω)
        (fun ω' => geometricRainMeasure
          (Coding.fourPoint (codedExcursion (e ω)))
          (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
          (codedMarks (e ω) (v ω)) (points ω'))
        (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT (e ω)))) := by
  exact conditional_brownianGeometricRain_isPoissonRandomMeasure
    (P : Measure Ω) e v hP.measurable_excursion hP.measurable_times hP.excursion_law
    hP.time_law hP.independent_excursion_times points ξ
    (fun q => hP.measurable_points q) hP.poisson_slabs hP.representation
    hP.independent_slabs hP.independent_marks_slabs


/-! ## 3. First arrivals and the pattern race on a Poisson random measure -/

/-- First arrival of a deterministic point measure in a measurable region. -/
noncomputable def firstArrivalOfMeasure {X : Type*} [MeasurableSpace X]
    (ξ : Measure (ℝ≥0 × X)) (A : Set X) : ℝ≥0∞ :=
  AdditiveCoalescentCoupling.Poisson.firstArrival (fun _ : Unit => ξ) A ()

/-- The fixed-measure first arrival agrees with the Poisson-node first arrival. -/
@[simp] theorem firstArrivalOfMeasure_apply {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ξ : Ω → Measure (ℝ≥0 × X)) (A : Set X) (ω : Ω) :
    firstArrivalOfMeasure (ξ ω) A = AdditiveCoalescentCoupling.Poisson.firstArrival ξ A ω := rfl

/-- Convert an extended nonnegative arrival time to `WithTop ℝ`, preserving `⊤`. -/
noncomputable def ennrealToWithTop (x : ℝ≥0∞) : WithTop ℝ :=
  if x = ⊤ then ⊤ else ((x.toReal : ℝ) : WithTop ℝ)

@[simp] theorem ennrealToWithTop_top : ennrealToWithTop (⊤ : ℝ≥0∞) = ⊤ := by
  simp [ennrealToWithTop]

theorem ennrealToWithTop_eq_coe {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ennrealToWithTop x = ((x.toReal : ℝ) : WithTop ℝ) := by
  simp [ennrealToWithTop, hx]

@[simp] theorem ennrealToWithTop_ofReal {x : ℝ} (hx : 0 ≤ x) :
    ennrealToWithTop (ENNReal.ofReal x) = (x : WithTop ℝ) := by
  rw [ennrealToWithTop_eq_coe ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

@[simp] theorem ennrealToWithTop_coe_nnreal (x : ℝ≥0) :
    ennrealToWithTop (x : ℝ≥0∞) = ((x : ℝ) : WithTop ℝ) := by
  rw [ennrealToWithTop_eq_coe ENNReal.coe_ne_top]
  congr 1

theorem measurable_ennrealToWithTop : Measurable ennrealToWithTop := by
  unfold ennrealToWithTop
  exact Measurable.ite (measurableSet_singleton (⊤ : ℝ≥0∞)) measurable_const
    (WithTop.measurable_coe.comp ENNReal.measurable_toReal)

/-- Per-pattern separation time in `WithTop ℝ` read from the first arrival in the region.
A nonpositive rate is sent to `⊤`. -/
noncomputable def arrivalSeparation {X : Type*} [MeasurableSpace X] {m : ℕ}
    (ξ : Measure (ℝ≥0 × X)) (region : NonemptyPattern m → Set X)
    (lam : NonemptyPattern m → ℝ) (A : NonemptyPattern m) : WithTop ℝ :=
  if 0 < lam A then ennrealToWithTop (firstArrivalOfMeasure ξ (region A)) else ⊤

/-- Law of a positive-rate first arrival converted to `WithTop ℝ`. -/
theorem map_ennrealToWithTop_firstArrival {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × X)} {μ : Measure X} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : Set X} (hA : MeasurableSet A) (hfin : μ A < ⊤) (hr : 0 < (μ A).toReal) :
    P.map (fun ω => ennrealToWithTop (firstArrivalOfMeasure (ξ ω) A)) =
      (expMeasure (μ A).toReal).map (fun x : ℝ => (x : WithTop ℝ)) := by
  have hfirst := AdditiveCoalescentCoupling.Poisson.map_firstArrival hξ hA hfin hr
  calc
    P.map (fun ω => ennrealToWithTop (firstArrivalOfMeasure (ξ ω) A)) =
        (P.map (fun ω => AdditiveCoalescentCoupling.Poisson.firstArrival ξ A ω)).map
          ennrealToWithTop := by
      rw [Measure.map_map measurable_ennrealToWithTop
        (AdditiveCoalescentCoupling.Poisson.measurable_firstArrival hξ.measurable hA)]
      rfl
    _ = ((expMeasure (μ A).toReal).map ENNReal.ofReal).map ennrealToWithTop := by rw [hfirst]
    _ = (expMeasure (μ A).toReal).map (ennrealToWithTop ∘ ENNReal.ofReal) := by
      rw [Measure.map_map measurable_ennrealToWithTop ENNReal.measurable_ofReal]
    _ = (expMeasure (μ A).toReal).map (fun x : ℝ => (x : WithTop ℝ)) := by
      apply Measure.map_congr
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg hr] with x hx
      exact ennrealToWithTop_ofReal hx

/-- Joint law of first arrivals on disjoint measurable regions, in `WithTop ℝ`.
A nonpositive rate is sent to `⊤`. -/
theorem map_arrivalSeparation_eq_pi {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {m : ℕ} {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × X)} {μ : Measure X} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {region : NonemptyPattern m → Set X} (hmeas : ∀ A, MeasurableSet (region A))
    (hfin : ∀ A, μ (region A) < ⊤)
    (hdisj : Pairwise (fun A B : NonemptyPattern m => Disjoint (region A) (region B)))
    (lam : NonemptyPattern m → ℝ) (hlam : ∀ A, 0 ≤ lam A)
    (hμ : ∀ A, μ (region A) = ENNReal.ofReal (lam A)) :
    P.map (fun ω A => arrivalSeparation (ξ ω) region lam A) =
      Measure.pi (fun A =>
        if 0 < lam A then (expMeasure (lam A)).map (fun x : ℝ => (x : WithTop ℝ))
        else Measure.dirac ⊤) := by
  classical
  let nodeProbability : IsProbabilityMeasure P :=
    AdditiveCoalescentCoupling.Poisson.isProbabilityMeasure hξ
  let g : ∀ A : NonemptyPattern m, ℝ≥0∞ → WithTop ℝ := fun A =>
    if 0 < lam A then ennrealToWithTop else fun _ => ⊤
  have hg : ∀ A, Measurable (g A) := by
    intro A
    by_cases h : 0 < lam A
    · simp only [g, ite_eq_left h]
      exact measurable_ennrealToWithTop
    · simp only [g, ite_eq_right h]
      exact measurable_const
  have hfirst : iIndepFun (fun A ω =>
      AdditiveCoalescentCoupling.Poisson.firstArrival ξ (region A) ω) P :=
    AdditiveCoalescentCoupling.Poisson.iIndepFun_firstArrival hξ hmeas hfin hdisj
  have hi : iIndepFun (fun A ω => g A
      (AdditiveCoalescentCoupling.Poisson.firstArrival ξ (region A) ω)) P :=
    hfirst.comp g hg
  have hmeasY (A) : Measurable (fun ω => g A
      (AdditiveCoalescentCoupling.Poisson.firstArrival ξ (region A) ω)) :=
    (hg A).comp (AdditiveCoalescentCoupling.Poisson.measurable_firstArrival hξ.measurable (hmeas A))
  have hlaw := hi.map_fun_eq_pi_map (fun A => (hmeasY A).aemeasurable)
  have hfun : (fun ω A => arrivalSeparation (ξ ω) region lam A) =
      fun ω A => g A (AdditiveCoalescentCoupling.Poisson.firstArrival ξ (region A) ω) := by
    funext ω A
    by_cases h : 0 < lam A <;> simp [arrivalSeparation, g, h]
  rw [hfun, hlaw]
  congr 1
  funext A
  by_cases h : 0 < lam A
  · have hμA : μ (region A) = ENNReal.ofReal (lam A) := hμ A
    have hfinA : μ (region A) < ⊤ := hfin A
    have hr : 0 < (μ (region A)).toReal := by
      rw [hμA, ENNReal.toReal_ofReal (hlam A)]
      exact h
    have hsingle := map_ennrealToWithTop_firstArrival hξ (hmeas A) hfinA hr
    have hto : (μ (region A)).toReal = lam A := by
      rw [hμA, ENNReal.toReal_ofReal (hlam A)]
    have hgA : g A = ennrealToWithTop := by simp [g, h]
    simp only [hgA, ite_eq_left h]
    rw [← hto]
    exact hsingle
  · have hgA : g A = fun _ : ℝ≥0∞ => ⊤ := by simp [g, h]
    simp only [hgA, ite_eq_right h]
    rw [Measure.map_const, measure_univ, one_smul]


/-! ### Measurability and laws of the pattern race -/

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
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, Measure.real_def,
    Measure.real_def, Measure.map_apply hmeas measurableSet_Iic, hset,
    ← Measure.real_def, ← Measure.real_def, ← ProbabilityTheory.cdf_eq_real,
    ← ProbabilityTheory.cdf_eq_real, cdf_expMeasure_eq one_pos, cdf_expMeasure_eq hr]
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

/-- Joint measurability of `raceOfMin T` on `WithTop ℝ`-valued pattern clocks. -/
theorem measurable_raceOfMin {m : ℕ} (T : ℝ) :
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

/-- Measurability of `sepFromInv lam` as a map into `WithTop ℝ`-valued pattern clocks. -/
theorem measurable_sepFromInv {m : ℕ} (lam : NonemptyPattern m → ℝ) :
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

/-- The law of `sepFromInv lam` for unit exponential clocks is the product of the
scaled exponential laws, with nonpositive rates sent to `⊤`. -/
theorem map_sepFromInv_eq_pi {m : ℕ} (lam : NonemptyPattern m → ℝ)
    (_hlam : ∀ A, 0 ≤ lam A) :
    (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map (sepFromInv lam) =
      Measure.pi (fun A : NonemptyPattern m =>
        if 0 < lam A then (expMeasure (lam A)).map (fun x : ℝ => (x : WithTop ℝ))
        else Measure.dirac ⊤) := by
  classical
  let ν : NonemptyPattern m → Measure (WithTop ℝ) := fun A =>
    if 0 < lam A then (expMeasure (lam A)).map (fun x : ℝ => (x : WithTop ℝ))
    else Measure.dirac ⊤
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
      simp [ν, hA]
    change Measure.map (g A) (expMeasure (1 : ℝ)) = ν A
    rw [hνA]
    have hfun : g A = (fun x : ℝ => (x : WithTop ℝ)) ∘ (fun t : ℝ => t / lam A) := by
      funext t; simp [g, hA]
    have hmeas_div : Measurable (fun t : ℝ => t / lam A) := by fun_prop
    rw [hfun, ← Measure.map_map WithTop.measurable_coe hmeas_div, map_div_expMeasure_one hA]
  · have hνA : ν A = Measure.dirac ⊤ := by
      simp [ν, hA]
    change Measure.map (g A) (expMeasure (1 : ℝ)) = ν A
    rw [hνA]
    have hfun : g A = fun _ : ℝ => (⊤ : WithTop ℝ) := by
      funext t; simp [g, hA]
    rw [hfun]
    have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    rw [Measure.map_const]
    have : (expMeasure (1 : ℝ)) Set.univ = 1 := measure_univ
    rw [this, one_smul]

private theorem ae_pos_expLaw (m : ℕ) :
    ∀ᵐ E ∂(expLaw m : Measure (NonemptyPattern m → ℝ)), ∀ A, 0 < E A := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  change ∀ᵐ E ∂(Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))), ∀ A, 0 < E A
  exact BGW.Probability.ae_forall_pos_of_exponential
    (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)))
    (fun (A : NonemptyPattern m) (E : NonemptyPattern m → ℝ) => E A) (fun _ => (1 : ℝ))
    (fun A => measurable_pi_apply A)
    (fun A => (measurePreserving_eval
      (fun _ : NonemptyPattern m => expMeasure (1 : ℝ)) A).map_eq)

/-- The pattern race computed from first arrivals in disjoint regions has the same law as
the race of independent unit exponential clocks divided by the rates. -/
theorem map_raceOfMin_arrivalSeparation_eq_expLaw {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {m : ℕ} {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × X)}
    {μ : Measure X} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {region : NonemptyPattern m → Set X} (hmeas : ∀ A, MeasurableSet (region A))
    (hfin : ∀ A, μ (region A) < ⊤)
    (hdisj : Pairwise (fun A B : NonemptyPattern m => Disjoint (region A) (region B)))
    (lam : NonemptyPattern m → ℝ) (hlam : ∀ A, 0 ≤ lam A)
    (hμ : ∀ A, μ (region A) = ENNReal.ofReal (lam A)) (T : ℝ) :
    P.map (fun ω => raceOfMin T (fun A => arrivalSeparation (ξ ω) region lam A)) =
      ((expLaw m : Measure (NonemptyPattern m → ℝ))).map (fun E => patternRace T lam E) := by
  classical
  have hlaw := map_arrivalSeparation_eq_pi hξ hmeas hfin hdisj lam hlam hμ
  have hvec : Measurable (fun ω A => arrivalSeparation (ξ ω) region lam A) := by
    refine measurable_pi_iff.mpr (fun A => ?_)
    unfold arrivalSeparation
    by_cases h : 0 < lam A
    · simp only [ite_eq_left h]
      exact measurable_ennrealToWithTop.comp
        (AdditiveCoalescentCoupling.Poisson.measurable_firstArrival hξ.measurable (hmeas A))
    · simp only [ite_eq_right h]
      exact measurable_const
  calc
    P.map (fun ω => raceOfMin T (fun A => arrivalSeparation (ξ ω) region lam A)) =
        (P.map (fun ω A => arrivalSeparation (ξ ω) region lam A)).map (raceOfMin T) := by
      rw [Measure.map_map (measurable_raceOfMin T) hvec]
      rfl
    _ = (Measure.pi (fun A : NonemptyPattern m =>
          if 0 < lam A then (expMeasure (lam A)).map (fun x : ℝ => (x : WithTop ℝ))
          else Measure.dirac ⊤)).map (raceOfMin T) := by rw [hlaw]
    _ = ((Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
          (sepFromInv lam)).map (raceOfMin T) := by rw [map_sepFromInv_eq_pi lam hlam]
    _ = (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
          (fun E => raceOfMin T (sepFromInv lam E)) := by
      rw [Measure.map_map (measurable_raceOfMin T) (measurable_sepFromInv lam)]
      rfl
    _ = (Measure.pi (fun _ : NonemptyPattern m => expMeasure (1 : ℝ))).map
          (fun E => patternRace T lam E) := by
      apply Measure.map_congr
      filter_upwards [ae_pos_expLaw m] with E hE
      exact (patternRace_eq_raceOfMin T lam E hlam hE).symm
    _ = ((expLaw m : Measure (NonemptyPattern m → ℝ))).map (fun E => patternRace T lam E) := rfl


/-! ## 4. The CRT race from first arrivals -/

/-- Per-pattern first-arrival separation time on the coded CRT. -/
noncomputable def crtPatternArrival (m : ℕ) (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) (A : NonemptyPattern m) : WithTop ℝ :=
  arrivalSeparation (rainMeasure e v points)
    (fun B : NonemptyPattern m => crtPatternRegion e v B.1)
    (patternLengthFamily (brownianRootedInputMatrix m e v)) A

/-- The oriented separation race computed from first arrivals in the CRT pattern regions. -/
noncomputable def crtPatternRace (m : ℕ) (T : ℝ) (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) : PairIndex m → ℝ × ℝ :=
  raceOfMin T (crtPatternArrival m e v points)

/-- Conditional on a fixed coded CRT, the race of first arrivals in the pattern regions has
the law of `patternRace` with lengths read from the rooted input matrix. -/
theorem map_crtPatternRace_fixed_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (e : C(I, ℝ)) (v : ℕ → I) (T : ℝ) {K : Measure Ω}
    {points : Ω → RainSlab → FiniteSlab}
    (hprm : IsPoissonRandomMeasure K
      (fun ω => geometricRainMeasure
        (Coding.fourPoint (codedExcursion e))
        (fun a b => (Coding.isRealTree (codedExcursion e) a b).1)
        (codedMarks e v) (points ω))
      (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT e)))) :
    K.map (fun ω => crtPatternRace m T e v (points ω)) =
      ((expLaw m : Measure (NonemptyPattern m → ℝ))).map
        (fun E => patternRace T (patternLengthFamily (brownianRootedInputMatrix m e v)) E) := by
  have : SigmaFinite (RealTree.lengthMeasure (CRT e)) :=
    RealTree.sigmaFinite_lengthMeasure (Coding.fourPoint (codedExcursion e))
      (fun a b => (Coding.isRealTree (codedExcursion e) a b).1)
  let lam : NonemptyPattern m → ℝ :=
    patternLengthFamily (brownianRootedInputMatrix m e v)
  have hmeas : ∀ A : NonemptyPattern m,
      MeasurableSet ((fun B : NonemptyPattern m => crtPatternRegion e v B.1) A) :=
    fun A => measurableSet_crtPatternRegion e v A.1
  have hfin : ∀ A : NonemptyPattern m,
      RealTree.lengthMeasure (CRT e) (crtPatternRegion e v A.1) < ⊤ := by
    intro A
    rw [lengthMeasure_crtPatternRegion_nonempty]
    exact ENNReal.ofReal_lt_top
  have hdisj : Pairwise (fun A B : NonemptyPattern m =>
      Disjoint ((fun C : NonemptyPattern m => crtPatternRegion e v C.1) A)
        ((fun C : NonemptyPattern m => crtPatternRegion e v C.1) B)) :=
    pairwise_disjoint_crtPatternRegion e v
  have hlam : ∀ A : NonemptyPattern m, 0 ≤ lam A :=
    fun A => patternLength_nonneg (brownianRootedInputMatrix m e v) A
  have hμ : ∀ A : NonemptyPattern m,
      RealTree.lengthMeasure (CRT e) ((fun B : NonemptyPattern m => crtPatternRegion e v B.1) A) =
        ENNReal.ofReal (lam A) := by
    intro A
    exact lengthMeasure_crtPatternRegion_nonempty e v A
  change K.map (fun ω => raceOfMin T
    (fun A => arrivalSeparation (rainMeasure e v (points ω))
      (fun B : NonemptyPattern m => crtPatternRegion e v B.1) lam A)) = _
  exact map_raceOfMin_arrivalSeparation_eq_expLaw hprm hmeas hfin hdisj lam hlam hμ T

/-- Almost surely under a Brownian cut-rain source, the conditional law of the oriented
separation race given the excursion and marks is the limiting pattern race. -/
theorem ae_sourceKernel_crtPatternRace_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) (T : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (sourceKernel P e v ω).map
          (fun ω' => crtPatternRace m T (e ω') (v ω') (points ω')) =
        ((expLaw m : Measure (NonemptyPattern m → ℝ))).map
          (fun E => patternRace T
            (patternLengthFamily (brownianRootedInputMatrix m (e ω) (v ω))) E) := by
  have hprm := ae_sourceKernel_geometricRain_isPoissonRandomMeasure hP
  have hfib := BGW.Fragmentation.MarkedPoissonCuts.ae_condExpKernel_comap_eq
    (P : Measure Ω) (Z := fun ω => (e ω, v ω))
    (hP.measurable_excursion.prodMk hP.measurable_times)
  filter_upwards [hprm, hfib] with ω0 hprm0 hfib0
  have hmap : (sourceKernel P e v ω0).map
      (fun ω' => crtPatternRace m T (e ω') (v ω') (points ω')) =
      (sourceKernel P e v ω0).map
      (fun ω' => crtPatternRace m T (e ω0) (v ω0) (points ω')) := by
    apply Measure.map_congr
    filter_upwards [hfib0] with ω' hω'
    obtain ⟨he, hv⟩ := Prod.mk.inj hω'
    rw [he, hv]
  rw [hmap]
  exact map_crtPatternRace_fixed_eq (e ω0) (v ω0) T hprm0


/-! ## 5. Measurability of the source race -/

private theorem localDistOfMemSegment {X : Type*} [MetricSpace X] (h4 : FourPoint X) {a b c y : X}
    (hc : c ∈ segment a b) :
    dist c y = dist a c + dist a y - 2 * min (dist a c) (Metric.gromovProduct a b y) := by
  rw [mem_segment_iff] at hc
  have h := h4 c y a b
  rw [dist_comm c a, dist_comm y b, dist_comm y a] at h
  by_cases hg : dist a c ≤ Metric.gromovProduct a b y
  · rw [min_eq_left hg]
    have hmax : max (dist a c + dist b y) (dist c b + dist a y) = dist c b + dist a y := by
      apply max_eq_right
      simp only [Metric.gromovProduct_eq] at hg
      linarith [hc]
    rw [hmax] at h
    have ht := dist_triangle a c y
    linarith
  · have hg' : Metric.gromovProduct a b y ≤ dist a c := le_of_not_ge hg
    rw [min_eq_right hg']
    simp only [Metric.gromovProduct_eq]
    have hmax : max (dist a c + dist b y) (dist c b + dist a y) = dist a c + dist b y := by
      apply max_eq_left
      simp only [Metric.gromovProduct_eq] at hg'
      linarith [hc]
    rw [hmax] at h
    have ht := dist_triangle b c y
    rw [dist_comm b c] at ht
    linarith

private theorem localRealizedMemRootSegment (e : C(I, ℝ)) (v : ℕ → I) (k : ℕ)
    {u : ℝ} (hu : 0 < u ∧ u < codedStickLengths e v k) :
    let x := codedMarks e v
    realizedCutPoint (Coding.fourPoint (codedExcursion e))
      (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) x k u ∈
      segment (x (k + 1)) (x 0) := by
  let x := codedMarks e v
  let h4 := Coding.fourPoint (codedExcursion e)
  let hseg := fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  let w : Fin (k + 2) → CRT e := fun i => x i
  let p := spanProjection h4 hseg (prefixSample w (Fin.last k)) (x (k + 1))
  let c := realizedCutPoint h4 hseg x k u
  have hroot : x 0 ∈ span (prefixSample w (Fin.last k)) :=
    sample_mem_span (prefixSample w (Fin.last k)) 0
  have hgate := dist_eq_dist_spanProjection_add_dist h4 hseg
    (prefixSample w (Fin.last k)) (x (k + 1)) hroot
  have hc : c ∈ segment p (x (k + 1)) :=
    (realizedCutPoint_mem_segment h4 hseg x k hu).1
  rw [mem_segment_iff] at hc ⊢
  change dist (x (k + 1)) (x 0) = dist (x (k + 1)) p + dist p (x 0) at hgate
  change dist (x (k + 1)) c + dist c (x 0) = dist (x (k + 1)) (x 0)
  rw [dist_comm p (x (k + 1))] at hc
  rw [dist_comm c (x (k + 1))] at hc
  have h := dist_triangle c p (x 0)
  rw [dist_comm c p] at h
  exact le_antisymm (by linarith) (dist_triangle _ _ _)

private def localRadialDist (e : C(I, ℝ)) (v : ℕ → I) (k : ℕ) (u : ℝ)
    (b : I) : ℝ :=
  let d := Coding.codingDist (codedExcursion e)
  let a := markTime v (k + 1)
  u + d a b - 2 * min u ((d a (markTime v 0) + d a b - d (markTime v 0) b) / 2)

private theorem localRadialDist_eq (e : C(I, ℝ)) (v : ℕ → I) (k : ℕ) (u : ℝ)
    (b : I) (hu : 0 < u ∧ u < codedStickLengths e v k) :
    localRadialDist e v k u b =
      dist (realizedCutPoint (Coding.fourPoint (codedExcursion e))
        (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) (codedMarks e v) k u)
        (Coding.projection (codedExcursion e) b) := by
  let h4 := Coding.fourPoint (codedExcursion e)
  let hseg := fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  let x := codedMarks e v
  rw [localDistOfMemSegment h4 (localRealizedMemRootSegment e v k hu),
    (realizedCutPoint_mem_segment h4 hseg x k hu).2, Metric.gromovProduct_eq]
  simp only [localRadialDist, ← Coding.dist_projection, projection_markTime]

private theorem measurable_localCodingDistance {A : Type*} [MeasurableSpace A]
    {e : A → C(I, ℝ)} {a b : A → I}
    (he : Measurable e) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => Coding.codingDist (codedExcursion (e z)) (a z) (b z)) :=
  BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    (((continuous_const_smul (2 : ℝ)).measurable.comp he).prodMk (ha.prodMk hb))

private theorem measurable_localRadialDist {A : Type*} [MeasurableSpace A]
    {e : A → C(I, ℝ)} {v : A → ℕ → I} {u : A → ℝ} {b : A → I}
    (he : Measurable e) (hv : Measurable v) (hu : Measurable u) (hb : Measurable b) (k : ℕ) :
    Measurable (fun z => localRadialDist (e z) (v z) k (u z) (b z)) := by
  have ha := (measurable_markTime (k + 1)).comp hv
  have hr := (measurable_markTime 0).comp hv
  have hab := measurable_localCodingDistance he ha hb
  have har := measurable_localCodingDistance he ha hr
  have hrb := measurable_localCodingDistance he hr hb
  exact (hu.add hab).sub (measurable_const.mul (hu.min
    (((har.add hab).sub hrb).div_const 2)))

/-- Tests whether a realized slab atom is valid, lies in the time slab and has pattern `A`. -/
private def localPatternTest {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I) (A : Finset (Fin m))
    (s : ℝ) (q : RainSlab) (p : ℝ≥0 × ℝ) : Prop :=
  let u := (q.2.2 : ℝ) + p.2
  (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ 0 < u ∧ u < codedStickLengths e v q.1) ∧
  ((q.2.1 : ℝ) + (p.1 : ℝ) ≤ s ∧
    ∀ i : Fin m,
      (localRadialDist e v q.1 u (markTime v 0) +
          localRadialDist e v q.1 u (markTime v (i.val + 1)) =
        Coding.codingDist (codedExcursion e) (markTime v 0) (markTime v (i.val + 1))) ↔
        i ∈ A)

private theorem measurableSet_localPatternTest {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {A : Finset (Fin m)} {s : Ω → ℝ}
    {p : Ω → ℝ≥0 × ℝ} (he : Measurable e) (hv : Measurable v)
    (hs : Measurable s) (hp : Measurable p) (q : RainSlab) :
    MeasurableSet {z | localPatternTest (e z) (v z) A (s z) q (p z)} := by
  have hℓ := (measurable_pi_apply q.1).comp (measurable_codedStickLengths.comp (he.prodMk hv))
  have hu : Measurable fun z => (q.2.2 : ℝ) + (p z).2 :=
    measurable_const.add hp.snd
  have hvalid : MeasurableSet {z | 0 < (p z).1 ∧ (p z).1 ≤ 1 ∧ 0 < (p z).2 ∧
      (p z).2 < 1 ∧ 0 < (q.2.2 : ℝ) + (p z).2 ∧
      (q.2.2 : ℝ) + (p z).2 < codedStickLengths (e z) (v z) q.1} :=
    (measurableSet_lt measurable_const hp.fst).inter <|
      (measurableSet_le hp.fst measurable_const).inter <|
      (measurableSet_lt measurable_const hp.snd).inter <|
      (measurableSet_lt hp.snd measurable_const).inter <|
      (measurableSet_lt measurable_const hu).inter (measurableSet_lt hu hℓ)
  have htime : MeasurableSet {z | (q.2.1 : ℝ) + ((p z).1 : ℝ) ≤ s z} :=
    measurableSet_le (measurable_const.add hp.fst.coe_nnreal_real) hs
  have hpat : MeasurableSet {z | ∀ i : Fin m,
      (localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2) (markTime (v z) 0) +
          localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2)
            (markTime (v z) (i.val + 1)) =
        Coding.codingDist (codedExcursion (e z)) (markTime (v z) 0)
          (markTime (v z) (i.val + 1))) ↔ i ∈ A} := by
    have hpat_eq : {z | ∀ i : Fin m,
        (localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2) (markTime (v z) 0) +
            localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2)
              (markTime (v z) (i.val + 1)) =
          Coding.codingDist (codedExcursion (e z)) (markTime (v z) 0)
            (markTime (v z) (i.val + 1))) ↔ i ∈ A} =
        ⋂ i ∈ (Finset.univ : Finset (Fin m)), {z |
          (localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2) (markTime (v z) 0) +
              localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2)
                (markTime (v z) (i.val + 1)) =
            Coding.codingDist (codedExcursion (e z)) (markTime (v z) 0)
              (markTime (v z) (i.val + 1))) ↔ i ∈ A} := by
      ext z
      simp
    rw [hpat_eq]
    refine Finset.measurableSet_biInter (Finset.univ : Finset (Fin m)) (fun i _ => ?_)
    have h0 := measurable_localRadialDist he hv hu ((measurable_markTime 0).comp hv) q.1
    have hi := measurable_localRadialDist he hv hu
      ((measurable_markTime (i.val + 1)).comp hv) q.1
    have hcd := measurable_localCodingDistance he ((measurable_markTime 0).comp hv)
      ((measurable_markTime (i.val + 1)).comp hv)
    let P : Ω → Prop := fun z =>
      localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2) (markTime (v z) 0) +
          localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2)
            (markTime (v z) (i.val + 1)) =
        Coding.codingDist (codedExcursion (e z)) (markTime (v z) 0)
          (markTime (v z) (i.val + 1))
    have hP : MeasurableSet {z | P z} := by
      dsimp only [P]
      simpa only [Pi.add_apply, Function.comp_def] using measurableSet_eq_fun (h0.add hi) hcd
    by_cases hiA : i ∈ A
    · convert hP using 1
      ext z
      simp [P, hiA]
    · have hPc : MeasurableSet {z | ¬ P z} := by
        simpa only [P, Set.compl_ofPred] using hP.compl
      convert hPc using 1
      ext z
      simp [P, hiA]
  have hset : {z | localPatternTest (e z) (v z) A (s z) q (p z)} =
      {z | 0 < (p z).1 ∧ (p z).1 ≤ 1 ∧ 0 < (p z).2 ∧
        (p z).2 < 1 ∧ 0 < (q.2.2 : ℝ) + (p z).2 ∧
        (q.2.2 : ℝ) + (p z).2 < codedStickLengths (e z) (v z) q.1} ∩
      ({z | (q.2.1 : ℝ) + ((p z).1 : ℝ) ≤ s z} ∩
        {z | ∀ i : Fin m,
          (localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2) (markTime (v z) 0) +
              localRadialDist (e z) (v z) q.1 ((q.2.2 : ℝ) + (p z).2)
                (markTime (v z) (i.val + 1)) =
            Coding.codingDist (codedExcursion (e z)) (markTime (v z) 0)
              (markTime (v z) (i.val + 1))) ↔ i ∈ A}) := by
    ext z
    simp only [localPatternTest, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hset]
  exact hvalid.inter (htime.inter hpat)

private theorem localMemSegment_iff {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (k : ℕ) {u : ℝ} (hu : 0 < u ∧ u < codedStickLengths e v k) (i : Fin m) :
    (localRadialDist e v k u (markTime v 0) +
        localRadialDist e v k u (markTime v (i.val + 1)) =
      Coding.codingDist (codedExcursion e) (markTime v 0) (markTime v (i.val + 1))) ↔
    realizedCutPoint (Coding.fourPoint (codedExcursion e))
        (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) (codedMarks e v) k u ∈
      RealTree.segment (crtRoot e) (crtMark e v (i.val + 1)) := by
  let z := realizedCutPoint (Coding.fourPoint (codedExcursion e))
    (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) (codedMarks e v) k u
  rw [localRadialDist_eq e v k u (markTime v 0) hu,
    localRadialDist_eq e v k u (markTime v (i.val + 1)) hu,
    RealTree.mem_segment_iff,
    ← Coding.dist_projection (codedExcursion e) (markTime v 0) (markTime v (i.val + 1))]
  simp only [projection_markTime]
  change dist z (codedMarks e v 0) + dist z (codedMarks e v (i.val + 1)) =
      dist (codedMarks e v 0) (codedMarks e v (i.val + 1)) ↔
    dist (codedMarks e v 0) z + dist z (codedMarks e v (i.val + 1)) =
      dist (codedMarks e v 0) (codedMarks e v (i.val + 1))
  rw [dist_comm z (codedMarks e v 0)]


private theorem patternRegionCount_eq_sum {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) (A : Finset (Fin m)) (s : ℝ≥0) :
    geometricRainMeasure (Coding.fourPoint (codedExcursion e))
      (fun a b => (Coding.isRealTree (codedExcursion e) a b).1)
      (codedMarks e v) points
      (AdditiveCoalescentCoupling.Poisson.region (crtPatternRegion e v A) s) =
    ∑' q, ∑ j : Fin (points q).1,
      if localPatternTest e v A (s : ℝ) q ((points q).2 j) then (1 : ℝ≥0∞) else 0 := by
  classical
  let h4 := Coding.fourPoint (codedExcursion e)
  let hseg := fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  rw [geometricRainMeasure_apply h4 hseg (codedMarks e v) points _
    (AdditiveCoalescentCoupling.Poisson.measurableSet_region
      (measurableSet_crtPatternRegion e v A) s)]
  refine tsum_congr fun q => Finset.sum_congr rfl fun j _ => ?_
  generalize (points q).2 j = p
  by_cases hp : 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
      0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < codedStickLengths e v q.1
  · have hu : 0 < (q.2.2 : ℝ) + p.2 ∧
        (q.2.2 : ℝ) + p.2 < codedStickLengths e v q.1 := ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    have hp' : 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
        0 < (q.2.2 : ℝ) + p.2 ∧
        (q.2.2 : ℝ) + p.2 < sampledStickSequence (codedMarks e v) q.1 := hp
    rw [ite_eq_left hp']
    let t : ℝ≥0 := ⟨(q.2.1 : ℝ) + (p.1 : ℝ), by positivity⟩
    let z := realizedCutPoint h4 hseg (codedMarks e v) q.1 ((q.2.2 : ℝ) + p.2)
    have hregion : (t, z) ∈ AdditiveCoalescentCoupling.Poisson.region
        (crtPatternRegion e v A) s ↔
        ((q.2.1 : ℝ) + (p.1 : ℝ) ≤ (s : ℝ)) ∧ z ∈ crtPatternRegion e v A := by
      simp only [AdditiveCoalescentCoupling.Poisson.region, Set.mem_prod]
      constructor
      · rintro ⟨ht, hz⟩
        exact ⟨by exact_mod_cast ht.2, hz⟩
      · rintro ⟨hle, hz⟩
        exact ⟨⟨zero_le, by exact_mod_cast hle⟩, hz⟩
    have hpat_iff : (∀ i : Fin m,
        (localRadialDist e v q.1 ((q.2.2 : ℝ) + p.2) (markTime v 0) +
            localRadialDist e v q.1 ((q.2.2 : ℝ) + p.2) (markTime v (i.val + 1)) =
          Coding.codingDist (codedExcursion e) (markTime v 0) (markTime v (i.val + 1))) ↔
          i ∈ A) ↔ z ∈ crtPatternRegion e v A := by
      rw [crtPatternRegion, mem_ofPred_eq, rootPathPattern]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff]
      constructor
      · intro h i
        exact (localMemSegment_iff e v q.1 hu i).symm.trans (h i)
      · intro h i
        exact (localMemSegment_iff e v q.1 hu i).trans (h i)
    have hlocal : localPatternTest e v A (s : ℝ) q p ↔
        ((q.2.1 : ℝ) + (p.1 : ℝ) ≤ (s : ℝ)) ∧ z ∈ crtPatternRegion e v A := by
      simp only [localPatternTest, hp, true_and, hpat_iff, z]
    by_cases hc : localPatternTest e v A (s : ℝ) q p
    · have hc' := hlocal.mp hc
      have hmem : (t, z) ∈ AdditiveCoalescentCoupling.Poisson.region
          (crtPatternRegion e v A) s := hregion.mpr hc'
      rw [Set.indicator_of_mem hmem]
      simp [hc]
    · have hc' : ¬ (((q.2.1 : ℝ) + (p.1 : ℝ) ≤ (s : ℝ)) ∧
          z ∈ crtPatternRegion e v A) := fun h => hc (hlocal.mpr h)
      have hmem : (t, z) ∉ AdditiveCoalescentCoupling.Poisson.region
          (crtPatternRegion e v A) s := fun h => hc' (hregion.mp h)
      rw [Set.indicator_of_notMem hmem]
      simp [hc]
  · have hp' : ¬ (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
        0 < (q.2.2 : ℝ) + p.2 ∧
        (q.2.2 : ℝ) + p.2 < sampledStickSequence (codedMarks e v) q.1) := hp
    have hnot : ¬ localPatternTest e v A (s : ℝ) q p := by
      intro h
      exact hp h.1
    rw [ite_eq_right hp', ite_eq_right hnot]


private def localPaddedPoint (c : FiniteSlab) (i : ℕ) : ℝ≥0 × ℝ :=
  if hi : i < c.1 then c.2 ⟨i, hi⟩ else 0

private theorem measurable_onSlab {Y : Type*} [MeasurableSpace Y]
    {f : FiniteSlab → Y}
    (hf : ∀ n, Measurable (fun x : Fin n → (ℝ≥0 × ℝ) => f ⟨n, x⟩)) :
    Measurable f := by
  intro B hB
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => hf n hB

private theorem measurable_localPaddedPoint (i : ℕ) :
    Measurable (fun c : FiniteSlab => localPaddedPoint c i) := by
  apply measurable_onSlab
  intro n
  by_cases hi : i < n
  · simpa only [localPaddedPoint, hi, dite_true] using
      (measurable_pi_apply (⟨i, hi⟩ : Fin n) :
        Measurable (fun x : Fin n → ℝ≥0 × ℝ => x ⟨i, hi⟩))
  · simpa only [localPaddedPoint, hi, dite_false] using
      (measurable_const : Measurable (fun _ : Fin n → ℝ≥0 × ℝ => (0 : ℝ≥0 × ℝ)))

private theorem finite_sum_localPatternTest_eq_tsum_padded {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (A : Finset (Fin m)) (s : ℝ) (q : RainSlab) (c : FiniteSlab) :
    (∑ j : Fin c.1, if localPatternTest e v A s q (c.2 j) then (1 : ℝ≥0∞) else 0) =
      ∑' i : ℕ, if localPatternTest e v A s q (localPaddedPoint c i) then (1 : ℝ≥0∞) else 0 := by
  rw [tsum_eq_sum (s := Finset.range c.1)]
  · rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp [localPaddedPoint, i.isLt]
  · intro i hi
    have hn : ¬ i < c.1 := fun h => hi (Finset.mem_range.mpr h)
    simp [localPatternTest, localPaddedPoint, hn]

/-- The count of the rain in a pattern time slab is jointly measurable in the source data. -/
theorem measurable_patternRegionCount {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v)
    (hp : ∀ q, Measurable (fun ω => points ω q))
    (A : Finset (Fin m)) (t : ℝ≥0) :
    Measurable (fun ω => rainMeasure (e ω) (v ω) (points ω)
      (AdditiveCoalescentCoupling.Poisson.region (crtPatternRegion (e ω) (v ω) A) t)) := by
  classical
  have hfun : (fun ω => rainMeasure (e ω) (v ω) (points ω)
      (AdditiveCoalescentCoupling.Poisson.region (crtPatternRegion (e ω) (v ω) A) t)) =
      fun ω => ∑' q, ∑' i : ℕ,
        if localPatternTest (e ω) (v ω) A (t : ℝ) q (localPaddedPoint (points ω q) i)
        then (1 : ℝ≥0∞) else 0 := by
    funext ω
    change geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
      (codedMarks (e ω) (v ω)) (points ω)
      (AdditiveCoalescentCoupling.Poisson.region
        (crtPatternRegion (e ω) (v ω) A) t) = _
    rw [patternRegionCount_eq_sum]
    refine tsum_congr fun q => ?_
    exact finite_sum_localPatternTest_eq_tsum_padded (e ω) (v ω) A (t : ℝ) q (points ω q)
  rw [hfun]
  exact Measurable.tsum fun q => Measurable.tsum fun i =>
    Measurable.ite (measurableSet_localPatternTest he hv measurable_const
      ((measurable_localPaddedPoint i).comp (hp q)) q) measurable_const measurable_const

private lemma firstArrivalOfMeasure_le {X : Type*} [MeasurableSpace X] {ξ : Measure (ℝ≥0 × X)}
    {A : Set X} {t : ℝ≥0} (ht : 0 < ξ (AdditiveCoalescentCoupling.Poisson.region A t)) :
    firstArrivalOfMeasure ξ A ≤ (t : ℝ≥0∞) :=
  sInf_le ⟨t, rfl, ht⟩

/-- The first arrival in a pattern region is jointly measurable in the source data. -/
theorem measurable_firstArrivalOfMeasure_source {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v)
    (hp : ∀ q, Measurable (fun ω => points ω q))
    (A : Finset (Fin m)) :
    Measurable (fun ω => firstArrivalOfMeasure (rainMeasure (e ω) (v ω) (points ω))
      (crtPatternRegion (e ω) (v ω) A)) := by
  classical
  apply measurable_of_Iio
  intro a
  have hcount (q : ℚ) : MeasurableSet {ω |
      0 < rainMeasure (e ω) (v ω) (points ω)
        (AdditiveCoalescentCoupling.Poisson.region
          (crtPatternRegion (e ω) (v ω) A) (Real.toNNReal q))} :=
    measurableSet_lt measurable_const
      (measurable_patternRegionCount he hv hp A (Real.toNNReal q))
  have hset : (fun ω => firstArrivalOfMeasure (rainMeasure (e ω) (v ω) (points ω))
      (crtPatternRegion (e ω) (v ω) A)) ⁻¹' Iio a =
      ⋃ q : ℚ, if (Real.toNNReal q : ℝ≥0∞) < a then
        {ω | 0 < rainMeasure (e ω) (v ω) (points ω)
          (AdditiveCoalescentCoupling.Poisson.region
            (crtPatternRegion (e ω) (v ω) A) (Real.toNNReal q))} else ∅ := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ite_empty_right, mem_ofPred_eq]
    constructor
    · intro h
      change sInf {x : ℝ≥0∞ | ∃ t : ℝ≥0, x = (t : ℝ≥0∞) ∧
        0 < rainMeasure (e ω) (v ω) (points ω)
          (AdditiveCoalescentCoupling.Poisson.region
            (crtPatternRegion (e ω) (v ω) A) t)} < a at h
      obtain ⟨_, ⟨t, rfl, ht⟩, hta⟩ := sInf_lt_iff.mp h
      obtain ⟨q, _, htq, hqa⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hta
      refine ⟨q, hqa, ?_⟩
      exact lt_of_lt_of_le ht (measure_mono
        (AdditiveCoalescentCoupling.Poisson.region_mono (by exact_mod_cast htq.le)))
    · rintro ⟨q, hqa, hq⟩
      exact (firstArrivalOfMeasure_le hq).trans_lt hqa
  rw [hset]
  exact MeasurableSet.iUnion fun q => by split_ifs <;> simp_all

/-- The per-pattern first-arrival separation time on the source is measurable. -/
theorem measurable_crtPatternArrival_source {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v)
    (hp : ∀ q, Measurable (fun ω => points ω q)) (A : NonemptyPattern m) :
    Measurable (fun ω => crtPatternArrival m (e ω) (v ω) (points ω) A) := by
  have hD : Measurable (fun ω => brownianRootedInputMatrix m (e ω) (v ω)) :=
    (measurable_brownianRootedInputMatrix m).comp (he.prodMk hv)
  have hlam : Measurable (fun ω =>
      patternLengthFamily (brownianRootedInputMatrix m (e ω) (v ω)) A) :=
    (measurable_patternLength A).comp hD
  have hfirst := measurable_firstArrivalOfMeasure_source he hv hp A.1
  have hfun : (fun ω => crtPatternArrival m (e ω) (v ω) (points ω) A) =
      fun ω => if 0 < patternLengthFamily (brownianRootedInputMatrix m (e ω) (v ω)) A
        then ennrealToWithTop (firstArrivalOfMeasure (rainMeasure (e ω) (v ω) (points ω))
          (crtPatternRegion (e ω) (v ω) A.1)) else ⊤ := by
    funext ω
    simp [crtPatternArrival, arrivalSeparation, patternLengthFamily]
  rw [hfun]
  exact Measurable.ite (measurableSet_lt measurable_const hlam)
    (measurable_ennrealToWithTop.comp hfirst) measurable_const

/-- The oriented separation race on a cut-rain source is measurable. -/
theorem measurable_crtPatternRace_source {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    (he : Measurable e) (hv : Measurable v)
    (hp : ∀ q, Measurable (fun ω => points ω q)) (T : ℝ) :
    Measurable (fun ω => crtPatternRace m T (e ω) (v ω) (points ω)) := by
  have harr : Measurable (fun ω (A : NonemptyPattern m) =>
      crtPatternArrival m (e ω) (v ω) (points ω) A) :=
    measurable_pi_iff.mpr (fun A => measurable_crtPatternArrival_source he hv hp A)
  exact (measurable_raceOfMin T).comp harr


/-! ## 6. Unconditional law under a Brownian cut-rain source -/

private theorem map_eq_bind_of_conditional_law {Ω A B : Type*}
    [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {R : Ω → A} {L : Ω → B} {F : B → Measure A}
    (hR : Measurable[mΩ] R) (hL : Measurable[mΩ] L) (hF : Measurable F)
    (hK : ∀ᵐ ω ∂μ,
      @Measure.map Ω A mΩ mA R (condExpKernel (mΩ := mΩ) μ m ω) = F (L ω)) :
    @Measure.map Ω A mΩ mA R μ = (@Measure.map Ω B mΩ mB L μ).bind F := by
  let : MeasurableSpace Ω := mΩ
  apply Measure.ext
  intro A hA
  have hpre : MeasurableSet (R ⁻¹' A) := hR hA
  calc
    μ.map R A = μ (R ⁻¹' A) := Measure.map_apply hR hA
    _ = (condExpKernel μ m ∘ₘ μ.trim hm) (R ⁻¹' A) := by
      rw [condExpKernel_comp_trim (μ := μ) hm]
    _ = ∫⁻ ω, condExpKernel μ m ω (R ⁻¹' A) ∂μ.trim hm :=
      Measure.bind_apply hpre (condExpKernel μ m).aemeasurable
    _ = ∫⁻ ω, condExpKernel μ m ω (R ⁻¹' A) ∂μ :=
      lintegral_trim hm (measurable_condExpKernel hpre)
    _ = ∫⁻ ω, F (L ω) A ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hK] with ω hω
      rw [← Measure.map_apply hR hA, hω]
    _ = (μ.map L).bind F A := by
      rw [Measure.bind_apply hA hF.aemeasurable]
      have hG : Measurable (fun b => F b A) := (Measure.measurable_coe hA).comp hF
      exact (lintegral_map hG hL).symm

/-- The transition matrix to race law is measurable. -/
theorem measurable_patternRaceLaw_from_matrix {m : ℕ} (T : ℝ) :
    Measurable (fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      (expLaw m : Measure (NonemptyPattern m → ℝ)).map
        (fun E => patternRace T (patternLengthFamily D) E)) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  let U : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × (NonemptyPattern m → ℝ)) :=
    raceMap (m := m) T ⁻¹' s
  have hU : MeasurableSet U := (measurable_raceMap (m := m) T) hs
  have hmeas : Measurable fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      (expLaw m : Measure (NonemptyPattern m → ℝ)) (Prod.mk D ⁻¹' U) :=
    measurable_measure_prodMk_left (ν := (expLaw m : Measure (NonemptyPattern m → ℝ))) hU
  have hfun : (fun D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      (expLaw m : Measure (NonemptyPattern m → ℝ)).map
        (fun E => patternRace T (patternLengthFamily D) E) s) =
      fun D => (expLaw m : Measure (NonemptyPattern m → ℝ)) (Prod.mk D ⁻¹' U) := by
    funext D
    have hmeasE : Measurable (fun E => patternRace T (patternLengthFamily D) E) := by
      change Measurable ((raceMap (m := m) T) ∘ fun E => (D, E))
      exact (measurable_raceMap (m := m) T).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hmeasE hs]
    rfl
  rw [hfun]
  exact hmeas

private theorem source_markCoordinates_map {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (fun ω => (e ω, v ω)) =
      (brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))) := by
  rw [hP.independent_excursion_times.map_prod_eq_prod_map_map
    hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable,
    hP.excursion_law, hP.time_law]
  rfl

/-- **The CRT identity for oriented separations.** Almost surely under a Brownian cut-rain
source, the oriented separation race computed from first arrivals in the pattern regions has
the limiting pattern race law. -/
theorem map_crtPatternRace_eq_limitPatternRaceLaw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) (T : ℝ) :
    (P : Measure Ω).map (fun ω => crtPatternRace m T (e ω) (v ω) (points ω)) =
      (limitPatternRaceLaw m T : Measure (PairIndex m → ℝ × ℝ)) := by
  let μ : Measure Ω := P
  let Z := fun ω => (e ω, v ω)
  let L := fun ω => brownianRootedInputMatrix m (e ω) (v ω)
  let R := fun ω => crtPatternRace m T (e ω) (v ω) (points ω)
  let F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → Measure (PairIndex m → ℝ × ℝ) :=
    fun D => (expLaw m : Measure (NonemptyPattern m → ℝ)).map
      (fun E => patternRace T (patternLengthFamily D) E)
  have hm : excursionMarkMeasurableSpace e v ≤ mΩ :=
    (hP.measurable_excursion.prodMk hP.measurable_times).comap_le
  have hR : Measurable R :=
    measurable_crtPatternRace_source hP.measurable_excursion hP.measurable_times
      hP.measurable_points T
  have hL : Measurable L :=
    (measurable_brownianRootedInputMatrix m).comp
      (hP.measurable_excursion.prodMk hP.measurable_times)
  have hF : Measurable F := measurable_patternRaceLaw_from_matrix (m := m) T
  have hcond : ∀ᵐ ω ∂μ,
      @Measure.map Ω (PairIndex m → ℝ × ℝ) mΩ _ R
        (condExpKernel (mΩ := mΩ) μ (excursionMarkMeasurableSpace e v) ω) = F (L ω) := by
    simpa [μ, R, L, F, sourceKernel] using ae_sourceKernel_crtPatternRace_eq hP m T
  have hbind := map_eq_bind_of_conditional_law (μ := μ) hm hR hL hF hcond
  have hLmap : μ.map L =
      (brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))).map
        (fun z => brownianRootedInputMatrix m z.1 z.2) := by
    have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
    have hD : Measurable (fun z : C(I, ℝ) × (ℕ → I) =>
        brownianRootedInputMatrix m z.1 z.2) := measurable_brownianRootedInputMatrix m
    change μ.map ((fun z => brownianRootedInputMatrix m z.1 z.2) ∘ Z) = _
    rw [← Measure.map_map hD hZ, source_markCoordinates_map hP]
  let ν : Measure (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    (brownianMarkCoordinatesLaw : Measure (C(I, ℝ) × (ℕ → I))).map
      (fun z => brownianRootedInputMatrix m z.1 z.2)
  let κ : Measure (NonemptyPattern m → ℝ) := (expLaw m : Measure _)
  have hF_eq : F = fun D => κ.map (fun E => raceMap (m := m) T (D, E)) := by
    funext D
    simp [F, κ, raceMap]
  have hprodlaw : (μ.map L).bind F =
      ((ν.prod κ).map (raceMap (m := m) T)) := by
    rw [hLmap, hF_eq]
    have hmap : (ν.bind (fun D => κ.map (Prod.mk D))).map (raceMap (m := m) T) =
        ν.bind (fun D => κ.map (fun E => raceMap (m := m) T (D, E))) := by
      rw [Measure.map_bind (Measurable.map_prodMk_left (ν := κ)).aemeasurable
        (measurable_raceMap (m := m) T).aemeasurable]
      congr 1
      funext D
      exact Measure.map_map (measurable_raceMap (m := m) T) measurable_prodMk_left
    rw [Measure.prod_eq_of_sfinite ν κ, hmap]
  rw [hbind, hprodlaw]
  rfl


/-- The CRT race reads the orientation from which side wins and the time from the minimum over
eligible pattern first-arrival times. -/
@[simp] theorem crtPatternRace_apply {m : ℕ} (T : ℝ) (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) (p : PairIndex m) :
    crtPatternRace m T e v points p =
      (if (sidePatterns p.1.1 p.1.2).fold min ⊤
            (fun A => crtPatternArrival m e v points A) <
          (sidePatterns p.1.2 p.1.1).fold min ⊤
            (fun A => crtPatternArrival m e v points A)
        then 1 else 0,
        truncTop T ((eligiblePatterns p.1.1 p.1.2).fold min ⊤
          (fun A => crtPatternArrival m e v points A))) := rfl

/-- The eligible minimum is the minimum of the two side minima. -/
theorem crtPatternRace_eligible_min_eq_side_min {m : ℕ} (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) (i j : Fin m) :
    (eligiblePatterns i j).fold min ⊤ (fun A => crtPatternArrival m e v points A) =
      min ((sidePatterns i j).fold min ⊤ (fun A => crtPatternArrival m e v points A))
        ((sidePatterns j i).fold min ⊤ (fun A => crtPatternArrival m e v points A)) :=
  fold_eligible_min_eq_side_min (fun A => crtPatternArrival m e v points A) i j

/-- Conditionally on the excursion and marks, the first arrivals in the CRT pattern regions
are independent exponential times with rates equal to the pattern lengths. -/
theorem ae_sourceKernel_crtPatternArrival_eq_pi {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (m : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (sourceKernel P e v ω).map
          (fun ω' (A : NonemptyPattern m) =>
            crtPatternArrival m (e ω') (v ω') (points ω') A) =
        Measure.pi (fun A : NonemptyPattern m =>
          if 0 < patternLengthFamily
              (brownianRootedInputMatrix m (e ω) (v ω)) A then
            (expMeasure (patternLengthFamily
              (brownianRootedInputMatrix m (e ω) (v ω)) A)).map
                (fun x : ℝ => (x : WithTop ℝ))
          else Measure.dirac ⊤) := by
  have hprm := ae_sourceKernel_geometricRain_isPoissonRandomMeasure hP
  have hfib := BGW.Fragmentation.MarkedPoissonCuts.ae_condExpKernel_comap_eq
    (P : Measure Ω) (Z := fun ω => (e ω, v ω))
    (hP.measurable_excursion.prodMk hP.measurable_times)
  filter_upwards [hprm, hfib] with ω0 hprm0 hfib0
  have hmap : (sourceKernel P e v ω0).map
      (fun ω' (A : NonemptyPattern m) =>
        crtPatternArrival m (e ω') (v ω') (points ω') A) =
      (sourceKernel P e v ω0).map
      (fun ω' (A : NonemptyPattern m) =>
        crtPatternArrival m (e ω0) (v ω0) (points ω') A) := by
    apply Measure.map_congr
    filter_upwards [hfib0] with ω' hω'
    obtain ⟨he, hv⟩ := Prod.mk.inj hω'
    funext A
    rw [he, hv]
  rw [hmap]
  have : SigmaFinite (RealTree.lengthMeasure (CRT (e ω0))) :=
    RealTree.sigmaFinite_lengthMeasure (Coding.fourPoint (codedExcursion (e ω0)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
  let lam : NonemptyPattern m → ℝ :=
    patternLengthFamily (brownianRootedInputMatrix m (e ω0) (v ω0))
  have hmeas : ∀ A : NonemptyPattern m,
      MeasurableSet (crtPatternRegion (e ω0) (v ω0) A.1) :=
    fun A => measurableSet_crtPatternRegion (e ω0) (v ω0) A.1
  have hfin : ∀ A : NonemptyPattern m,
      RealTree.lengthMeasure (CRT (e ω0)) (crtPatternRegion (e ω0) (v ω0) A.1) < ⊤ := by
    intro A
    rw [lengthMeasure_crtPatternRegion_nonempty]
    exact ENNReal.ofReal_lt_top
  have hdisj : Pairwise (fun A B : NonemptyPattern m =>
      Disjoint (crtPatternRegion (e ω0) (v ω0) A.1)
        (crtPatternRegion (e ω0) (v ω0) B.1)) :=
    pairwise_disjoint_crtPatternRegion (e ω0) (v ω0)
  have hlam : ∀ A : NonemptyPattern m, 0 ≤ lam A :=
    fun A => patternLength_nonneg (brownianRootedInputMatrix m (e ω0) (v ω0)) A
  have hμ : ∀ A : NonemptyPattern m,
      RealTree.lengthMeasure (CRT (e ω0)) (crtPatternRegion (e ω0) (v ω0) A.1) =
        ENNReal.ofReal (lam A) :=
    fun A => lengthMeasure_crtPatternRegion_nonempty (e ω0) (v ω0) A
  change (sourceKernel P e v ω0).map
      (fun ω' A => arrivalSeparation
        (geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω0)))
          (fun a b => (Coding.isRealTree (codedExcursion (e ω0)) a b).1)
          (codedMarks (e ω0) (v ω0)) (points ω'))
        (fun B : NonemptyPattern m => crtPatternRegion (e ω0) (v ω0) B.1) lam A) = _
  exact map_arrivalSeparation_eq_pi hprm0 hmeas hfin hdisj lam hlam hμ

end

end AdditiveCoalescentCoupling.Pattern
