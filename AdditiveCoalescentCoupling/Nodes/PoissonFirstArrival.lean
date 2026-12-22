module

public import BGW.Fragmentation.BrownianMarkedCutsAuxCounts
public import BGW.Probability.ExponentialResidual
public import BGW.StableTrees.ExcursionMeasureIntensity
public import Mathlib.Probability.CDF

/-!
# First arrivals in disjoint regions of a Poisson random measure

The time coordinate is `ℝ≥0`; `ℝ≥0∞` is used for first-arrival times so that no arrival is
represented by `⊤`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace AdditiveCoalescentCoupling.Poisson

open BGW.Probability
open BGW.Fragmentation.MarkedPoissonCuts

universe u v

variable {Ω : Type u} {M : Type v} [MeasurableSpace Ω] [MeasurableSpace M]

/-- The initial time slab with marks in `A`. -/
def region (A : Set M) (t : ℝ≥0) : Set (ℝ≥0 × M) := Icc 0 t ×ˢ A

@[simp] lemma measurableSet_region {A : Set M} (hA : MeasurableSet A) (t : ℝ≥0) :
    MeasurableSet (region A t) := measurableSet_Icc.prod hA

omit [MeasurableSpace M] in
lemma region_mono {A : Set M} {s t : ℝ≥0} (h : s ≤ t) : region A s ⊆ region A t := by
  exact Set.prod_mono (Icc_subset_Icc_right h) Subset.rfl

lemma intensity_region {μ : Measure M} [SFinite μ] (A : Set M) (t : ℝ≥0) :
    (BGW.Probability.lebNN.prod μ) (region A t) = (t : ℝ≥0∞) * μ A := by
  rw [region, Measure.prod_prod]
  congr 1
  rw [show Icc (0 : ℝ≥0) t = Iic t by ext; simp]
  exact BGW.StableTrees.lebNN_Iic t

lemma intensity_region_lt_top {μ : Measure M} [SFinite μ] {A : Set M} (hfin : μ A < ⊤) (t : ℝ≥0) :
    (BGW.Probability.lebNN.prod μ) (region A t) < ⊤ := by
  rw [intensity_region]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin

private lemma measurable_prmCount {ξ : Ω → Measure (ℝ≥0 × M)}
    (hξ : Measurable ξ) {B : Set (ℝ≥0 × M)} (hB : MeasurableSet B) :
    Measurable (fun ω => prmCount (ξ ω) B) :=
  Measurable.nat_floor ((Measure.measurable_coe hB).comp hξ).ennreal_toNNReal

/-- The ambient measure of a Poisson random measure is a probability measure. -/
lemma isProbabilityMeasure {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) : IsProbabilityMeasure P := by
  have h := hξ.poisson ∅ MeasurableSet.empty (by simp)
  have h0 := congrArg (fun ν : Measure ℕ => ν ({0} : Set ℕ)) h
  refine ⟨?_⟩
  simpa [Measure.map_apply measurable_const (measurableSet_singleton 0),
    poissonMeasure_singleton] using h0

/-- Void probability in one initial slab. -/
theorem measure_region_eq_zero {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : Set M} (hA : MeasurableSet A) (hfinA : μ A < ⊤) (t : ℝ≥0) :
    P {ω | ξ ω (region A t) = 0} =
      ENNReal.ofReal (Real.exp (-((t : ℝ) * (μ A).toReal))) := by
  have hfin : (BGW.Probability.lebNN.prod μ) (region A t) < ⊤ :=
    intensity_region_lt_top hfinA t
  have hc := ae_natCount_cast hξ (measurableSet_region hA t) hfin
  have hset : {ω | ξ ω (region A t) = 0} =ᵐ[P]
      (fun ω => prmCount (ξ ω) (region A t)) ⁻¹' {0} := by
    filter_upwards [hc] with ω hω
    simp only [mem_preimage, mem_singleton_iff]
    rw [← hω]
    simp
  have hp : P.map (fun ω => prmCount (ξ ω) (region A t)) =
      poissonMeasure (((BGW.Probability.lebNN.prod μ) (region A t)).toNNReal) :=
    hξ.poisson _ (measurableSet_region hA t) hfin
  rw [measure_congr hset, ← Measure.map_apply (measurable_prmCount hξ.measurable
    (measurableSet_region hA t)) (measurableSet_singleton 0), hp, poissonMeasure_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have hrate : ((((BGW.Probability.lebNN.prod μ) (region A t)).toNNReal : ℝ≥0) : ℝ) =
      (t : ℝ) * (μ A).toReal := by
    rw [intensity_region]
    simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe, NNReal.coe_mul,
      ENNReal.coe_toNNReal_eq_toReal]
  rw [hrate]

/-- First arrival in `A`, with value `⊤` when there is no arrival. -/
noncomputable def firstArrival (ξ : Ω → Measure (ℝ≥0 × M)) (A : Set M) (ω : Ω) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ t : ℝ≥0, x = (t : ℝ≥0∞) ∧ 0 < ξ ω (region A t)}

omit [MeasurableSpace Ω] in
private lemma firstArrival_le {ξ : Ω → Measure (ℝ≥0 × M)} {A : Set M} {ω : Ω} {t : ℝ≥0}
    (ht : 0 < ξ ω (region A t)) : firstArrival ξ A ω ≤ (t : ℝ≥0∞) :=
  sInf_le ⟨t, rfl, ht⟩

omit [MeasurableSpace Ω] in
private lemma le_firstArrival {ξ : Ω → Measure (ℝ≥0 × M)} {A : Set M} {ω : Ω} {x : ℝ≥0∞}
    (hx : ∀ t : ℝ≥0, 0 < ξ ω (region A t) → x ≤ (t : ℝ≥0∞)) :
    x ≤ firstArrival ξ A ω := by
  apply le_sInf
  rintro _ ⟨t, rfl, ht⟩
  exact hx t ht

/-- The defining infimum is measurable; rational times make the strict sublevel sets countable
unions of count-positivity events. -/
theorem measurable_firstArrival {ξ : Ω → Measure (ℝ≥0 × M)} (hξ : Measurable ξ)
    {A : Set M} (hA : MeasurableSet A) : Measurable (firstArrival ξ A) := by
  apply measurable_of_Iio
  intro a
  have hm (q : ℚ) : MeasurableSet {ω | 0 < ξ ω (region A (Real.toNNReal q))} :=
    measurableSet_lt measurable_const
      ((Measure.measurable_coe (measurableSet_region hA _)).comp hξ)
  have hset : firstArrival ξ A ⁻¹' Iio a = ⋃ q : ℚ,
      if (Real.toNNReal q : ℝ≥0∞) < a then {ω | 0 < ξ ω (region A (Real.toNNReal q))} else ∅ := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ite_empty_right, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨_, ⟨t, rfl, ht⟩, hta⟩ := sInf_lt_iff.mp h
      obtain ⟨q, _, htq, hqa⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hta
      refine ⟨q, hqa, ?_⟩
      exact lt_of_lt_of_le ht (measure_mono (region_mono (by exact_mod_cast (le_of_lt htq))))
    · rintro ⟨q, hqa, hq⟩
      exact (firstArrival_le hq).trans_lt hqa
  rw [hset]
  exact MeasurableSet.iUnion fun q => by split_ifs <;> simp_all


/-- Simultaneous void probability for a finite subfamily of disjoint mark regions. -/
theorem measure_void_finset {ι : Type*} [Fintype ι] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : ι → Set M} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (rate : ι → ℝ≥0)
    (hrate : ∀ i, μ (A i) = (rate i : ℝ≥0∞)) (S : Finset ι) (t : ℝ≥0) :
    P {ω | ∀ i ∈ S, ξ ω (region (A i) t) = 0} =
      ENNReal.ofReal (Real.exp (-((t : ℝ) * (∑ i ∈ S, (rate i : ℝ))))) := by
  classical
  let B : ι → Set (ℝ≥0 × M) := fun i => region (A i) t
  have hB (i) : MeasurableSet (B i) := measurableSet_region (hA i) t
  have hBd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (hd hij) hx.2 hy.2
  have hμU : μ (⋃ i ∈ S, A i) = ∑ i ∈ S, μ (A i) := by
    apply measure_biUnion_finset
    · intro i hi j hj hij
      exact hd hij
    · intro i hi
      exact hA i
  have hμUfin : μ (⋃ i ∈ S, A i) < ⊤ := by
    rw [hμU]
    exact ENNReal.sum_lt_top.mpr fun i hi => by simp [hrate]
  have hBU : (⋃ i ∈ S, B i) = region (⋃ i ∈ S, A i) t := by
    ext x
    simp [B, region]
  have hzero (ν : Measure (ℝ≥0 × M)) :
      ν (⋃ i ∈ S, B i) = 0 ↔ ∀ i ∈ S, ν (B i) = 0 := by
    rw [measure_biUnion_finset]
    · simp
    · intro i hi j hj hij
      exact hBd hij
    · intro i hi
      exact hB i
  have hset : {ω | ∀ i ∈ S, ξ ω (region (A i) t) = 0} =
      {ω | ξ ω (region (⋃ i ∈ S, A i) t) = 0} := by
    ext ω
    change (∀ i ∈ S, ξ ω (B i) = 0) ↔ ξ ω (region (⋃ i ∈ S, A i) t) = 0
    rw [← hBU]
    exact (hzero (ξ ω)).symm
  rw [hset, measure_region_eq_zero hξ (S.measurableSet_biUnion fun i _ => hA i) hμUfin t,
    hμU, ENNReal.toReal_sum]
  · simp only [hrate, ENNReal.coe_toReal]
  · intro i hi
    simp [hrate]

private lemma mass_eq_listCount {ν : Measure (ℝ≥0 × M)} {A B : Set (ℝ≥0 × M)}
    (hB : MeasurableSet B) (hBA : B ⊆ A) {points : List (ℝ≥0 × M)}
    (hpoints : ν.restrict A = (points.map Measure.dirac).sum) :
    ν B = (listCount B points : ℝ≥0∞) := by
  have h := congrArg (fun m : Measure (ℝ≥0 × M) => m B) hpoints
  rwa [Measure.restrict_apply hB, inter_eq_left.mpr hBA, list_dirac_mass _ hB] at h

private lemma exists_mem_of_mass_pos {ν : Measure (ℝ≥0 × M)} {A B : Set (ℝ≥0 × M)}
    (hB : MeasurableSet B) (hBA : B ⊆ A) {points : List (ℝ≥0 × M)}
    (hpoints : ν.restrict A = (points.map Measure.dirac).sum) (hpos : 0 < ν B) :
    ∃ p ∈ points, p ∈ B := by
  rw [mass_eq_listCount hB hBA hpoints] at hpos
  have hcount : 0 < listCount B points := by exact_mod_cast hpos
  simpa only [listCount, List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq] using hcount

private lemma mass_pos_of_mem {ν : Measure (ℝ≥0 × M)} {A B : Set (ℝ≥0 × M)}
    (hB : MeasurableSet B) (hBA : B ⊆ A) {points : List (ℝ≥0 × M)}
    (hpoints : ν.restrict A = (points.map Measure.dirac).sum) {p : ℝ≥0 × M}
    (hp : p ∈ points) (hpB : p ∈ B) : 0 < ν B := by
  rw [mass_eq_listCount hB hBA hpoints]
  have hcount : 0 < listCount B points := by
    simp only [listCount, List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq]
    exact ⟨p, hp, hpB⟩
  exact_mod_cast hcount

omit [MeasurableSpace Ω] in
/-- On a finite-list restriction, an arrival below the horizon makes the infimum an attained
arrival time. -/
private lemma firstArrival_attained {ξ : Ω → Measure (ℝ≥0 × M)} {A : Set M}
    (hA : MeasurableSet A) {ω : Ω} {q s : ℝ≥0} {points : List (ℝ≥0 × M)}
    (hpoints : (ξ ω).restrict (region A q) = (points.map Measure.dirac).sum)
    (hs : 0 < ξ ω (region A s)) (hsq : s ≤ q) :
    ∃ r : ℝ≥0, r ≤ q ∧ firstArrival ξ A ω = (r : ℝ≥0∞) ∧ 0 < ξ ω (region A r) := by
  classical
  have hqpos : 0 < ξ ω (region A q) :=
    hs.trans_le (measure_mono (region_mono hsq))
  obtain ⟨p, hp, hpq⟩ := exists_mem_of_mass_pos (measurableSet_region hA q) Subset.rfl
    hpoints hqpos
  let times : Finset ℝ≥0 := ((points.filter fun p => decide (p ∈ region A q)).map Prod.fst).toFinset
  have htimes : times.Nonempty := by
    refine ⟨p.1, ?_⟩
    change p.1 ∈ ((points.filter fun p => decide (p ∈ region A q)).map Prod.fst).toFinset
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨p, ⟨hp, hpq⟩, rfl⟩
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image times id htimes
  have hr' : r ∈ (points.filter fun p => decide (p ∈ region A q)).map Prod.fst := by
    simpa [times] using hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
  have hp' : p ∈ points ∧ p ∈ region A q := by simpa using hp
  rcases hp' with ⟨hp, hpq⟩
  have hpqle : p.1 ≤ q := hpq.1.2
  have hpA : p.2 ∈ A := hpq.2
  have hpp : p ∈ region A p.1 := by
    exact ⟨⟨by simp, le_rfl⟩, hpA⟩
  have hppos : 0 < ξ ω (region A p.1) :=
    mass_pos_of_mem (measurableSet_region hA _) (region_mono hpqle) hpoints hp hpp
  refine ⟨p.1, hpqle, ?_, hppos⟩
  apply le_antisymm
  · exact firstArrival_le hppos
  · apply le_firstArrival
    intro u hu
    rcases le_total u q with huq | hqu
    · obtain ⟨p', hp', hpu⟩ := exists_mem_of_mass_pos (measurableSet_region hA u)
        (region_mono huq) hpoints hu
      have hp'q : p' ∈ region A q := region_mono huq hpu
      have hmem : p'.1 ∈ times := by
        change p'.1 ∈ ((points.filter fun p => decide (p ∈ region A q)).map Prod.fst).toFinset
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨p', ⟨hp', hp'q⟩, rfl⟩
      have hle : p.1 ≤ p'.1 := by simpa only [id_eq] using hmin _ hmem
      exact ENNReal.coe_le_coe.mpr (hle.trans hpu.1.2)
    · exact ENNReal.coe_le_coe.mpr (hpqle.trans hqu)

/-- Almost surely, being later than `t` is exactly voidness of the slab through `t`. -/
theorem ae_firstArrival_tail {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M}
    [SFinite μ] (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : Set M} (hA : MeasurableSet A) (hfinA : μ A < ⊤) (t : ℝ≥0) :
    {ω | (t : ℝ≥0∞) < firstArrival ξ A ω} =ᵐ[P] {ω | ξ ω (region A t) = 0} := by
  classical
  have hc : ∀ᵐ ω ∂P, ∀ q : ℚ, ∃ points : List (ℝ≥0 × M),
      (ξ ω).restrict (region A (Real.toNNReal q)) = (points.map Measure.dirac).sum := by
    apply ae_all_iff.mpr
    intro q
    exact hξ.counting _ (measurableSet_region hA _) (intensity_region_lt_top hfinA _)
  filter_upwards [hc] with ω hω
  apply propext
  constructor
  · intro ht
    by_contra hne
    have hpos : 0 < ξ ω (region A t) := bot_lt_iff_ne_bot.mpr hne
    exact (not_le_of_gt ht) (firstArrival_le hpos)
  · intro hz
    by_contra hnot
    have hle : firstArrival ξ A ω ≤ (t : ℝ≥0∞) := le_of_not_gt hnot
    have hS : {x : ℝ≥0∞ | ∃ s : ℝ≥0, x = (s : ℝ≥0∞) ∧
        0 < ξ ω (region A s)}.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have htop : firstArrival ξ A ω = ⊤ := by simp [firstArrival, hn]
      rw [htop] at hle
      simp at hle
    obtain ⟨_, ⟨s, rfl, hs⟩⟩ := hS
    obtain ⟨q, _, hsq, hqtop⟩ := ENNReal.lt_iff_exists_rat_btwn.mp
      (show (s : ℝ≥0∞) < ⊤ by simp)
    obtain ⟨points, hpoints⟩ := hω q
    obtain ⟨r, hrq, hrfirst, hrpos⟩ := firstArrival_attained hA hpoints hs
      (by exact_mod_cast hsq.le)
    have hrt : r ≤ t := by
      rw [hrfirst] at hle
      exact_mod_cast hle
    have : 0 < ξ ω (region A t) := hrpos.trans_le (measure_mono (region_mono hrt))
    simp [hz] at this

/-- Exponential upper tail of a first arrival. -/
theorem measure_firstArrival_gt {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M}
    [SFinite μ] (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : Set M} (hA : MeasurableSet A) (hfinA : μ A < ⊤) (t : ℝ≥0) :
    P {ω | (t : ℝ≥0∞) < firstArrival ξ A ω} =
      ENNReal.ofReal (Real.exp (-((t : ℝ) * (μ A).toReal))) := by
  rw [measure_congr (ae_firstArrival_tail hξ hA hfinA t),
    measure_region_eq_zero hξ hA hfinA t]

/-- A zero-intensity region has no first arrival almost surely. -/
theorem ae_firstArrival_eq_top {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M}
    [SFinite μ] (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : Set M} (hA : MeasurableSet A) (hzero : μ A = 0) :
    ∀ᵐ ω ∂P, firstArrival ξ A ω = ⊤ := by
  let nodeProbability : IsProbabilityMeasure P := isProbabilityMeasure hξ
  have hfinA : μ A < ⊤ := by simp [hzero]
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, ξ ω (region A (Real.toNNReal q)) = 0 := by
    intro q
    have hm : MeasurableSet {ω | ξ ω (region A (Real.toNNReal q)) = 0} :=
      (measurableSet_singleton (0 : ℝ≥0∞)).preimage
        ((Measure.measurable_coe (measurableSet_region hA _)).comp hξ.measurable)
    change {ω | ξ ω (region A (Real.toNNReal q)) = 0} ∈ ae P
    rw [mem_ae_iff_prob_eq_one hm]
    simpa [hzero] using measure_region_eq_zero hξ hA hfinA (Real.toNNReal q)
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  have hS : {x : ℝ≥0∞ | ∃ t : ℝ≥0, x = (t : ℝ≥0∞) ∧
      0 < ξ ω (region A t)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨t, rfl, ht⟩
    obtain ⟨q, _, htq, _⟩ := ENNReal.lt_iff_exists_rat_btwn.mp
      (show (t : ℝ≥0∞) < ⊤ by simp)
    have htq' : t ≤ Real.toNNReal q := by exact_mod_cast htq.le
    have hpos := ht.trans_le (measure_mono (region_mono htq'))
    simp [hω q] at hpos
  simp [firstArrival, hS]

private lemma iIndep_prmCount {ι : Type*} [Fintype ι] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × M)} {η : Measure (ℝ≥0 × M)}
    (hξ : IsPoissonRandomMeasure P ξ η) (B : ι → Set (ℝ≥0 × M))
    (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, η (B i) < ⊤)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun i ω => prmCount (ξ ω) (B i)) P := by
  let e := Fintype.equivFin ι
  have hi := hξ.indep (Fintype.card ι) (fun j => B (e.symm j))
    (fun j => hB _) (fun j => hfin _)
    (fun i j hij => hd (e.symm.injective.ne hij))
  have hp := hi.precomp e.injective
  simpa only [prmCount, Equiv.symm_apply_apply] using hp

private lemma measure_iInter_firstArrival_gt {ι : Type*} [Fintype ι] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : ι → Set M} (hA : ∀ i, MeasurableSet (A i)) (hfinA : ∀ i, μ (A i) < ⊤)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (J : Finset ι) (x : ι → ℝ≥0∞) :
    P (⋂ i ∈ J, {ω | x i < firstArrival ξ (A i) ω}) =
      ∏ i ∈ J, P {ω | x i < firstArrival ξ (A i) ω} := by
  classical
  let nodeProbability : IsProbabilityMeasure P := isProbabilityMeasure hξ
  by_cases htop : ∃ i ∈ J, x i = ⊤
  · obtain ⟨i, hiJ, hi⟩ := htop
    have hempty : (⋂ j ∈ J, {ω | x j < firstArrival ξ (A j) ω}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have := Set.mem_iInter₂.mp hω i hiJ
      simp [hi] at this
    rw [hempty, measure_empty]
    exact (Finset.prod_eq_zero hiJ (by simp [hi])).symm
  · push Not at htop
    let t : ι → ℝ≥0 := fun i => (x i).toNNReal
    have hxt (i) : i ∈ J → x i = (t i : ℝ≥0∞) := by
      intro hi
      exact (ENNReal.coe_toNNReal (htop i hi)).symm
    let B : ι → Set (ℝ≥0 × M) := fun i => region (A i) (t i)
    have hB (i) : MeasurableSet (B i) := measurableSet_region (hA i) _
    have hBd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hy hz =>
        Set.disjoint_left.mp (hd hij) hy.2 hz.2
    have hi := iIndep_prmCount hξ B hB
      (fun i => intensity_region_lt_top (hfinA i) _) hBd
    have hcount (i) : {ω | ξ ω (B i) = 0} =ᵐ[P]
        {ω | prmCount (ξ ω) (B i) = 0} := by
      filter_upwards [ae_natCount_cast hξ (hB i) (intensity_region_lt_top (hfinA i) _)] with ω hω
      apply propext
      rw [← hω]
      simp
    have hvoid : P (⋂ i ∈ J, {ω | prmCount (ξ ω) (B i) = 0}) =
        ∏ i ∈ J, P {ω | prmCount (ξ ω) (B i) = 0} := by
      exact hi.meas_biInter fun i hiJ =>
        (measurableSet_singleton (0 : ℕ)).preimage (comap_measurable _)
    have htail (i) (hiJ : i ∈ J) : {ω | x i < firstArrival ξ (A i) ω} =ᵐ[P]
        {ω | prmCount (ξ ω) (B i) = 0} := by
      rw [hxt i hiJ]
      exact (ae_firstArrival_tail hξ (hA i) (hfinA i) (t i)).trans (hcount i)
    have hae : ∀ᵐ ω ∂P, ∀ i, i ∈ J →
        (x i < firstArrival ξ (A i) ω) = (prmCount (ξ ω) (B i) = 0) := by
      apply ae_all_iff.mpr
      intro i
      by_cases hiJ : i ∈ J
      · filter_upwards [htail i hiJ] with ω hω
        intro _
        exact hω
      · exact Eventually.of_forall fun ω hi => (hiJ hi).elim
    have hinter : (⋂ i ∈ J, {ω | x i < firstArrival ξ (A i) ω}) =ᵐ[P]
        (⋂ i ∈ J, {ω | prmCount (ξ ω) (B i) = 0}) := by
      filter_upwards [hae] with ω hω
      apply propext
      simp only [mem_iInter₂]
      exact forall_congr' fun i => forall_congr' fun hiJ => by
        change (x i < firstArrival ξ (A i) ω) ↔ (prmCount (ξ ω) (B i) = 0)
        rw [hω i hiJ]
    rw [measure_congr hinter, hvoid]
    apply Finset.prod_congr rfl
    intro i hiJ
    exact (measure_congr (htail i hiJ)).symm

/-- First arrivals in pairwise-disjoint finite-intensity regions are jointly independent. -/
theorem iIndepFun_firstArrival {ι : Type*} [Fintype ι] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : ι → Set M} (hA : ∀ i, MeasurableSet (A i)) (hfinA : ∀ i, μ (A i) < ⊤)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    iIndepFun (fun i => firstArrival ξ (A i)) P := by
  classical
  let nodeProbability : IsProbabilityMeasure P := isProbabilityMeasure hξ
  rw [iIndepFun_iff_iIndep]
  let C (i : ι) : Set (Set Ω) := preimage (firstArrival ξ (A i)) '' range Ioi
  refine iIndepSets.iIndep
    (fun i => (measurable_firstArrival hξ.measurable (hA i)).comap_le) C
    (fun i => isPiSystem_Ioi.comap (firstArrival ξ (A i))) (fun i => ?_) ?_
  · rw [show ENNReal.measurableSpace = borel ℝ≥0∞ from BorelSpace.measurable_eq,
      borel_eq_generateFrom_Ioi, MeasurableSpace.comap_generateFrom]
  · rw [iIndepSets_iff]
    intro J E hE
    have hex (i : ι) : ∃ x : ℝ≥0∞, i ∈ J → E i = firstArrival ξ (A i) ⁻¹' Ioi x := by
      by_cases hi : i ∈ J
      · obtain ⟨_, ⟨x, rfl⟩, hEx⟩ := hE i hi
        exact ⟨x, fun _ => hEx.symm⟩
      · exact ⟨0, fun hi' => (hi hi').elim⟩
    choose x hx using hex
    rw [show (⋂ i ∈ J, E i) = ⋂ i ∈ J, firstArrival ξ (A i) ⁻¹' Ioi (x i) by
      ext ω
      simp only [mem_iInter₂]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hx i hi],
      Finset.prod_congr rfl (fun i hi => congrArg P (hx i hi))]
    exact measure_iInter_firstArrival_gt hξ hA hfinA hd J x

/-- Law of a positive-rate first arrival as an extended-nonnegative random variable. -/
theorem map_firstArrival {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M}
    [SFinite μ] (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : Set M} (hA : MeasurableSet A) (hfinA : μ A < ⊤) (hr : 0 < (μ A).toReal) :
    P.map (firstArrival ξ A) =
      (expMeasure (μ A).toReal).map ENNReal.ofReal := by
  let nodeProbability : IsProbabilityMeasure P := isProbabilityMeasure hξ
  let nodeExpProbability : IsProbabilityMeasure (expMeasure (μ A).toReal) :=
    isProbabilityMeasure_expMeasure hr
  have hfirst : Measurable (firstArrival ξ A) := measurable_firstArrival hξ.measurable hA
  let nodeMapProbability : IsProbabilityMeasure (P.map (firstArrival ξ A)) :=
    (Measure.isProbabilityMeasure_map_iff hfirst.aemeasurable).mpr nodeProbability
  let nodeTargetProbability : IsProbabilityMeasure
      ((expMeasure (μ A).toReal).map ENNReal.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_ofReal.aemeasurable).mpr
      nodeExpProbability
  apply Measure.ext_of_Iic
  intro a
  by_cases ha : a = ⊤
  · subst a
    simp only [Iic_top, measure_univ]
  · lift a to ℝ≥0 using ha with t
    have hpre : ENNReal.ofReal ⁻¹' Ioi (t : ℝ≥0∞) = Ioi (t : ℝ) := by
      ext x
      simp [ENNReal.coe_lt_ofReal]
    have htail : (P.map (firstArrival ξ A)) (Ioi (t : ℝ≥0∞)) =
        ((expMeasure (μ A).toReal).map ENNReal.ofReal) (Ioi (t : ℝ≥0∞)) := by
      rw [Measure.map_apply hfirst measurableSet_Ioi,
        Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi, hpre,
        BGW.Probability.expMeasure_Ioi_of_nonneg hr (by positivity)]
      change P {ω | (t : ℝ≥0∞) < firstArrival ξ A ω} = _
      rw [measure_firstArrival_gt hξ hA hfinA t]
      congr 2
      ring
    calc
      (P.map (firstArrival ξ A)) (Iic (t : ℝ≥0∞)) =
          1 - (P.map (firstArrival ξ A)) (Ioi (t : ℝ≥0∞)) := by
        rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
      _ = 1 - ((expMeasure (μ A).toReal).map ENNReal.ofReal) (Ioi (t : ℝ≥0∞)) := by
        rw [htail]
      _ = ((expMeasure (μ A).toReal).map ENNReal.ofReal) (Iic (t : ℝ≥0∞)) := by
        rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]

/-- Truncating a positive-rate first arrival at `T` has the law of a truncated exponential. -/
theorem map_truncatedFirstArrival {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M}
    [SFinite μ] (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : Set M} (hA : MeasurableSet A) (hfinA : μ A < ⊤) (hr : 0 < (μ A).toReal)
    (T : ℝ≥0) :
    P.map (fun ω => ENNReal.truncateToReal (T : ℝ≥0∞) (firstArrival ξ A ω)) =
      (expMeasure (μ A).toReal).map (fun x => min x (T : ℝ)) := by
  have hfirst : Measurable (firstArrival ξ A) := measurable_firstArrival hξ.measurable hA
  have htr : Measurable (ENNReal.truncateToReal (T : ℝ≥0∞)) :=
    (ENNReal.continuous_truncateToReal ENNReal.coe_ne_top).measurable
  calc
    P.map (fun ω => ENNReal.truncateToReal (T : ℝ≥0∞) (firstArrival ξ A ω)) =
        (P.map (firstArrival ξ A)).map (ENNReal.truncateToReal (T : ℝ≥0∞)) := by
      rw [Measure.map_map htr hfirst]
      rfl
    _ = ((expMeasure (μ A).toReal).map ENNReal.ofReal).map
        (ENNReal.truncateToReal (T : ℝ≥0∞)) := by rw [map_firstArrival hξ hA hfinA hr]
    _ = (expMeasure (μ A).toReal).map
        (ENNReal.truncateToReal (T : ℝ≥0∞) ∘ ENNReal.ofReal) := by
      rw [Measure.map_map htr ENNReal.measurable_ofReal]
    _ = (expMeasure (μ A).toReal).map (fun x => min x (T : ℝ)) := by
      apply Measure.map_congr
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg hr] with x hx
      change ENNReal.truncateToReal (T : ℝ≥0∞) (ENNReal.ofReal x) = min x (T : ℝ)
      rw [ENNReal.truncateToReal, show ENNReal.ofReal x = (Real.toNNReal x : ℝ≥0∞) from rfl,
        ← ENNReal.coe_min, ENNReal.coe_toReal, NNReal.coe_min, Real.coe_toNNReal x hx]
      exact min_comm _ _

/-- Joint law of the truncated first arrivals on disjoint regions. -/
theorem map_truncatedFirstArrival_pi {ι : Type*} [Fintype ι] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × M)} {μ : Measure M} [SFinite μ]
    (hξ : IsPoissonRandomMeasure P ξ (BGW.Probability.lebNN.prod μ))
    {A : ι → Set M} (hA : ∀ i, MeasurableSet (A i)) (hfinA : ∀ i, μ (A i) < ⊤)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hr : ∀ i, 0 < (μ (A i)).toReal) (T : ℝ≥0) :
    P.map (fun ω i => ENNReal.truncateToReal (T : ℝ≥0∞) (firstArrival ξ (A i) ω)) =
      (Measure.pi fun i => expMeasure (μ (A i)).toReal).map (fun x i => min (x i) (T : ℝ)) := by
  let nodeProbability : IsProbabilityMeasure P := isProbabilityMeasure hξ
  let nodeExpProbability : ∀ i, IsProbabilityMeasure (expMeasure (μ (A i)).toReal) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  let nodeTargetProbability : ∀ i, IsProbabilityMeasure
      ((expMeasure (μ (A i)).toReal).map (fun x => min x (T : ℝ))) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr (nodeExpProbability i)
  have htr : Measurable (ENNReal.truncateToReal (T : ℝ≥0∞)) :=
    (ENNReal.continuous_truncateToReal ENNReal.coe_ne_top).measurable
  have hmeas (i) : Measurable (fun ω =>
      ENNReal.truncateToReal (T : ℝ≥0∞) (firstArrival ξ (A i) ω)) :=
    htr.comp (measurable_firstArrival hξ.measurable (hA i))
  have hi := (iIndepFun_firstArrival hξ hA hfinA hd).comp
    (fun _ => ENNReal.truncateToReal (T : ℝ≥0∞)) (fun _ => htr)
  have hmap := hi.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)
  calc
    P.map (fun ω i => ENNReal.truncateToReal (T : ℝ≥0∞) (firstArrival ξ (A i) ω)) =
        Measure.pi (fun i => P.map (fun ω =>
          ENNReal.truncateToReal (T : ℝ≥0∞) (firstArrival ξ (A i) ω))) := by
      simpa only [Function.comp_def] using hmap
    _ = Measure.pi (fun i => (expMeasure (μ (A i)).toReal).map
        (fun x => min x (T : ℝ))) := by
      congr 1
      funext i
      exact map_truncatedFirstArrival hξ (hA i) (hfinA i) (hr i) T
    _ = (Measure.pi fun i => expMeasure (μ (A i)).toReal).map
        (fun x i => min (x i) (T : ℝ)) := by
      symm
      exact Measure.pi_map_pi (f := fun _ : ι => fun x : ℝ => min x (T : ℝ))
        (fun i => (by fun_prop))
