module

public import AdditiveCoalescentCoupling.Nodes.RecordDecoder
public import AdditiveCoalescentCoupling.Nodes.BranchpointDensity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# A total measurable decoder `H` of `pacPath` from the observation counts (B10c, C7)

This module implements C7 and its finite-permutation invariance (L1) of the B10c decoder.

* `J` embeds a continuous path `f : C(I, ℝ)` into its rational lower cuts at the fixed dense
  sequence `densePoint = TopologicalSpace.denseSeq I`.
* `A n q` is the Borel threshold test reading from the decoded branchpoint graph whether `q` is
  below the decoded value at `densePoint n`.
* `H` is the total measurable decoder obtained by applying the measurable left inverse
  `MeasurableEmbedding.invFun` of `J`.

On the good event of a Brownian cut-rain source, `A n q` is equivalent to
`q < pacPath (densePoint n)` by continuity and density of the branchpoint `h₁` values (C6).
Consequently `H` decodes `pacPath`.  The test `A`, and hence `H`, is invariant under every
finitely supported permutation of the positive labels fixing `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace PacPathDecoder

open CountDecoder RecordDecoder

/-- The fixed dense sequence of evaluation points on the unit interval
(`TopologicalSpace.denseSeq I`). -/
noncomputable def densePoint : ℕ → I := TopologicalSpace.denseSeq I

theorem denseRange_densePoint : DenseRange densePoint :=
  TopologicalSpace.denseRange_denseSeq I

/-- The rational lower-cut embedding `J(f)_{n,q} = 1_{q < f(r_n)}` of a continuous path into
`ℕ → ℚ → ℝ≥0∞`. -/
noncomputable def J (f : C(I, ℝ)) : ℕ → ℚ → ℝ≥0∞ :=
  fun n q => if (q : ℝ) < f (densePoint n) then 1 else 0

/-- The rational lower-cut embedding is measurable. -/
theorem measurable_J : Measurable J := by
  classical
  apply Measurable.of_eval
  intro n
  apply Measurable.of_eval
  intro q
  change Measurable fun f : C(I, ℝ) =>
    (if (q : ℝ) < f (densePoint n) then (1 : ℝ≥0∞) else 0)
  exact Measurable.ite
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval (densePoint n)))
    measurable_const measurable_const

/-- The rational lower-cut embedding is injective by density and continuity. -/
theorem injective_J : Function.Injective J := by
  intro f g hfg
  have hfun : (f : I → ℝ) = (g : I → ℝ) := by
    apply denseRange_densePoint.equalizer f.continuous g.continuous
    funext n
    apply eq_of_forall_rat_lt_iff_lt
    intro q
    have h := congrFun (congrFun hfg n) q
    simp only [J] at h
    by_cases hf : (q : ℝ) < f (densePoint n)
    · have hg : (q : ℝ) < g (densePoint n) := by
        by_contra hng
        simp [hf, hng] at h
      exact iff_of_true hf hg
    · have hg : ¬ (q : ℝ) < g (densePoint n) := by
        intro hg
        simp [hf, hg] at h
      exact iff_of_false hf hg
  exact ContinuousMap.ext (congrFun hfun)

/-- The rational lower-cut embedding is a measurable embedding. -/
theorem measurableEmbedding_J : MeasurableEmbedding J :=
  measurable_J.measurableEmbedding injective_J

def GraphTest (n : ℕ) (a : ℚ) (l i j : ℕ) (o : Observation) : Prop :=
  |RecordDecoder.decodedH1 o i j - ((densePoint n : I) : ℝ)| < 1 / (l + 1 : ℝ) ∧
    (a : ℝ) ≤ RecordDecoder.decodedValue o i j

/-- The Borel threshold test `A_{n,q}` reading whether `q` is below the decoded path at
`densePoint n`. -/
def A (n : ℕ) (q : ℚ) (o : Observation) : Prop :=
  ∃ a : ℚ, q < a ∧ ∀ l : ℕ, ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧ GraphTest n a l i j o

private theorem measurableSet_GraphTest (n : ℕ) (a : ℚ) (l i j : ℕ) :
    MeasurableSet {o : Observation | GraphTest n a l i j o} := by
  have hlt : MeasurableSet {o : Observation |
      |RecordDecoder.decodedH1 o i j - ((densePoint n : I) : ℝ)| < 1 / (l + 1 : ℝ)} := by
    have hsub : Measurable fun o : Observation =>
        RecordDecoder.decodedH1 o i j - ((densePoint n : I) : ℝ) :=
      (RecordDecoder.measurable_decodedH1 i j).sub
        (measurable_const : Measurable fun _ : Observation => ((densePoint n : I) : ℝ))
    have hdiff : Measurable fun o : Observation =>
        |RecordDecoder.decodedH1 o i j - ((densePoint n : I) : ℝ)| :=
      continuous_abs.measurable.comp hsub
    exact measurableSet_lt hdiff measurable_const
  have hle : MeasurableSet {o : Observation |
      (a : ℝ) ≤ RecordDecoder.decodedValue o i j} :=
    measurableSet_le measurable_const (RecordDecoder.measurable_decodedValue i j)
  exact hlt.inter hle

private theorem measurableSet_domain_inter_GraphTest (n : ℕ) (a : ℚ) (l i j : ℕ) :
    MeasurableSet {o : Observation | 0 < i ∧ 0 < j ∧ i ≠ j ∧ GraphTest n a l i j o} := by
  by_cases h : 0 < i ∧ 0 < j ∧ i ≠ j
  · have hset : {o : Observation | 0 < i ∧ 0 < j ∧ i ≠ j ∧ GraphTest n a l i j o} =
        {o : Observation | GraphTest n a l i j o} := by
      ext o
      simp [h]
    rw [hset]
    exact measurableSet_GraphTest n a l i j
  · have hset : {o : Observation | 0 < i ∧ 0 < j ∧ i ≠ j ∧ GraphTest n a l i j o} = ∅ := by
      ext o
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hG
      exact h ⟨hG.1, hG.2.1, hG.2.2.1⟩
    rw [hset]
    exact MeasurableSet.empty

theorem measurableSet_A (n : ℕ) (q : ℚ) :
    MeasurableSet {o : Observation | A n q o} := by
  have hset : {o : Observation | A n q o} =
      ⋃ a : ℚ, ({o : Observation | q < a} ∩
        ⋂ l : ℕ, ⋃ i : ℕ, ⋃ j : ℕ,
          {o : Observation | 0 < i ∧ 0 < j ∧ i ≠ j ∧ GraphTest n a l i j o}) := by
    ext o
    simp only [A, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.inter ?_ ?_
  · by_cases h : q < a <;> simp [h]
  · apply MeasurableSet.iInter
    intro l
    exact MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun j => measurableSet_domain_inter_GraphTest n a l i j

private theorem perm_pos_iff (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0) (x : ℕ) :
    0 < π x ↔ 0 < x := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
  constructor
  · intro h hx
    exact h (by rw [hx, hπ0])
  · intro h hx
    exact h (π.injective (by rw [hx, hπ0]))

private theorem exists_pair_perm_iff (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (P : ℕ → ℕ → Prop) :
    (∃ i j, 0 < i ∧ 0 < j ∧ i ≠ j ∧ P (π i) (π j)) ↔
      ∃ i j, 0 < i ∧ 0 < j ∧ i ≠ j ∧ P i j := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, hP⟩
    exact ⟨π i, π j, (perm_pos_iff π hπ0 i).mpr hi, (perm_pos_iff π hπ0 j).mpr hj,
      fun h => hij (π.injective h), hP⟩
  · rintro ⟨i, j, hi, hj, hij, hP⟩
    refine ⟨π.symm i, π.symm j, ?_, ?_, ?_, ?_⟩
    · exact (perm_pos_iff π hπ0 (π.symm i)).mp (by simpa using hi)
    · exact (perm_pos_iff π hπ0 (π.symm j)).mp (by simpa using hj)
    · intro h
      exact hij (π.symm.injective h)
    · simpa using hP

/-- The Borel threshold test is invariant under finitely supported permutations of the positive
labels fixing `0`. -/
theorem A_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (n : ℕ) (q : ℚ) (o : Observation) :
    A n q (CountDecoder.permObservation π o) ↔ A n q o := by
  have hpair : ∀ (a : ℚ) (l i j : ℕ),
      GraphTest n a l i j (CountDecoder.permObservation π o) ↔
        GraphTest n a l (π i) (π j) o := by
    intro a l i j
    unfold GraphTest
    rw [RecordDecoder.decodedH1_permObservation π hπ0 hfin o i j,
      RecordDecoder.decodedValue_permObservation π hπ0 hfin o i j]
  have htest : ∀ (a : ℚ) (l : ℕ),
      (∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧
        GraphTest n a l i j (CountDecoder.permObservation π o)) ↔
      (∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧
        GraphTest n a l (π i) (π j) o) := by
    intro a l
    simp only [hpair]
  simp only [A]
  constructor
  · rintro ⟨a, hqa, h⟩
    refine ⟨a, hqa, fun l => ?_⟩
    exact ((htest a l).trans (exists_pair_perm_iff π hπ0 (fun i j => GraphTest n a l i j o))).mp
      (h l)
  · rintro ⟨a, hqa, h⟩
    refine ⟨a, hqa, fun l => ?_⟩
    exact ((htest a l).trans (exists_pair_perm_iff π hπ0 (fun i j => GraphTest n a l i j o))).mpr
      (h l)

/-- The threshold code of an observation, read from the Borel tests `A n q`. -/
noncomputable def thresholdCode (o : Observation) : ℕ → ℚ → ℝ≥0∞ := by
  classical
  exact fun n q => if A n q o then 1 else 0

/-- The threshold code is measurable. -/
theorem measurable_thresholdCode : Measurable thresholdCode := by
  classical
  apply Measurable.of_eval
  intro n
  apply Measurable.of_eval
  intro q
  change Measurable fun o : Observation =>
    (if A n q o then (1 : ℝ≥0∞) else 0)
  exact Measurable.ite (measurableSet_A n q) measurable_const measurable_const

/-- The total measurable decoder `H` of the Pac-Man path: the measurable left inverse of `J`
applied to the threshold code of the observation. -/
noncomputable def H (o : Observation) : C(I, ℝ) :=
  measurableEmbedding_J.invFun (thresholdCode o)

/-- The total decoder `H` is measurable. -/
theorem measurable_H : Measurable H :=
  measurableEmbedding_J.measurable_invFun.comp measurable_thresholdCode

/-- `H` recovers a path whose threshold code is `J f`. -/
theorem H_eq_of_thresholdCode_eq_J {o : Observation} {f : C(I, ℝ)}
    (h : thresholdCode o = J f) : H o = f := by
  unfold H
  rw [h]
  exact measurableEmbedding_J.leftInverse_invFun f

/-- On the good event, the Borel threshold test `A n q` is equivalent to
`q < pacPath (densePoint n)`. -/
theorem A_iff_of_good {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
    (hg : RecordDecoder.DecoderGood f u p)
    (hrep : ∀ b : CutTreeCarrier f u p, IsBranchpoint b →
      ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧
        RecordDecoder.branchMeet f u p i j = b)
    (n : ℕ) (q : ℚ) :
    A n q (sourceTripleCode f u p) ↔
      (q : ℝ) < (routedCutTree f u p).pacPath (densePoint n) := by
  classical
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  let r : I := densePoint n
  constructor
  · intro hA
    obtain ⟨a, hqa, hA'⟩ := hA
    choose i j hG using hA'
    have hi : ∀ l : ℕ, 0 < i l := fun l => (hG l).1
    have hj : ∀ l : ℕ, 0 < j l := fun l => (hG l).2.1
    have hij : ∀ l : ℕ, i l ≠ j l := fun l => (hG l).2.2.1
    have hdist : ∀ l : ℕ, |RecordDecoder.decodedH1 o (i l) (j l) - (r : ℝ)| <
        1 / (l + 1 : ℝ) := fun l => (hG l).2.2.2.1
    have hval : ∀ l : ℕ, (a : ℝ) ≤ RecordDecoder.decodedValue o (i l) (j l) :=
      fun l => (hG l).2.2.2.2
    let s : ℕ → I := fun l =>
      ⟨T.h₁ (RecordDecoder.branchMeet f u p (i l) (j l)),
        RecordDecoder.h1MemI T hg.isGood
          (RecordDecoder.branchMeet_isBranchpoint (i := i l) (j := j l)
            hg (hi l) (hj l) (hij l))⟩
    have hdist_l : ∀ l : ℕ, dist (s l) r < 1 / (l + 1 : ℝ) := by
      intro l
      have h := hdist l
      have h1 : RecordDecoder.decodedH1 o (i l) (j l) =
          T.h₁ (RecordDecoder.branchMeet f u p (i l) (j l)) :=
        RecordDecoder.decodedH1_eq hg (hi l) (hj l) (hij l)
      rw [h1] at h
      rw [Subtype.dist_eq, Real.dist_eq]
      simpa [s, r] using h
    have hs : Tendsto s atTop (𝓝 r) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun l => dist_nonneg) (fun l => (hdist_l l).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hval_l : ∀ l : ℕ, (a : ℝ) ≤ T.pacPath (s l) := by
      intro l
      have h := hval l
      have h2 : RecordDecoder.decodedValue o (i l) (j l) =
          T.pacPath ⟨T.h₁ (RecordDecoder.branchMeet f u p (i l) (j l)),
            RecordDecoder.h1MemI T hg.isGood
              (RecordDecoder.branchMeet_isBranchpoint hg (hi l) (hj l) (hij l))⟩ :=
        RecordDecoder.decodedValue_eq_pacPath hg (hi l) (hj l) (hij l)
      rw [h2] at h
      simpa [s] using h
    have hc : Tendsto (fun l => T.pacPath (s l)) atTop (𝓝 (T.pacPath r)) :=
      T.pacPath.continuous.continuousAt.tendsto.comp hs
    have habs : (a : ℝ) ≤ T.pacPath r :=
      ge_of_tendsto hc (Filter.Eventually.of_forall hval_l)
    have hqaR : (q : ℝ) < (a : ℝ) := by exact_mod_cast hqa
    exact lt_of_lt_of_le hqaR habs
  · intro hq
    obtain ⟨a, hqaR, hac⟩ := exists_rat_btwn hq
    have hqa : q < a := by exact_mod_cast hqaR
    refine ⟨a, hqa, fun l => ?_⟩
    have hpos : 0 < T.pacPath r - (a : ℝ) := sub_pos.mpr hac
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.continuousAt_iff.mp T.pacPath.continuous.continuousAt (T.pacPath r - a) hpos
    have hlt_of_dist : ∀ y : I, dist y r < δ → (a : ℝ) < T.pacPath y := by
      intro y hy
      have h := hδ hy
      rw [Real.dist_eq] at h
      have h' : -(T.pacPath r - (a : ℝ)) < T.pacPath y - T.pacPath r := (abs_lt.mp h).1
      linarith
    have hdense : Dense {h : I | ∃ b, IsBranchpoint b ∧ T.h₁ b = (h : ℝ)} :=
      BranchpointDensity.dense_h₁_branchpoints_of_recoveryGood hg.isGood.recoveryGood
    have hρ : 0 < min δ (1 / (l + 1 : ℝ)) := lt_min hδpos (by positivity)
    obtain ⟨h, hhD, hhball⟩ := hdense.inter_nhds_nonempty (Metric.ball_mem_nhds r hρ)
    have hhdist : dist h r < min δ (1 / (l + 1 : ℝ)) := by
      simpa [Metric.mem_ball] using hhball
    obtain ⟨b, hb, hhb⟩ := hhD
    have hdist_b : |T.h₁ b - (r : ℝ)| < 1 / (l + 1 : ℝ) := by
      have h1 : dist h r < 1 / (l + 1 : ℝ) := hhdist.trans_le (min_le_right _ _)
      rw [Subtype.dist_eq, Real.dist_eq] at h1
      rw [← hhb] at h1
      exact h1
    have hlt_b : (a : ℝ) < T.pacPath h :=
      hlt_of_dist h (hhdist.trans_le (min_le_left _ _))
    obtain ⟨i, j, hi, hj, hij, hbm⟩ := hrep b hb
    refine ⟨i, j, ?_⟩
    refine ⟨hi, hj, hij, ?_⟩
    unfold GraphTest
    refine ⟨?_, ?_⟩
    · change |RecordDecoder.decodedH1 o i j - (r : ℝ)| < 1 / (l + 1 : ℝ)
      rw [RecordDecoder.decodedH1_eq hg hi hj hij, hbm]
      exact hdist_b
    · change (a : ℝ) ≤ RecordDecoder.decodedValue o i j
      rw [RecordDecoder.decodedValue_eq_pacPath hg hi hj hij]
      have hEq : (⟨T.h₁ (RecordDecoder.branchMeet f u p i j),
          RecordDecoder.h1MemI T hg.isGood
            (RecordDecoder.branchMeet_isBranchpoint hg hi hj hij)⟩ : I) = h := by
        apply Subtype.ext
        show T.h₁ (RecordDecoder.branchMeet f u p i j) = (h : ℝ)
        rw [hbm]
        exact hhb
      rw [hEq]
      exact hlt_b.le

/-- Almost surely, the total decoder `H` reads the Pac-Man path of the routed cut-tree from the
source triple code. -/
theorem ae_H_eq_pacPath
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      H (sourceTripleCode (e ω) (v ω) (points ω)) =
        (routedCutTree (e ω) (v ω) (points ω)).pacPath := by
  classical
  filter_upwards [RecordDecoder.ae_decoderGood hP,
    RecordDecoder.ae_exists_branchMeet_of_isBranchpoint hP] with ω hg hrep
  let f := e ω
  let u := v ω
  let p := points ω
  let T := routedCutTree f u p
  let o := sourceTripleCode f u p
  have hA : ∀ n q, A n q o ↔ (q : ℝ) < T.pacPath (densePoint n) :=
    fun n q => A_iff_of_good hg hrep n q
  have hthr : thresholdCode o = J T.pacPath := by
    funext n q
    by_cases h : (q : ℝ) < T.pacPath (densePoint n)
    · have hA' : A n q o := (hA n q).mpr h
      simp [thresholdCode, J, hA', h]
    · have hA' : ¬ A n q o := fun hh => h ((hA n q).mp hh)
      simp [thresholdCode, J, hA', h]
  exact H_eq_of_thresholdCode_eq_J hthr

/-- The threshold code is invariant under finitely supported permutations of the positive labels
fixing `0`. -/
theorem thresholdCode_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) :
    thresholdCode (CountDecoder.permObservation π o) = thresholdCode o := by
  funext n q
  by_cases h : A n q o
  · have h' : A n q (CountDecoder.permObservation π o) :=
      (A_permObservation π hπ0 hfin n q o).mpr h
    simp [thresholdCode, h, h']
  · have h' : ¬ A n q (CountDecoder.permObservation π o) :=
      fun hh => h ((A_permObservation π hπ0 hfin n q o).mp hh)
    simp [thresholdCode, h, h']

/-- Everywhere (not only almost surely), the decoder `H` is invariant under finitely supported
permutations of the positive labels fixing `0`. -/
theorem H_permObservation (π : Equiv.Perm ℕ) (hπ0 : π 0 = 0)
    (hfin : {m : ℕ | π m ≠ m}.Finite) (o : Observation) :
    H (CountDecoder.permObservation π o) = H o := by
  unfold H
  rw [thresholdCode_permObservation π hπ0 hfin o]

end PacPathDecoder

end AdditiveCoalescentCoupling
