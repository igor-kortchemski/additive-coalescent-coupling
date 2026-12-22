/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.EmpiricalPreceding
public import AdditiveCoalescentCoupling.Nodes.OrientedSeparationsCayley
public import AdditiveCoalescentCoupling.Nodes.OrientedSeparationsActual
public import AdditiveCoalescentCoupling.Nodes.PrimTruncation
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedJointPrefix
public import BGW.Fragmentation.CayleyCutComparisonAuxPrefixDeadline
public import BGW.Probability.WeakConvergence

/-!
# Sampled ranks and truncated preceding weights (Proposition 3.18, K3)

This module proves the sampled rank and truncated weight convergence used in
Proposition 3.18 (route B, K3 of the plan).  The finite source law is the Cayley tree with
independent rate-`1/√N` clocks and independent uniform sampled vertices; the limiting law is
the law of the continuum ranks and truncated record weights from I2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators Topology unitInterval symmDiff

namespace AdditiveCoalescentCoupling.SampledRankWeight

open AdditiveCoalescentCoupling.Pattern
open AdditiveCoalescentCoupling.Prim
open AdditiveCoalescentCoupling.PrimDiscovery
open AdditiveCoalescentCoupling.PrimDiscoveryLaw
open AdditiveCoalescentCoupling.PrimClockCount
open AdditiveCoalescentCoupling.PrimTruncation
open AdditiveCoalescentCoupling.EmpiricalPreceding
open BGW.Fragmentation
open BGW.Fragmentation.BrownianCutDistanceLaw
open BGW.MetricMeasure
open scoped BGW.MetricMeasure.RootedArcCompletion BGW.MetricMeasure.RootedSampledReconstruction
open BGW.Fragmentation.CayleyCutComparisonAux
open BGW.Combinatorics
open BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-! ## The clock and rooted-tree structure of a marked Cayley input -/

variable {n : ℕ}

/-- A fixed injective positive clock on the vertices of the canonical tree, used as a
measurable fallback off the full-measure set of good clocks. -/
def canonicalVertexClock (n : ℕ) (v : V n) : ℝ := (v.1 : ℝ) + 1

theorem canonicalVertexClock_pos (n : ℕ) (v : V n) (_hv : v ≠ root n) :
    0 < canonicalVertexClock n v := by
  unfold canonicalVertexClock
  positivity

theorem canonicalVertexClock_injective (n : ℕ) :
    Function.Injective (canonicalVertexClock n) := by
  intro u v h
  unfold canonicalVertexClock at h
  have h' : (u.1 : ℝ) = (v.1 : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast h')

/-- The edge clock on a tree edge. -/
def edgeClock {n : ℕ} (T : LabelledTree (n + 1)) (c : CayleyClockLabel (n + 1) → ℝ)
    (e : T.1.edgeSet) : ℝ := c (.inl e.val)

/-- The vertex clock induced by the edge clock on the parent edge of each nonroot vertex. -/
def cayleyVertexClock {n : ℕ} (T : LabelledTree (n + 1))
    (c : CayleyClockLabel (n + 1) → ℝ) (v : V n) : ℝ := by
  classical
  exact if hv : v = root n then 0 else
    edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩)

/-- The rooted tree clock on a labelled tree with positive injective edge clocks. -/
def cayleyRootedClockOfGood {n : ℕ} (T : LabelledTree (n + 1))
    (c : CayleyClockLabel (n + 1) → ℝ)
    (hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e)
    (hinj : Function.Injective (edgeClock T c)) : RootedTreeClock (V n) := by
  classical
  refine treeRootedClock T (cayleyVertexClock T c) ?_ ?_
  · intro v hv
    simp only [cayleyVertexClock, hv, dite_false]
    exact hpos _
  · intro u v huv
    by_cases hu : u = root n
    · subst u
      by_cases hv : v = root n
      · exact hv.symm
      · exfalso
        simp only [cayleyVertexClock, hv, dite_true, dite_false] at huv
        have hpos' := hpos (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩)
        linarith
    · by_cases hv : v = root n
      · subst v
        exfalso
        simp only [cayleyVertexClock, hu, dite_true, dite_false] at huv
        have hpos' := hpos (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩)
        linarith
      · have h' : edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩) =
            edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
          simpa only [cayleyVertexClock, hu, hv, dite_false] using huv
        have heq := hinj h'
        have heq' := (rootedEdgeEquiv T.2 (root n)).injective heq
        exact congrArg Subtype.val heq'

/-- Total rooted clock attached to a marked Cayley input; off the good set it uses the fixed
canonical clock. -/
def cayleyRootedClock {n : ℕ} (T : LabelledTree (n + 1))
    (c : CayleyClockLabel (n + 1) → ℝ) : RootedTreeClock (V n) := by
  classical
  exact if h : (∀ e : T.1.edgeSet, 0 < edgeClock T c e) ∧
      Function.Injective (edgeClock T c) then
    cayleyRootedClockOfGood T c h.1 h.2
  else
    treeRootedClock T (canonicalVertexClock n) (canonicalVertexClock_pos n)
      (canonicalVertexClock_injective n)

/-- On the good set, the total rooted clock is the clock induced by the edge clocks. -/
theorem cayleyRootedClock_eq_of_good {T : LabelledTree (n + 1)}
    {c : CayleyClockLabel (n + 1) → ℝ}
    (hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e)
    (hinj : Function.Injective (edgeClock T c)) :
    cayleyRootedClock T c = cayleyRootedClockOfGood T c hpos hinj := by
  classical
  unfold cayleyRootedClock
  rw [dite_eq_left ⟨hpos, hinj⟩]

/-! ## Finite comparison formulas for ranks and truncated preceding weights -/

/-- A fixed rooted clock on a labelled tree, used only to access the underlying root-path
edge sets. -/
def canonicalTreeClock (n : ℕ) (T : LabelledTree (n + 1)) : RootedTreeClock (V n) :=
  treeRootedClock T (canonicalVertexClock n) (canonicalVertexClock_pos n)
    (canonicalVertexClock_injective n)

/-- Root-path edge sets of the labelled tree, independent of the chosen clocks. -/
def treePathEdges (n : ℕ) (T : LabelledTree (n + 1)) (v : V n) : Finset (V n) :=
  (canonicalTreeClock n T).pathEdges v

theorem treeRootedClock_parent {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk) :
    (treeRootedClock T clk hpos hinj).parent = treeParent T := rfl

theorem treeRootedClock_root {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk) :
    (treeRootedClock T clk hpos hinj).root = root n := rfl

theorem pathEdges_treeRootedClock {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk) (v : V n) :
    (treeRootedClock T clk hpos hinj).pathEdges v = treePathEdges n T v := by
  unfold RootedTreeClock.pathEdges treePathEdges canonicalTreeClock
  simp only [treeRootedClock_root]
  rfl

/-- The clock of the first cut between `y` and `x`, expressed as the minimum over the
symmetric difference of their root-path edge sets. -/
def pathMinFormula {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ) (y x : V n) : ℝ := by
  classical
  let S := treePathEdges n T y ∆ treePathEdges n T x
  exact if h : S.Nonempty then S.inf' h clk else 0

/-- The formula `y <_P x`, read from the minimum clock in the symmetric difference of
root-path edge sets. -/
def lexBeforeFormula {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ) (y x : V n) : Prop := by
  classical
  let S := treePathEdges n T y ∆ treePathEdges n T x
  exact if h : S.Nonempty then ∃ e ∈ S, e ∈ treePathEdges n T x ∧ clk e = S.inf' h clk
    else False

/-- The normalized rank formula. -/
def rankFormula {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ) (x : V n) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun y : V n => lexBeforeFormula T clk y x)).card : ℝ) /
    ((n + 1 : ℕ) : ℝ)

/-- The normalized truncated preceding-weight formula. -/
def weightFormula {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ)
    (H : ℝ≥0) (x : V n) : ℝ := by
  classical
  exact (∑ y : V n,
      if lexBeforeFormula T clk y x then min (pathMinFormula T clk y x) (H : ℝ) else 0) /
    ((n + 1 : ℕ) : ℝ)

/-! ### Measurability of the formulas in the vertex clock -/

private theorem measurable_finset_inf' {ι β : Type*} [MeasurableSpace β]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → β → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : β => s.inf' hs (fun i => f i x)) := by
  apply measurable_of_Iic
  intro a
  change MeasurableSet {x : β | s.inf' hs (fun i => f i x) ≤ a}
  have hset : {x : β | s.inf' hs (fun i => f i x) ≤ a} =
      ⋃ i ∈ s, {x : β | f i x ≤ a} := by
    ext x
    simp [Finset.inf'_le_iff]
  rw [hset]
  exact MeasurableSet.biUnion s.countable_toSet fun i _ =>
    measurableSet_le (hf i) measurable_const

theorem measurable_pathMinFormula {n : ℕ} (T : LabelledTree (n + 1)) (y x : V n) :
    Measurable (fun clk : V n → ℝ => pathMinFormula T clk y x) := by
  classical
  let S := treePathEdges n T y ∆ treePathEdges n T x
  by_cases h : S.Nonempty
  · have hfun : (fun clk : V n → ℝ => pathMinFormula T clk y x) =
        fun clk => S.inf' h clk := by
      funext clk
      simp [pathMinFormula, S, h]
    rw [hfun]
    exact measurable_finset_inf' (β := V n → ℝ) S h (fun v (clk : V n → ℝ) => clk v)
      (fun v => measurable_pi_apply v)
  · have hfun : (fun clk : V n → ℝ => pathMinFormula T clk y x) = fun _ => 0 := by
      funext clk
      simp [pathMinFormula, S, h]
    rw [hfun]
    exact measurable_const

theorem measurableSet_lexBeforeFormula {n : ℕ} (T : LabelledTree (n + 1)) (y x : V n) :
    MeasurableSet {clk : V n → ℝ | lexBeforeFormula T clk y x} := by
  classical
  let S := treePathEdges n T y ∆ treePathEdges n T x
  by_cases h : S.Nonempty
  · have hset : {clk : V n → ℝ | lexBeforeFormula T clk y x} =
        ⋃ e ∈ S.filter (fun e => e ∈ treePathEdges n T x),
          {clk : V n → ℝ | clk e = S.inf' h clk} := by
      ext clk
      simp only [Set.mem_ofPred_eq, lexBeforeFormula, S, h, dite_true, Set.mem_iUnion,
        Finset.mem_filter]
      constructor
      · rintro ⟨e, heS, hex, heq⟩
        exact ⟨e, ⟨heS, hex⟩, heq⟩
      · rintro ⟨e, ⟨heS, hex⟩, heq⟩
        exact ⟨e, heS, hex, heq⟩
    rw [hset]
    refine MeasurableSet.biUnion (S.filter _).countable_toSet fun e _ => ?_
    exact measurableSet_eq_fun (measurable_pi_apply e)
      (measurable_finset_inf' (β := V n → ℝ) S h (fun v (clk : V n → ℝ) => clk v)
        (fun v => measurable_pi_apply v))
  · have hset : {clk : V n → ℝ | lexBeforeFormula T clk y x} = ∅ := by
      ext clk
      simp [lexBeforeFormula, S, h]
    rw [hset]
    exact MeasurableSet.empty

theorem measurable_rankFormula {n : ℕ} (T : LabelledTree (n + 1)) (x : V n) :
    Measurable (fun clk : V n → ℝ => rankFormula T clk x) := by
  classical
  have hsum : (fun clk : V n → ℝ => rankFormula T clk x) =
      fun clk => (∑ y : V n, if lexBeforeFormula T clk y x then (1 : ℝ) else 0) /
        ((n + 1 : ℕ) : ℝ) := by
    funext clk
    unfold rankFormula
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  rw [hsum]
  refine (Finset.measurable_sum _ fun y _ => ?_).div_const _
  exact Measurable.ite (measurableSet_lexBeforeFormula T y x) measurable_const measurable_const

theorem measurable_weightFormula {n : ℕ} (T : LabelledTree (n + 1))
    (H : ℝ≥0) (x : V n) :
    Measurable (fun clk : V n → ℝ => weightFormula T clk H x) := by
  classical
  unfold weightFormula
  refine (Finset.measurable_sum _ fun y _ => ?_).div_const _
  exact Measurable.ite (measurableSet_lexBeforeFormula T y x)
    ((measurable_pathMinFormula T y x).min measurable_const) measurable_const

theorem measurable_cayleyVertexClock {n : ℕ} (T : LabelledTree (n + 1)) :
    Measurable (fun c : CayleyClockLabel (n + 1) → ℝ => cayleyVertexClock T c) := by
  classical
  refine measurable_pi_iff.mpr fun v => ?_
  by_cases hv : v = root n
  · have hfun : (fun c : CayleyClockLabel (n + 1) → ℝ => cayleyVertexClock T c v) =
        fun _ => (0 : ℝ) := by
      funext c
      simp [cayleyVertexClock, hv]
    rw [hfun]
    exact measurable_const
  · have hfun : (fun c : CayleyClockLabel (n + 1) → ℝ => cayleyVertexClock T c v) =
        fun c => c (.inl (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩).val) := by
      funext c
      simp [cayleyVertexClock, edgeClock, hv]
    rw [hfun]
    exact measurable_pi_apply _

/-! ### The formulas agree with the rooted-tree clock on good clocks -/

theorem pathMinFormula_eq {n : ℕ} (T : LabelledTree (n + 1)) {clk : V n → ℝ}
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk)
    {y x : V n} (hyx : y ≠ x) :
    pathMinFormula T clk y x = (treeRootedClock T clk hpos hinj).pathMin y x := by
  classical
  let R := treeRootedClock T clk hpos hinj
  let S := treePathEdges n T y ∆ treePathEdges n T x
  have hS_eq : S = R.pathEdges y ∆ R.pathEdges x := by
    simp only [S, R, pathEdges_treeRootedClock T clk hpos hinj]
  have hS : S.Nonempty := by
    rw [hS_eq]
    exact R.symmDiff_nonempty_of_ne hyx
  have hfirst_mem : R.firstCut y x ∈ S := by
    rw [hS_eq]
    exact R.firstCut_mem hyx
  have hle : S.inf' hS clk ≤ clk (R.firstCut y x) :=
    Finset.inf'_le (fun v => clk v) hfirst_mem
  have hge : clk (R.firstCut y x) ≤ S.inf' hS clk := by
    rw [Finset.le_inf'_iff]
    intro e he
    exact R.clock_firstCut_le hyx (hS_eq ▸ he)
  have hinf : S.inf' hS clk = clk (R.firstCut y x) := le_antisymm hle hge
  simp only [pathMinFormula, S, hS, dite_true, RootedTreeClock.pathMin, hinf, R]
  rfl

theorem lexBeforeFormula_iff_primLt {n : ℕ} (T : LabelledTree (n + 1)) {clk : V n → ℝ}
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk)
    (y x : V n) :
    lexBeforeFormula T clk y x ↔ (treeRootedClock T clk hpos hinj).PrimLt y x := by
  classical
  let R := treeRootedClock T clk hpos hinj
  let S := treePathEdges n T y ∆ treePathEdges n T x
  have hS_eq : S = R.pathEdges y ∆ R.pathEdges x := by
    simp only [S, R, pathEdges_treeRootedClock T clk hpos hinj]
  by_cases hyx : y = x
  · subst x
    have hS : ¬ S.Nonempty := by
      simp [S]
    simpa [lexBeforeFormula, S, hS, R] using R.primLt_irrefl y
  · have hS : S.Nonempty := by
      rw [hS_eq]
      exact R.symmDiff_nonempty_of_ne hyx
    have hfirst_mem : R.firstCut y x ∈ S := by
      rw [hS_eq]
      exact R.firstCut_mem hyx
    have hle : S.inf' hS clk ≤ clk (R.firstCut y x) :=
      Finset.inf'_le (fun v => clk v) hfirst_mem
    have hge : clk (R.firstCut y x) ≤ S.inf' hS clk := by
      rw [Finset.le_inf'_iff]
      intro e he
      exact R.clock_firstCut_le hyx (hS_eq ▸ he)
    have hinf : S.inf' hS clk = clk (R.firstCut y x) := le_antisymm hle hge
    have hC : treePathEdges n T x = R.pathEdges x :=
      (pathEdges_treeRootedClock T clk hpos hinj x).symm
    have hprim : R.PrimLt y x ↔ R.firstCut y x ∈ treePathEdges n T x := by
      rw [R.primLt_iff_lexLt]
      simp only [RootedTreeClock.lexLt, hC]
    rw [hprim]
    simp only [lexBeforeFormula, S, hS, dite_true]
    constructor
    · rintro ⟨e, heS, heC, heq⟩
      have hclock_eq : clk e = clk (R.firstCut y x) := by
        rw [heq, hinf]
      have he_eq : e = R.firstCut y x := hinj hclock_eq
      simpa [he_eq] using heC
    · intro hfc
      refine ⟨R.firstCut y x, hfirst_mem, hfc, hinf.symm⟩

theorem rankFormula_eq {n : ℕ} (T : LabelledTree (n + 1)) {clk : V n → ℝ}
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk)
    (x : V n) :
    rankFormula T clk x =
      ((treeRootedClock T clk hpos hinj).primPos x : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical
  let R := treeRootedClock T clk hpos hinj
  have hfilter : (Finset.univ.filter (fun y : V n => lexBeforeFormula T clk y x)) =
      R.predecessorSet x := by
    ext y
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, RootedTreeClock.predecessorSet, R]
      using lexBeforeFormula_iff_primLt T hpos hinj y x
  rw [rankFormula, hfilter, R.card_predecessorSet]

theorem weightFormula_eq {n : ℕ} (T : LabelledTree (n + 1)) {clk : V n → ℝ}
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk)
    (H : ℝ≥0) (x : V n) :
    weightFormula T clk H x =
      (treeRootedClock T clk hpos hinj).precedingWeight (H : ℝ) x := by
  classical
  let R := treeRootedClock T clk hpos hinj
  have hfilter : R.predecessorSet x =
      Finset.univ.filter (fun y : V n => lexBeforeFormula T clk y x) := by
    ext y
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, RootedTreeClock.predecessorSet, R]
      using (lexBeforeFormula_iff_primLt T hpos hinj y x).symm
  have hsum : (∑ y : V n,
      if lexBeforeFormula T clk y x then min (pathMinFormula T clk y x) (H : ℝ) else 0) =
      ∑ y ∈ R.predecessorSet x, min (R.pathMin y x) (H : ℝ) := by
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hlex : lexBeforeFormula T clk y x
    · have hy_prim : R.PrimLt y x :=
        (lexBeforeFormula_iff_primLt T hpos hinj y x).mp hlex
      have hyx : y ≠ x := by
        intro hxy
        subst y
        exact R.primLt_irrefl x hy_prim
      simp [hlex, pathMinFormula_eq T hpos hinj hyx, R]
    · simp [hlex]
  simp only [weightFormula, hsum]
  unfold RootedTreeClock.precedingWeight RootedTreeClock.precedingMass
  simp [R, Fintype.card_fin]

/-! ### The graph-tree correspondence for root-path edge sets -/

private theorem dist_treeParent_add_one {n : ℕ} (T : LabelledTree (n + 1)) {v : V n}
    (hv : v ≠ root n) :
    T.1.dist (root n) (treeParent T v) + 1 = T.1.dist (root n) v := by
  classical
  unfold treeParent
  rw [ite_eq_right hv]
  let p := (CayleyCutComparisonAux.treePath T.2 (root n) v).val
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
  have hmem := (CayleyCutComparisonAux.mem_treePathEdges_iff T.2 (a := root n) (b := v)
    (u := p.penultimate) (v := v)).mp (SimpleGraph.Walk.mk_penultimate_end_mem_edges hnil)
  have h2 : T.1.dist p.penultimate v = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.Walk.adj_penultimate hnil)
  rw [h2] at hmem
  exact hmem.2.1

private theorem eq_treeParent_of_adj_of_dist {n : ℕ} (T : LabelledTree (n + 1)) {a z : V n}
    (hadj : T.1.Adj z a) (hdist : T.1.dist (root n) z + 1 = T.1.dist (root n) a) :
    treeParent T a = z := by
  classical
  have ha : a ≠ root n := by
    intro h
    rw [h, SimpleGraph.dist_self] at hdist
    omega
  let p := (CayleyCutComparisonAux.treePath T.2 (root n) z).val
  have hp_len : p.length = T.1.dist (root n) z :=
    BrownianCutDistanceLaw.path_length_eq_dist T.2 p
      (CayleyCutComparisonAux.treePath T.2 (root n) z).property
  let q := p.concat hadj
  have hq_len : q.length = T.1.dist (root n) a := by
    rw [SimpleGraph.Walk.length_concat, hp_len, hdist]
  have hq_path : q.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist q hq_len
  have heq : q = (CayleyCutComparisonAux.treePath T.2 (root n) a).val :=
    (T.2.existsUnique_path (root n) a).unique hq_path
      (CayleyCutComparisonAux.treePath T.2 (root n) a).property
  have hpen : q.penultimate = (CayleyCutComparisonAux.treePath T.2 (root n) a).val.penultimate :=
    congrArg SimpleGraph.Walk.penultimate heq
  rw [SimpleGraph.Walk.penultimate_concat] at hpen
  unfold treeParent
  rw [ite_eq_right ha]
  exact hpen.symm


private theorem treeParent_iterate_root_eq {n : ℕ} (T : LabelledTree (n + 1)) (m : ℕ) :
    (treeParent T)^[m] (root n) = root n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply, treeParent_root T, ih]

private theorem treeParent_iterate_dist_eq_root {n : ℕ} (T : LabelledTree (n + 1)) (y : V n) :
    (treeParent T)^[T.1.dist (root n) y] y = root n := by
  let P : ℕ → Prop := fun d => ∀ y : V n, T.1.dist (root n) y = d →
    (treeParent T)^[d] y = root n
  have hP : ∀ d, P d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro y hdy
        by_cases hy : y = root n
        · subst y
          simp [treeParent_iterate_root_eq T]
        · have hstep := dist_treeParent_add_one T hy
          have hlt : T.1.dist (root n) (treeParent T y) < d := by omega
          have hd : d = T.1.dist (root n) (treeParent T y) + 1 := by omega
          rw [hd, Function.iterate_succ_apply]
          exact ih (T.1.dist (root n) (treeParent T y)) hlt (treeParent T y) rfl
  exact hP (T.1.dist (root n) y) y rfl

private theorem treeParent_iterate_dist_add {n : ℕ} (T : LabelledTree (n + 1)) (y : V n) {k : ℕ}
    (hk : k ≤ T.1.dist (root n) y) :
    T.1.dist (root n) ((treeParent T)^[k] y) + k = T.1.dist (root n) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
      by_cases hy : y = root n
      · subst y
        simp at hk
      · have hstep := dist_treeParent_add_one T hy
        have hk' : k ≤ T.1.dist (root n) (treeParent T y) := by omega
        rw [Function.iterate_succ_apply]
        have h := ih (treeParent T y) hk'
        omega

private theorem dist_treeParent_iterate_le {n : ℕ} (T : LabelledTree (n + 1)) (y : V n) (k : ℕ) :
    T.1.dist ((treeParent T)^[k] y) y ≤ k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
      have htri := T.2.connected.dist_triangle (u := (treeParent T)^[k + 1] y)
        (v := (treeParent T)^[k] y) (w := y)
      have hadj_le : T.1.dist ((treeParent T)^[k + 1] y) ((treeParent T)^[k] y) ≤ 1 := by
        rw [Function.iterate_succ_apply']
        by_cases hv : (treeParent T)^[k] y = root n
        · simp [hv, treeParent_root T]
        · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr (adj_treeParent T hv).symm)
      have hik := ih y
      omega

private theorem exists_treeParent_iterate_eq_of_dist_add_eq {n : ℕ} (T : LabelledTree (n + 1))
    (v y : V n) (h : T.1.dist (root n) v + T.1.dist v y = T.1.dist (root n) y) :
    ∃ k : ℕ, (treeParent T)^[k] y = v := by
  let P : ℕ → Prop := fun d => ∀ v y : V n, T.1.dist v y = d →
    T.1.dist (root n) v + T.1.dist v y = T.1.dist (root n) y →
    ∃ k : ℕ, (treeParent T)^[k] y = v
  have hP : ∀ d, P d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro v y hd hcond
        by_cases hd0 : d = 0
        · have hd_eq : T.1.dist v y = 0 := by omega
          have hvy : v = y := (T.2.connected.dist_eq_zero_iff).mp hd_eq
          subst v
          exact ⟨0, rfl⟩
        · obtain ⟨q, hq⟩ := T.2.connected.exists_walk_length_eq_dist v y
          cases q with
          | nil => simp at hq; omega
          | @cons _ w _ hadj q' =>
              have hqlen : q'.length + 1 = d := by
                simpa [SimpleGraph.Walk.length_cons, hd] using hq
              have hwy_le : T.1.dist w y ≤ q'.length := by
                exact SimpleGraph.dist_le (by simpa using q')
              have hvw : T.1.dist v w = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr hadj
              have hwy_eq : T.1.dist w y = q'.length := by
                have htri := T.2.connected.dist_triangle (u := v) (v := w) (w := y)
                rw [hvw] at htri
                omega
              have hwd : T.1.dist w y = d - 1 := by omega
              have hw_eq : T.1.dist (root n) w = T.1.dist (root n) v + 1 := by
                have htri := T.2.connected.dist_triangle (u := root n) (v := w) (w := y)
                have htri' := T.2.connected.dist_triangle (u := root n) (v := v) (w := w)
                have hA : T.1.dist (root n) v + T.1.dist w y + 1 = T.1.dist (root n) y := by
                  omega
                have hC : T.1.dist (root n) v + 1 ≤ T.1.dist (root n) w := by omega
                have hD : T.1.dist (root n) w ≤ T.1.dist (root n) v + 1 := by omega
                omega
              have hw_cond : T.1.dist (root n) w + T.1.dist w y = T.1.dist (root n) y := by
                omega
              have hlt : T.1.dist w y < d := by omega
              obtain ⟨k, hk⟩ := ih (T.1.dist w y) hlt w y rfl hw_cond
              refine ⟨k + 1, ?_⟩
              rw [Function.iterate_succ_apply']
              rw [hk]
              exact eq_treeParent_of_adj_of_dist T hadj hw_eq.symm
  exact hP (T.1.dist v y) v y rfl h

private theorem treeParent_iterate_eq_iff_dist_add_eq {n : ℕ} (T : LabelledTree (n + 1))
    (v y : V n) :
    (∃ k : ℕ, (treeParent T)^[k] y = v) ↔
      T.1.dist (root n) v + T.1.dist v y = T.1.dist (root n) y := by
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k ≤ T.1.dist (root n) y
    · have hadd := treeParent_iterate_dist_add T y hk
      have hle := dist_treeParent_iterate_le T y k
      have htri := T.2.connected.dist_triangle (u := root n)
        (v := (treeParent T)^[k] y) (w := y)
      omega
    · have hroot : (treeParent T)^[k] y = root n := by
        have hstep := treeParent_iterate_dist_eq_root T y
        have hk' : k = (k - T.1.dist (root n) y) + T.1.dist (root n) y := by omega
        rw [hk', Function.iterate_add_apply, hstep]
        exact treeParent_iterate_root_eq T (k - T.1.dist (root n) y)
      rw [hroot, SimpleGraph.dist_self, zero_add, SimpleGraph.dist_comm]
  · exact exists_treeParent_iterate_eq_of_dist_add_eq T v y

private theorem rootedEdge_mem_treePath_iff {n : ℕ} (T : LabelledTree (n + 1))
    (y : V n) (v : {v : V n // v ≠ root n}) :
    (rootedEdgeEquiv T.2 (root n) v).val ∈
        (CayleyCutComparisonAux.treePath T.2 (root n) y).val.edges ↔
      T.1.dist (root n) v.val + T.1.dist v.val y = T.1.dist (root n) y := by
  classical
  let z := v.val
  let p := (CayleyCutComparisonAux.treePath T.2 (root n) z).val
  let w := p.penultimate
  have he : (rootedEdgeEquiv T.2 (root n) v).val = s(w, z) :=
    rootedEdgeEquiv_val T.2 (root n) v
  have hmemv : s(w, z) ∈ p.edges := by
    simpa [p, z] using (SimpleGraph.Walk.mk_penultimate_end_mem_edges
      (p := p) (SimpleGraph.Walk.not_nil_of_ne (p := p) (Ne.symm v.property)))
  have hpend := (CayleyCutComparisonAux.mem_pathEdges_iff T.2 p
    (CayleyCutComparisonAux.treePath T.2 (root n) z).property).mp hmemv
  have hadj : T.1.Adj w z := hpend.1
  have hdwz : T.1.dist w z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hpar : T.1.dist (root n) w + 1 = T.1.dist (root n) z := by
    have := hpend.2.1
    rwa [hdwz] at this
  constructor
  · intro hm
    rw [he] at hm
    exact ((CayleyCutComparisonAux.mem_treePathEdges_iff T.2 (a := root n) (b := y)
      (u := w) (v := z)).mp hm).2.2
  · intro hzy
    change T.1.dist (root n) z + T.1.dist z y = T.1.dist (root n) y at hzy
    rw [he, CayleyCutComparisonAux.mem_treePathEdges_iff]
    refine ⟨hadj, ?_, hzy⟩
    have htri1 : T.1.dist w y ≤ T.1.dist w z + T.1.dist z y := T.2.connected.dist_triangle
    rw [hdwz] at htri1
    have htri2 : T.1.dist (root n) y ≤ T.1.dist (root n) w + T.1.dist w y :=
      T.2.connected.dist_triangle
    omega

private theorem mem_treePathEdges_iff_dist_add_eq {n : ℕ} (T : LabelledTree (n + 1))
    (v y : V n) :
    v ∈ treePathEdges n T y ↔
      v ≠ root n ∧ T.1.dist (root n) v + T.1.dist v y = T.1.dist (root n) y := by
  classical
  let R := canonicalTreeClock n T
  have hroot : R.root = root n := rfl
  have hpar : R.parent = treeParent T := rfl
  constructor
  · intro hv
    change v ∈ R.pathEdges y at hv
    rw [RootedTreeClock.mem_pathEdges_iff] at hv
    refine ⟨?_, ?_⟩
    · simpa [hroot] using hv.1
    · have hanc : R.IsAncestor v y := hv.2
      have hanc' : ∃ k : ℕ, (treeParent T)^[k] y = v := by
        simpa [RootedTreeClock.IsAncestor, hpar] using hanc
      exact (treeParent_iterate_eq_iff_dist_add_eq T v y).mp hanc'
  · rintro ⟨hv, hdist⟩
    change v ∈ R.pathEdges y
    rw [RootedTreeClock.mem_pathEdges_iff]
    refine ⟨by simpa [hroot] using hv, ?_⟩
    have hanc' : ∃ k : ℕ, (treeParent T)^[k] y = v :=
      (treeParent_iterate_eq_iff_dist_add_eq T v y).mpr hdist
    simpa [RootedTreeClock.IsAncestor, hpar] using hanc'


private theorem mem_treePath_iff_edge_mem_pathEdges {n : ℕ} (T : LabelledTree (n + 1))
    (e : T.1.edgeSet) (y : V n) :
    e.val ∈ (CayleyCutComparisonAux.treePath T.2 (root n) y).val.edges ↔
      ((rootedEdgeEquiv T.2 (root n)).symm e).val ∈ treePathEdges n T y := by
  classical
  let v := (rootedEdgeEquiv T.2 (root n)).symm e
  have hve : rootedEdgeEquiv T.2 (root n) v = e :=
    Equiv.apply_symm_apply (rootedEdgeEquiv T.2 (root n)) e
  rw [← hve]
  simp only [Equiv.symm_apply_apply]
  have hthird : (T.1.dist (root n) v.val + T.1.dist v.val y = T.1.dist (root n) y) ↔
      v.val ∈ treePathEdges n T y := by
    rw [mem_treePathEdges_iff_dist_add_eq T v.val y]
    exact ⟨fun h => ⟨v.property, h⟩, fun h => h.2⟩
  exact (rootedEdge_mem_treePath_iff T y v).trans hthird

private theorem finiteEdgePattern_iff {n M : ℕ} (T : LabelledTree (n + 1))
    (x : Fin M → V n) (e : T.1.edgeSet) (i : Fin M) :
    i ∈ finiteEdgePattern T.2 (root n) x e ↔
      ((rootedEdgeEquiv T.2 (root n)).symm e).val ∈ treePathEdges n T (x i) := by
  classical
  simp only [finiteEdgePattern, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_treePath_iff_edge_mem_pathEdges T e (x i)

/-- Edges whose root-path pattern contains `i` but not `j`. -/
def sideEdges {n M : ℕ} (T : LabelledTree (n + 1)) (x : Fin M → V n) (i j : Fin M) :
    Finset T.1.edgeSet := by
  classical
  exact Finset.univ.filter (fun e =>
    i ∈ finiteEdgePattern T.2 (root n) x e ∧ j ∉ finiteEdgePattern T.2 (root n) x e)

private theorem fold_min_union {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → WithTop ℝ) :
    (s ∪ t).fold min ⊤ f = min (s.fold min ⊤ f) (t.fold min ⊤ f) := by
  apply le_antisymm
  · refine le_min_iff.mpr ⟨?_, ?_⟩
    · by_contra h
      have hlt : s.fold min ⊤ f < (s ∪ t).fold min ⊤ f := not_le.mp h
      have hb : s.fold min ⊤ f < (⊤ : WithTop ℝ) := lt_of_lt_of_le hlt le_top
      have hlt' := hlt
      rw [Finset.lt_fold_min] at hlt'
      have hall : ∀ a ∈ s ∪ t, s.fold min ⊤ f < f a := hlt'.2
      have hcontra : s.fold min ⊤ f < s.fold min ⊤ f := by
        rw [Finset.lt_fold_min]
        exact ⟨hb, fun a ha => hall a (Finset.mem_union_left t ha)⟩
      exact lt_irrefl _ hcontra
    · by_contra h
      have hlt : t.fold min ⊤ f < (s ∪ t).fold min ⊤ f := not_le.mp h
      have hb : t.fold min ⊤ f < (⊤ : WithTop ℝ) := lt_of_lt_of_le hlt le_top
      have hlt' := hlt
      rw [Finset.lt_fold_min] at hlt'
      have hall : ∀ a ∈ s ∪ t, t.fold min ⊤ f < f a := hlt'.2
      have hcontra : t.fold min ⊤ f < t.fold min ⊤ f := by
        rw [Finset.lt_fold_min]
        exact ⟨hb, fun a ha => hall a (Finset.mem_union_right s ha)⟩
      exact lt_irrefl _ hcontra
  · by_contra h
    have hlt : (s ∪ t).fold min ⊤ f < min (s.fold min ⊤ f) (t.fold min ⊤ f) := not_le.mp h
    have htop : (s ∪ t).fold min ⊤ f < (⊤ : WithTop ℝ) := lt_of_lt_of_le hlt le_top
    have hs : (s ∪ t).fold min ⊤ f < s.fold min ⊤ f :=
      lt_of_lt_of_le hlt (min_le_left _ _)
    have ht : (s ∪ t).fold min ⊤ f < t.fold min ⊤ f :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    have hs' := hs
    rw [Finset.lt_fold_min] at hs'
    have ht' := ht
    rw [Finset.lt_fold_min] at ht'
    have hxs : ∀ a ∈ s, (s ∪ t).fold min ⊤ f < f a :=
      fun a ha => hs'.2 a ha
    have hxt : ∀ a ∈ t, (s ∪ t).fold min ⊤ f < f a :=
      fun a ha => ht'.2 a ha
    have hcontra : (s ∪ t).fold min ⊤ f < (s ∪ t).fold min ⊤ f := by
      rw [Finset.lt_fold_min]
      refine ⟨htop, fun a ha => by
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hxs a ha
        · exact hxt a ha⟩
    exact lt_irrefl _ hcontra

private theorem fold_min_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → WithTop ℝ) :
    s.fold min ⊤ (fun i => (t i).fold min ⊤ f) = (s.biUnion t).fold min ⊤ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.biUnion_insert, fold_min_union, ih]

private theorem minClockOfBlock_eq_fold {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (s : Finset G.edgeSet) (c : G.edgeSet → ℝ) :
    minClockOfBlock s c = s.fold min ⊤ (fun e => (c e : WithTop ℝ)) := by
  classical
  by_cases h : s.Nonempty
  · simp only [minClockOfBlock, h, dite_true]
    apply le_antisymm
    · rw [Finset.le_fold_min]
      refine ⟨le_top, fun e he => ?_⟩
      exact WithTop.coe_le_coe.mpr (Finset.inf'_le c he)
    · rw [Finset.fold_min_le]
      right
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s c h
      have hinf : s.inf' h c = c a :=
        le_antisymm (Finset.inf'_le c ha) (Finset.le_inf' h c fun b hb => hmin b hb)
      exact ⟨a, ha, by simp [hinf]⟩
  · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst hemp
    simp [minClockOfBlock]

private theorem fold_minPatternClock_side {n M : ℕ} (T : LabelledTree (n + 1))
    (x : Fin M → V n) (c : T.1.edgeSet → ℝ) (i j : Fin M) :
    (sidePatterns i j).fold min ⊤ (minPatternClock T.2 (root n) x c) =
      (sideEdges T x i j).fold min ⊤ (fun e => (c e : WithTop ℝ)) := by
  classical
  have hfun : minPatternClock T.2 (root n) x c =
      fun A : NonemptyPattern M => (edgePatternBlock T.2 (root n) x A).fold min ⊤
        (fun e => (c e : WithTop ℝ)) := by
    funext A
    exact minClockOfBlock_eq_fold (edgePatternBlock T.2 (root n) x A) c
  have hunion : (sidePatterns i j).biUnion (edgePatternBlock T.2 (root n) x) =
      sideEdges T x i j := by
    ext e
    simp only [sideEdges, Finset.mem_biUnion, sidePatterns, Finset.mem_filter, Finset.mem_univ,
      true_and, edgePatternBlock]
    constructor
    · rintro ⟨A, ⟨hAi, hAj⟩, heA⟩
      have hpat : finiteEdgePattern T.2 (root n) x e = A.1 := by
        simpa using heA
      exact ⟨by simpa [hpat] using hAi, by simpa [hpat] using hAj⟩
    · rintro ⟨hAi, hAj⟩
      let A : NonemptyPattern M := ⟨finiteEdgePattern T.2 (root n) x e, ⟨i, hAi⟩⟩
      refine ⟨A, ⟨hAi, hAj⟩, ?_⟩
      simp [A]
  rw [hfun, fold_min_biUnion, hunion]


private theorem cayleyVertexClock_apply {n : ℕ} {T : LabelledTree (n + 1)}
    {c : CayleyClockLabel (n + 1) → ℝ} {v : V n} (hv : v ≠ root n) :
    cayleyVertexClock T c v = edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
  simp [cayleyVertexClock, hv]

private theorem mem_sideEdges_iff_pathEdges {n M : ℕ} (T : LabelledTree (n + 1))
    (x : Fin M → V n) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk)
    (i j : Fin M) (e : T.1.edgeSet) :
    e ∈ sideEdges T x i j ↔
      ((rootedEdgeEquiv T.2 (root n)).symm e).val ∈
          (treeRootedClock T clk hpos hinj).pathEdges (x i) ∧
        ((rootedEdgeEquiv T.2 (root n)).symm e).val ∉
          (treeRootedClock T clk hpos hinj).pathEdges (x j) := by
  classical
  simp only [sideEdges, Finset.mem_filter, Finset.mem_univ, true_and, finiteEdgePattern_iff,
    pathEdges_treeRootedClock T clk hpos hinj]

private theorem fold_min_le_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → WithTop ℝ} {a : α} (ha : a ∈ s) :
    s.fold min ⊤ f ≤ f a := by
  rw [Finset.fold_min_le]
  exact Or.inr ⟨a, ha, le_rfl⟩

private theorem le_fold_min_of_forall {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → WithTop ℝ} {c : WithTop ℝ} (h : ∀ a ∈ s, c ≤ f a) :
    c ≤ s.fold min ⊤ f := by
  rw [Finset.le_fold_min]
  exact ⟨le_top, h⟩

private theorem lt_fold_min_of_forall {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → WithTop ℝ} {c : WithTop ℝ} (hc : c < ⊤) (h : ∀ a ∈ s, c < f a) :
    c < s.fold min ⊤ f := by
  rw [Finset.lt_fold_min]
  exact ⟨hc, h⟩

private theorem sideEdges_endpoint_mem_symmDiff {n M : ℕ} (T : LabelledTree (n + 1))
    (x : Fin M → V n) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk)
    {i j : Fin M} {e : T.1.edgeSet}
    (he : e ∈ sideEdges T x i j ∨ e ∈ sideEdges T x j i) :
    ((rootedEdgeEquiv T.2 (root n)).symm e).val ∈
      (treeRootedClock T clk hpos hinj).pathEdges (x i) ∆
        (treeRootedClock T clk hpos hinj).pathEdges (x j) := by
  classical
  rcases he with he | he
  · have h := (mem_sideEdges_iff_pathEdges T x clk hpos hinj i j e).mp he
    exact Finset.mem_symmDiff.mpr (Or.inl ⟨h.1, h.2⟩)
  · have h := (mem_sideEdges_iff_pathEdges T x clk hpos hinj j i e).mp he
    exact Finset.mem_symmDiff.mpr (Or.inr ⟨h.1, h.2⟩)

private theorem sideFold_lt_iff {n M : ℕ} (T : LabelledTree (n + 1))
    (x : Fin M → V n) {c : CayleyClockLabel (n + 1) → ℝ}
    (hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e)
    (hinj : Function.Injective (edgeClock T c)) (i j : Fin M) (hxy : x i ≠ x j) :
    let R := cayleyRootedClockOfGood T c hpos hinj
    let sideFold (a b : Fin M) :=
      (sideEdges T x a b).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ))
    sideFold i j < sideFold j i ↔ R.PrimLt (x j) (x i) := by
  classical
  intro R sideFold
  let clk := cayleyVertexClock T c
  have hvpos : ∀ v : V n, v ≠ root n → 0 < clk v := by
    intro v hv
    change 0 < cayleyVertexClock T c v
    rw [cayleyVertexClock_apply hv]
    exact hpos _
  have hvinj : Function.Injective clk := by
    intro u v huv
    by_cases hu : u = root n
    · subst u
      by_cases hv : v = root n
      · exact hv.symm
      · exfalso
        have h1 : clk (root n) = 0 := by simp [clk, cayleyVertexClock]
        have h2 : 0 < clk v := hvpos v hv
        linarith
    · by_cases hv : v = root n
      · subst v
        exfalso
        have h1 : clk (root n) = 0 := by simp [clk, cayleyVertexClock]
        have h2 : 0 < clk u := hvpos u hu
        linarith
      · have h' : edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩) =
            edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
          change cayleyVertexClock T c u = cayleyVertexClock T c v at huv
          simpa only [cayleyVertexClock_apply hu, cayleyVertexClock_apply hv] using huv
        exact congrArg Subtype.val ((rootedEdgeEquiv T.2 (root n)).injective (hinj h'))
  have hR : treeRootedClock T clk hvpos hvinj = R := by
    rfl
  have hmem_symm : R.firstCut (x i) (x j) ∈ R.pathEdges (x i) ∆ R.pathEdges (x j) :=
    R.firstCut_mem hxy
  have hv0_ne : R.firstCut (x i) (x j) ≠ root n := by
    intro hroot
    have hrootR : R.firstCut (x i) (x j) = R.root := hroot
    rcases Finset.mem_symmDiff.mp hmem_symm with h | h
    · exact R.root_notMem_pathEdges (x i) (hrootR ▸ h.1)
    · exact R.root_notMem_pathEdges (x j) (hrootR ▸ h.1)
  let e0 : T.1.edgeSet := rootedEdgeEquiv T.2 (root n) ⟨R.firstCut (x i) (x j), hv0_ne⟩
  have he0_clock : R.clock (R.firstCut (x i) (x j)) = edgeClock T c e0 := by
    change cayleyVertexClock T c (R.firstCut (x i) (x j)) = edgeClock T c e0
    rw [cayleyVertexClock_apply hv0_ne]
  have he0_side_iff : e0 ∈ sideEdges T x i j ↔ R.firstCut (x i) (x j) ∈ R.pathEdges (x i) := by
    rw [mem_sideEdges_iff_pathEdges T x clk hvpos hvinj i j e0]
    have hsymm : ((rootedEdgeEquiv T.2 (root n)).symm e0).val = R.firstCut (x i) (x j) := by
      simp [e0]
    rw [hsymm]
    constructor
    · intro h; exact h.1
    · intro hi
      refine ⟨hi, ?_⟩
      intro hj
      rcases Finset.mem_symmDiff.mp hmem_symm with h | h
      · exact h.2 hj
      · exact h.2 hi
  have hge : ∀ {e : T.1.edgeSet}, (e ∈ sideEdges T x i j ∨ e ∈ sideEdges T x j i) →
      (edgeClock T c e0 : WithTop ℝ) ≤ (edgeClock T c e : WithTop ℝ) := by
    intro e he
    let v := (rootedEdgeEquiv T.2 (root n)).symm e
    have hvm := sideEdges_endpoint_mem_symmDiff T x clk hvpos hvinj he
    have hle : R.clock (R.firstCut (x i) (x j)) ≤ R.clock v.val :=
      R.clock_firstCut_le hxy hvm
    have hv_eq : R.clock v.val = edgeClock T c e := by
      change cayleyVertexClock T c v.val = edgeClock T c e
      rw [cayleyVertexClock_apply v.property]
      have hve : rootedEdgeEquiv T.2 (root n) ⟨v.val, v.property⟩ = e := by
        change rootedEdgeEquiv T.2 (root n) ((rootedEdgeEquiv T.2 (root n)).symm e) = e
        exact Equiv.apply_symm_apply _ e
      rw [hve]
    rw [he0_clock, hv_eq] at hle
    exact WithTop.coe_le_coe.mpr hle
  have hgt : ∀ {e : T.1.edgeSet}, (e ∈ sideEdges T x i j ∨ e ∈ sideEdges T x j i) →
      e ≠ e0 → (edgeClock T c e0 : WithTop ℝ) < (edgeClock T c e : WithTop ℝ) := by
    intro e he hne
    have hle : edgeClock T c e0 ≤ edgeClock T c e := WithTop.coe_le_coe.mp (hge he)
    exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle (fun hEq => hne (hinj hEq).symm))
  -- The two possible positions of the first-cut edge
  by_cases hmem_i : e0 ∈ sideEdges T x i j
  · have hnot_j : e0 ∉ sideEdges T x j i := by
      intro hj
      have hi := (mem_sideEdges_iff_pathEdges T x clk hvpos hvinj i j e0).mp hmem_i
      have hj' := (mem_sideEdges_iff_pathEdges T x clk hvpos hvinj j i e0).mp hj
      exact hi.2 hj'.1
    have hi_le : sideFold i j ≤ (edgeClock T c e0 : WithTop ℝ) := by
      apply fold_min_le_of_mem (a := e0) hmem_i
    have hj_gt : (edgeClock T c e0 : WithTop ℝ) < sideFold j i := by
      apply lt_fold_min_of_forall
      · exact WithTop.coe_lt_top _
      · intro e he
        exact hgt (Or.inr he) (fun hEq => hnot_j (hEq ▸ he))
    have hcmp : sideFold i j < sideFold j i := lt_of_le_of_lt hi_le hj_gt
    have hprim : R.PrimLt (x j) (x i) := by
      have hfirst_i := he0_side_iff.mp hmem_i
      rw [R.primLt_iff_lexLt]
      simpa only [RootedTreeClock.lexLt, R.firstCut_symm] using hfirst_i
    constructor
    · intro _; exact hprim
    · intro _; exact hcmp
  · have hmem_j : e0 ∈ sideEdges T x j i := by
      have hv_mem : ((rootedEdgeEquiv T.2 (root n)).symm e0).val ∈
          R.pathEdges (x i) ∆ R.pathEdges (x j) := by
        simpa [e0] using hmem_symm
      rw [mem_sideEdges_iff_pathEdges T x clk hvpos hvinj j i e0]
      have hsymm : ((rootedEdgeEquiv T.2 (root n)).symm e0).val = R.firstCut (x i) (x j) := by
        simp [e0]
      rw [hsymm] at hv_mem
      rw [hR, hsymm]
      rcases Finset.mem_symmDiff.mp hv_mem with h | h
      · exfalso
        apply hmem_i
        rw [he0_side_iff]
        exact h.1
      · exact ⟨h.1, h.2⟩
    have hj_le : sideFold j i ≤ (edgeClock T c e0 : WithTop ℝ) :=
      fold_min_le_of_mem (a := e0) hmem_j
    have hi_gt : (edgeClock T c e0 : WithTop ℝ) < sideFold i j := by
      apply lt_fold_min_of_forall
      · exact WithTop.coe_lt_top _
      · intro e he
        exact hgt (Or.inl he) (fun hEq => hmem_i (hEq ▸ he))
    have hnot_cmp : ¬ sideFold i j < sideFold j i := fun hlt =>
      not_lt_of_ge (le_trans hj_le hi_gt.le) hlt
    have hnot_mem : ¬ R.PrimLt (x j) (x i) := by
      intro hprim
      apply hmem_i
      apply he0_side_iff.mpr
      rw [R.primLt_iff_lexLt] at hprim
      simpa only [RootedTreeClock.lexLt, R.firstCut_symm] using hprim
    constructor
    · intro hlt; exact (hnot_cmp hlt).elim
    · intro hprim; exact (hnot_mem hprim).elim


private theorem sideFold_min_eq_firstCut {n M : ℕ} (T : LabelledTree (n + 1))
    (x : Fin M → V n) {c : CayleyClockLabel (n + 1) → ℝ}
    (hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e)
    (hinj : Function.Injective (edgeClock T c)) (i j : Fin M) (hxy : x i ≠ x j) :
    let R := cayleyRootedClockOfGood T c hpos hinj
    min ((sideEdges T x i j).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ)))
        ((sideEdges T x j i).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ))) =
      (R.clock (R.firstCut (x i) (x j)) : WithTop ℝ) := by
  classical
  intro R
  let clk := cayleyVertexClock T c
  have hvpos : ∀ v : V n, v ≠ root n → 0 < clk v := by
    intro v hv
    change 0 < cayleyVertexClock T c v
    rw [cayleyVertexClock_apply hv]
    exact hpos _
  have hvinj : Function.Injective clk := by
    intro u v huv
    by_cases hu : u = root n
    · subst u
      by_cases hv : v = root n
      · exact hv.symm
      · exfalso
        have h1 : clk (root n) = 0 := by simp [clk, cayleyVertexClock]
        have h2 : 0 < clk v := hvpos v hv
        linarith
    · by_cases hv : v = root n
      · subst v
        exfalso
        have h1 : clk (root n) = 0 := by simp [clk, cayleyVertexClock]
        have h2 : 0 < clk u := hvpos u hu
        linarith
      · have h' : edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩) =
            edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
          change cayleyVertexClock T c u = cayleyVertexClock T c v at huv
          simpa only [cayleyVertexClock_apply hu, cayleyVertexClock_apply hv] using huv
        exact congrArg Subtype.val ((rootedEdgeEquiv T.2 (root n)).injective (hinj h'))
  have hR : treeRootedClock T clk hvpos hvinj = R := rfl
  have hmem_symm : R.firstCut (x i) (x j) ∈ R.pathEdges (x i) ∆ R.pathEdges (x j) :=
    R.firstCut_mem hxy
  have hv0_ne : R.firstCut (x i) (x j) ≠ root n := by
    intro hroot
    have hrootR : R.firstCut (x i) (x j) = R.root := hroot
    rcases Finset.mem_symmDiff.mp hmem_symm with h | h
    · exact R.root_notMem_pathEdges (x i) (hrootR ▸ h.1)
    · exact R.root_notMem_pathEdges (x j) (hrootR ▸ h.1)
  let e0 : T.1.edgeSet := rootedEdgeEquiv T.2 (root n) ⟨R.firstCut (x i) (x j), hv0_ne⟩
  have he0_clock : R.clock (R.firstCut (x i) (x j)) = edgeClock T c e0 := by
    change cayleyVertexClock T c (R.firstCut (x i) (x j)) = edgeClock T c e0
    rw [cayleyVertexClock_apply hv0_ne]
  have hsymm : ((rootedEdgeEquiv T.2 (root n)).symm e0).val = R.firstCut (x i) (x j) := by
    simp [e0]
  have he0_side : e0 ∈ sideEdges T x i j ∨ e0 ∈ sideEdges T x j i := by
    rw [mem_sideEdges_iff_pathEdges T x clk hvpos hvinj, mem_sideEdges_iff_pathEdges T x clk hvpos hvinj]
    rw [hsymm]
    rcases Finset.mem_symmDiff.mp hmem_symm with h | h
    · exact Or.inl ⟨h.1, h.2⟩
    · exact Or.inr ⟨h.1, h.2⟩
  have hge : ∀ {e : T.1.edgeSet}, (e ∈ sideEdges T x i j ∨ e ∈ sideEdges T x j i) →
      (edgeClock T c e0 : WithTop ℝ) ≤ (edgeClock T c e : WithTop ℝ) := by
    intro e he
    let v := (rootedEdgeEquiv T.2 (root n)).symm e
    have hvm := sideEdges_endpoint_mem_symmDiff T x clk hvpos hvinj he
    have hle : R.clock (R.firstCut (x i) (x j)) ≤ R.clock v.val :=
      R.clock_firstCut_le hxy (by simpa [hR] using hvm)
    have hv_eq : R.clock v.val = edgeClock T c e := by
      change cayleyVertexClock T c v.val = edgeClock T c e
      rw [cayleyVertexClock_apply v.property]
      have hve : rootedEdgeEquiv T.2 (root n) ⟨v.val, v.property⟩ = e := by
        change rootedEdgeEquiv T.2 (root n) ((rootedEdgeEquiv T.2 (root n)).symm e) = e
        exact Equiv.apply_symm_apply _ e
      rw [hve]
    rw [he0_clock, hv_eq] at hle
    exact WithTop.coe_le_coe.mpr hle
  -- Lower bound: every edge in either side has clock at least the first-cut clock.
  have hlower : (edgeClock T c e0 : WithTop ℝ) ≤
      min ((sideEdges T x i j).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ)))
          ((sideEdges T x j i).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ))) := by
    refine le_min_iff.mpr ⟨?_, ?_⟩
    · apply le_fold_min_of_forall
      intro e he
      exact hge (Or.inl he)
    · apply le_fold_min_of_forall
      intro e he
      exact hge (Or.inr he)
  -- Upper bound: the side containing the first-cut edge has fold at most its clock.
  have hupper : min ((sideEdges T x i j).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ)))
      ((sideEdges T x j i).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ))) ≤
      (edgeClock T c e0 : WithTop ℝ) := by
    rcases he0_side with h | h
    · exact le_trans (min_le_left _ _) (fold_min_le_of_mem (a := e0) h)
    · exact le_trans (min_le_right _ _) (fold_min_le_of_mem (a := e0) h)
  have hmin : min ((sideEdges T x i j).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ)))
      ((sideEdges T x j i).fold min ⊤ (fun e => (edgeClock T c e : WithTop ℝ))) =
      (edgeClock T c e0 : WithTop ℝ) := le_antisymm hupper hlower
  rw [hmin, he0_clock]


private theorem finiteTreeRace_coords {n M : ℕ} (T : LabelledTree (n + 1))
    (x : Fin M → V n) {c : CayleyClockLabel (n + 1) → ℝ}
    (hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e)
    (hinj : Function.Injective (edgeClock T c)) (H : ℝ≥0) (p : PairIndex M) :
    let R := cayleyRootedClockOfGood T c hpos hinj
    let ec : T.1.edgeSet → ℝ := fun e => edgeClock T c e
    let race := finiteTreeRace T.2 (root n) x (H : ℝ) ec
    (R.PrimLt (x p.1.2) (x p.1.1) →
      race p = (1, (race p).2) ∧
        (race p).1 * (race p).2 = min (R.pathMin (x p.1.2) (x p.1.1)) (H : ℝ)) ∧
      (¬ R.PrimLt (x p.1.2) (x p.1.1) →
        race p = (0, (race p).2) ∧ (race p).1 * (race p).2 = 0) := by
  classical
  intro R ec race
  let i := p.1.1
  let j := p.1.2
  have hij : i ≠ j := p.2
  let SFold (a b : Fin M) : WithTop ℝ :=
    (sidePatterns a b).fold min ⊤ (minPatternClock T.2 (root n) x ec)
  have hSFold_eq (a b : Fin M) :
      SFold a b = (sideEdges T x a b).fold min ⊤
        (fun e => (edgeClock T c e : WithTop ℝ)) := by
    simpa [SFold, ec] using fold_minPatternClock_side T x ec a b
  have helig : (eligiblePatterns i j).fold min ⊤ (minPatternClock T.2 (root n) x ec) =
      min (SFold i j) (SFold j i) := by
    unfold SFold
    rw [eligiblePatterns_eq_union i j, fold_min_union]
  have hrace_def : race p = raceOfMin (H : ℝ) (minPatternClock T.2 (root n) x ec) p := rfl
  have hrace_apply : race p =
      (if SFold i j < SFold j i then (1 : ℝ) else 0,
        truncTop (H : ℝ) (eligiblePatterns i j |>.fold min ⊤
          (minPatternClock T.2 (root n) x ec))) := by
    rw [hrace_def]
    rfl
  by_cases hxy : x i = x j
  · have hempty_ij : sideEdges T x i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hm := (mem_sideEdges_iff_pathEdges T x (cayleyVertexClock T c) (by
        intro v hv
        rw [cayleyVertexClock_apply hv]
        exact hpos _) (by
          intro u v huv
          by_cases hu : u = root n
          · subst u
            by_cases hv : v = root n
            · exact hv.symm
            · exfalso
              have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
              have h2 : 0 < cayleyVertexClock T c v := by
                rw [cayleyVertexClock_apply hv]; exact hpos _
              linarith
          · by_cases hv : v = root n
            · subst v
              exfalso
              have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
              have h2 : 0 < cayleyVertexClock T c u := by
                rw [cayleyVertexClock_apply hu]; exact hpos _
              linarith
            · have h' : edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩) =
                  edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
                change cayleyVertexClock T c u = cayleyVertexClock T c v at huv
                simpa only [cayleyVertexClock_apply hu, cayleyVertexClock_apply hv] using huv
              exact congrArg Subtype.val ((rootedEdgeEquiv T.2 (root n)).injective (hinj h'))) i j e).mp he
      exact hm.2 (by rw [← hxy]; exact hm.1)
    have hempty_ji : sideEdges T x j i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hm := (mem_sideEdges_iff_pathEdges T x (cayleyVertexClock T c) (by
        intro v hv
        rw [cayleyVertexClock_apply hv]
        exact hpos _) (by
          intro u v huv
          by_cases hu : u = root n
          · subst u
            by_cases hv : v = root n
            · exact hv.symm
            · exfalso
              have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
              have h2 : 0 < cayleyVertexClock T c v := by
                rw [cayleyVertexClock_apply hv]; exact hpos _
              linarith
          · by_cases hv : v = root n
            · subst v
              exfalso
              have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
              have h2 : 0 < cayleyVertexClock T c u := by
                rw [cayleyVertexClock_apply hu]; exact hpos _
              linarith
            · have h' : edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩) =
                  edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
                change cayleyVertexClock T c u = cayleyVertexClock T c v at huv
                simpa only [cayleyVertexClock_apply hu, cayleyVertexClock_apply hv] using huv
              exact congrArg Subtype.val ((rootedEdgeEquiv T.2 (root n)).injective (hinj h'))) j i e).mp he
      exact hm.2 (hxy ▸ hm.1)
    have hfi : SFold i j = ⊤ := by
      rw [hSFold_eq i j, hempty_ij]; simp
    have hfj : SFold j i = ⊤ := by
      rw [hSFold_eq j i, hempty_ji]; simp
    have hnot : ¬ R.PrimLt (x j) (x i) := by
      rw [← hxy]
      exact R.primLt_irrefl (x i)
    constructor
    · intro hp; exact absurd hp (by simpa [i, j] using hnot)
    · intro _
      constructor
      · rw [hrace_apply]; simp [hfi, hfj, i, j]
      · rw [hrace_apply]; simp [hfi, hfj, i, j]
  · have hcmp : SFold i j < SFold j i ↔ R.PrimLt (x j) (x i) := by
      have h := sideFold_lt_iff T x hpos hinj i j hxy
      simpa [SFold, hSFold_eq, ec] using h
    have hmin : min (SFold i j) (SFold j i) = (R.pathMin (x j) (x i) : WithTop ℝ) := by
      have h := sideFold_min_eq_firstCut T x hpos hinj i j hxy
      have hpath : R.pathMin (x j) (x i) = R.clock (R.firstCut (x i) (x j)) := by
        unfold RootedTreeClock.pathMin
        rw [R.firstCut_symm]
      rw [hpath]
      simpa [SFold, hSFold_eq, ec] using h
    have helig_val : (eligiblePatterns i j).fold min ⊤ (minPatternClock T.2 (root n) x ec) =
        (R.pathMin (x j) (x i) : WithTop ℝ) := by
      rw [helig]; exact hmin
    have htrunc : truncTop (H : ℝ) (eligiblePatterns i j |>.fold min ⊤
        (minPatternClock T.2 (root n) x ec)) =
        min (R.pathMin (x j) (x i)) (H : ℝ) := by
      rw [helig_val]
      simp [truncTop, WithTop.untopD_coe]
    constructor
    · intro hprim
      have hlt : SFold i j < SFold j i := hcmp.mpr hprim
      constructor
      · rw [hrace_apply]; simp [hlt, i, j]
      · rw [hrace_apply]; simp [hlt, htrunc, i, j]
    · intro hnp
      have hnot : ¬ SFold i j < SFold j i := fun hlt => hnp (hcmp.mp hlt)
      constructor
      · rw [hrace_apply]; simp [hnot, i, j]
      · rw [hrace_apply]; simp [hnot, i, j]


/-! ## Finite and continuum sampled rank-weight vectors -/

/-- The finite race vector of the first `M` marks of a marked Cayley input. -/
def finiteRaceVector {n M : ℕ} (H : ℝ≥0) (z : CayleyMarkedInput (n + 1) M) :
    PairIndex M → ℝ × ℝ :=
  finiteTreeRace z.1.2 (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) z.2.1 (H : ℝ)
    (fun e => z.2.2 (.inl e.val))

/-- The pair index comparing target slot `i < k` with probe slot `k + r`. -/
def pairTargetProbe (k m : ℕ) (i : Fin k) (r : Fin m) : PairIndex (k + m) :=
  ⟨(Fin.castAdd m i, Fin.natAdd k r), by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega⟩

/-- The empirical average of the first `k` target entries against `m` probes, read from a race
vector on `k + m` marks. -/
def probeAverageFromRace (k m : ℕ) (r : PairIndex (k + m) → ℝ × ℝ) :
    Fin k → ℝ × ℝ :=
  fun i =>
    let inv : ℝ := (m : ℝ)⁻¹
    (inv * ∑ a : Fin m, (r (pairTargetProbe k m i a)).1,
      inv * ∑ a : Fin m, (r (pairTargetProbe k m i a)).1 *
        (r (pairTargetProbe k m i a)).2)

/-- The finite target vector computed from the measurable rank and weight formulas. -/
def finiteTargetVector (k : ℕ) (H : ℝ≥0) {n : ℕ}
    (z : CayleyMarkedInput (n + 1) k) : Fin k → ℝ × ℝ :=
  fun i =>
    let clk := cayleyVertexClock z.1 z.2.2
    (rankFormula z.1 clk (z.2.1 i), weightFormula z.1 clk H (z.2.1 i))

/-- The probe-average vector on the product carrier with `k` targets and `m` separate probes. -/
def finiteProbeVector (k m : ℕ) (H : ℝ≥0) {n : ℕ}
    (z : CayleyMarkedInput (n + 1) k) (u : Fin m → Fin (n + 1)) : Fin k → ℝ × ℝ :=
  probeAverageFromRace k m (finiteRaceVector H (appendCayleyProbes z u))

/-- The target vector on the product carrier. -/
def finiteTargetProduct (k m : ℕ) (H : ℝ≥0) {n : ℕ}
    (z : CayleyMarkedInput (n + 1) k) (_u : Fin m → Fin (n + 1)) : Fin k → ℝ × ℝ :=
  finiteTargetVector k H z

/-! ### Measurability of the finite vectors -/

private theorem measurable_fold_min_WithTop {m : ℕ} (s : Finset (NonemptyPattern m)) :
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

private theorem measurable_raceOfMin_finite {m : ℕ} (T : ℝ) :
    Measurable (raceOfMin (m := m) T) := by
  apply measurable_pi_iff.mpr
  intro p
  have hside1 := measurable_fold_min_WithTop (sidePatterns p.1.1 p.1.2)
  have hside2 := measurable_fold_min_WithTop (sidePatterns p.1.2 p.1.1)
  have helig := measurable_fold_min_WithTop (eligiblePatterns p.1.1 p.1.2)
  have horient : Measurable (fun M : NonemptyPattern m → WithTop ℝ =>
      if (sidePatterns p.1.1 p.1.2).fold min ⊤ (fun A => M A) <
        (sidePatterns p.1.2 p.1.1).fold min ⊤ (fun A => M A) then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_lt hside1 hside2) measurable_const
  have hsep : Measurable (fun M : NonemptyPattern m → WithTop ℝ =>
      truncTop T ((eligiblePatterns p.1.1 p.1.2).fold min ⊤ (fun A => M A))) := by
    unfold truncTop
    exact (helig.untopD T).min measurable_const
  exact horient.prodMk hsep

private theorem measurable_minPatternClock_finite {α : Type*} [Fintype α] [DecidableEq α]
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

private theorem measurable_finiteTreeRace {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [Fintype G.edgeSet] (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α)
    (T : ℝ) :
    Measurable (finiteTreeRace hG r x T) :=
  (measurable_raceOfMin_finite (m := m) T).comp (measurable_minPatternClock_finite hG r x)

private theorem measurable_finiteRaceVector (n M : ℕ) (H : ℝ≥0) :
    Measurable (finiteRaceVector (n := n) (M := M) H) := by
  classical
  unfold finiteRaceVector
  apply measurable_from_prod_countable_right
  intro tree
  apply measurable_from_prod_countable_right
  intro marks
  have hclock : Measurable (fun c : CayleyClockLabel (n + 1) → ℝ =>
      fun e : tree.1.edgeSet => c (.inl e.val)) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply _)
  exact (measurable_finiteTreeRace (G := tree.1) tree.2
    (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) marks (H : ℝ)).comp hclock

private theorem continuous_probeAverageFromRace (k m : ℕ) :
    Continuous (probeAverageFromRace (k := k) (m := m)) := by
  classical
  apply continuous_pi
  intro i
  refine (continuous_const.mul ?_).prodMk (continuous_const.mul ?_)
  · exact continuous_finsetSum _ fun a _ =>
      (continuous_apply (pairTargetProbe k m i a)).fst
  · exact continuous_finsetSum _ fun a _ => by
      have h1 : Continuous (fun r : PairIndex (k + m) → ℝ × ℝ =>
          (r (pairTargetProbe k m i a)).1) :=
        (continuous_apply (pairTargetProbe k m i a)).fst
      have h2 : Continuous (fun r : PairIndex (k + m) → ℝ × ℝ =>
          (r (pairTargetProbe k m i a)).2) :=
        (continuous_apply (pairTargetProbe k m i a)).snd
      exact h1.mul h2

private theorem measurable_probeAverageFromRace (k m : ℕ) :
    Measurable (probeAverageFromRace (k := k) (m := m)) :=
  (continuous_probeAverageFromRace k m).measurable

private theorem measurable_finiteProbeVector (k m : ℕ) (H : ℝ≥0) :
    Measurable (fun z : (CayleyMarkedInput (n + 1) k) × (Fin m → Fin (n + 1)) =>
      finiteProbeVector (n := n) k m H z.1 z.2) := by
  classical
  have happ : Measurable (fun z : (CayleyMarkedInput (n + 1) k) × (Fin m → Fin (n + 1)) =>
      appendCayleyProbes z.1 z.2) := by
    refine Measurable.prodMk measurable_fst.fst ?_
    refine Measurable.prodMk ?_ measurable_fst.snd.snd
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (measurable_pi_apply j).comp (measurable_fst.snd.fst)
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp measurable_snd
  exact (measurable_probeAverageFromRace k m).comp
    ((measurable_finiteRaceVector (n := n) (M := k + m) H).comp happ)

private theorem measurable_finiteTargetVector (k : ℕ) (H : ℝ≥0) :
    Measurable (finiteTargetVector (n := n) k H) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  unfold finiteTargetVector
  refine Measurable.prodMk ?_ ?_
  · apply measurable_from_prod_countable_right
    intro tree
    apply measurable_from_prod_countable_right
    intro marks
    exact (measurable_rankFormula tree (marks i)).comp (measurable_cayleyVertexClock tree)
  · apply measurable_from_prod_countable_right
    intro tree
    apply measurable_from_prod_countable_right
    intro marks
    exact (measurable_weightFormula tree H (marks i)).comp (measurable_cayleyVertexClock tree)

private theorem measurable_finiteTargetProduct (k m : ℕ) (H : ℝ≥0) :
    Measurable (fun z : (CayleyMarkedInput (n + 1) k) × (Fin m → Fin (n + 1)) =>
      finiteTargetProduct (n := n) k m H z.1 z.2) := by
  have hfst : Measurable (fun z : (CayleyMarkedInput (n + 1) k) × (Fin m → Fin (n + 1)) =>
      z.1) := measurable_fst
  change Measurable (fun z : (CayleyMarkedInput (n + 1) k) × (Fin m → Fin (n + 1)) =>
    finiteTargetVector (n := n) k H z.1)
  exact (measurable_finiteTargetVector (n := n) k H).comp hfst

private theorem cayleyVertexClock_good {n : ℕ} {T : LabelledTree (n + 1)}
    {c : CayleyClockLabel (n + 1) → ℝ}
    (hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e)
    (hinj : Function.Injective (edgeClock T c)) :
    (∀ v : V n, v ≠ root n → 0 < cayleyVertexClock T c v) ∧
      Function.Injective (cayleyVertexClock T c) := by
  classical
  constructor
  · intro v hv
    rw [cayleyVertexClock_apply hv]
    exact hpos _
  · intro u v huv
    by_cases hu : u = root n
    · subst u
      by_cases hv : v = root n
      · exact hv.symm
      · exfalso
        have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
        have h2 : 0 < cayleyVertexClock T c v := by
          rw [cayleyVertexClock_apply hv]; exact hpos _
        linarith
    · by_cases hv : v = root n
      · subst v
        exfalso
        have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
        have h2 : 0 < cayleyVertexClock T c u := by
          rw [cayleyVertexClock_apply hu]; exact hpos _
        linarith
      · have h' : edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩) =
            edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
          simpa only [cayleyVertexClock_apply hu, cayleyVertexClock_apply hv] using huv
        exact congrArg Subtype.val ((rootedEdgeEquiv T.2 (root n)).injective (hinj h'))

private theorem finiteTargetVector_eq {n k : ℕ} (H : ℝ≥0)
    (z : CayleyMarkedInput (n + 1) k)
    (hpos : ∀ e : z.1.1.edgeSet, 0 < edgeClock z.1 z.2.2 e)
    (hinj : Function.Injective (edgeClock z.1 z.2.2)) (i : Fin k) :
    let R := cayleyRootedClockOfGood z.1 z.2.2 hpos hinj
    finiteTargetVector k H z i =
      ((R.primPos (z.2.1 i) : ℝ) / ((n + 1 : ℕ) : ℝ),
        R.precedingWeight (H : ℝ) (z.2.1 i)) := by
  classical
  intro R
  have hgood := cayleyVertexClock_good hpos hinj
  unfold finiteTargetVector
  refine Prod.ext ?_ ?_
  · have h := rankFormula_eq z.1 (clk := cayleyVertexClock z.1 z.2.2) hgood.1 hgood.2 (z.2.1 i)
    simpa [R, cayleyRootedClockOfGood] using h
  · have h := weightFormula_eq z.1 (clk := cayleyVertexClock z.1 z.2.2) hgood.1 hgood.2 H (z.2.1 i)
    simpa [R, cayleyRootedClockOfGood] using h

/-- Indicator of the Prim precedence relation, as a real number. -/
noncomputable def primIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (R : RootedTreeClock V) (y x : V) : ℝ := by
  classical
  exact if R.PrimLt y x then 1 else 0

/-- Truncated separation weight of a Prim predecessor, as a real number. -/
noncomputable def primTruncWeight {V : Type*} [Fintype V] [DecidableEq V]
    (H : ℝ≥0) (R : RootedTreeClock V) (y x : V) : ℝ := by
  classical
  exact if R.PrimLt y x then min (R.pathMin y x) (H : ℝ) else 0

private theorem finiteProbeVector_eq {n k m : ℕ} (H : ℝ≥0)
    (z : CayleyMarkedInput (n + 1) k) (u : Fin m → Fin (n + 1))
    (hpos : ∀ e : z.1.1.edgeSet, 0 < edgeClock z.1 z.2.2 e)
    (hinj : Function.Injective (edgeClock z.1 z.2.2)) :
    let R := cayleyRootedClockOfGood z.1 z.2.2 hpos hinj
    finiteProbeVector k m H z u =
      fun i =>
        ((m : ℝ)⁻¹ * ∑ a : Fin m, primIndicator R (u a) (z.2.1 i),
          (m : ℝ)⁻¹ * ∑ a : Fin m, primTruncWeight H R (u a) (z.2.1 i)) := by
  classical
  intro R
  funext i
  unfold finiteProbeVector probeAverageFromRace
  let x := Fin.append z.2.1 u
  have hrace_eq : finiteRaceVector H (appendCayleyProbes z u) =
      finiteTreeRace z.1.2 (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) x (H : ℝ)
        (fun e => z.2.2 (.inl e.val)) := rfl
  have hori : ∀ a : Fin m,
      (finiteRaceVector H (appendCayleyProbes z u) (pairTargetProbe k m i a)).1 =
        primIndicator R (u a) (z.2.1 i) := by
    intro a
    have hx1 : x (pairTargetProbe k m i a).1.1 = z.2.1 i := by
      simp [x, pairTargetProbe, Fin.append_left]
    have hx2 : x (pairTargetProbe k m i a).1.2 = u a := by
      simp [x, pairTargetProbe, Fin.append_right]
    have hcoords := finiteTreeRace_coords (T := z.1) (x := x) (c := z.2.2)
      (by simpa [x] using hpos) (by simpa [x] using hinj) H (pairTargetProbe k m i a)
    by_cases hp : R.PrimLt (u a) (z.2.1 i)
    · have hp' : R.PrimLt (x (pairTargetProbe k m i a).1.2)
          (x (pairTargetProbe k m i a).1.1) := by
        simpa [hx1, hx2] using hp
      have h1 : (finiteTreeRace z.1.2 (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) x (H : ℝ)
          (fun e => edgeClock z.1 z.2.2 e) (pairTargetProbe k m i a)).1 = 1 := by
        simpa [hx1, hx2] using congrArg Prod.fst (hcoords.1 hp').1
      unfold primIndicator
      rw [ite_eq_left hp]
      simpa [hrace_eq, edgeClock] using h1
    · have hp' : ¬ R.PrimLt (x (pairTargetProbe k m i a).1.2)
          (x (pairTargetProbe k m i a).1.1) := by
        simpa [hx1, hx2] using hp
      have h1 : (finiteTreeRace z.1.2 (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) x (H : ℝ)
          (fun e => edgeClock z.1 z.2.2 e) (pairTargetProbe k m i a)).1 = 0 := by
        simpa [hx1, hx2] using congrArg Prod.fst (hcoords.2 hp').1
      unfold primIndicator
      rw [ite_eq_right hp]
      simpa [hrace_eq, edgeClock] using h1
  have hwt : ∀ a : Fin m,
      (finiteRaceVector H (appendCayleyProbes z u) (pairTargetProbe k m i a)).1 *
          (finiteRaceVector H (appendCayleyProbes z u) (pairTargetProbe k m i a)).2 =
        primTruncWeight H R (u a) (z.2.1 i) := by
    intro a
    have hx1 : x (pairTargetProbe k m i a).1.1 = z.2.1 i := by
      simp [x, pairTargetProbe, Fin.append_left]
    have hx2 : x (pairTargetProbe k m i a).1.2 = u a := by
      simp [x, pairTargetProbe, Fin.append_right]
    have hcoords := finiteTreeRace_coords (T := z.1) (x := x) (c := z.2.2)
      (by simpa [x] using hpos) (by simpa [x] using hinj) H (pairTargetProbe k m i a)
    by_cases hp : R.PrimLt (u a) (z.2.1 i)
    · have hp' : R.PrimLt (x (pairTargetProbe k m i a).1.2)
          (x (pairTargetProbe k m i a).1.1) := by
        simpa [hx1, hx2] using hp
      have h2 := (hcoords.1 hp').2
      unfold primTruncWeight
      rw [ite_eq_left hp]
      simpa [hrace_eq, edgeClock, hx1, hx2] using h2
    · have hp' : ¬ R.PrimLt (x (pairTargetProbe k m i a).1.2)
          (x (pairTargetProbe k m i a).1.1) := by
        simpa [hx1, hx2] using hp
      have h2 := (hcoords.2 hp').2
      unfold primTruncWeight
      rw [ite_eq_right hp]
      simpa [hrace_eq, edgeClock] using h2
  dsimp only
  have hsum1 : (∑ a : Fin m, (finiteRaceVector H (appendCayleyProbes z u)
      (pairTargetProbe k m i a)).1) =
      ∑ a : Fin m, primIndicator R (u a) (z.2.1 i) :=
    Finset.sum_congr rfl fun a _ => hori a
  have hsum2 : (∑ a : Fin m, (finiteRaceVector H (appendCayleyProbes z u)
      (pairTargetProbe k m i a)).1 *
        (finiteRaceVector H (appendCayleyProbes z u) (pairTargetProbe k m i a)).2) =
      ∑ a : Fin m, primTruncWeight H R (u a) (z.2.1 i) :=
    Finset.sum_congr rfl fun a _ => hwt a
  simp only [hsum1, hsum2]

private theorem integral_vertexLaw {n : ℕ} (f : V n → ℝ) :
    ∫ x, f x ∂(vertexLaw n) = (∑ x : V n, f x) / ((n + 1 : ℕ) : ℝ) := by
  classical
  let s : Finset (V n) := Finset.univ
  have hs_card : s.card = n + 1 := by simp [s]
  have hμ : vertexLaw n = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ • Measure.dirac a := by
    simp [vertexLaw, s, Measure.uniformOfFinset]
  rw [hμ]
  have hint : ∀ a ∈ s, Integrable f ((s.card : ℝ≥0∞)⁻¹ • Measure.dirac a) := by
    intro a _
    exact (integrable_dirac (f := f) (a := a) (by simp)).smul_measure (c := (s.card : ℝ≥0∞)⁻¹)
      (by rw [hs_card]; exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.succ_ne_zero n))
  rw [integral_finsetSum_measure hint]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  have hinv : ((s.card : ℝ≥0∞)⁻¹).toReal = (s.card : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hinv, hs_card, ← Finset.mul_sum]
  simp [s, div_eq_mul_inv, mul_comm]

private theorem probe_average_chebyshev {n m : ℕ} (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C)
    (f : V n → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin m => (vertexLaw n)).real
        {u : Fin m → V n |
          ε ≤ |((m : ℝ)⁻¹ * ∑ a : Fin m, f (u a)) -
            (∑ x : V n, f x) / ((n + 1 : ℕ) : ℝ)|} ≤
      C ^ 2 / ((m : ℝ) * ε ^ 2) := by
  classical
  let μ : Measure (V n) := vertexLaw n
  let ν : Measure (Fin m → V n) := Measure.pi fun _ : Fin m => μ
  let mean : ℝ := (∑ x : V n, f x) / ((n + 1 : ℕ) : ℝ)
  let S : (Fin m → V n) → ℝ := fun u => ∑ a : Fin m, f (u a)
  have : IsProbabilityMeasure μ := primTruncationVertexIsProbabilityMeasure n
  have : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmean : ∫ x, f x ∂μ = mean := integral_vertexLaw f
  have hf_meas : AEStronglyMeasurable f μ := (measurable_of_countable f).aestronglyMeasurable
  have hf_memLp : MemLp f 2 μ :=
    memLp_of_bounded (a := 0) (b := C) (Eventually.of_forall fun x => ⟨hf0 x, hfC x⟩) hf_meas 2
  have heval (a : Fin m) :
      ∫ u : Fin m → V n, f (u a) ∂ν = mean := by
    have hmeas_map : AEStronglyMeasurable f (ν.map (fun u : Fin m → V n => u a)) := by
      rw [(measurePreserving_eval (fun _ : Fin m => μ) a).map_eq]
      exact hf_meas
    rw [← integral_map (μ := ν) (measurable_pi_apply a).aemeasurable hmeas_map]
    rw [(measurePreserving_eval (fun _ : Fin m => μ) a).map_eq]
    exact hmean
  have hmem_eval (a : Fin m) : MemLp (fun u : Fin m → V n => f (u a)) 2 ν :=
    hf_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) a)
  have hSmean : ∫ u, S u ∂ν = (m : ℝ) * mean := by
    dsimp only [S]
    rw [integral_finsetSum _ (fun a _ => (hmem_eval a).integrable one_le_two)]
    simp only [heval]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hvarf : variance f μ ≤ C ^ 2 := by
    have hv := variance_le_expectation_sq (μ := μ) hf_meas
    have hsq : ∫ x, f x ^ 2 ∂μ ≤ C ^ 2 := by
      calc
        ∫ x, f x ^ 2 ∂μ ≤ ∫ _ : V n, C ^ 2 ∂μ := by
          refine integral_mono ?_ (integrable_const _) ?_
          · exact (memLp_of_bounded (a := 0) (b := C)
              (Eventually.of_forall fun x => ⟨hf0 x, hfC x⟩) hf_meas 2).integrable_sq
          · intro x
            have h0 := hf0 x
            have h1 := hfC x
            nlinarith
        _ = C ^ 2 := by simp
    simpa only [Pi.pow_apply] using hv.trans hsq
  have hvar : variance S ν ≤ (m : ℝ) * C ^ 2 := by
    have hSfun : S = ∑ a : Fin m, fun u : Fin m → V n => f (u a) := by
      funext u
      simp [S]
    rw [hSfun, variance_sum_pi (X := fun _ : Fin m => f) (μ := fun _ : Fin m => μ)
      (fun _ => hf_memLp)]
    have hsum : ∑ _a : Fin m, variance f μ ≤ ∑ _a : Fin m, C ^ 2 :=
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun a _ => hvarf)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hSmeas : Measurable S := by
    dsimp only [S]
    exact Finset.measurable_sum _ fun a _ =>
      (measurable_of_countable f).comp (measurable_pi_apply a)
  have hS_bdd : ∀ᵐ u ∂ν, S u ∈ Set.Icc 0 ((m : ℝ) * C) := by
    filter_upwards with u
    constructor
    · dsimp only [S]
      exact Finset.sum_nonneg fun a _ => hf0 _
    · dsimp only [S]
      calc
        ∑ a : Fin m, f (u a) ≤ ∑ _a : Fin m, C := Finset.sum_le_sum fun a _ => hfC _
        _ = (m : ℝ) * C := by simp
  have hS_memLp : MemLp S 2 ν := memLp_of_bounded hS_bdd hSmeas.aestronglyMeasurable 2
  have hevent : {u : Fin m → V n |
        ε ≤ |((m : ℝ)⁻¹ * ∑ a : Fin m, f (u a)) - mean|} =
      {u : Fin m → V n | (m : ℝ) * ε ≤ |S u - ∫ u, S u ∂ν|} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [hSmean]
    have hsum : (∑ a : Fin m, f (u a)) = S u := rfl
    have hEq : |S u - (m : ℝ) * mean| = (m : ℝ) * |(m : ℝ)⁻¹ * S u - mean| := by
      calc
        |S u - (m : ℝ) * mean| = |(m : ℝ) * ((m : ℝ)⁻¹ * S u - mean)| := by
          congr 1
          field_simp
        _ = |(m : ℝ)| * |(m : ℝ)⁻¹ * S u - mean| := abs_mul _ _
        _ = (m : ℝ) * |(m : ℝ)⁻¹ * S u - mean| := by rw [abs_of_pos hmpos]
    rw [hsum, hEq]
    constructor
    · intro h
      nlinarith [abs_nonneg ((m : ℝ)⁻¹ * S u - mean)]
    · intro h
      have h' : (m : ℝ) * ε ≤ (m : ℝ) * |(m : ℝ)⁻¹ * S u - mean| := by
        simpa [hEq] using h
      exact le_of_mul_le_mul_left h' hmpos
  have hcheb := meas_ge_le_variance_div_sq (μ := ν) hS_memLp
    (c := (m : ℝ) * ε) (by positivity)
  have hreal : ν.real {u : Fin m → V n | (m : ℝ) * ε ≤ |S u - ∫ u, S u ∂ν|} ≤
      variance S ν / ((m : ℝ) * ε) ^ 2 := by
    have hvnonneg : 0 ≤ variance S ν / ((m : ℝ) * ε) ^ 2 :=
      div_nonneg (variance_nonneg _ _) (by positivity)
    calc
      ν.real {u : Fin m → V n | (m : ℝ) * ε ≤ |S u - ∫ u, S u ∂ν|} =
          (ν {u : Fin m → V n | (m : ℝ) * ε ≤ |S u - ∫ u, S u ∂ν|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (variance S ν / ((m : ℝ) * ε) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance S ν / ((m : ℝ) * ε) ^ 2 := ENNReal.toReal_ofReal hvnonneg
  have hbound : variance S ν / ((m : ℝ) * ε) ^ 2 ≤ C ^ 2 / ((m : ℝ) * ε ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hmul := mul_le_mul_of_nonneg_right hvar (by positivity : (0 : ℝ) ≤ (m : ℝ) * ε ^ 2)
    nlinarith
  rw [show {u : Fin m → V n |
        ε ≤ |((m : ℝ)⁻¹ * ∑ a : Fin m, f (u a)) -
          (∑ x : V n, f x) / ((n + 1 : ℕ) : ℝ)|} =
      {u : Fin m → V n | (m : ℝ) * ε ≤ |S u - ∫ u, S u ∂ν|} by simpa [mean] using hevent]
  exact hreal.trans hbound

private theorem sum_primIndicator_eq_card {n : ℕ} (R : RootedTreeClock (V n)) (x : V n) :
    (∑ y : V n, primIndicator R y x) = ((R.predecessorSet x).card : ℝ) := by
  classical
  simp only [primIndicator]
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun y : V n => R.PrimLt y x)) = R.predecessorSet x := by
    ext y
    simp [RootedTreeClock.predecessorSet]
  rw [h]
  simp

private theorem sum_primTruncWeight_eq {n : ℕ} (H : ℝ≥0) (R : RootedTreeClock (V n))
    (x : V n) :
    (∑ y : V n, primTruncWeight H R y x) =
      ∑ y ∈ R.predecessorSet x, min (R.pathMin y x) (H : ℝ) := by
  classical
  simp only [primTruncWeight]
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun y : V n => R.PrimLt y x)) = R.predecessorSet x := by
    ext y
    simp [RootedTreeClock.predecessorSet]
  rw [h]

private theorem finiteTargetVector_eq_avg {n k : ℕ} (H : ℝ≥0)
    (z : CayleyMarkedInput (n + 1) k)
    (hpos : ∀ e : z.1.1.edgeSet, 0 < edgeClock z.1 z.2.2 e)
    (hinj : Function.Injective (edgeClock z.1 z.2.2)) (i : Fin k) :
    let R := cayleyRootedClockOfGood z.1 z.2.2 hpos hinj
    let x := z.2.1 i
    finiteTargetVector k H z i =
      ((∑ y : V n, primIndicator R y x) / ((n + 1 : ℕ) : ℝ),
        (∑ y : V n, primTruncWeight H R y x) / ((n + 1 : ℕ) : ℝ)) := by
  classical
  intro R x
  have hgood := cayleyVertexClock_good hpos hinj
  have htarget := finiteTargetVector_eq H z hpos hinj i
  have hcard : R.primPos x = (R.predecessorSet x).card := (R.card_predecessorSet x).symm
  have hrank : (R.primPos x : ℝ) / ((n + 1 : ℕ) : ℝ) =
      (∑ y : V n, primIndicator R y x) / ((n + 1 : ℕ) : ℝ) := by
    rw [hcard, ← sum_primIndicator_eq_card R x]
  have hweight : R.precedingWeight (H : ℝ) x =
      (∑ y : V n, primTruncWeight H R y x) / ((n + 1 : ℕ) : ℝ) := by
    unfold RootedTreeClock.precedingWeight RootedTreeClock.precedingMass
    rw [← sum_primTruncWeight_eq H R x]
    simp [Fintype.card_fin]
  dsimp only [R, x] at hrank hweight htarget ⊢
  rw [htarget, hrank, hweight]


private theorem primIndicator_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (R : RootedTreeClock V) (y x : V) : 0 ≤ primIndicator R y x := by
  classical
  unfold primIndicator
  split_ifs <;> norm_num

private theorem primIndicator_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (R : RootedTreeClock V) (y x : V) : primIndicator R y x ≤ 1 := by
  classical
  unfold primIndicator
  split_ifs <;> norm_num

private theorem pathMin_nonneg_of_clock_nonneg {n : ℕ} (R : RootedTreeClock (V n))
    (hclk : ∀ v, 0 ≤ R.clock v) (y x : V n) : 0 ≤ R.pathMin y x := by
  unfold RootedTreeClock.pathMin
  exact hclk _

private theorem primTruncWeight_nonneg_of_clock_nonneg {n : ℕ} (H : ℝ≥0)
    (R : RootedTreeClock (V n)) (hclk : ∀ v, 0 ≤ R.clock v) (y x : V n) :
    0 ≤ primTruncWeight H R y x := by
  classical
  unfold primTruncWeight
  split_ifs
  · exact le_min (pathMin_nonneg_of_clock_nonneg R hclk y x) H.coe_nonneg
  · exact le_rfl

private theorem primTruncWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : ℝ≥0) (R : RootedTreeClock V) (y x : V) :
    primTruncWeight H R y x ≤ (H : ℝ) := by
  classical
  unfold primTruncWeight
  split_ifs
  · exact min_le_right _ _
  · exact H.coe_nonneg

private theorem finite_probe_error_section {n k : ℕ} (H : ℝ≥0)
    (z : CayleyMarkedInput (n + 1) k)
    (hpos : ∀ e : z.1.1.edgeSet, 0 < edgeClock z.1 z.2.2 e)
    (hinj : Function.Injective (edgeClock z.1 z.2.2))
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin m => (vertexLaw n)).real
        {u : Fin m → V n |
          ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H z u i).1 -
              (finiteTargetVector k H z i).1| ∨
            ε ≤ |(finiteProbeVector k m H z u i).2 -
              (finiteTargetVector k H z i).2|} ≤
      (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2) := by
  classical
  let R := cayleyRootedClockOfGood z.1 z.2.2 hpos hinj
  let ν := Measure.pi fun _ : Fin m => (vertexLaw n)
  have hRclk : ∀ v : V n, 0 ≤ R.clock v := by
    intro v
    change 0 ≤ cayleyVertexClock z.1 z.2.2 v
    by_cases hv : v = root n
    · simp [cayleyVertexClock, hv]
    · rw [cayleyVertexClock_apply hv]
      exact (hpos _).le
  let E (i : Fin k) : Set (Fin m → V n) :=
    {u | ε ≤ |(finiteProbeVector k m H z u i).1 - (finiteTargetVector k H z i).1|}
  let F (i : Fin k) : Set (Fin m → V n) :=
    {u | ε ≤ |(finiteProbeVector k m H z u i).2 - (finiteTargetVector k H z i).2|}
  have hsub : {u : Fin m → V n |
        ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H z u i).1 -
            (finiteTargetVector k H z i).1| ∨
          ε ≤ |(finiteProbeVector k m H z u i).2 -
            (finiteTargetVector k H z i).2|} ⊆
      ⋃ i : Fin k, E i ∪ F i := by
    intro u hu
    rcases hu with ⟨i, hi | hi⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inl hi⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
  have hE (i : Fin k) : ν.real (E i) ≤ 1 / ((m : ℝ) * ε ^ 2) := by
    let f : V n → ℝ := fun y => primIndicator R y (z.2.1 i)
    have heq : E i = {u : Fin m → V n |
        ε ≤ |((m : ℝ)⁻¹ * ∑ a : Fin m, f (u a)) -
          (∑ y : V n, f y) / ((n + 1 : ℕ) : ℝ)|} := by
      ext u
      have hp_fun := finiteProbeVector_eq (n := n) (k := k) (m := m) H z u hpos hinj
      have hp := congrFun (by simpa [R] using hp_fun) i
      have ht := by simpa [R] using finiteTargetVector_eq_avg (n := n) (k := k) H z hpos hinj i
      simp only [Set.mem_ofPred_eq, E, f, R]
      rw [hp, ht]
      simp
    rw [heq]
    have hf0 : ∀ y, 0 ≤ f y := fun y => primIndicator_nonneg R y (z.2.1 i)
    have hf1 : ∀ y, f y ≤ 1 := fun y => primIndicator_le_one R y (z.2.1 i)
    have hC := probe_average_chebyshev (n := n) (m := m) hm (C := 1) zero_le_one f hf0 hf1 hε
    simpa [ν] using hC
  have hF (i : Fin k) : ν.real (F i) ≤ (H : ℝ) ^ 2 / ((m : ℝ) * ε ^ 2) := by
    let f : V n → ℝ := fun y => primTruncWeight H R y (z.2.1 i)
    have heq : F i = {u : Fin m → V n |
        ε ≤ |((m : ℝ)⁻¹ * ∑ a : Fin m, f (u a)) -
          (∑ y : V n, f y) / ((n + 1 : ℕ) : ℝ)|} := by
      ext u
      have hp_fun := finiteProbeVector_eq (n := n) (k := k) (m := m) H z u hpos hinj
      have hp := congrFun (by simpa [R] using hp_fun) i
      have ht := by simpa [R] using finiteTargetVector_eq_avg (n := n) (k := k) H z hpos hinj i
      simp only [Set.mem_ofPred_eq, F, f, R]
      rw [hp, ht]
      simp
    rw [heq]
    have hf0 : ∀ y, 0 ≤ f y := fun y => primTruncWeight_nonneg_of_clock_nonneg H R hRclk y (z.2.1 i)
    have hfC : ∀ y, f y ≤ (H : ℝ) := fun y => primTruncWeight_le H R y (z.2.1 i)
    exact probe_average_chebyshev (n := n) (m := m) hm H.coe_nonneg f hf0 hfC hε
  have hunion : ν.real (⋃ i : Fin k, E i ∪ F i) ≤
      ∑ i : Fin k, (ν.real (E i) + ν.real (F i)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    exact Finset.sum_le_sum fun i _ => measureReal_union_le _ _
  calc
    ν.real {u : Fin m → V n |
        ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H z u i).1 -
            (finiteTargetVector k H z i).1| ∨
          ε ≤ |(finiteProbeVector k m H z u i).2 -
            (finiteTargetVector k H z i).2|} ≤ ν.real (⋃ i : Fin k, E i ∪ F i) :=
      measureReal_mono hsub
    _ ≤ ∑ i : Fin k, (1 / ((m : ℝ) * ε ^ 2) + (H : ℝ) ^ 2 / ((m : ℝ) * ε ^ 2)) :=
      hunion.trans (Finset.sum_le_sum fun i _ => add_le_add (hE i) (hF i))
    _ = (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- A clock field on all Cayley clock labels is good when all values are positive and distinct. -/
def GoodLabelClock {N : ℕ} (c : CayleyClockLabel N → ℝ) : Prop :=
  (∀ l, 0 < c l) ∧ Function.Injective c

private theorem measurableSet_goodLabelClock (N : ℕ) :
    MeasurableSet {c : CayleyClockLabel N → ℝ | GoodLabelClock c} := by
  classical
  have hpos : MeasurableSet {c : CayleyClockLabel N → ℝ | ∀ l, 0 < c l} := by
    have h : {c : CayleyClockLabel N → ℝ | ∀ l, 0 < c l} =
        ⋂ l : CayleyClockLabel N, {c | 0 < c l} := by
      ext c
      simp
    rw [h]
    exact MeasurableSet.iInter fun l =>
      measurableSet_lt measurable_const (measurable_pi_apply l)
  have hinj : MeasurableSet {c : CayleyClockLabel N → ℝ | Function.Injective c} := by
    have h : {c : CayleyClockLabel N → ℝ | Function.Injective c} =
        ⋂ a : CayleyClockLabel N, ⋂ b : CayleyClockLabel N,
          {c | c a = c b → a = b} := by
      ext c
      simp [Function.Injective]
    rw [h]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · have hset : {c : CayleyClockLabel N → ℝ | c a = c b → a = b} =
          {c | c a ≠ c b} := by
        ext c
        simp [hab]
      rw [hset]
      exact (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl
  exact hpos.inter hinj

private theorem ae_goodLabelClock_sourceLaw (N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ c ∂cayleyClockSourceLaw N lam, GoodLabelClock c := by
  have hpos : ∀ᵐ c ∂cayleyClockSourceLaw N lam, ∀ l : CayleyClockLabel N, 0 < c l := by
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    refine BGW.Probability.ae_forall_pos_of_exponential (cayleyClockSourceLaw N lam)
      (fun l c => c l) (fun _ => lam) (fun l => measurable_pi_apply l) ?_
    intro l
    simpa [cayleyClockSourceLaw] using
      (measurePreserving_eval (fun _ : CayleyClockLabel N => expMeasure lam) l).map_eq
  filter_upwards [hpos, BGW.Fragmentation.CayleyCutComparisonAux.ae_cayleyClockSource_no_ties hlam]
    with c hc hno
  exact ⟨hc, hno.1⟩

private theorem ae_goodLabelClock_markedInput (n k : ℕ) :
    ∀ᵐ z ∂(cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure (CayleyMarkedInput (n + 1) k)),
      GoodLabelClock z.2.2 := by
  classical
  have hproj : Measurable (fun z : CayleyMarkedInput (n + 1) k => z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmeas : MeasurableSet {z : CayleyMarkedInput (n + 1) k | GoodLabelClock z.2.2} :=
    (measurableSet_goodLabelClock (n + 1)).preimage hproj
  have hU : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) :=
    ⟨by
      rw [Measure.uniformOfFinset_apply]
      simp only [Finset.card_univ, Fintype.card_fin, Set.mem_univ, Finset.filter_true]
      exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)⟩
  have hC : IsProbabilityMeasure (cayleyClockSourceLaw (n + 1) (1 / Real.sqrt ((n + 1 : ℕ) : ℝ))) :=
    isProbabilityMeasure_cayleyClockSourceLaw (n + 1) (by positivity)
  have hpi : IsProbabilityMeasure
      (Measure.pi fun _ : Fin k => Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) :=
    inferInstance
  change ∀ᵐ z ∂(cayleyMarkedInputMeasure (n + 1) k), GoodLabelClock z.2.2
  rw [cayleyMarkedInputMeasure]
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards with tree
  have hmeas2 : MeasurableSet {b : (Fin k → Fin (n + 1)) × (CayleyClockLabel (n + 1) → ℝ) |
      GoodLabelClock b.2} :=
    (measurableSet_goodLabelClock (n + 1)).preimage measurable_snd
  rw [Measure.ae_prod_iff_ae_ae hmeas2]
  filter_upwards with marks
  filter_upwards [ae_goodLabelClock_sourceLaw (n + 1) (by positivity : 0 < 1 / Real.sqrt ((n + 1 : ℕ) : ℝ))] with c hc
  simpa using hc

private theorem finite_probe_error_product {n k m : ℕ} (H : ℝ≥0) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) :
    (((cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure (CayleyMarkedInput (n + 1) k)).prod
      (Measure.pi fun _ : Fin m => vertexLaw n)).real
      {p : CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) |
        ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H p.1 p.2 i).1 -
            (finiteTargetVector k H p.1 i).1| ∨
          ε ≤ |(finiteProbeVector k m H p.1 p.2 i).2 -
            (finiteTargetVector k H p.1 i).2|}) ≤
      (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2) := by
  classical
  let Z := CayleyMarkedInput (n + 1) k
  let U := Fin m → Fin (n + 1)
  let μ0 : Measure Z := (cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure (CayleyMarkedInput (n + 1) k))
  let ν : Measure U := Measure.pi fun _ : Fin m => vertexLaw n
  let A : Set (Z × U) := {p |
    ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H p.1 p.2 i).1 -
        (finiteTargetVector k H p.1 i).1| ∨
      ε ≤ |(finiteProbeVector k m H p.1 p.2 i).2 -
        (finiteTargetVector k H p.1 i).2|}
  let Good : Set (Z × U) := {p | GoodLabelClock p.1.2.2}
  let B : Set (Z × U) := {p | ¬ GoodLabelClock p.1.2.2}
  have hμprob : IsProbabilityMeasure μ0 := by dsimp only [μ0]; infer_instance
  have hνprob : IsProbabilityMeasure ν := by
    dsimp only [ν]
    infer_instance
  have hprobe : Measurable (fun p : Z × U => finiteProbeVector k m H p.1 p.2) :=
    measurable_finiteProbeVector (n := n) k m H
  have htarget : Measurable (fun p : Z × U => finiteTargetVector k H p.1) :=
    measurable_finiteTargetProduct (n := n) k m H
  have hmeasA : MeasurableSet A := by
    have hAeq : A = ⋃ i : Fin k, {p : Z × U |
        ε ≤ |(finiteProbeVector k m H p.1 p.2 i).1 -
            (finiteTargetVector k H p.1 i).1| ∨
          ε ≤ |(finiteProbeVector k m H p.1 p.2 i).2 -
            (finiteTargetVector k H p.1 i).2|} := by
      ext p
      simp [A]
    rw [hAeq]
    refine MeasurableSet.iUnion fun i : Fin k => ?_
    have hp := (measurable_pi_apply i).comp hprobe
    have ht := (measurable_pi_apply i).comp htarget
    refine MeasurableSet.union ?_ ?_
    · exact measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hp.fst.sub ht.fst))
    · exact measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hp.snd.sub ht.snd))
  have hgoodZ : MeasurableSet {z : Z | GoodLabelClock z.2.2} :=
    (measurableSet_goodLabelClock (n + 1)).preimage (measurable_snd.comp measurable_snd)
  have hBadZ : MeasurableSet {z : Z | ¬ GoodLabelClock z.2.2} := hgoodZ.compl
  have hmeasGood : MeasurableSet {p : Z × U | GoodLabelClock p.1.2.2} :=
    hgoodZ.preimage measurable_fst
  have hmeasB : MeasurableSet B := by
    change MeasurableSet {p : Z × U | ¬ GoodLabelClock p.1.2.2}
    exact hBadZ.preimage measurable_fst
  have hmeasAgood : MeasurableSet (A ∩ Good) := hmeasA.inter hmeasGood
  have hBad0 : μ0 {z : Z | ¬ GoodLabelClock z.2.2} = 0 := by
    simpa [μ0] using (ae_iff.mp (ae_goodLabelClock_markedInput n k))
  have hBnull : (μ0.prod ν) B = 0 := by
    have hB_eq : B = {z : Z | ¬ GoodLabelClock z.2.2} ×ˢ (Set.univ : Set U) := by
      ext p
      simp [B]
    rw [hB_eq, Measure.prod_prod, hBad0, zero_mul]
  have hsub : A ⊆ (A ∩ Good) ∪ B := by
    intro p hp
    by_cases hg : GoodLabelClock p.1.2.2
    · exact Or.inl ⟨hp, hg⟩
    · exact Or.inr hg
  let C : ℝ := (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2)
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hAgood : (μ0.prod ν) (A ∩ Good) ≤ ENNReal.ofReal C := by
    rw [Measure.prod_apply hmeasAgood]
    have hsec : ∀ z : Z, ν (Prod.mk z ⁻¹' (A ∩ Good)) ≤ ENNReal.ofReal C := by
      intro z
      by_cases hg : GoodLabelClock z.2.2
      · have hpos : ∀ e : z.1.1.edgeSet, 0 < edgeClock z.1 z.2.2 e :=
          fun e => hg.1 (.inl e.val)
        have hinj : Function.Injective (edgeClock z.1 z.2.2) := by
          intro e1 e2 h
          have h' : z.2.2 (.inl e1.val) = z.2.2 (.inl e2.val) := h
          exact Subtype.ext (Sum.inl.inj (hg.2 h'))
        have hsec_eq : Prod.mk z ⁻¹' (A ∩ Good) =
            {u : U | ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H z u i).1 -
                (finiteTargetVector k H z i).1| ∨
              ε ≤ |(finiteProbeVector k m H z u i).2 -
                (finiteTargetVector k H z i).2|} := by
          ext u
          simp [A, Good, hg]
        rw [hsec_eq]
        have hbound := finite_probe_error_section (n := n) H z hpos hinj hm hε
        have hfin : ν {u : U | ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H z u i).1 -
              (finiteTargetVector k H z i).1| ∨
            ε ≤ |(finiteProbeVector k m H z u i).2 -
              (finiteTargetVector k H z i).2|} ≠ ⊤ := measure_ne_top _ _
        calc
          ν {u : U | ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H z u i).1 -
                (finiteTargetVector k H z i).1| ∨
              ε ≤ |(finiteProbeVector k m H z u i).2 -
                (finiteTargetVector k H z i).2|} =
              ENNReal.ofReal (ν.real {u : U | ∃ i : Fin k,
                ε ≤ |(finiteProbeVector k m H z u i).1 -
                  (finiteTargetVector k H z i).1| ∨
                ε ≤ |(finiteProbeVector k m H z u i).2 -
                  (finiteTargetVector k H z i).2|}) := (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by simpa [C, ν] using hbound)
      · have hempty : Prod.mk z ⁻¹' (A ∩ Good) = ∅ := by
          ext u
          simp [A, Good, hg]
        rw [hempty]
        simp
    calc
      ∫⁻ z, ν (Prod.mk z ⁻¹' (A ∩ Good)) ∂μ0 ≤ ∫⁻ _z : Z, ENNReal.ofReal C ∂μ0 :=
        lintegral_mono hsec
      _ = ENNReal.ofReal C * μ0 Set.univ := by simp
      _ = ENNReal.ofReal C := by rw [measure_univ]; simp
  have hA_le : (μ0.prod ν) A ≤ ENNReal.ofReal C := by
    calc
      (μ0.prod ν) A ≤ (μ0.prod ν) ((A ∩ Good) ∪ B) := measure_mono hsub
      _ ≤ (μ0.prod ν) (A ∩ Good) + (μ0.prod ν) B := measure_union_le _ _
      _ = (μ0.prod ν) (A ∩ Good) := by rw [hBnull, add_zero]
      _ ≤ ENNReal.ofReal C := hAgood
  have hreal : (μ0.prod ν).real A ≤ C := by
    calc
      (μ0.prod ν).real A = ((μ0.prod ν) A).toReal := rfl
      _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_le
      _ = C := ENNReal.toReal_ofReal hCnonneg
  simpa [A, U, ν, C, μ0] using hreal

/-- Restriction of an infinite probe stream to its first `m` coordinates. -/
def probePrefix {n m : ℕ} (u : ℕ → Fin (n + 1)) : Fin m → Fin (n + 1) :=
  fun a => u a.val

theorem measurable_probePrefix {n m : ℕ} : Measurable (probePrefix (n := n) (m := m)) := by
  apply measurable_pi_iff.mpr
  intro a
  exact measurable_pi_apply a.val

private theorem map_infinitePi_finPrefix {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun v : ℕ → U => fun i : Fin m => v i.val) =
    Measure.pi (fun _ : Fin m => μ) := by
  let S := Finset.range m
  let e : Fin m ≃ S :=
    { toFun := fun j => ⟨j, Finset.mem_range.mpr j.isLt⟩
      invFun := fun j => ⟨j, Finset.mem_range.mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin m => U) e.symm
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (E ∘ S.restrict) = _
  rw [← Measure.map_map E.measurable (Finset.measurable_restrict S),
    Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e.symm (fun _ => μ)

private theorem map_probePrefix (n m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ =>
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1))))).map
        (probePrefix (n := n) (m := m)) =
      Measure.pi (fun _ : Fin m =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) := by
  classical
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  have hprob : IsProbabilityMeasure U := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Finset.card_univ, Fintype.card_fin, Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)⟩
  exact map_infinitePi_finPrefix U m

private theorem measurableSet_finiteProbeError {n k m : ℕ} (H : ℝ≥0) (ε : ℝ) :
    MeasurableSet {p : CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) |
      ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H p.1 p.2 i).1 -
          (finiteTargetVector k H p.1 i).1| ∨
        ε ≤ |(finiteProbeVector k m H p.1 p.2 i).2 -
          (finiteTargetVector k H p.1 i).2|} := by
  classical
  let Z := CayleyMarkedInput (n + 1) k
  let U := Fin m → Fin (n + 1)
  have hprobe : Measurable (fun p : Z × U => finiteProbeVector k m H p.1 p.2) :=
    measurable_finiteProbeVector (n := n) k m H
  have htarget : Measurable (fun p : Z × U => finiteTargetVector k H p.1) :=
    measurable_finiteTargetProduct (n := n) k m H
  have hset : {p : Z × U | ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H p.1 p.2 i).1 -
          (finiteTargetVector k H p.1 i).1| ∨
        ε ≤ |(finiteProbeVector k m H p.1 p.2 i).2 -
          (finiteTargetVector k H p.1 i).2|} =
      ⋃ i : Fin k, {p : Z × U |
        ε ≤ |(finiteProbeVector k m H p.1 p.2 i).1 -
            (finiteTargetVector k H p.1 i).1| ∨
          ε ≤ |(finiteProbeVector k m H p.1 p.2 i).2 -
            (finiteTargetVector k H p.1 i).2|} := by
    ext p
    simp
  rw [hset]
  refine MeasurableSet.iUnion fun i : Fin k => ?_
  have hp := (measurable_pi_apply i).comp hprobe
  have ht := (measurable_pi_apply i).comp htarget
  refine MeasurableSet.union ?_ ?_
  · exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hp.fst.sub ht.fst))
  · exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hp.snd.sub ht.snd))

private theorem dist_ge_imp_coord {k : ℕ} (x y : Fin k → ℝ × ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ dist x y) :
    ∃ i : Fin k, ε ≤ |(x i).1 - (y i).1| ∨ ε ≤ |(x i).2 - (y i).2| := by
  classical
  by_contra hnot
  have hnot' : ∀ i : Fin k, dist (x i) (y i) < ε := by
    intro i
    have h1 : |(x i).1 - (y i).1| < ε := by
      by_contra hge
      exact hnot ⟨i, Or.inl (not_lt.mp hge)⟩
    have h2 : |(x i).2 - (y i).2| < ε := by
      by_contra hge
      exact hnot ⟨i, Or.inr (not_lt.mp hge)⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h1 h2
  exact not_lt_of_ge h ((dist_pi_lt_iff hε).mpr hnot')


noncomputable def probeStreamLaw (n : ℕ) : Measure (ℕ → Fin (n + 1)) :=
  Measure.infinitePi (fun _ : ℕ =>
    Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1))))

private theorem isProbabilityMeasure_probeStreamLaw (n : ℕ) :
    IsProbabilityMeasure (probeStreamLaw n) := by
  classical
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  have hU : IsProbabilityMeasure U := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Finset.card_univ, Fintype.card_fin, Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)⟩
  dsimp only [probeStreamLaw, U]
  infer_instance

private instance sampledRankWeightProbeStreamIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (probeStreamLaw n) :=
  isProbabilityMeasure_probeStreamLaw n

noncomputable def sampleMeasure (n k : ℕ) :
    Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) :=
  (cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure _).prod (probeStreamLaw n)

instance sampledRankWeightSampleMeasureIsProbabilityMeasure (n k : ℕ) :
    IsProbabilityMeasure (sampleMeasure n k) := by
  unfold sampleMeasure
  infer_instance

noncomputable def sampleLaw (n k : ℕ) :
    ProbabilityMeasure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) :=
  ⟨sampleMeasure n k, sampledRankWeightSampleMeasureIsProbabilityMeasure n k⟩

noncomputable def sampleTarget (k : ℕ) (H : ℝ≥0) {n : ℕ}
    (p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) : Fin k → ℝ × ℝ :=
  finiteTargetVector (n := n) k H p.1

noncomputable def sampleProbe (k m : ℕ) (H : ℝ≥0) {n : ℕ}
    (p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) : Fin k → ℝ × ℝ :=
  finiteProbeVector (n := n) k m H p.1 (probePrefix (n := n) (m := m) p.2)

private theorem measurable_sampleTarget (k : ℕ) (H : ℝ≥0) {n : ℕ} :
    Measurable (sampleTarget (n := n) k H) := by
  classical
  have hfst : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) => p.1) :=
    measurable_fst
  exact (measurable_finiteTargetVector (n := n) k H).comp hfst

private theorem measurable_sampleProbe_fun (k m : ℕ) (H : ℝ≥0) {n : ℕ} :
    Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      finiteProbeVector (n := n) k m H p.1 (fun a : Fin m => p.2 a.val)) := by
  classical
  have hg : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      (p.1, fun a : Fin m => p.2 a.val)) := by
    have hfst : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) => p.1) :=
      measurable_fst
    have hsnd : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
        fun a : Fin m => p.2 a.val) :=
      measurable_pi_iff.mpr fun a => (measurable_pi_apply a.val).comp measurable_snd
    exact hfst.prodMk hsnd
  have hp := measurable_finiteProbeVector (n := n) k m H
  change Measurable ((fun z : (CayleyMarkedInput (n + 1) k) × (Fin m → Fin (n + 1)) =>
      finiteProbeVector (n := n) k m H z.1 z.2) ∘
      (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
        (p.1, fun a : Fin m => p.2 a.val)))
  exact hp.comp hg

private theorem finite_probe_error_stream {n k m : ℕ} (H : ℝ≥0) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) :
    (sampleMeasure n k).real {p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) |
      ε ≤ dist (sampleProbe k m H p) (sampleTarget k H p)} ≤
      (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2) := by
  classical
  let μ0 : Measure (CayleyMarkedInput (n + 1) k) :=
    (cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure (CayleyMarkedInput (n + 1) k))
  let ν : Measure (Fin m → Fin (n + 1)) :=
    Measure.pi fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  let f : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) →
      CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) :=
    fun p => (p.1, probePrefix (n := n) (m := m) p.2)
  have hf : Measurable f :=
    measurable_fst.prodMk (measurable_probePrefix.comp measurable_snd)
  have hmap : (sampleMeasure n k).map f = μ0.prod ν := by
    have h1 := (Measure.map_prod_map
      (μa := (cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure (CayleyMarkedInput (n + 1) k)))
      (μc := probeStreamLaw n) (f := id) (g := probePrefix (n := n) (m := m))
      measurable_id measurable_probePrefix).symm
    simp only [Measure.map_id] at h1
    change ((cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure _).prod (probeStreamLaw n)).map
      (Prod.map id (probePrefix (n := n) (m := m))) = μ0.prod ν
    rw [h1]
    rw [show (probeStreamLaw n).map (probePrefix (n := n) (m := m)) = ν by
      dsimp only [probeStreamLaw, ν]
      exact map_probePrefix (n := n) (m := m)]
  let A : Set (CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1))) :=
    {q | ∃ i : Fin k, ε ≤ |(finiteProbeVector k m H q.1 q.2 i).1 -
        (finiteTargetVector k H q.1 i).1| ∨
      ε ≤ |(finiteProbeVector k m H q.1 q.2 i).2 -
        (finiteTargetVector k H q.1 i).2|}
  have hA : MeasurableSet A := by
    simpa [A] using measurableSet_finiteProbeError (n := n) (k := k) (m := m) H ε
  have hsub : {p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) |
      ε ≤ dist (sampleProbe k m H p) (sampleTarget k H p)} ⊆ f ⁻¹' A := by
    intro p hp
    have hcoord := dist_ge_imp_coord (sampleProbe k m H p) (sampleTarget k H p) hε hp
    simpa [A, f, sampleProbe, sampleTarget] using hcoord
  have hmapReal : (sampleMeasure n k).real (f ⁻¹' A) = ((sampleMeasure n k).map f).real A := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hf hA]
  calc
    (sampleMeasure n k).real {p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) |
        ε ≤ dist (sampleProbe k m H p) (sampleTarget k H p)} ≤ (sampleMeasure n k).real (f ⁻¹' A) :=
      measureReal_mono hsub
    _ = ((sampleMeasure n k).map f).real A := hmapReal
    _ = (μ0.prod ν).real A := by rw [hmap]
    _ ≤ (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2) := by
      simpa [A, μ0, ν, vertexLaw] using finite_probe_error_product (n := n) (k := k) (m := m) H hm hε

private theorem measurable_appendCayleyProbes (n k m : ℕ) :
    Measurable (fun z : CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) =>
      appendCayleyProbes z.1 z.2) := by
  classical
  refine Measurable.prodMk measurable_fst.fst ?_
  refine Measurable.prodMk ?_ measurable_fst.snd.snd
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (measurable_pi_apply j).comp (measurable_fst.snd.fst)
  · simp only [Fin.append_right]
    exact (measurable_pi_apply j).comp measurable_snd

private theorem map_sampleMeasure_appendProbes (n k m : ℕ) :
    (sampleMeasure n k).map
        (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
          appendCayleyProbes p.1 (probePrefix (n := n) (m := m) p.2)) =
      (cayleyMarkedInputMeasure (n + 1) (k + m)) := by
  classical
  let μ0 : Measure (CayleyMarkedInput (n + 1) k) :=
    (cayleyMarkedInputLaw (Nat.succ_pos n) k : Measure (CayleyMarkedInput (n + 1) k))
  let ν : Measure (Fin m → Fin (n + 1)) :=
    Measure.pi fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  let f1 : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) →
      CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) :=
    fun p => (p.1, probePrefix (n := n) (m := m) p.2)
  have hf1 : Measurable f1 :=
    measurable_fst.prodMk (measurable_probePrefix.comp measurable_snd)
  have h1 := (Measure.map_prod_map
    (μa := μ0) (μc := probeStreamLaw n) (f := id) (g := probePrefix (n := n) (m := m))
    measurable_id measurable_probePrefix).symm
  simp only [Measure.map_id] at h1
  have hmap1 : (sampleMeasure n k).map f1 = μ0.prod ν := by
    dsimp only [sampleMeasure]
    change (μ0.prod (probeStreamLaw n)).map
      (Prod.map id (probePrefix (n := n) (m := m))) = μ0.prod ν
    rw [h1]
    rw [show (probeStreamLaw n).map (probePrefix (n := n) (m := m)) = ν by
      dsimp only [probeStreamLaw, ν]
      exact map_probePrefix (n := n) (m := m)]
  have happ : Measurable (fun z : CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) =>
      appendCayleyProbes z.1 z.2) := measurable_appendCayleyProbes n k m
  have hFn : (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      appendCayleyProbes p.1 (probePrefix (n := n) (m := m) p.2)) =
      (fun z : CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) =>
        appendCayleyProbes z.1 z.2) ∘ f1 := rfl
  rw [hFn, ← Measure.map_map happ hf1, hmap1]
  change Measure.map (fun z : CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) =>
      appendCayleyProbes z.1 z.2)
      ((cayleyMarkedInputMeasure (n + 1) k).prod
        (Measure.pi fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1))))) =
    cayleyMarkedInputMeasure (n + 1) (k + m)
  exact (measurePreserving_appendCayleyProbes (Nat.succ_pos n) k m).map_eq

private theorem sampleProbe_map_eq (n k m : ℕ) (H : ℝ≥0) :
    (sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))).map
        (sampleProbe (n := n) k m H) =
      ((cayleyClockLabelRaceLaw (k + m) (n + 1) (Nat.succ_pos n) (H : ℝ) :
        ProbabilityMeasure (PairIndex (k + m) → ℝ × ℝ)) : Measure _).map
          (probeAverageFromRace k m) := by
  classical
  let F : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) →
      CayleyMarkedInput (n + 1) (k + m) :=
    fun p => appendCayleyProbes p.1 (probePrefix (n := n) (m := m) p.2)
  have hF : Measurable F := by
    let f1 : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) →
        CayleyMarkedInput (n + 1) k × (Fin m → Fin (n + 1)) :=
      fun p => (p.1, probePrefix (n := n) (m := m) p.2)
    have hf1 : Measurable f1 :=
      measurable_fst.prodMk (measurable_probePrefix.comp measurable_snd)
    exact (measurable_appendCayleyProbes n k m).comp hf1
  have hsample : (sampleMeasure n k).map F = cayleyMarkedInputMeasure (n + 1) (k + m) :=
    map_sampleMeasure_appendProbes n k m
  have hcomp : sampleProbe (n := n) k m H =
      (probeAverageFromRace k m) ∘ (finiteRaceVector (n := n) (M := k + m) H) ∘ F := rfl
  have hrace_meas : Measurable (fun z : CayleyMarkedInput (n + 1) (k + m) =>
      finiteRaceVector (n := n) (M := k + m) H z) :=
    measurable_finiteRaceVector (n := n) (M := k + m) H
  have hprobe_meas : Measurable (probeAverageFromRace (k := k) (m := m)) :=
    measurable_probeAverageFromRace k m
  rw [show (sampleLaw n k : Measure _) = sampleMeasure n k from rfl, hcomp]
  rw [← Measure.map_map hprobe_meas (hrace_meas.comp hF)]
  rw [← Measure.map_map hrace_meas hF]
  rw [hsample]
  have hclock : (cayleyClockLabelRaceLaw (k + m) (n + 1) (Nat.succ_pos n) (H : ℝ) :
      Measure (PairIndex (k + m) → ℝ × ℝ)) =
      (cayleyMarkedInputMeasure (n + 1) (k + m)).map
        (finiteRaceVector (n := n) (M := k + m) H) := by
    rfl
  rw [hclock]

private theorem tendsto_sampleProbe_law (k m : ℕ) (H : ℝ≥0) :
    Tendsto (fun n : ℕ => (sampleLaw n k).map (sampleProbe (n := n) k m H)) atTop
      (𝓝 (((limitPatternRaceLaw (k + m) (H : ℝ))).map (probeAverageFromRace k m))) := by
  classical
  have hK := tendsto_cayleyClockLabelRaceLaw (k + m) (H : ℝ)
  have hcont := continuous_probeAverageFromRace (k := k) (m := m)
  have hmap := MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (νs := fun n : ℕ => cayleyClockLabelRaceLaw (k + m) (n + 1) (Nat.succ_pos n) (H : ℝ))
    (ν := limitPatternRaceLaw (k + m) (H : ℝ)) hK hcont
  refine hmap.congr' (Eventually.of_forall fun n => ?_)
  exact ProbabilityMeasure.toMeasure_injective (sampleProbe_map_eq n k m H).symm

/-! ## The continuum sampled rank-weight vector -/

/-- The continuum rank-weight vector at the first `k` positive labels. -/
noncomputable def continuumVector {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
    (k : ℕ) (H : ℝ≥0) (ω : Ω) : Fin k → ℝ × ℝ :=
  fun i =>
    let T := routedCutTree (e ω) (v ω) (points ω)
    let x := cutLabel (e ω) (v ω) (points ω) (i.val + 1)
    (T.h₁ x, recordWeight T x H)

/-- The empirical probe vector on a continuum source, written using the empirical masses and
weights and omitting the fixed initial prefix of length `k`. -/
noncomputable def continuumProbeVector {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
    (k m : ℕ) (H : ℝ≥0) (ω : Ω) : Fin k → ℝ × ℝ :=
  fun i =>
    let f := e ω
    let u := v ω
    let p := points ω
    let A : ℝ := ((k + m : ℕ) : ℝ) / (m : ℝ)
    let B : ℝ := (k : ℝ) / (m : ℝ)
    (A * empiricalMass f u p i.val (k + m) - B * empiricalMass f u p i.val k,
      A * empiricalWeight f u p i.val H (k + m) - B * empiricalWeight f u p i.val H k)

/-- The limiting law of the sampled rank-weight vector. -/
noncomputable def continuumRankWeightLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I)
    (points : Ω → RainSlab → FiniteSlab) (k : ℕ) (H : ℝ≥0) :
    ProbabilityMeasure (Fin k → ℝ × ℝ) :=
  P.map (continuumVector e v points k H)

theorem aemeasurable_continuumVector {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (H : ℝ≥0) :
    AEMeasurable (continuumVector e v points k H) (P : Measure Ω) := by
  apply aemeasurable_pi_iff.mpr
  intro i
  exact (aemeasurable_precedingRank hP i.val).prodMk (aemeasurable_recordWeight hP i.val H)

theorem aemeasurable_continuumProbeVector {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k m : ℕ) (H : ℝ≥0) :
    AEMeasurable (continuumProbeVector e v points k m H) (P : Measure Ω) := by
  apply aemeasurable_pi_iff.mpr
  intro i
  dsimp only [continuumProbeVector]
  have hm1 := aemeasurable_empiricalMass hP i.val (k + m)
  have hm0 := aemeasurable_empiricalMass hP i.val k
  have hw1 := aemeasurable_empiricalWeight hP i.val H (k + m)
  have hw0 := aemeasurable_empiricalWeight hP i.val H k
  refine AEMeasurable.prodMk ?_ ?_
  · exact (hm1.const_mul _).sub (hm0.const_mul _)
  · exact (hw1.const_mul _).sub (hw0.const_mul _)

private theorem probeAverage_combination (a : ℕ → ℝ) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (((k + m : ℕ) : ℝ) / (m : ℝ)) *
        ((∑ j ∈ Finset.range (k + m), a j) / ((k + m : ℕ) : ℝ)) -
      ((k : ℝ) / (m : ℝ)) * ((∑ j ∈ Finset.range k, a j) / (k : ℝ)) =
    (m : ℝ)⁻¹ * ∑ r : Fin m, a (k + r.val) := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hk : k = 0
  · subst k
    simp only [Nat.zero_add, Nat.cast_zero, zero_div, zero_mul, sub_zero]
    rw [Fin.sum_univ_eq_sum_range (fun j => a j) m]
    field_simp [hm0]
  · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hsum : (∑ j ∈ Finset.range (k + m), a j) =
        (∑ j ∈ Finset.range k, a j) + ∑ r : Fin m, a (k + r.val) := by
      rw [Finset.sum_range_add]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun j => a (k + j)) m]
    rw [hsum]
    have hkm : ((k + m : ℕ) : ℝ) = (k : ℝ) + (m : ℝ) := by exact_mod_cast rfl
    rw [hkm]
    field_simp [hm0, hk0, show (k : ℝ) + (m : ℝ) ≠ 0 by positivity]
    ring

private theorem ae_probeAverage_eq_continuumProbeVector {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k m : ℕ) (H : ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      probeAverageFromRace k m (actualRace (e ω) (v ω) (points ω) (H : ℝ)) =
        continuumProbeVector e v points k m H ω := by
  classical
  by_cases hm : m = 0
  · subst m
    filter_upwards with ω
    ext i
    · simp [probeAverageFromRace, continuumProbeVector]
    · simp [probeAverageFromRace, continuumProbeVector, empiricalWeight, precedingAverage]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hPairs : ∀ᵐ ω ∂(P : Measure Ω), ∀ i : Fin k, ∀ a : Fin m,
        let q := pairTargetProbe k m i a
        (actualRace (e ω) (v ω) (points ω) (H : ℝ) q).1 =
            precedingContribution (e ω) (v ω) (points ω) i.val (k + a.val) 1 ∧
          (actualRace (e ω) (v ω) (points ω) (H : ℝ) q).1 *
              (actualRace (e ω) (v ω) (points ω) (H : ℝ) q).2 =
            precedingContribution (e ω) (v ω) (points ω) i.val (k + a.val)
              (min (separation (e ω) (v ω) (points ω) (i.val + 1) (k + a.val + 1))
                (H : ℝ≥0∞)) := by
      filter_upwards [ae_crtPatternRace_eq_actualRace hP (k + m) (H : ℝ),
        ae_all_iff.mpr (fun q : PairIndex (k + m) =>
          ae_patternRace_eq_preceding_contributions hP q H)] with ω hactual hq
      intro i a
      let q := pairTargetProbe k m i a
      have hq' := hq q
      have hact := hactual q
      dsimp only [q, pairTargetProbe] at hq' hact ⊢
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hq' hact ⊢
      rw [← hact] at ⊢
      exact ⟨hq'.1, hq'.2⟩
    filter_upwards [hPairs] with ω hω
    ext i
    · dsimp only [probeAverageFromRace, continuumProbeVector]
      have hsum1 : (∑ a : Fin m,
          (actualRace (e ω) (v ω) (points ω) (H : ℝ) (pairTargetProbe k m i a)).1) =
          ∑ a : Fin m, precedingContribution (e ω) (v ω) (points ω) i.val (k + a.val) 1 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (hω i a).1
      rw [hsum1]
      simp only [empiricalMass, precedingAverage]
      exact (probeAverage_combination
        (fun j => precedingContribution (e ω) (v ω) (points ω) i.val j 1) k hmpos).symm
    · dsimp only [probeAverageFromRace, continuumProbeVector]
      have hsum2 : (∑ a : Fin m,
          (actualRace (e ω) (v ω) (points ω) (H : ℝ) (pairTargetProbe k m i a)).1 *
            (actualRace (e ω) (v ω) (points ω) (H : ℝ) (pairTargetProbe k m i a)).2) =
          ∑ a : Fin m, precedingContribution (e ω) (v ω) (points ω) i.val (k + a.val)
            (min (separation (e ω) (v ω) (points ω) (i.val + 1) (k + a.val + 1))
              (H : ℝ≥0∞)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (hω i a).2
      rw [hsum2]
      simp only [empiricalWeight, precedingAverage]
      exact (probeAverage_combination
        (fun j => precedingContribution (e ω) (v ω) (points ω) i.val j
          (min (separation (e ω) (v ω) (points ω) (i.val + 1) (j + 1)) (H : ℝ≥0∞))) k hmpos).symm

private theorem ae_continuumProbeVector_tendsto {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (H : ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun m : ℕ => continuumProbeVector e v points k m H ω) atTop
        (𝓝 (continuumVector e v points k H ω)) := by
  classical
  filter_upwards [ae_empirical_preceding_limits hP] with ω hω
  have hB : Tendsto (fun m : ℕ => (k : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)
  have hA : Tendsto (fun m : ℕ => (((k + m : ℕ) : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => 1 + (k : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hB
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Nat.cast_add, add_div, div_self hm0]
    ring
  rw [tendsto_pi_nhds]
  intro i
  obtain ⟨hi, hmass_sum, hmass_lim, hweight_lim, hrecord_lim⟩ := hω i.val
  have hEm : Tendsto (fun m : ℕ => empiricalMass (e ω) (v ω) (points ω) i.val (k + m))
      atTop (𝓝 ((routedCutTree (e ω) (v ω) (points ω)).h₁
        (cutLabel (e ω) (v ω) (points ω) (i.val + 1)))) := by
    have h := hmass_lim.comp (tendsto_add_atTop_nat k)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hWm : Tendsto (fun m : ℕ => empiricalWeight (e ω) (v ω) (points ω) i.val H (k + m))
      atTop (𝓝 (recordWeight (routedCutTree (e ω) (v ω) (points ω))
        (cutLabel (e ω) (v ω) (points ω) (i.val + 1)) H)) := by
    have h := (hweight_lim H).comp (tendsto_add_atTop_nat k)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hEmk : Tendsto (fun _ : ℕ => empiricalMass (e ω) (v ω) (points ω) i.val k)
      atTop (𝓝 (empiricalMass (e ω) (v ω) (points ω) i.val k)) := tendsto_const_nhds
  have hWmk : Tendsto (fun _ : ℕ => empiricalWeight (e ω) (v ω) (points ω) i.val H k)
      atTop (𝓝 (empiricalWeight (e ω) (v ω) (points ω) i.val H k)) := tendsto_const_nhds
  have hlim1 : Tendsto (fun m : ℕ =>
      (((k + m : ℕ) : ℝ) / (m : ℝ)) * empiricalMass (e ω) (v ω) (points ω) i.val (k + m) -
        ((k : ℝ) / (m : ℝ)) * empiricalMass (e ω) (v ω) (points ω) i.val k)
      atTop (𝓝 ((routedCutTree (e ω) (v ω) (points ω)).h₁
        (cutLabel (e ω) (v ω) (points ω) (i.val + 1)))) := by
    simpa [one_mul, zero_mul, sub_zero] using (hA.mul hEm).sub (hB.mul hEmk)
  have hlim2 : Tendsto (fun m : ℕ =>
      (((k + m : ℕ) : ℝ) / (m : ℝ)) * empiricalWeight (e ω) (v ω) (points ω) i.val H (k + m) -
        ((k : ℝ) / (m : ℝ)) * empiricalWeight (e ω) (v ω) (points ω) i.val H k)
      atTop (𝓝 (recordWeight (routedCutTree (e ω) (v ω) (points ω))
        (cutLabel (e ω) (v ω) (points ω) (i.val + 1)) H)) := by
    simpa [one_mul, zero_mul, sub_zero] using (hA.mul hWm).sub (hB.mul hWmk)
  exact hlim1.prodMk_nhds hlim2

private theorem tendsto_continuumProbeVector_map {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (H : ℝ≥0) :
    Tendsto (fun m : ℕ => P.map (continuumProbeVector e v points k m H))
      atTop (𝓝 (P.map (continuumVector e v points k H))) := by
  classical
  let g (m : ℕ) : Ω → Fin k → ℝ × ℝ :=
    (aemeasurable_continuumProbeVector hP k m H).mk (continuumProbeVector e v points k m H)
  let f : Ω → Fin k → ℝ × ℝ :=
    (aemeasurable_continuumVector hP k H).mk (continuumVector e v points k H)
  have hg (m : ℕ) : Measurable (g m) :=
    (aemeasurable_continuumProbeVector hP k m H).measurable_mk
  have hf : Measurable f := (aemeasurable_continuumVector hP k H).measurable_mk
  have hg_ae (m : ℕ) : g m =ᵐ[(P : Measure Ω)] continuumProbeVector e v points k m H :=
    (aemeasurable_continuumProbeVector hP k m H).ae_eq_mk.symm
  have hf_ae : f =ᵐ[(P : Measure Ω)] continuumVector e v points k H :=
    (aemeasurable_continuumVector hP k H).ae_eq_mk.symm
  have hlim : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun m => g m ω) atTop (𝓝 (f ω)) := by
    filter_upwards [ae_all_iff.mpr hg_ae, hf_ae, ae_continuumProbeVector_tendsto hP k H]
      with ω hgall hfω hlim
    have h1 : Tendsto (fun m => g m ω) atTop
        (𝓝 (continuumVector e v points k H ω)) := by
      refine hlim.congr' ?_
      filter_upwards with m
      exact (hgall m).symm
    simpa [hfω] using h1
  have hmap := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto
    P (g := g) (f := f) hg hf hlim
  have hP_eq_g : Tendsto (fun m : ℕ => P.map (continuumProbeVector e v points k m H))
      atTop (𝓝 (P.map f)) := by
    refine hmap.congr' (Eventually.of_forall fun m => ?_)
    exact ProbabilityMeasure.toMeasure_injective (by
      simpa using Measure.map_congr (hg_ae m))
  have hf_eq : P.map f = P.map (continuumVector e v points k H) :=
    ProbabilityMeasure.toMeasure_injective (by
      simpa using Measure.map_congr hf_ae)
  rwa [hf_eq] at hP_eq_g

private theorem limitPatternRaceLaw_map_probeAverage_eq {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k m : ℕ) (H : ℝ≥0) :
    (limitPatternRaceLaw (k + m) (H : ℝ)).map (probeAverageFromRace k m) =
      P.map (continuumProbeVector e v points k m H) := by
  classical
  have hcrt_meas : Measurable (fun ω : Ω =>
      crtPatternRace (k + m) (H : ℝ) (e ω) (v ω) (points ω)) :=
    measurable_crtPatternRace_source hP.measurable_excursion hP.measurable_times
      hP.measurable_points (H : ℝ)
  have hcrt_actual_fun : (fun ω : Ω =>
        crtPatternRace (k + m) (H : ℝ) (e ω) (v ω) (points ω)) =ᵐ[(P : Measure Ω)]
        (fun ω : Ω => actualRace (e ω) (v ω) (points ω) (H : ℝ)) := by
    filter_upwards [ae_crtPatternRace_eq_actualRace hP (k + m) (H : ℝ)] with ω hω
    funext p
    exact hω p
  have hcrt_law : (P : Measure Ω).map (fun ω : Ω =>
        crtPatternRace (k + m) (H : ℝ) (e ω) (v ω) (points ω)) =
      (limitPatternRaceLaw (k + m) (H : ℝ) : Measure (PairIndex (k + m) → ℝ × ℝ)) := by
    rw [← map_actualRace_eq_limitPatternRaceLaw hP (k + m) (H : ℝ)]
    exact Measure.map_congr hcrt_actual_fun
  apply ProbabilityMeasure.toMeasure_injective
  change ((limitPatternRaceLaw (k + m) (H : ℝ) : Measure _).map (probeAverageFromRace k m)) =
    ((P : Measure Ω).map (continuumProbeVector e v points k m H))
  calc
    ((limitPatternRaceLaw (k + m) (H : ℝ) : Measure _).map (probeAverageFromRace k m)) =
        ((P : Measure Ω).map (fun ω : Ω =>
          crtPatternRace (k + m) (H : ℝ) (e ω) (v ω) (points ω))).map
            (probeAverageFromRace k m) := by rw [hcrt_law]
    _ = (P : Measure Ω).map (fun ω : Ω =>
          probeAverageFromRace k m
            (crtPatternRace (k + m) (H : ℝ) (e ω) (v ω) (points ω))) := by
          rw [Measure.map_map (measurable_probeAverageFromRace k m) hcrt_meas]
          rfl
    _ = (P : Measure Ω).map (fun ω : Ω =>
          probeAverageFromRace k m
            (actualRace (e ω) (v ω) (points ω) (H : ℝ))) := by
          apply Measure.map_congr
          filter_upwards [hcrt_actual_fun] with ω hω
          rw [hω]
    _ = (P : Measure Ω).map (continuumProbeVector e v points k m H) := by
          exact Measure.map_congr (ae_probeAverage_eq_continuumProbeVector hP k m H)

private theorem tendsto_limitProbe_continuum {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (H : ℝ≥0) :
    Tendsto (fun m : ℕ =>
      (limitPatternRaceLaw (k + m) (H : ℝ)).map (probeAverageFromRace k m))
      atTop (𝓝 (continuumRankWeightLaw P e v points k H)) := by
  have h := tendsto_continuumProbeVector_map hP k H
  have h' : Tendsto (fun m : ℕ =>
        (limitPatternRaceLaw (k + m) (H : ℝ)).map (probeAverageFromRace k m)) atTop
      (𝓝 (P.map (continuumVector e v points k H))) := by
    refine h.congr' (Eventually.of_forall fun m => ?_)
    exact (limitPatternRaceLaw_map_probeAverage_eq hP k m H).symm
  simpa only [continuumRankWeightLaw] using h' 

/-- **K3: sampled ranks and truncated preceding weights.**  For independent uniform sampled
vertices on the finite Cayley clock-tree, the empirical rank and truncated preceding-weight
vector converges in law to the continuum rank-weight vector of the source. -/
theorem tendsto_sampled_rank_weight {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (H : ℝ≥0) :
    Tendsto (fun n : ℕ => (sampleLaw n k).map (sampleTarget (n := n) k H)) atTop
      (𝓝 (continuumRankWeightLaw P e v points k H)) := by
  classical
  have hY : ∀ n : ℕ, Measurable (sampleTarget (n := n) k H) := fun n =>
    measurable_sampleTarget k H
  have hX : ∀ m n : ℕ, Measurable (sampleProbe (n := n) k m H) := by
    intro m n
    change Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      finiteProbeVector (n := n) k m H p.1 (fun a : Fin m => p.2 a.val))
    exact measurable_sampleProbe_fun (n := n) k m H
  have hXZ : ∀ m : ℕ, Tendsto (fun n : ℕ => (sampleLaw n k).map (sampleProbe (n := n) k m H))
      atTop (𝓝 ((limitPatternRaceLaw (k + m) (H : ℝ)).map (probeAverageFromRace k m))) :=
    fun m => tendsto_sampleProbe_law k m H
  have hZ : Tendsto (fun m : ℕ =>
        (limitPatternRaceLaw (k + m) (H : ℝ)).map (probeAverageFromRace k m))
      atTop (𝓝 (continuumRankWeightLaw P e v points k H)) :=
    tendsto_limitProbe_continuum hP k H
  refine BGW.Probability.tendsto_of_tendsto_approx (Ω := fun n : ℕ =>
      CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))
    (μ := fun n => sampleLaw n k) (Y := fun n => sampleTarget (n := n) k H)
    (X := fun m n => sampleProbe (n := n) k m H)
    (Z := fun m => (limitPatternRaceLaw (k + m) (H : ℝ)).map (probeAverageFromRace k m))
    (ν := continuumRankWeightLaw P e v points k H) hY hX hXZ hZ ?_
  intro ε hε
  let u : ℕ → ℕ → ℝ := fun m n =>
    ((sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))))).real
      {ω | ε ≤ dist (sampleProbe (n := n) k m H ω) (sampleTarget (n := n) k H ω)}
  change Tendsto (fun m : ℕ => limsup (u m) atTop) atTop (𝓝 0)
  have hlim : Tendsto (fun m : ℕ =>
      (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) * (1 + (H : ℝ) ^ 2) / ε ^ 2)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hlower : ∀ᶠ m in atTop, (0 : ℝ) ≤ limsup (u m) atTop := by
    refine Eventually.of_forall fun m => ?_
    have hubdd : IsBoundedUnder (fun x y : ℝ => x ≤ y) atTop (u m) :=
      isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (Eventually.of_forall fun n => measureReal_le_one)
    apply le_limsup_of_le (a := (0 : ℝ)) hubdd
    intro b hb
    by_contra hb0
    have hbneg : b < 0 := not_le.mp hb0
    obtain ⟨n, hn1, hn2⟩ := (hb.and (Eventually.of_forall fun n => measureReal_nonneg)).exists
    linarith
  have hupper : ∀ᶠ m in atTop, limsup (u m) atTop ≤
      (k : ℝ) * (1 + (H : ℝ) ^ 2) / ((m : ℝ) * ε ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : 0 < m := hm
    have hcobdd : IsCoboundedUnder (fun x y : ℝ => x ≤ y) atTop (u m) :=
      isCoboundedUnder_le_of_le atTop (fun n => measureReal_nonneg)
    exact limsup_le_of_le hcobdd (Eventually.of_forall fun n =>
      finite_probe_error_stream (n := n) (k := k) (m := m) H hmpos hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlower hupper

end

end AdditiveCoalescentCoupling.SampledRankWeight
