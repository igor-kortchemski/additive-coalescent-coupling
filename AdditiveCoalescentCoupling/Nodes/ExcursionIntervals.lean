module

public import AdditiveCoalescentCoupling.Defs.Ranking
public import AdditiveCoalescentCoupling.Nodes.RankingBij
public import BGW.ContinuumTrees.Coding
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Excursion intervals of continuous paths

Deterministic results on the excursions of a continuous path `g : C(I, ℝ)` above its running
infimum: identification of the running infimum with the interval minimum, openness of the
strict-excess set, classification of its connected components when `g 1 = runningInf g 1`,
volumes of these components, exhaustion by disjoint components, and the resulting description
of the ranked excursion lengths.
-/

@[expose] public section

open MeasureTheory Set unitInterval
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling
namespace ExcursionIntervals

open BGW.Probability

/-- The unit interval, as a convex subset of `ℝ`, is locally path-connected. -/
private instance nodeLocallyPathConnectedUnitInterval : LocallyPathConnectedSpace I :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc (0 : ℝ) 1)

/-- The unit interval is locally connected. -/
private instance nodeLocallyConnectedUnitInterval : LocallyConnectedSpace I :=
  instLocallyConnectedSpace

/-! ## F6.1 Running infimum -/


/-- A continuous real function on the compact interval is bounded below. -/
private lemma bddBelow_range_Iic (g : C(I, ℝ)) (s : I) :
    BddBelow (range (fun r : Iic s => g r)) := by
  have hcomp : IsCompact (g '' (univ : Set I)) := isCompact_univ.image g.continuous
  refine hcomp.bddBelow.mono ?_
  rintro _ ⟨r, rfl⟩
  exact ⟨r.1, mem_univ _, rfl⟩

private lemma bddBelow_image_Iic (g : C(I, ℝ)) (s : I) :
    BddBelow (g '' (Iic s : Set I)) := by
  rw [Set.image_eq_range]
  exact bddBelow_range_Iic g s

/-- For a continuous path on `[0,1]`, the running infimum at `s` is the interval minimum on
`[0,s]`. -/
theorem runningInf_eq_intervalMin (g : C(I, ℝ)) (s : I) :
    runningInf (⇑g) s = BGW.ContinuumTrees.Coding.intervalMin g 0 s := by
  unfold runningInf BGW.ContinuumTrees.Coding.intervalMin
  have huIcc : Set.uIcc (0 : I) s = Iic s := by
    rw [Set.uIcc_of_le zero_le]
    ext x
    simp
  rw [huIcc]
  apply le_antisymm
  · apply le_csInf (s := g '' (Iic s : Set I)) ⟨g s, s, le_rfl, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact ciInf_le (bddBelow_range_Iic g s) ⟨r, hr⟩
  · apply le_ciInf
    intro r
    exact csInf_le (bddBelow_image_Iic g s) ⟨r, r.2, rfl⟩

/-- The running infimum of a continuous path is continuous. -/
theorem continuous_runningInf (g : C(I, ℝ)) : Continuous (runningInf (⇑g)) := by
  have hfun : runningInf (⇑g) = fun s : I => BGW.ContinuumTrees.Coding.intervalMin g 0 s :=
    funext (runningInf_eq_intervalMin g)
  rw [hfun]
  simpa only [Function.comp_def] using
    (BGW.ContinuumTrees.Coding.continuous_intervalMin g).comp
      (show Continuous (fun s : I => ((0 : I), s)) from by fun_prop)

/-- The strict-excess set of a continuous path above its running infimum is open. -/
theorem isOpen_aboveRunningInf (g : C(I, ℝ)) : IsOpen (aboveRunningInf (⇑g)) := by
  unfold aboveRunningInf
  exact isOpen_lt (continuous_runningInf g) g.continuous

/-- The running infimum of a continuous path is at most the value of the path. -/
theorem runningInf_le_self (g : C(I, ℝ)) (s : I) : runningInf (⇑g) s ≤ g s :=
  ciInf_le (bddBelow_range_Iic g s) ⟨s, le_rfl⟩

/-- The left endpoint `0` never lies strictly above the running infimum. -/
theorem zero_notMem_aboveRunningInf (g : C(I, ℝ)) : (0 : I) ∉ aboveRunningInf (⇑g) := by
  change ¬ (runningInf (⇑g) 0 < g 0)
  rw [runningInf_eq_intervalMin, BGW.ContinuumTrees.Coding.intervalMin_self]
  exact lt_irrefl _

/-- If `g 1 = runningInf g 1`, then `1` does not lie strictly above the running infimum. -/
theorem one_notMem_aboveRunningInf_of_terminal (g : C(I, ℝ))
    (hg : g 1 = runningInf (⇑g) 1) : (1 : I) ∉ aboveRunningInf (⇑g) := by
  change ¬ (runningInf (⇑g) 1 < g 1)
  rw [hg]
  exact lt_irrefl _

/-- Values at points outside the strict-excess set equal the running infimum there. -/
theorem runningInf_eq_self_of_notMem (g : C(I, ℝ)) (s : I)
    (hs : s ∉ aboveRunningInf (⇑g)) : runningInf (⇑g) s = g s := by
  have hle := runningInf_le_self g s
  change ¬ (runningInf (⇑g) s < g s) at hs
  exact le_antisymm hle (le_of_not_gt hs)

/-- The running infimum at `s` is at most the value at any earlier time. -/
theorem runningInf_le_of_le (g : C(I, ℝ)) {r s : I} (h : r ≤ s) :
    runningInf (⇑g) s ≤ g r :=
  ciInf_le (bddBelow_range_Iic g s) ⟨r, h⟩

/-- The running infimum is nonincreasing. -/
theorem runningInf_antitone (g : C(I, ℝ)) : Antitone (runningInf (⇑g)) := by
  intro s t hst
  apply le_ciInf
  intro r
  exact ciInf_le (bddBelow_range_Iic g t) ⟨r.1, le_trans r.2 hst⟩

/-- Two connected components of the same set which intersect are equal. -/
theorem eq_of_mem_componentsOf_inter {S C D : Set I}
    (hC : C ∈ componentsOf S) (hD : D ∈ componentsOf S) (hne : (C ∩ D).Nonempty) :
    C = D := by
  rcases hC with ⟨x, _, rfl⟩
  rcases hD with ⟨y, _, rfl⟩
  obtain ⟨z, hzC, hzD⟩ := hne
  exact (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzD).symm

/-- Distinct connected components of the same set are disjoint. -/
theorem disjoint_of_mem_componentsOf_ne {S C D : Set I}
    (hC : C ∈ componentsOf S) (hD : D ∈ componentsOf S) (hne : C ≠ D) : Disjoint C D := by
  rw [Set.disjoint_left]
  intro z hzC hzD
  exact hne (eq_of_mem_componentsOf_inter hC hD ⟨z, hzC, hzD⟩)

/-- Every connected component of a set is contained in that set. -/
theorem subset_of_mem_componentsOf {S C : Set I} (hC : C ∈ componentsOf S) : C ⊆ S := by
  rcases hC with ⟨x, _, rfl⟩
  exact connectedComponentIn_subset S x

/-! ### Interval geometry in the unit interval -/

/-- Metric balls in the unit interval are preconnected. -/
private lemma isPreconnected_ball_unitInterval (a : I) (ε : ℝ) :
    IsPreconnected (Metric.ball a ε) := by
  rw [isPreconnected_iff_ordConnected]
  refine ⟨fun x hx z hz y hy => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hx hz ⊢
  have hxy : (x : ℝ) ≤ (y : ℝ) := hy.1
  have hyz : (y : ℝ) ≤ (z : ℝ) := hy.2
  constructor <;> linarith

/-- Any open interval in `[0,1]` contains points arbitrarily close to its left endpoint. -/
private lemma exists_mem_ball_Ioo_left {a b : I} (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Ioo a b, z ∈ Metric.ball a ε := by
  set δ : ℝ := min (((b : ℝ) - a) / 2) (ε / 2) with hδdef
  have hba : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  have hδb : δ < (b : ℝ) - a := by
    rw [hδdef]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ < ε := by
    rw [hδdef]
    exact (min_le_right _ _).trans_lt (by linarith)
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  refine ⟨⟨(a : ℝ) + δ, by linarith, by linarith⟩,
    ⟨by change (a : ℝ) < (a : ℝ) + δ; linarith, by change (a : ℝ) + δ < (b : ℝ); linarith⟩, ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
    abs_of_pos (by change 0 < (a : ℝ) + δ - (a : ℝ); linarith)]
  linarith

/-- Any open interval in `[0,1]` contains points arbitrarily close to its right endpoint. -/
private lemma exists_mem_ball_Ioo_right {a b : I} (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Ioo a b, z ∈ Metric.ball b ε := by
  set δ : ℝ := min (((b : ℝ) - a) / 2) (ε / 2) with hδdef
  have hba : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  have hδb : δ < (b : ℝ) - a := by
    rw [hδdef]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ < ε := by
    rw [hδdef]
    exact (min_le_right _ _).trans_lt (by linarith)
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  refine ⟨⟨(b : ℝ) - δ, by linarith, by linarith⟩,
    ⟨by change (a : ℝ) < (b : ℝ) - δ; linarith, by change (b : ℝ) - δ < (b : ℝ); linarith⟩, ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
    abs_of_neg (by change (b : ℝ) - δ - (b : ℝ) < 0; linarith)]
  linarith

/-- A point of `[0,1]` different from `0` has points of `[0,1]` arbitrarily close to it on
its left. -/
private lemma exists_mem_ball_lt {a : I} (ha0 : (0 : I) < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : I, z < a ∧ z ∈ Metric.ball a ε := by
  set δ : ℝ := min ((a : ℝ) / 2) (ε / 2) with hδdef
  have hapos : 0 < (a : ℝ) := ha0
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  have hδa : δ < (a : ℝ) := by
    rw [hδdef]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ < ε := by
    rw [hδdef]
    exact (min_le_right _ _).trans_lt (by linarith)
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  refine ⟨⟨(a : ℝ) - δ, by linarith, by linarith⟩, ?_, ?_⟩
  · change (a : ℝ) - δ < (a : ℝ)
    linarith
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      abs_of_neg (by change (a : ℝ) - δ - (a : ℝ) < 0; linarith)]
    linarith

/-- A point of `[0,1]` different from `1` has points of `[0,1]` arbitrarily close to it on
its right. -/
private lemma exists_mem_ball_gt {b : I} (hb1 : b < (1 : I)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : I, b < z ∧ z ∈ Metric.ball b ε := by
  set δ : ℝ := min (((1 : ℝ) - b) / 2) (ε / 2) with hδdef
  have hb1' : (b : ℝ) < 1 := hb1
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  have hδb : δ < (1 : ℝ) - (b : ℝ) := by
    rw [hδdef]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ < ε := by
    rw [hδdef]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hb0 : (0 : ℝ) ≤ b := b.2.1
  refine ⟨⟨(b : ℝ) + δ, by linarith, by linarith⟩, ?_, ?_⟩
  · change (b : ℝ) < (b : ℝ) + δ
    linarith
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      abs_of_pos (by change 0 < (b : ℝ) + δ - (b : ℝ); linarith)]
    linarith

/-- Under the terminal-minimum hypothesis, the strict-excess set is contained in `(0,1)`. -/
theorem aboveRunningInf_subset_Ioo (g : C(I, ℝ)) (hg : g 1 = runningInf (⇑g) 1) :
    aboveRunningInf (⇑g) ⊆ Ioo (0 : I) 1 := by
  intro s hs
  refine ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩
  · intro h
    subst h
    exact zero_notMem_aboveRunningInf g hs
  · intro h
    subst h
    exact one_notMem_aboveRunningInf_of_terminal g hg hs

/-! ## F6.2 Component criterion and classification -/

/-- A strict excursion interval between two times at the same running-infimum level is a
connected component of the strict-excess set. -/
theorem mem_componentsOf_Ioo (g : C(I, ℝ)) {a b : I} (hab : a < b)
    (ha : g a = g b) (hb : g b = runningInf (⇑g) b)
    (hstrict : ∀ u ∈ Ioo a b, g a < g u) :
    Ioo a b ∈ componentsOf (aboveRunningInf (⇑g)) := by
  have hsub : Ioo a b ⊆ aboveRunningInf (⇑g) := by
    intro u hu
    have h1 : runningInf (⇑g) u ≤ g a := runningInf_le_of_le g (le_of_lt hu.1)
    have h2 : g a ≤ runningInf (⇑g) u := by
      rw [ha, hb]
      exact runningInf_antitone g (le_of_lt hu.2)
    have h3 : runningInf (⇑g) u = g a := le_antisymm h1 h2
    change runningInf (⇑g) u < g u
    rw [h3]
    exact hstrict u hu
  have ha_inf : runningInf (⇑g) a = g a := by
    apply le_antisymm (runningInf_le_self g a)
    rw [ha, hb]
    exact runningInf_antitone g (le_of_lt hab)
  have hb_inf : runningInf (⇑g) b = g b := hb.symm
  have haS : a ∉ aboveRunningInf (⇑g) := by
    change ¬ (runningInf (⇑g) a < g a)
    rw [ha_inf]
    exact lt_irrefl _
  have hbS : b ∉ aboveRunningInf (⇑g) := by
    change ¬ (runningInf (⇑g) b < g b)
    rw [hb_inf]
    exact lt_irrefl _
  obtain ⟨u0, hu0⟩ := nonempty_Ioo.mpr hab
  have hu0S : u0 ∈ aboveRunningInf (⇑g) := hsub hu0
  have hcomp_sub : connectedComponentIn (aboveRunningInf (⇑g)) u0 ⊆ Ioo a b := by
    intro z hz
    have hu0C : u0 ∈ connectedComponentIn (aboveRunningInf (⇑g)) u0 :=
      mem_connectedComponentIn hu0S
    have hpre : IsPreconnected (connectedComponentIn (aboveRunningInf (⇑g)) u0) :=
      isPreconnected_connectedComponentIn
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hza : z ≤ a := le_of_not_gt hlt
      have haC : a ∈ connectedComponentIn (aboveRunningInf (⇑g)) u0 :=
        hpre.Icc_subset hz hu0C ⟨hza, le_of_lt hu0.1⟩
      exact haS (connectedComponentIn_subset _ _ haC)
    · by_contra hlt
      have hzb : b ≤ z := le_of_not_gt hlt
      have hbC : b ∈ connectedComponentIn (aboveRunningInf (⇑g)) u0 :=
        hpre.Icc_subset hu0C hz ⟨le_of_lt hu0.2, hzb⟩
      exact hbS (connectedComponentIn_subset _ _ hbC)
  refine ⟨u0, hu0S, ?_⟩
  exact (isPreconnected_Ioo.subset_connectedComponentIn hu0 hsub).antisymm hcomp_sub

/-- Under the terminal-minimum hypothesis `g 1 = runningInf g 1`, every connected component
of the strict-excess set is an interval `Ioo a b` with `a < b`, equal endpoint values at the
running-infimum level at `b`, and strictly above this level in the interior.

The terminal-minimum hypothesis is necessary: for `g s = s` the strict-excess set is `(0,1]`,
whose single component contains `1`. -/
theorem exists_Ioo_of_mem_componentsOf (g : C(I, ℝ)) (hg : g 1 = runningInf (⇑g) 1)
    {C : Set I} (hC : C ∈ componentsOf (aboveRunningInf (⇑g))) :
    ∃ a b : I, a < b ∧ C = Ioo a b ∧ g a = g b ∧ g b = runningInf (⇑g) b ∧
      ∀ u ∈ Ioo a b, g a < g u := by
  rcases hC with ⟨x, hxS, rfl⟩
  set S : Set I := aboveRunningInf (⇑g) with hSdef
  have hxS' : x ∈ S := by simpa [hSdef] using hxS
  have hSopen : IsOpen S := isOpen_aboveRunningInf g
  have hCopen : IsOpen (connectedComponentIn S x) := hSopen.connectedComponentIn
  have hCsub : connectedComponentIn S x ⊆ S := connectedComponentIn_subset S x
  have hconn : IsConnected (connectedComponentIn S x) :=
    isConnected_connectedComponentIn_iff.mpr hxS'
  have hxmem : x ∈ connectedComponentIn S x := mem_connectedComponentIn hxS'
  have h0S : (0 : I) ∉ S := zero_notMem_aboveRunningInf g
  have h1S : (1 : I) ∉ S := one_notMem_aboveRunningInf_of_terminal g hg
  have hbddBelow : BddBelow (connectedComponentIn S x) := ⟨⊥, fun _ _ => bot_le⟩
  have hbddAbove : BddAbove (connectedComponentIn S x) := ⟨⊤, fun _ _ => le_top⟩
  set a : I := sInf (connectedComponentIn S x) with hadef
  set b : I := sSup (connectedComponentIn S x) with hbdef
  have ha_notMemC : a ∉ connectedComponentIn S x := by
    intro haC
    have haS : a ∈ S := hCsub haC
    have ha_ne0 : a ≠ (0 : I) := by
      intro h
      exact h0S (by simpa [h] using haS)
    have ha0 : (0 : I) < a := lt_of_le_of_ne bot_le (Ne.symm ha_ne0)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCopen a haC
    obtain ⟨z, hzlt, hzball⟩ := exists_mem_ball_lt ha0 hε
    have hzC : z ∈ connectedComponentIn S x := hball hzball
    have haz : a ≤ z := csInf_le hbddBelow hzC
    exact not_lt_of_ge haz hzlt
  have hb_notMemC : b ∉ connectedComponentIn S x := by
    intro hbC
    have hbS : b ∈ S := hCsub hbC
    have hb_ne1 : b ≠ (1 : I) := by
      intro h
      exact h1S (by simpa [h] using hbS)
    have hb1 : b < (1 : I) := lt_of_le_of_ne le_top hb_ne1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCopen b hbC
    obtain ⟨z, hblt, hzball⟩ := exists_mem_ball_gt hb1 hε
    have hzC : z ∈ connectedComponentIn S x := hball hzball
    have hbz : z ≤ b := le_csSup hbddAbove hzC
    exact not_lt_of_ge hbz hblt
  have hC_eq : connectedComponentIn S x = Ioo a b := by
    apply Subset.antisymm
    · intro y hy
      have hay : a ≤ y := csInf_le hbddBelow hy
      have hyb : y ≤ b := le_csSup hbddAbove hy
      have hya : y ≠ a := by
        intro h
        apply ha_notMemC
        rwa [h] at hy
      have hyb' : y ≠ b := by
        intro h
        apply hb_notMemC
        rwa [h] at hy
      exact ⟨lt_of_le_of_ne hay (Ne.symm hya), lt_of_le_of_ne hyb hyb'⟩
    · exact hconn.Ioo_csInf_csSup_subset hbddBelow hbddAbove
  have hxIoo : x ∈ Ioo a b := by rw [← hC_eq]; exact hxmem
  have hab : a < b := lt_trans hxIoo.1 hxIoo.2
  have ha_notMemS : a ∉ S := by
    intro haS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSopen a haS
    obtain ⟨y, hyab, hyball⟩ := exists_mem_ball_Ioo_left hab hε
    have hball_pre : IsPreconnected (Metric.ball a ε) := isPreconnected_ball_unitInterval a ε
    have hsub_comp : Metric.ball a ε ⊆ connectedComponentIn S y :=
      hball_pre.subset_connectedComponentIn hyball hball
    have hyC : y ∈ connectedComponentIn S x := by rw [hC_eq]; exact hyab
    have heq : connectedComponentIn S y = connectedComponentIn S x :=
      (connectedComponentIn_eq hyC).symm
    have ha_comp : a ∈ connectedComponentIn S x := by
      rw [← heq]
      exact hsub_comp (Metric.mem_ball_self hε)
    have haIoo : a ∈ Ioo a b := by rwa [← hC_eq]
    exact lt_irrefl a haIoo.1
  have hb_notMemS : b ∉ S := by
    intro hbS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSopen b hbS
    obtain ⟨y, hyab, hyball⟩ := exists_mem_ball_Ioo_right hab hε
    have hball_pre : IsPreconnected (Metric.ball b ε) := isPreconnected_ball_unitInterval b ε
    have hsub_comp : Metric.ball b ε ⊆ connectedComponentIn S y :=
      hball_pre.subset_connectedComponentIn hyball hball
    have hyC : y ∈ connectedComponentIn S x := by rw [hC_eq]; exact hyab
    have heq : connectedComponentIn S y = connectedComponentIn S x :=
      (connectedComponentIn_eq hyC).symm
    have hb_comp : b ∈ connectedComponentIn S x := by
      rw [← heq]
      exact hsub_comp (Metric.mem_ball_self hε)
    have hbIoo : b ∈ Ioo a b := by rwa [← hC_eq]
    exact lt_irrefl b hbIoo.2
  have ha_inf : runningInf (⇑g) a = g a := runningInf_eq_self_of_notMem g a ha_notMemS
  have hb_inf : runningInf (⇑g) b = g b := runningInf_eq_self_of_notMem g b hb_notMemS
  have hge : ∀ u ∈ Ioo a b, g a ≤ g u := by
    intro u hu
    by_contra hnot
    have hgu : g u < g a := lt_of_not_ge hnot
    obtain ⟨t, htIcc, htmin⟩ :=
      (isCompact_Icc (a := a) (b := u)).exists_isMinOn (nonempty_Icc.mpr (le_of_lt hu.1))
        g.continuous.continuousOn
    have htu : t ≤ u := htIcc.2
    have hat : a ≤ t := htIcc.1
    have hgt_le_gu : g t ≤ g u := (Filter.eventually_principal.mp htmin) u ⟨le_of_lt hu.1, le_rfl⟩
    have hgt_lt_ga : g t < g a := lt_of_le_of_lt hgt_le_gu hgu
    have hat_lt : a < t := lt_of_le_of_ne hat (by
      intro h
      rw [h] at hgt_lt_ga
      exact lt_irrefl _ hgt_lt_ga)
    have htIoo : t ∈ Ioo a b := ⟨hat_lt, lt_of_le_of_lt htu hu.2⟩
    have htC : t ∈ connectedComponentIn S x := by rw [hC_eq]; exact htIoo
    have htS : t ∈ S := hCsub htC
    have ht_inf : runningInf (⇑g) t = g t := by
      apply le_antisymm (runningInf_le_self g t)
      apply le_ciInf
      intro r
      by_cases hr : r.1 ≤ a
      · have h1 : runningInf (⇑g) a ≤ g r := ciInf_le (bddBelow_range_Iic g a) ⟨r.1, hr⟩
        rw [ha_inf] at h1
        exact le_trans (le_of_lt hgt_lt_ga) h1
      · have hra : a ≤ r.1 := le_of_not_ge hr
        have hrIcc : r.1 ∈ Icc a u := ⟨hra, le_trans r.2 htu⟩
        exact (Filter.eventually_principal.mp htmin) r.1 hrIcc
    have ht_notS : t ∉ S := by
      change ¬ (runningInf (⇑g) t < g t)
      rw [ht_inf]
      exact lt_irrefl _
    exact ht_notS htS
  have h_inf_u : ∀ u ∈ Ioo a b, runningInf (⇑g) u = g a := by
    intro u hu
    apply le_antisymm
    · exact runningInf_le_of_le g (le_of_lt hu.1)
    · apply le_ciInf
      intro r
      by_cases hr : r.1 ≤ a
      · have h1 : runningInf (⇑g) a ≤ g r := ciInf_le (bddBelow_range_Iic g a) ⟨r.1, hr⟩
        rw [ha_inf] at h1
        exact h1
      · have hra : a ≤ r.1 := le_of_not_ge hr
        have hra' : a < r.1 := lt_of_le_of_ne hra (by intro h; exact hr (le_of_eq h.symm))
        have hrIoo : r.1 ∈ Ioo a b := ⟨hra', lt_of_le_of_lt r.2 hu.2⟩
        exact hge r.1 hrIoo
  have hstrict : ∀ u ∈ Ioo a b, g a < g u := by
    intro u hu
    have huC : u ∈ connectedComponentIn S x := by rw [hC_eq]; exact hu
    have huS : u ∈ S := hCsub huC
    have : runningInf (⇑g) u < g u := huS
    rwa [h_inf_u u hu] at this
  have hga_le_gb : g a ≤ g b := by
    by_contra hnot
    have hlt : g b < g a := lt_of_not_ge hnot
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt
      (g a - g b) (by linarith)
    obtain ⟨u, huab, hub⟩ := exists_mem_ball_Ioo_right hab hδ
    have hdist : dist (g u) (g b) < g a - g b :=
      hball (Metric.mem_ball.mp hub)
    have hgu : g u < g a := by
      rw [Real.dist_eq] at hdist
      have := (abs_lt.mp hdist).2
      linarith
    exact not_lt_of_ge (hge u huab) hgu
  have hgb_eq_ga : g b = g a := by
    apply le_antisymm
    · rw [← hb_inf]
      exact runningInf_le_of_le g (le_of_lt hab)
    · exact hga_le_gb
  exact ⟨a, b, hab, hC_eq, hgb_eq_ga.symm, hb_inf.symm, hstrict⟩

/-! ## F6.3 Volumes, exhaustion and ranked lengths -/

/-- The drifted path bundled as a continuous map. -/
def driftCM (f : C(I, ℝ)) (t : ℝ) : C(I, ℝ) :=
  ⟨drift f t, f.continuous.sub (continuous_const.mul continuous_subtype_val)⟩

@[simp] theorem coe_driftCM (f : C(I, ℝ)) (t : ℝ) : ⇑(driftCM f t) = drift f t := rfl

/-- If `f ≥ 0` and `f 1 = 0`, then for a nonnegative drift the drifted path attains its running
infimum at the right endpoint `1`. -/
theorem drift_one_eq_runningInf (f : C(I, ℝ)) (hf0 : ∀ s : I, 0 ≤ f s) (hf1 : f 1 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    drift f t 1 = runningInf (drift f t) 1 := by
  have hlb : ∀ s : I, -t ≤ drift f t s := by
    intro s
    have hfs : 0 ≤ f s := hf0 s
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hts : t * (s : ℝ) ≤ t := by nlinarith [ht, s.2.1]
    simp only [drift]
    linarith
  have hbdd : BddBelow (range (fun r : Iic (1 : I) => drift f t r)) :=
    ⟨-t, by rintro _ ⟨r, rfl⟩; exact hlb r.1⟩
  apply le_antisymm
  · rw [show drift f t 1 = -t by simp [drift, hf1]]
    exact le_ciInf (fun r => hlb r.1)
  · exact ciInf_le hbdd ⟨(1 : I), le_rfl⟩

/-- The volume of an open interval `(a,b)` in `[0,1]` is `b - a`. -/
theorem volume_Ioo_unitInterval (a b : I) :
    (volume : Measure I) (Ioo a b) = ENNReal.ofReal ((b : ℝ) - a) :=
  unitInterval.volume_Ioo a b

/-- The `ℝ≥0`-valued measure of an open interval `(a,b)` in `[0,1]` is the nonnegative part
of `b - a`. -/
theorem volume_Ioo_toNNReal (a b : I) :
    ((volume : Measure I) (Ioo a b)).toNNReal = Real.toNNReal ((b : ℝ) - a) := by
  rw [volume_Ioo_unitInterval, ENNReal.ofReal, ENNReal.toNNReal_coe]

/-- A countable pairwise disjoint family of connected components of a set in `[0,1]` whose
total volume equals the volume of the ambient set exhausts all positive-volume components. -/
theorem eq_of_mem_componentsOf_of_tsum_volume_eq {A : Set I} {ι : Type*} [Countable ι]
    {C : ι → Set I}
    (hC : ∀ i, C i ∈ componentsOf A)
    (hmeas : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (hvol : (∑' i, (volume : Measure I) (C i)) = (volume : Measure I) A)
    {D : Set I} (hD : D ∈ componentsOf A) (hDpos : 0 < (volume : Measure I) D) :
    ∃ i, D = C i := by
  by_contra hne
  push Not at hne
  have hDdisj : ∀ i, Disjoint D (C i) := fun i =>
    disjoint_of_mem_componentsOf_ne hD (hC i) (hne i)
  let U : Set I := ⋃ i, C i
  have hmeasU : MeasurableSet U := MeasurableSet.iUnion hmeas
  have hdisjDU : Disjoint D U := Set.disjoint_iUnion_right.mpr hDdisj
  have hvolU : (volume : Measure I) U = (∑' i, (volume : Measure I) (C i)) := by
    simp only [U]
    exact measure_iUnion hdisj hmeas
  have hsub : D ∪ U ⊆ A :=
    union_subset (subset_of_mem_componentsOf hD)
      (iUnion_subset fun i => subset_of_mem_componentsOf (hC i))
  have hle : (volume : Measure I) D + (volume : Measure I) U ≤ (volume : Measure I) A := by
    rw [← measure_union hdisjDU hmeasU]
    exact measure_mono hsub
  rw [hvolU, ← hvol] at hle
  have hsum_fin : (∑' i, (volume : Measure I) (C i)) ≠ ⊤ := by
    rw [hvol]
    exact ne_top_of_le_ne_top (by simp) (measure_mono (subset_univ A))
  have hzero : (volume : Measure I) D ≤ 0 := by
    have h := (ENNReal.add_le_add_iff_right (a := (∑' i, (volume : Measure I) (C i)))
      (b := (volume : Measure I) D) (c := 0) hsum_fin).mp (by simpa using hle)
    simpa using h
  exact hDpos.ne' (le_antisymm hzero zero_le)

/-- A countable pairwise disjoint family of connected components of a set in `[0,1]` whose
total volume is `1` exhausts all positive-volume components. -/
theorem eq_of_mem_componentsOf_of_totalVolume_one {A : Set I} {ι : Type*} [Countable ι]
    {C : ι → Set I}
    (hC : ∀ i, C i ∈ componentsOf A)
    (hmeas : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (hvol : (∑' i, (volume : Measure I) (C i)) = 1)
    {D : Set I} (hD : D ∈ componentsOf A) (hDpos : 0 < (volume : Measure I) D) :
    ∃ i, D = C i := by
  have hvolA : (volume : Measure I) A = 1 := by
    apply le_antisymm
    · calc (volume : Measure I) A ≤ (volume : Measure I) (univ : Set I) :=
            measure_mono (subset_univ _)
        _ = 1 := by simp
    · rw [← hvol, ← measure_iUnion hdisj hmeas]
      exact measure_mono (iUnion_subset fun i => subset_of_mem_componentsOf (hC i))
  exact eq_of_mem_componentsOf_of_tsum_volume_eq hC hmeas hdisj (hvol.trans hvolA.symm) hD hDpos

/-- Every connected component of the strict-excess set is an open interval whose volume is
the difference of its endpoints. -/
theorem exists_volume_eq_of_mem_componentsOf (g : C(I, ℝ)) (hg : g 1 = runningInf (⇑g) 1)
    {C : Set I} (hC : C ∈ componentsOf (aboveRunningInf (⇑g))) :
    ∃ a b : I, a < b ∧ C = Ioo a b ∧
      (volume : Measure I) C = ENNReal.ofReal ((b : ℝ) - a) := by
  obtain ⟨a, b, hab, hEq, _⟩ := exists_Ioo_of_mem_componentsOf g hg hC
  exact ⟨a, b, hab, hEq, by rw [hEq, volume_Ioo_unitInterval]⟩

/-- Under the terminal-minimum hypothesis, every component of the strict-excess set is an open
interval with positive volume. -/
theorem measurableSet_and_pos_volume_of_mem_componentsOf (g : C(I, ℝ))
    (hg : g 1 = runningInf (⇑g) 1) {C : Set I}
    (hC : C ∈ componentsOf (aboveRunningInf (⇑g))) :
    MeasurableSet C ∧ 0 < (volume : Measure I) C := by
  obtain ⟨a, b, hab, hEq, _⟩ := exists_Ioo_of_mem_componentsOf g hg hC
  rw [hEq]
  refine ⟨isOpen_Ioo.measurableSet, ?_⟩
  rw [volume_Ioo_unitInterval]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- Under the terminal-minimum hypothesis, a countable pairwise disjoint family of components
of the strict-excess set whose total volume is `1` exhausts all components. -/
theorem exists_eq_of_mem_componentsOf_totalVolume_one (g : C(I, ℝ))
    (hg : g 1 = runningInf (⇑g) 1) {ι : Type*} [Countable ι] {C : ι → Set I}
    (hC : ∀ i, C i ∈ componentsOf (aboveRunningInf (⇑g)))
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (hvol : (∑' i, (volume : Measure I) (C i)) = 1)
    {D : Set I} (hD : D ∈ componentsOf (aboveRunningInf (⇑g))) :
    ∃ i, D = C i := by
  have hmeas : ∀ i, MeasurableSet (C i) :=
    fun i => (measurableSet_and_pos_volume_of_mem_componentsOf g hg (hC i)).1
  obtain ⟨_, hDpos⟩ := measurableSet_and_pos_volume_of_mem_componentsOf g hg hD
  exact eq_of_mem_componentsOf_of_totalVolume_one hC hmeas hdisj hvol hD hDpos

/-- For a drifted path with terminal minimum, a countable pairwise disjoint family of components
of the strict-excess set whose total length equals the volume of the strict-excess set exhausts
all components. -/
theorem exists_eq_of_mem_componentsOf_drift_of_tsum_volume_eq (f : C(I, ℝ)) (t : ℝ)
    (hg : drift f t 1 = runningInf (drift f t) 1) {ι : Type*} [Countable ι] {C : ι → Set I}
    (hC : ∀ i, C i ∈ componentsOf (aboveRunningInf (drift f t)))
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (hvol : (∑' i, (volume : Measure I) (C i)) =
      (volume : Measure I) (aboveRunningInf (drift f t)))
    {D : Set I} (hD : D ∈ componentsOf (aboveRunningInf (drift f t))) :
    ∃ i, D = C i := by
  have hC' : ∀ i, C i ∈ componentsOf (aboveRunningInf (⇑(driftCM f t))) := by
    intro i
    simpa only [coe_driftCM] using hC i
  have hD' : D ∈ componentsOf (aboveRunningInf (⇑(driftCM f t))) := by
    simpa only [coe_driftCM] using hD
  have hg' : (driftCM f t) 1 = runningInf (⇑(driftCM f t)) 1 := by
    simpa only [coe_driftCM] using hg
  have hmeas : ∀ i, MeasurableSet (C i) :=
    fun i => (measurableSet_and_pos_volume_of_mem_componentsOf (driftCM f t) hg' (hC' i)).1
  obtain ⟨_, hDpos⟩ := measurableSet_and_pos_volume_of_mem_componentsOf (driftCM f t) hg' hD'
  have hvol' : (∑' i, (volume : Measure I) (C i)) =
      (volume : Measure I) (aboveRunningInf (⇑(driftCM f t))) := by
    simpa only [coe_driftCM] using hvol
  exact eq_of_mem_componentsOf_of_tsum_volume_eq hC' hmeas hdisj hvol' hD' hDpos

/-- For a drifted path with terminal minimum, a countable pairwise disjoint family of components
of the strict-excess set with total length `1` exhausts all components. -/
theorem exists_eq_of_mem_componentsOf_drift_totalVolume_one (f : C(I, ℝ)) (t : ℝ)
    (hg : drift f t 1 = runningInf (drift f t) 1) {ι : Type*} [Countable ι] {C : ι → Set I}
    (hC : ∀ i, C i ∈ componentsOf (aboveRunningInf (drift f t)))
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (hvol : (∑' i, (volume : Measure I) (C i)) = 1)
    {D : Set I} (hD : D ∈ componentsOf (aboveRunningInf (drift f t))) :
    ∃ i, D = C i := by
  have hC' : ∀ i, C i ∈ componentsOf (aboveRunningInf (⇑(driftCM f t))) := by
    intro i
    simpa only [coe_driftCM] using hC i
  have hD' : D ∈ componentsOf (aboveRunningInf (⇑(driftCM f t))) := by
    simpa only [coe_driftCM] using hD
  have hg' : (driftCM f t) 1 = runningInf (⇑(driftCM f t)) 1 := by
    simpa only [coe_driftCM] using hg
  exact exists_eq_of_mem_componentsOf_totalVolume_one (driftCM f t) hg' hC' hdisj hvol hD'

/-- The classification of components for a drifted continuous path. -/
theorem exists_Ioo_of_mem_componentsOf_drift (f : C(I, ℝ)) (t : ℝ)
    (hg : drift f t 1 = runningInf (drift f t) 1)
    {C : Set I} (hC : C ∈ componentsOf (aboveRunningInf (drift f t))) :
    ∃ a b : I, a < b ∧ C = Ioo a b ∧
      drift f t a = drift f t b ∧ drift f t b = runningInf (drift f t) b ∧
      ∀ u ∈ Ioo a b, drift f t a < drift f t u := by
  have hC' : C ∈ componentsOf (aboveRunningInf (⇑(driftCM f t))) := by
    simpa only [coe_driftCM] using hC
  have hg' : (driftCM f t) 1 = runningInf (⇑(driftCM f t)) 1 := by
    simpa only [coe_driftCM] using hg
  simpa only [coe_driftCM] using exists_Ioo_of_mem_componentsOf (driftCM f t) hg' hC'

/-- A bijection between an index type and the components of a set preserves the nonincreasing
rearrangement of their `μ`-masses. -/
theorem rankedMasses_eq_rankedComponentMassesOf {S : Set I} {ι : Type*}
    (e : ι ≃ componentsOf S) (μ : Measure I) :
    BGW.Probability.rankedMasses (fun i => (μ (e i)).toNNReal) =
      rankedComponentMassesOf μ S := by
  unfold rankedComponentMassesOf
  refine rankedMasses_eq_of_equiv ?_ ?_
  · exact ⟨fun i => ⟨e i.1, i.2⟩, fun C => ⟨e.symm C.1, by simpa using C.2⟩,
      fun i => by apply Subtype.ext; simp, fun C => by apply Subtype.ext; simp⟩
  · intro i
    rfl

/-- For a drifted path with terminal minimum, the ranked excursion lengths are the ranked
lengths of an indexed enumeration of the component intervals. -/
theorem excursionLengths_eq_rankedMasses_of_equiv (f : C(I, ℝ)) (t : ℝ)
    {ι : Type*} (e : ι ≃ componentsOf (aboveRunningInf (drift f t)))
    (a b : ι → I) (he : ∀ i, (e i : Set I) = Ioo (a i) (b i)) :
    excursionLengths f t =
      BGW.Probability.rankedMasses (fun i => Real.toNNReal ((b i : ℝ) - a i)) := by
  unfold excursionLengths
  rw [← rankedMasses_eq_rankedComponentMassesOf e (volume : Measure I)]
  congr 1
  funext i
  rw [he i, volume_Ioo_toNNReal]

/-- A countable pairwise disjoint family of components of the strict-excess set of a drifted
path with total volume `1` exhausts all components, and ranks the excursion lengths. -/
theorem excursionLengths_eq_rankedMasses_of_totalVolume_one (f : C(I, ℝ)) (t : ℝ)
    (hg : drift f t 1 = runningInf (drift f t) 1)
    {ι : Type*} [Countable ι] {C : ι → Set I}
    (hC : ∀ i, C i ∈ componentsOf (aboveRunningInf (drift f t)))
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (hvol : (∑' i, (volume : Measure I) (C i)) = 1) :
    excursionLengths f t =
      BGW.Probability.rankedMasses (fun i => ((volume : Measure I) (C i)).toNNReal) := by
  let S : Set I := aboveRunningInf (drift f t)
  have hC' : ∀ i, C i ∈ componentsOf S := hC
  let fmap : ι → componentsOf S := fun i => ⟨C i, hC' i⟩
  have hnonempty : ∀ i, (C i).Nonempty := by
    intro i
    rcases hC' i with ⟨x, hx, hEq⟩
    rw [hEq]
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hinj : Function.Injective fmap := by
    intro i j hij
    by_contra hne
    have hEq : C i = C j := congrArg Subtype.val hij
    obtain ⟨x, hx⟩ := hnonempty i
    exact (Set.disjoint_left.mp (hdisj hne) hx (hEq ▸ hx))
  have hsurj : Function.Surjective fmap := by
    intro D
    have hD : D.1 ∈ componentsOf (aboveRunningInf (drift f t)) := D.2
    obtain ⟨i, hi⟩ := exists_eq_of_mem_componentsOf_totalVolume_one (driftCM f t) hg
      (C := C) hC hdisj hvol hD
    exact ⟨i, Subtype.ext hi.symm⟩
  let e : ι ≃ componentsOf S := Equiv.ofBijective fmap ⟨hinj, hsurj⟩
  unfold excursionLengths
  rw [← rankedMasses_eq_rankedComponentMassesOf e (volume : Measure I)]
  have hfun : (fun i => ((volume : Measure I) (e i)).toNNReal) =
      fun i => ((volume : Measure I) (C i)).toNNReal := by
    funext i
    have hei : e i = fmap i := congrFun (Equiv.coe_ofBijective fmap ⟨hinj, hsurj⟩) i
    rw [hei]
  rw [hfun]

end ExcursionIntervals
end AdditiveCoalescentCoupling
