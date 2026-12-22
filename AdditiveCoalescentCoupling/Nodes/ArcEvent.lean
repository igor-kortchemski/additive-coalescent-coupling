module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Nodes.CarrierBridge
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding
public import AdditiveCoalescentCoupling.Nodes.TripleCodeMeasurable
public import AdditiveCoalescentCoupling.Nodes.PoissonStrongLaw
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawConditional
public import BGW.Fragmentation.BrownianMarkedCutsAux
public import BGW.Looptrees.BrownianLooptree
public import BGW.Looptrees.BrownianLooptreeAuxMeasurable
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# B6 part I: the simultaneous arc event

This file develops P1--P11 of the B6 plan: monotonicity and local finiteness of the cut
rain, uncut sampled endpoints, measurable rational probes on sampled arcs, density and
void bounds, and the simultaneous arc-event fields `ArcGood`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure BGW.Fragmentation.BrownianCutDistanceLaw
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

section Deterministic

variable (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)

local notation "X" => CRT f
local notation "U" => crtMark f u
local notation "K" => cutSet f u p
local notation "S" => RealTree.segment

/-- P1: cut horizons are monotone. -/
theorem cutSet_mono : Monotone (cutSet f u p) := by
  intro s t hst
  exact geometricRain_mono _ _ _ _ hst

/-- P1: no cut occurs at a nonpositive horizon. -/
theorem cutSet_nonpos {s : ℝ} (hs : s ≤ 0) : cutSet f u p s = ∅ := by
  apply Set.eq_empty_of_subset_empty
  intro z hz
  have hz0 : z ∈ cutSet f u p 0 := cutSet_mono f u p hs hz
  simp [cutSet, brownianCutLocations, geometricRain_zero] at hz0

/-- P1: membership in the cut set is equivalent to a nonzero atom of the rain measure. -/
theorem mem_cutSet_iff_atom (s : ℝ) (z : X) :
    z ∈ cutSet f u p s ↔
      ∃ t : ℝ≥0, (t : ℝ) ≤ s ∧ rainMeasure f u p {(t, z)} ≠ 0 := by
  rw [cutSet, brownianCutLocations,
    geometricRain_eq_rainCuts]
  simp [rainCuts]

/-- P1: survival near a point is antitone in the horizon. -/
theorem survivesNear_anti (c z : X) {s t : ℝ} (hst : s ≤ t) :
    SurvivesNear f u p c z t → SurvivesNear f u p c z s := by
  intro h
  exact h.mono_right (cutSet_mono f u p hst)

/-- P2: actual rain atoms on a sampled arc strip. -/
def ArcAtoms (i j n : ℕ) : Set (ℝ≥0 × X) :=
  {z | z ∈ arcStrip (U i) (U j) n ∧ rainMeasure f u p {z} ≠ 0}

/-- P2: a finite arc count implies local finiteness of the actual atoms. -/
theorem finite_arcAtoms_of_count (i j n : ℕ)
    (hf : rainMeasure f u p (arcStrip (U i) (U j) n) ≠ ⊤) :
    (ArcAtoms f u p i j n).Finite := by
  by_contra hinf
  let g := codedExcursion f
  let h4 := Coding.fourPoint g
  let hseg : ∀ a b : X, ∃ γ, RealTree.IsSegment a b γ :=
    fun a b => (Coding.isRealTree g a b).1
  have htop : rainMeasure f u p (ArcAtoms f u p i j n) = ⊤ := by
    apply Set.Infinite.meas_eq_top hinf
    refine ⟨1, one_ne_zero, ?_⟩
    intro z hz
    exact one_le_geomMeasure h4 hseg (codedMarks f u) p
      (measurableSet_singleton z) hz.2
  have hle : rainMeasure f u p (ArcAtoms f u p i j n) ≤
      rainMeasure f u p (arcStrip (U i) (U j) n) :=
    measure_mono fun z hz => hz.1
  exact hf (top_le_iff.mp (htop ▸ hle))

private theorem arcCount_markTime_eq_rainMeasure
    (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (i j n : ℕ) :
    arcCount e v points (markTime v i) (markTime v j) n =
      rainMeasure e v points
        (arcStrip (crtMark e v i) (crtMark e v j) n) := by
  simp only [arcCount, rainMeasure, crtMark, projection_markTime]

/-- P2: almost surely all sampled arc strips have finitely many actual atoms. -/
theorem ae_finite_arcAtoms {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j n : ℕ,
      (ArcAtoms (e ω) (v ω) (points ω) i j n).Finite := by
  have hcount : ∀ᵐ ω ∂(P : Measure Ω), ∀ i j n : ℕ,
      arcCount (e ω) (v ω) (points ω) (markTime (v ω) i) (markTime (v ω) j) n ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro n
    exact ae_arcCount_ne_top hP
      ((measurable_markTime i).comp hP.measurable_times)
      ((measurable_markTime j).comp hP.measurable_times)
      (ae_kernel_markTime hP i) (ae_kernel_markTime hP j) (n : ℝ≥0)
  filter_upwards [hcount] with ω hω i j n
  apply finite_arcAtoms_of_count
  have h := hω i j n
  simpa only [arcCount_markTime_eq_rainMeasure] using h

/-- P3: almost surely every retained mark is never cut. -/
theorem ae_marks_uncut {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ) (s : ℝ),
      crtMark (e ω) (v ω) i ∉ cutSet (e ω) (v ω) (points ω) s := by
  filter_upwards [BGW.Fragmentation.ae_brownianFirstSeparation_le_iff hP] with ω hω i s
  by_cases hs : s ≤ 0
  · simp [cutSet_nonpos (e ω) (v ω) (points ω) hs]
  · have hs' : 0 ≤ s := le_of_lt (lt_of_not_ge hs)
    let r : ℝ≥0 := ⟨s, hs'⟩
    intro hmem
    let x := codedMarks (e ω) (v ω)
    have hiff := hω i i r
    change firstSeparation (brownianCutLocations (e ω) (v ω) (points ω))
        (x i) (x i) ≤ (r : ℝ≥0∞) ↔
      ¬ Disjoint (S (x i) (x i)) (cutSet (e ω) (v ω) (points ω) s) at hiff
    have hself : firstSeparation (brownianCutLocations (e ω) (v ω) (points ω))
        (x i) (x i) = ⊤ := by
      unfold firstSeparation separationTimes
      simp
    rw [hself] at hiff
    have hnd : ¬ Disjoint (S (x i) (x i)) (cutSet (e ω) (v ω) (points ω) s) := by
      rw [Set.not_disjoint_iff]
      exact ⟨x i, RealTree.left_mem_segment _ _, hmem⟩
    have hrne : (r : ℝ≥0∞) ≠ ⊤ := by simp
    exact hrne (top_le_iff.mp (hiff.mpr hnd))

-- P3: the first-separation value `separation f u p i j` of two sampled marks is defined in
-- `AdditiveCoalescentCoupling.Nodes.BridgeData`.

/-- P3: the closed-arc hit test in terms of the first-separation time, assuming the
source separation equivalence. -/
theorem arc_hits_iff
    (hfirst_sep : ∀ i j (s : ℝ≥0),
      separation f u p i j ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (S (U i) (U j)) (cutSet f u p s))
    (i j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (S (U i) (U j) ∩ K s).Nonempty ↔
      separation f u p i j ≤ ENNReal.ofReal s := by
  let r : ℝ≥0 := ⟨s, hs⟩
  have hr : (r : ℝ≥0∞) = ENNReal.ofReal s := by
    rw [ENNReal.ofReal_eq_coe_nnreal hs]
    rfl
  rw [← hr, ← Set.not_disjoint_iff_nonempty_inter]
  have h := hfirst_sep i j r
  change (separation f u p i j ≤ (r : ℝ≥0∞)) ↔
    ¬ Disjoint (S (U i) (U j)) (K (r : ℝ)) at h
  exact h.symm

/-- P4: a real time at which a nonempty random subarc is first hit. -/
def FirstHit (E : Set X) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ s : ℝ, (E ∩ K s).Nonempty ↔ t ≤ s

/-- P4: existence of a first hit on a subarc, using local finiteness of atoms on an
enclosing sampled arc. -/
theorem exists_firstHit_of_subset (i j : ℕ)
    (hfin : ∀ n : ℕ, (ArcAtoms f u p i j n).Finite)
    {E : Set X}
    (hE : E ⊆ S (U i) (U j))
    (hh : ∃ s : ℝ, (E ∩ K s).Nonempty) :
    ∃ t : ℝ, FirstHit f u p E t ∧ ∃ c ∈ E, c ∈ K t := by
  obtain ⟨s₀, hs₀⟩ := hh
  obtain ⟨N, hN⟩ := exists_nat_gt s₀
  have hEN : (E ∩ K (N : ℝ)).Nonempty := by
    obtain ⟨c, hcE, hcK⟩ := hs₀
    refine ⟨c, hcE, cutSet_mono f u p (le_of_lt hN) hcK⟩
  let T : Set (ℝ≥0 × X) := {z | z ∈ ArcAtoms f u p i j N ∧ z.2 ∈ E}
  have hTfin : T.Finite := (hfin N).subset fun z hz => hz.1
  have hTne : T.Nonempty := by
    obtain ⟨c, hcE, hcK⟩ := hEN
    have hmem := (mem_cutSet_iff_atom f u p (N : ℝ) c).mp hcK
    obtain ⟨t, htN, ht⟩ := hmem
    refine ⟨(t, c), ?_⟩
    exact ⟨⟨⟨htN, hE hcE⟩, ht⟩, hcE⟩
  obtain ⟨z0, hz0T, hmin⟩ :=
    Set.exists_min_image T (fun z : ℝ≥0 × X => (z.1 : ℝ)) hTfin hTne
  let t0 : ℝ := z0.1
  let c0 : X := z0.2
  have hz0arc : z0 ∈ ArcAtoms f u p i j N := hz0T.1
  have hz0E : c0 ∈ E := hz0T.2
  have hz0atom : rainMeasure f u p {z0} ≠ 0 := hz0arc.2
  have hz0tN : t0 ≤ (N : ℝ) := hz0arc.1.1
  have ht0nonneg : 0 ≤ t0 := z0.1.2
  have hfirst : FirstHit f u p E t0 := by
    refine ⟨ht0nonneg, fun s => ?_⟩
    constructor
    · rintro ⟨c, hcE, hcK⟩
      by_cases hNs : (N : ℝ) ≤ s
      · exact hz0tN.trans hNs
      · have hlt : s < (N : ℝ) := lt_of_not_ge hNs
        obtain ⟨v, hvs, hv⟩ := (mem_cutSet_iff_atom f u p s c).mp hcK
        have hvT : (v, c) ∈ T := by
          refine ⟨⟨⟨hvs.trans hlt.le, hE hcE⟩, hv⟩, hcE⟩
        have hle := hmin (v, c) hvT
        exact hle.trans hvs
    · intro hts
      refine ⟨c0, hz0E, ?_⟩
      apply (mem_cutSet_iff_atom f u p s c0).mpr
      refine ⟨z0.1, ?_, ?_⟩
      · exact hts
      · simpa only [Prod.mk.eta] using hz0atom
  have hc0K : c0 ∈ K t0 := by
    apply (mem_cutSet_iff_atom f u p t0 c0).mpr
    refine ⟨z0.1, le_rfl, ?_⟩
    simpa only [Prod.mk.eta] using hz0atom
  exact ⟨t0, hfirst, c0, hz0E, hc0K⟩

/-- P4: uniqueness of the first-hit time. -/
theorem firstHit_unique {E : Set X} {a b : ℝ}
    (ha : FirstHit f u p E a) (hb : FirstHit f u p E b) : a = b := by
  have hA : (E ∩ K a).Nonempty := (ha.2 a).mpr le_rfl
  have hB : (E ∩ K b).Nonempty := (hb.2 b).mpr le_rfl
  exact le_antisymm ((ha.2 b).mp hB) ((hb.2 a).mp hA)

end Deterministic

section ArcProbe

/-- The input of a source measurable probe: the excursion and the retained coding times. -/
abbrev MarkInput := C(I, ℝ) × (ℕ → I)

namespace ArcEvent

/-- The coding pseudodistance of the doubled Brownian excursion. -/
noncomputable def codedDist (w : MarkInput) (s t : I) : ℝ :=
  Coding.codingDist (codedExcursion w.1) s t

theorem continuous_codedDist_three :
    Continuous (fun p : MarkInput × I × I => codedDist p.1 p.2.1 p.2.2) := by
  unfold codedDist
  exact BrownianCutDistanceLaw.continuous_codingDistance.comp
    (((continuous_const_smul (2 : ℝ)).comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))

theorem continuous_markTime (i : ℕ) : Continuous (fun v : ℕ → I => markTime v i) := by
  cases i with
  | zero => simpa [markTime] using continuous_const
  | succ i => simpa [markTime] using continuous_apply i

/-- The clipped arc coordinate determined by a rational. -/
noncomputable def arcProbeRadius (i j : ℕ) (q : ℚ) (w : MarkInput) : ℝ :=
  max 0 (min (q : ℝ) (codedDist w (markTime w.2 i) (markTime w.2 j)))

/-- Coding times realising the prescribed distances on a sampled arc. -/
noncomputable def arcProbeFiber (i j : ℕ) (q : ℚ) (w : MarkInput) : Set I :=
  {z | codedDist w (markTime w.2 i) z = arcProbeRadius i j q w ∧
    codedDist w z (markTime w.2 j) =
      codedDist w (markTime w.2 i) (markTime w.2 j) - arcProbeRadius i j q w}

theorem exists_codingProbe_point (g : C(I, ℝ)) (a b : I) {h : ℝ}
    (hh0 : 0 ≤ h) (hhd : h ≤ Coding.codingDist g a b) :
    ∃ z : I,
      Coding.codingDist g a z = h ∧
      Coding.codingDist g z b = Coding.codingDist g a b - h := by
  let x := Coding.projection g a
  let y := Coding.projection g b
  obtain ⟨γ, hγ⟩ := (Coding.isRealTree g x y).1
  have hp : h ∈ Set.Icc 0 (dist x y) := by
    refine ⟨hh0, ?_⟩
    simpa [x, y] using hhd
  obtain ⟨z, hz⟩ := Coding.projection_surjective g (γ h)
  refine ⟨z, ?_, ?_⟩
  · rw [← Coding.dist_projection g a z, hz]
    exact hγ.dist_left hp
  · rw [← Coding.dist_projection g z b, hz]
    exact hγ.dist_right hp

theorem arcProbeFiber_nonempty (i j : ℕ) (q : ℚ) (w : MarkInput) :
    (arcProbeFiber i j q w).Nonempty := by
  let g := codedExcursion w.1
  let ai := markTime w.2 i
  let aj := markTime w.2 j
  have h0 : 0 ≤ arcProbeRadius i j q w := le_max_left _ _
  have hd : arcProbeRadius i j q w ≤ codedDist w ai aj := by
    refine max_le ?_ ?_
    · exact Coding.codingDist_nonneg g ai aj
    · exact min_le_right _ _
  obtain ⟨z, hz1, hz2⟩ := exists_codingProbe_point g ai aj h0 hd
  exact ⟨z, hz1, hz2⟩

theorem isClosed_arcProbeFiber (i j : ℕ) (q : ℚ) (w : MarkInput) :
    IsClosed (arcProbeFiber i j q w) := by
  have h1 : Continuous (fun z : I => codedDist w (markTime w.2 i) z) := by
    have hc : Continuous (fun _ : I => w) := continuous_const
    exact continuous_codedDist_three.comp
      (hc.prodMk (continuous_const.prodMk continuous_id))
  have h2 : Continuous (fun z : I => codedDist w z (markTime w.2 j)) := by
    have hc : Continuous (fun _ : I => w) := continuous_const
    exact continuous_codedDist_three.comp
      (hc.prodMk (continuous_id.prodMk continuous_const))
  exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)

theorem isCompact_arcProbeFiber (i j : ℕ) (q : ℚ) (w : MarkInput) :
    IsCompact (arcProbeFiber i j q w) :=
  (isClosed_arcProbeFiber i j q w).isCompact

theorem continuous_codedDist_probe (i : ℕ) :
    Continuous (fun p : MarkInput × I => codedDist p.1 (markTime p.1.2 i) p.2) := by
  have hmi : Continuous (fun p : MarkInput × I => markTime p.1.2 i) :=
    (continuous_markTime i).comp (continuous_snd.comp continuous_fst)
  have h : Continuous (fun p : MarkInput × I => (p.1, markTime p.1.2 i, p.2)) :=
    continuous_fst.prodMk (hmi.prodMk continuous_snd)
  exact continuous_codedDist_three.comp h

theorem continuous_codedDist_probe_right (j : ℕ) :
    Continuous (fun p : MarkInput × I => codedDist p.1 p.2 (markTime p.1.2 j)) := by
  have hmj : Continuous (fun p : MarkInput × I => markTime p.1.2 j) :=
    (continuous_markTime j).comp (continuous_snd.comp continuous_fst)
  have h : Continuous (fun p : MarkInput × I => (p.1, p.2, markTime p.1.2 j)) :=
    continuous_fst.prodMk (continuous_snd.prodMk hmj)
  exact continuous_codedDist_three.comp h

theorem continuous_codedDist_marks (i j : ℕ) :
    Continuous (fun p : MarkInput × I =>
      codedDist p.1 (markTime p.1.2 i) (markTime p.1.2 j)) := by
  have hmi : Continuous (fun p : MarkInput × I => markTime p.1.2 i) :=
    (continuous_markTime i).comp (continuous_snd.comp continuous_fst)
  have hmj : Continuous (fun p : MarkInput × I => markTime p.1.2 j) :=
    (continuous_markTime j).comp (continuous_snd.comp continuous_fst)
  have h : Continuous (fun p : MarkInput × I =>
      (p.1, markTime p.1.2 i, markTime p.1.2 j)) :=
    continuous_fst.prodMk (hmi.prodMk hmj)
  exact continuous_codedDist_three.comp h

theorem continuous_arcProbeRadius (i j : ℕ) (q : ℚ) :
    Continuous (fun p : MarkInput × I => arcProbeRadius i j q p.1) := by
  exact continuous_const.max (continuous_const.min (continuous_codedDist_marks i j))

def arcProbeGraph (i j : ℕ) (q : ℚ) : Set (MarkInput × I) :=
  {p | p.2 ∈ arcProbeFiber i j q p.1}

theorem isClosed_arcProbeGraph (i j : ℕ) (q : ℚ) :
    IsClosed (arcProbeGraph i j q) := by
  have hz := continuous_codedDist_probe i
  have hzj := continuous_codedDist_probe_right j
  have hr := continuous_arcProbeRadius i j q
  have h1 : IsClosed {p : MarkInput × I |
      codedDist p.1 (markTime p.1.2 i) p.2 = arcProbeRadius i j q p.1} :=
    isClosed_eq hz hr
  have h2 : IsClosed {p : MarkInput × I |
      codedDist p.1 p.2 (markTime p.1.2 j) =
        codedDist p.1 (markTime p.1.2 i) (markTime p.1.2 j) - arcProbeRadius i j q p.1} :=
    isClosed_eq hzj ((continuous_codedDist_marks i j).sub hr)
  rw [show arcProbeGraph i j q =
      {p : MarkInput × I | codedDist p.1 (markTime p.1.2 i) p.2 = arcProbeRadius i j q p.1} ∩
      {p : MarkInput × I |
        codedDist p.1 p.2 (markTime p.1.2 j) =
          codedDist p.1 (markTime p.1.2 i) (markTime p.1.2 j) -
            arcProbeRadius i j q p.1} by
    ext p
    simp only [arcProbeGraph, arcProbeFiber, Set.mem_ofPred_eq, Set.mem_inter_iff]]
  exact h1.inter h2

end ArcEvent

/-- P5: the least coding time realising a prescribed clipped distance on a sampled arc. -/
noncomputable def arcProbeTime (i j : ℕ) (q : ℚ) (w : MarkInput) : I :=
  (ArcEvent.isCompact_arcProbeFiber i j q w).exists_isLeast
    (ArcEvent.arcProbeFiber_nonempty i j q w) |>.choose

private lemma arcProbeTime_isLeast (i j : ℕ) (q : ℚ) (w : MarkInput) :
    IsLeast (ArcEvent.arcProbeFiber i j q w) (arcProbeTime i j q w) := by
  unfold arcProbeTime
  exact (ArcEvent.isCompact_arcProbeFiber i j q w).exists_isLeast
    (ArcEvent.arcProbeFiber_nonempty i j q w) |>.choose_spec

private lemma measurableSet_arcProbeTime_le (i j : ℕ) (q : ℚ) (a : I) :
    MeasurableSet {w : MarkInput | arcProbeTime i j q w ≤ a} := by
  have hset : {w : MarkInput | arcProbeTime i j q w ≤ a} =
      Prod.fst '' (ArcEvent.arcProbeGraph i j q ∩ (univ ×ˢ Iic a)) := by
    ext w
    constructor
    · intro hw
      refine ⟨(w, arcProbeTime i j q w), ⟨?_, mem_univ _, hw⟩, rfl⟩
      exact (arcProbeTime_isLeast i j q w).1
    · rintro ⟨⟨w', z⟩, ⟨hg, -, hza⟩, hw'⟩
      change w' = w at hw'
      subst w'
      exact ((arcProbeTime_isLeast i j q w).2 hg).trans hza
  rw [hset]
  have hclosed : IsClosed (ArcEvent.arcProbeGraph i j q ∩ (univ ×ˢ Iic a)) :=
    (ArcEvent.isClosed_arcProbeGraph i j q).inter (isClosed_univ.prod isClosed_Iic)
  have himg := isClosedMap_fst_of_compactSpace (X := MarkInput) (Y := I)
    (ArcEvent.arcProbeGraph i j q ∩ (univ ×ˢ Iic a)) hclosed
  exact himg.measurableSet

/-- P5: measurability of the rational arc probe. -/
theorem measurable_arcProbeTime (i j : ℕ) (q : ℚ) :
    Measurable (arcProbeTime i j q) :=
  measurable_of_Iic (measurableSet_arcProbeTime_le i j q)

/-- P5: the rational arc probe lies on the sampled arc at the clipped distance from its
first endpoint. -/
theorem arcProbeTime_spec (f : C(I, ℝ)) (u : ℕ → I) (i j : ℕ) (q : ℚ) :
    let z := Coding.projection (codedExcursion f)
      (arcProbeTime i j q (f, u))
    z ∈ RealTree.segment (crtMark f u i) (crtMark f u j) ∧
      dist (crtMark f u i) z =
        max 0 (min (q : ℝ) (dist (crtMark f u i) (crtMark f u j))) := by
  let w : MarkInput := (f, u)
  let g := codedExcursion f
  let ai := markTime u i
  let aj := markTime u j
  let t := arcProbeTime i j q w
  let z := Coding.projection g t
  have hfib : t ∈ ArcEvent.arcProbeFiber i j q w := (arcProbeTime_isLeast i j q w).1
  have h1 : ArcEvent.codedDist w ai t = ArcEvent.arcProbeRadius i j q w := hfib.1
  have h2 : ArcEvent.codedDist w t aj =
      ArcEvent.codedDist w ai aj - ArcEvent.arcProbeRadius i j q w := hfib.2
  have hUi : crtMark f u i = Coding.projection g ai := (projection_markTime f u i).symm
  have hUj : crtMark f u j = Coding.projection g aj := (projection_markTime f u j).symm
  have hdi : dist (crtMark f u i) z = ArcEvent.arcProbeRadius i j q w := by
    rw [hUi]
    change dist (Coding.projection g ai) (Coding.projection g t) = _
    rw [Coding.dist_projection]
    simpa only [ArcEvent.codedDist, g, w] using h1
  have hdj : dist z (crtMark f u j) =
      ArcEvent.codedDist w ai aj - ArcEvent.arcProbeRadius i j q w := by
    rw [hUj]
    change dist (Coding.projection g t) (Coding.projection g aj) = _
    rw [Coding.dist_projection]
    simpa only [ArcEvent.codedDist, g, w] using h2
  have hdij : dist (crtMark f u i) (crtMark f u j) = ArcEvent.codedDist w ai aj := by
    rw [hUi, hUj, Coding.dist_projection]
    simp only [ArcEvent.codedDist, g, w]
  refine ⟨?_, ?_⟩
  · rw [RealTree.mem_segment_iff, hdi, hdj, hdij]
    ring
  · rw [hdi, hdij]
    rfl

end ArcProbe

section Density

/-- P6: almost surely the retained uniform coding times are dense in the time interval. -/
theorem ae_dense_markTimes {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), DenseRange (v ω) := by
  let Q : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  have hQ : ∀ᵐ u ∂Q, DenseRange u :=
    BGW.Looptrees.BrownianLooptreeGluing.ae_denseCodingTimes Q
      (fun g => BGW.Looptrees.ae_denseRange_iidMassSamples g)
  have hmap : ∀ᵐ u ∂((P : Measure Ω).map v), DenseRange u := by
    rw [hP.time_law]
    exact hQ
  exact ae_of_ae_map hP.measurable_times.aemeasurable hmap

/-- P6: almost surely the positive-indexed CRT marks are dense. -/
theorem ae_dense_crtMarks {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      DenseRange (fun k : ℕ => crtMark (e ω) (v ω) (k + 1)) := by
  filter_upwards [ae_dense_markTimes hP] with ω hω
  have hpos : DenseRange (fun k : ℕ =>
      Coding.projection (codedExcursion (e ω)) (v ω k)) :=
    (Coding.projection_surjective (codedExcursion (e ω))).denseRange.comp hω
      (Coding.continuous_projection (codedExcursion (e ω)))
  simpa only [crtMark, codedMarks_succ] using hpos

end Density

section NearIndex

namespace ArcEvent

/-- The radius used to choose the `m`-th nearby positive mark. -/
noncomputable def nearRadius (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

/-- The coding distance from a measurable probe to the `k`-th positive coding time. -/
noncomputable def nearDist (a : MarkInput → I) (_m : ℕ) (w : MarkInput) (k : ℕ) : ℝ :=
  codedDist w (a w) (w.2 k)

theorem measurable_nearDist {a : MarkInput → I} (ha : Measurable a) (_m k : ℕ) :
    Measurable (fun w : MarkInput => nearDist a _m w k) := by
  unfold nearDist codedDist
  have hcode : Measurable (fun w : MarkInput => codedExcursion w.1) :=
    (continuous_const_smul (2 : ℝ)).measurable.comp measurable_fst
  have hmark : Measurable (fun w : MarkInput => w.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    (hcode.prodMk (ha.prodMk hmark))

/-- The search predicate for the least nearby positive mark. -/
def nearPred (a : MarkInput → I) (m : ℕ) (w : MarkInput) (k : ℕ) : Prop :=
  nearDist a m w k < nearRadius m ∨
    (k = 0 ∧ ¬ ∃ l : ℕ, nearDist a m w l < nearRadius m)

theorem nearPred_exists (a : MarkInput → I) (m : ℕ) (w : MarkInput) :
    ∃ k : ℕ, nearPred a m w k := by
  by_cases h : ∃ l : ℕ, nearDist a m w l < nearRadius m
  · obtain ⟨l, hl⟩ := h
    exact ⟨l, Or.inl hl⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

theorem measurableSet_nearPred {a : MarkInput → I} (ha : Measurable a) (m k : ℕ) :
    MeasurableSet {w : MarkInput | nearPred a m w k} := by
  have hunion : MeasurableSet
      {w : MarkInput | ∃ l : ℕ, nearDist a m w l < nearRadius m} := by
    have h := MeasurableSet.iUnion (fun l : ℕ =>
      measurableSet_lt (measurable_nearDist ha m l)
        (measurable_const : Measurable fun _ : MarkInput => ArcEvent.nearRadius m))
    convert h using 1
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  by_cases hk : k = 0
  · have hset : {w : MarkInput | nearPred a m w k} =
        {w : MarkInput | nearDist a m w k < nearRadius m} ∪
          {w : MarkInput | ¬ ∃ l : ℕ, nearDist a m w l < nearRadius m} := by
      ext w
      simp [nearPred, hk]
    rw [hset]
    exact (measurableSet_lt (measurable_nearDist ha m k)
      (measurable_const : Measurable fun _ : MarkInput => ArcEvent.nearRadius m)).union hunion.compl
  · have hset : {w : MarkInput | nearPred a m w k} =
        {w : MarkInput | nearDist a m w k < nearRadius m} := by
      ext w
      simp [nearPred, hk]
    rw [hset]
    exact measurableSet_lt (measurable_nearDist ha m k)
      (measurable_const : Measurable fun _ : MarkInput => ArcEvent.nearRadius m)

end ArcEvent

/-- P7: index of the least positive mark within the prescribed rational distance. -/
noncomputable def nearIndex (a : MarkInput → I) (m : ℕ) (w : MarkInput) : ℕ := by
  classical
  exact Nat.find (ArcEvent.nearPred_exists a m w)

/-- P7: measurability of `nearIndex`. -/
theorem measurable_nearIndex {a : MarkInput → I} (ha : Measurable a) (m : ℕ) :
    Measurable (nearIndex a m) := by
  classical
  unfold nearIndex
  exact measurable_find (ArcEvent.nearPred_exists a m)
    (fun k => ArcEvent.measurableSet_nearPred ha m k)

/-- P7: under dense positive CRT marks, `nearIndex` selects a mark at distance below
`1 / (m + 1)`. -/
theorem nearIndex_spec (f : C(I, ℝ)) (u : ℕ → I) {a : MarkInput → I} (m : ℕ)
    (hd : DenseRange (fun k : ℕ => crtMark f u (k + 1))) :
    dist (Coding.projection (codedExcursion f) (a (f, u)))
        (crtMark f u (nearIndex a m (f, u) + 1)) <
      1 / ((m : ℝ) + 1) := by
  classical
  let w : MarkInput := (f, u)
  let z := Coding.projection (codedExcursion f) (a w)
  have hbound : 0 < ArcEvent.nearRadius m := by
    unfold ArcEvent.nearRadius
    positivity
  have hEx : ∃ l : ℕ, ArcEvent.nearDist a m w l < ArcEvent.nearRadius m := by
    obtain ⟨l, hl⟩ := hd.exists_dist_lt z hbound
    refine ⟨l, ?_⟩
    simpa only [ArcEvent.nearDist, ArcEvent.codedDist, z, w, crtMark, codedMarks_succ,
      Coding.dist_projection] using hl
  have hspec : ArcEvent.nearPred a m w (nearIndex a m w) := by
    unfold nearIndex
    exact Nat.find_spec (ArcEvent.nearPred_exists a m w)
  have hlt : ArcEvent.nearDist a m w (nearIndex a m w) < ArcEvent.nearRadius m := by
    rcases hspec with h | ⟨-, hn⟩
    · exact h
    · exact (hn hEx).elim
  simpa only [ArcEvent.nearDist, ArcEvent.nearRadius, ArcEvent.codedDist, z, w,
    crtMark, codedMarks_succ, ← Coding.dist_projection] using hlt

end NearIndex

section VoidBounds

private noncomputable def nearMarkTime (a : MarkInput → I) (m : ℕ) (w : MarkInput) : I :=
  w.2 (nearIndex a m w)

private lemma measurable_nearMarkTime {a : MarkInput → I} (ha : Measurable a) (m : ℕ) :
    Measurable (nearMarkTime a m) := by
  have heval : Measurable (fun p : ℕ × (ℕ → I) => p.2 p.1) :=
    measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → I) => p.2 p.1)
      (fun k => measurable_pi_apply k)
  have h := heval.comp ((measurable_nearIndex ha m).prodMk measurable_snd)
  change Measurable (fun x : MarkInput => x.2 (nearIndex a m x))
  exact h

private lemma ae_sourceKernel_eq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω,
      (e ω', v ω') = (e ω, v ω) :=
  BGW.Fragmentation.MarkedPoissonCuts.ae_condExpKernel_comap_eq (P : Measure Ω)
    (Z := fun ω => (e ω, v ω))
    (hP.measurable_excursion.prodMk hP.measurable_times)

private lemma ae_sourceKernel_eq_comp {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) {Y : Type*} (F : MarkInput → Y) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω,
      F (e ω', v ω') = F (e ω, v ω) :=
  (ae_sourceKernel_eq hP).mono fun _ hω => hω.mono fun _ heq => by rw [heq]

private lemma tendsto_exp_neg_div_nat (n N : ℕ) :
    Tendsto (fun k : ℕ =>
        ENNReal.ofReal (Real.exp (-(n : ℝ) / (((N + k : ℕ) : ℝ) + 1))))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => 1 / (((k + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
  have h1' : Tendsto (fun k : ℕ => 1 / (((N + k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using h1
  have h2 : Tendsto (fun k : ℕ =>
      -(n : ℝ) * (1 / (((N + k : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h1'.const_mul (-(n : ℝ))
  have h3 : Tendsto (fun k : ℕ =>
      -(n : ℝ) / (((N + k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    refine h2.congr fun k => ?_
    ring
  have h4 : Tendsto (fun k : ℕ =>
      Real.exp (-(n : ℝ) / (((N + k : ℕ) : ℝ) + 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h3
  simpa using ENNReal.tendsto_ofReal h4

/-- P8: every measurable probe has arbitrarily close surviving positive marks. -/
theorem ae_probe_survivors {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    {a : MarkInput → I} (ha : Measurable a) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let z := Coding.projection (codedExcursion (e ω)) (a (e ω, v ω))
      ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ k : ℕ,
        dist z (crtMark (e ω) (v ω) (k + 1)) < ε ∧
        Disjoint (RealTree.segment z (crtMark (e ω) (v ω) (k + 1)))
          (cutSet (e ω) (v ω) (points ω) n) := by
  let Z : Ω → MarkInput := fun ω => (e ω, v ω)
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  let aω : Ω → I := fun ω => a (Z ω)
  have haω : Measurable aω := ha.comp hZ
  let bω : ℕ → Ω → I := fun m ω => nearMarkTime a m (Z ω)
  have hbω (m : ℕ) : Measurable (bω m) := (measurable_nearMarkTime ha m).comp hZ
  have hfa : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, aω ω' = aω ω :=
    ae_sourceKernel_eq_comp hP a
  have hfb (m : ℕ) :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, bω m ω' = bω m ω :=
    ae_sourceKernel_eq_comp hP (nearMarkTime a m)
  let E : ℕ → ℕ → Set Ω := fun n m =>
    {ω | arcCount (e ω) (v ω) (points ω) (aω ω) (bω m ω) (n : ℝ) = 0}
  have hEmeas (n m : ℕ) : MeasurableSet (E n m) :=
    measurableSet_eq_fun
      (measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points
        (haω) (hbω m) (measurable_const (a := (n : ℝ)))) measurable_const
  have hnear (n m : ℕ) :
      ∀ᵐ ω ∂(P : Measure Ω),
        dist (Coding.projection (codedExcursion (e ω)) (aω ω))
            (Coding.projection (codedExcursion (e ω)) (bω m ω)) <
          1 / ((m : ℝ) + 1) := by
    filter_upwards [ae_dense_crtMarks hP] with ω hω
    have h := nearIndex_spec (e ω) (v ω) (a := a) m hω
    simpa only [aω, bω, Z, nearMarkTime, codedMarks_succ] using h
  have hbound (n m : ℕ) :
      ENNReal.ofReal (Real.exp (-(n : ℝ) / ((m : ℝ) + 1))) ≤ (P : Measure Ω) (E n m) := by
    have hvoid := measure_arcCount_zero hP haω (hbω m) hfa (hfb m) (n : ℝ≥0)
    have hvoid' : (P : Measure Ω) (E n m) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(n : ℝ) *
          dist (Coding.projection (codedExcursion (e ω)) (aω ω))
            (Coding.projection (codedExcursion (e ω)) (bω m ω)))) ∂(P : Measure Ω) := by
      simpa only [E, NNReal.coe_natCast] using hvoid
    rw [hvoid']
    calc
      ENNReal.ofReal (Real.exp (-(n : ℝ) / ((m : ℝ) + 1)))
          = ∫⁻ _ : Ω,
              ENNReal.ofReal (Real.exp (-(n : ℝ) / ((m : ℝ) + 1))) ∂(P : Measure Ω) := by
            simp
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(n : ℝ) *
            dist (Coding.projection (codedExcursion (e ω)) (aω ω))
              (Coding.projection (codedExcursion (e ω)) (bω m ω)))) ∂(P : Measure Ω) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hnear n m] with ω hω
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          let d := dist (Coding.projection (codedExcursion (e ω)) (aω ω))
            (Coding.projection (codedExcursion (e ω)) (bω m ω))
          have hd : d < 1 / ((m : ℝ) + 1) := hω
          have hnd : (n : ℝ) * d ≤ (n : ℝ) / ((m : ℝ) + 1) := by
            have hnd0 := mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg n)
            simpa only [mul_one_div] using hnd0
          have hneg : -((n : ℝ) / ((m : ℝ) + 1)) ≤ -((n : ℝ) * d) := neg_le_neg hnd
          convert hneg using 1 <;> ring
  let U : ℕ → ℕ → Set Ω := fun n N => ⋃ m : ℕ, ⋃ (_ : N ≤ m), E n m
  have hUmeas (n N : ℕ) : MeasurableSet (U n N) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hEmeas n m
  have hUone (n N : ℕ) : (P : Measure Ω) (U n N) = 1 := by
    apply le_antisymm prob_le_one
    have hle (k : ℕ) : ENNReal.ofReal (Real.exp (-(n : ℝ) / (((N + k : ℕ) : ℝ) + 1))) ≤
        (P : Measure Ω) (U n N) := by
      have hsub : E n (N + k) ⊆ U n N := by
        intro ω hω
        exact Set.mem_iUnion.mpr ⟨N + k, Set.mem_iUnion.mpr ⟨Nat.le_add_right N k, hω⟩⟩
      exact (hbound n (N + k)).trans (measure_mono hsub)
    exact le_of_tendsto_of_tendsto (tendsto_exp_neg_div_nat n N) tendsto_const_nhds
      (Eventually.of_forall hle)
  have hall : ∀ᵐ ω ∂(P : Measure Ω), ∀ n N : ℕ, ω ∈ U n N := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro N
    exact (mem_ae_iff_prob_eq_one (hUmeas n N)).mpr (hUone n N)
  have hnear_all : ∀ᵐ ω ∂(P : Measure Ω), ∀ n m : ℕ,
      dist (Coding.projection (codedExcursion (e ω)) (aω ω))
          (Coding.projection (codedExcursion (e ω)) (bω m ω)) <
        1 / ((m : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    exact hnear n m
  filter_upwards [hall, hnear_all] with ω hω hdistAll
  dsimp only
  intro n ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hmUnion⟩ := Set.mem_iUnion.mp (hω n N)
  obtain ⟨hmN, hmE⟩ := Set.mem_iUnion.mp hmUnion
  refine ⟨nearIndex a m (Z ω), ?_, ?_⟩
  · have hdist := hdistAll n m
    have hdist' : dist (Coding.projection (codedExcursion (e ω)) (a (e ω, v ω)))
        (crtMark (e ω) (v ω) (nearIndex a m (Z ω) + 1)) <
        1 / ((m : ℝ) + 1) := by
      simpa only [aω, bω, Z, nearMarkTime, codedMarks_succ] using hdist
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have hcast : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmN
      gcongr
    exact lt_trans (lt_of_lt_of_le hdist' hle) hN
  · have harc : geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω)))
        (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
        (codedMarks (e ω) (v ω)) (points ω)
        (arcStrip (Coding.projection (codedExcursion (e ω)) (aω ω))
          (Coding.projection (codedExcursion (e ω)) (bω m ω)) (n : ℝ)) = 0 := by
      change arcCount (e ω) (v ω) (points ω) (aω ω) (bω m ω) (n : ℝ) = 0 at hmE
      simpa only [arcCount] using hmE
    have hdis := (geomMeasure_arcStrip_eq_zero_iff
      (Coding.fourPoint (codedExcursion (e ω)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
      (codedMarks (e ω) (v ω)) (points ω)
      (Coding.projection (codedExcursion (e ω)) (aω ω))
      (Coding.projection (codedExcursion (e ω)) (bω m ω)) (n : ℝ)).mp harc
    simpa only [aω, bω, Z, nearMarkTime, codedMarks_succ,
      cutSet, brownianCutLocations] using hdis

end VoidBounds

section EventualHit

/-- P9: distinct measurable probes eventually separate at some integer horizon. -/
theorem ae_probe_eventually_hit {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ)
    {a b : MarkInput → I}
    (ha : Measurable a) (hb : Measurable b) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let π := Coding.projection (codedExcursion (e ω))
      let x := π (a (e ω, v ω))
      let y := π (b (e ω, v ω))
      x ≠ y →
        ∃ n : ℕ,
          (RealTree.segment x y ∩
            cutSet (e ω) (v ω) (points ω) n).Nonempty := by
  let Z : Ω → MarkInput := fun ω => (e ω, v ω)
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  let aω : Ω → I := fun ω => a (Z ω)
  have haω : Measurable aω := ha.comp hZ
  let bω : Ω → I := fun ω => b (Z ω)
  have hbω : Measurable bω := hb.comp hZ
  have hfa : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, aω ω' = aω ω :=
    ae_sourceKernel_eq_comp hP a
  have hfb : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, bω ω' = bω ω :=
    ae_sourceKernel_eq_comp hP b
  let D : Ω → ℝ := fun ω => ArcEvent.codedDist (Z ω) (aω ω) (bω ω)
  have hDmeas : Measurable D := by
    unfold D ArcEvent.codedDist
    have hcode : Measurable (fun ω : Ω => codedExcursion (e ω)) :=
      (continuous_const_smul (2 : ℝ)).measurable.comp hP.measurable_excursion
    exact BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
      (hcode.prodMk (haω.prodMk hbω))
  have hDnonneg (ω : Ω) : 0 ≤ D ω := by
    unfold D ArcEvent.codedDist
    exact Coding.codingDist_nonneg _ _ _
  let E : ℕ → Set Ω := fun n =>
    {ω | arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) = 0}
  have hEmeas (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_eq_fun
      (measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points
        haω hbω (measurable_const (a := (n : ℝ)))) measurable_const
  have hanti : Antitone E := by
    intro n m hnm ω hω
    change arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) = 0
    have hzero : arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (m : ℝ) = 0 := hω
    have hle : arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) ≤
        arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (m : ℝ) := by
      unfold arcCount
      exact measure_mono fun p hp =>
        ⟨le_trans hp.1 (by exact_mod_cast hnm), hp.2⟩
    rw [hzero] at hle
    exact le_antisymm hle bot_le
  have hP_E (n : ℕ) :
      (P : Measure Ω) (E n) = ∫⁻ ω,
        ENNReal.ofReal (Real.exp (-(n : ℝ) * D ω)) ∂(P : Measure Ω) := by
    change (P : Measure Ω)
      {ω | arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) = 0} =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(n : ℝ) * D ω)) ∂(P : Measure Ω)
    rw [show (P : Measure Ω)
        {ω | arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) = 0} =
        (P : Measure Ω)
        {ω | arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) ((n : ℝ≥0) : ℝ) = 0} by
      simp only [NNReal.coe_natCast]]
    rw [measure_arcCount_zero hP haω hbω hfa hfb (n : ℝ≥0)]
    apply lintegral_congr_ae
    filter_upwards with ω
    simp only [D, ArcEvent.codedDist, Z, NNReal.coe_natCast, Coding.dist_projection]
  let M : Set Ω := {ω | D ω = 0}
  have hMmeas : MeasurableSet M := measurableSet_eq_fun hDmeas measurable_const
  let f : Ω → ℝ≥0∞ := M.indicator fun _ => 1
  have hlim_lint : Tendsto (fun n : ℕ => ∫⁻ ω,
      ENNReal.ofReal (Real.exp (-(n : ℝ) * D ω)) ∂(P : Measure Ω))
      atTop (𝓝 ((P : Measure Ω) M)) := by
    have hFmeas (n : ℕ) : Measurable (fun ω : Ω =>
        ENNReal.ofReal (Real.exp (-(n : ℝ) * D ω))) := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      exact Real.continuous_exp.measurable.comp
        ((measurable_const (a := -(n : ℝ))).mul hDmeas)
    have hbound : ∀ n : ℕ, (fun ω : Ω =>
        ENNReal.ofReal (Real.exp (-(n : ℝ) * D ω))) ≤ᵐ[(P : Measure Ω)] fun _ => 1 := by
      intro n
      filter_upwards with ω
      rw [← ENNReal.ofReal_one, ← Real.exp_zero]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hmul : 0 ≤ (n : ℝ) * D ω :=
        mul_nonneg (Nat.cast_nonneg n) (hDnonneg ω)
      nlinarith [hmul]
    have hfin : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂(P : Measure Ω) ≠ ⊤ := by simp
    have hlim : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun n : ℕ =>
        ENNReal.ofReal (Real.exp (-(n : ℝ) * D ω))) atTop (𝓝 (f ω)) := by
      filter_upwards with ω
      by_cases hD0 : D ω = 0
      · have hf1 : f ω = 1 := by simp [f, M, hD0]
        have hconst : (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ) * D ω))) =
            fun _ => 1 := by
          funext n
          simp [hD0]
        rw [hconst, hf1]
        exact tendsto_const_nhds
      · have hpos : 0 < D ω := lt_of_le_of_ne (hDnonneg ω) (Ne.symm hD0)
        have htop : Tendsto (fun n : ℕ => (n : ℝ) * D ω) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
        have hbot : Tendsto (fun n : ℕ => -((n : ℝ) * D ω)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp htop
        have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * D ω)) atTop (𝓝 0) := by
          have h' := Real.tendsto_exp_atBot.comp hbot
          refine h'.congr fun n => ?_
          simp only [Function.comp_def]
          congr 1
          ring
        have hENN := ENNReal.tendsto_ofReal hexp
        have hf0 : f ω = 0 := by
          simp [f, Set.indicator_of_notMem, hD0, M]
        simpa only [ENNReal.ofReal_zero, hf0] using hENN
    have ht := tendsto_lintegral_of_dominated_convergence (μ := (P : Measure Ω))
      (bound := fun _ : Ω => 1) hFmeas hbound hfin hlim
    have hfint : ∫⁻ ω, f ω ∂(P : Measure Ω) = (P : Measure Ω) M := by
      change ∫⁻ ω, M.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(P : Measure Ω) = _
      exact lintegral_indicator_one hMmeas
    simpa only [hfint] using ht
  have hlim_meas : Tendsto (fun n : ℕ => (P : Measure Ω) (E n)) atTop
      (𝓝 ((P : Measure Ω) (⋂ n, E n))) :=
    tendsto_measure_iInter_atTop (fun n => (hEmeas n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hPElim : Tendsto (fun n : ℕ => (P : Measure Ω) (E n)) atTop
      (𝓝 ((P : Measure Ω) M)) := by
    simpa only [hP_E] using hlim_lint
  have hPM_eq : (P : Measure Ω) (⋂ n, E n) = (P : Measure Ω) M :=
    tendsto_nhds_unique hlim_meas hPElim
  -- Uncut diagonal probes
  have hdiagA : ∀ᵐ ω ∂(P : Measure Ω), ∀ n : ℕ,
      arcCount (e ω) (v ω) (points ω) (aω ω) (aω ω) (n : ℝ) = 0 := by
    have hmeasDiag (n : ℕ) : MeasurableSet
        {ω : Ω | arcCount (e ω) (v ω) (points ω) (aω ω) (aω ω) (n : ℝ) = 0} :=
      measurableSet_eq_fun
        (measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points
          haω haω (measurable_const (a := (n : ℝ)))) measurable_const
    rw [ae_all_iff]
    intro n
    have h := measure_arcCount_zero hP haω haω hfa hfa (n : ℝ≥0)
    have h1 : (P : Measure Ω)
        {ω : Ω | arcCount (e ω) (v ω) (points ω) (aω ω) (aω ω) (n : ℝ) = 0} = 1 := by
      simpa [NNReal.coe_natCast] using h
    exact (mem_ae_iff_prob_eq_one (hmeasDiag n)).mpr h1
  have hdiagB : ∀ᵐ ω ∂(P : Measure Ω), ∀ n : ℕ,
      arcCount (e ω) (v ω) (points ω) (bω ω) (bω ω) (n : ℝ) = 0 := by
    have hmeasDiag (n : ℕ) : MeasurableSet
        {ω : Ω | arcCount (e ω) (v ω) (points ω) (bω ω) (bω ω) (n : ℝ) = 0} :=
      measurableSet_eq_fun
        (measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points
          hbω hbω (measurable_const (a := (n : ℝ)))) measurable_const
    rw [ae_all_iff]
    intro n
    have h := measure_arcCount_zero hP hbω hbω hfb hfb (n : ℝ≥0)
    have h1 : (P : Measure Ω)
        {ω : Ω | arcCount (e ω) (v ω) (points ω) (bω ω) (bω ω) (n : ℝ) = 0} = 1 := by
      simpa [NNReal.coe_natCast] using h
    exact (mem_ae_iff_prob_eq_one (hmeasDiag n)).mpr h1
  have hMA : M ≤ᵐ[(P : Measure Ω)] ⋂ n, E n := by
    filter_upwards [hdiagA, hdiagB] with ω hA hB hM
    refine Set.mem_iInter.mpr fun n => ?_
    change arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) = 0
    have hM' : D ω = 0 := by
      change D ω = 0 at hM
      exact hM
    have hDeq : Coding.codingDist (codedExcursion (e ω)) (aω ω) (bω ω) = 0 := by
      simpa only [D, ArcEvent.codedDist, Z] using hM'
    have hxy : Coding.projection (codedExcursion (e ω)) (aω ω) =
        Coding.projection (codedExcursion (e ω)) (bω ω) := by
      apply (Coding.projection_eq_iff (codedExcursion (e ω)) (aω ω) (bω ω)).mpr
      exact hDeq
    simpa only [arcCount, ← hxy] using hA n
  have hAMeq : M =ᵐ[(P : Measure Ω)] ⋂ n, E n :=
    ae_eq_of_ae_subset_of_measure_ge hMA (le_of_eq hPM_eq)
      hMmeas.nullMeasurableSet (measure_ne_top _ _)
  have hAM : (⋂ n, E n) ≤ᵐ[(P : Measure Ω)] M :=
    ae_le_set.mpr (ae_eq_set.mp hAMeq).2
  filter_upwards [hAM] with ω hω
  dsimp only
  intro hne
  have hDne : D ω ≠ 0 := by
    intro hD0
    apply hne
    have hcd : Coding.codingDist (codedExcursion (e ω)) (aω ω) (bω ω) = 0 := by
      simpa only [D, ArcEvent.codedDist, Z] using hD0
    exact (Coding.projection_eq_iff (codedExcursion (e ω)) (aω ω) (bω ω)).mpr hcd
  have hnotmem : ω ∉ ⋂ n, E n := by
    intro hmem
    exact hDne (hω hmem)
  rw [Set.mem_iInter] at hnotmem
  obtain ⟨n, hn⟩ := not_forall.mp hnotmem
  have hne0 : arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) ≠ 0 := by
    intro h0
    exact hn (by change arcCount (e ω) (v ω) (points ω) (aω ω) (bω ω) (n : ℝ) = 0; exact h0)
  have hnd : ¬ Disjoint
      (RealTree.segment (Coding.projection (codedExcursion (e ω)) (aω ω))
        (Coding.projection (codedExcursion (e ω)) (bω ω)))
      (cutSet (e ω) (v ω) (points ω) n) := by
    intro hdis
    apply hne0
    have harc0 : geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω)))
        (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
        (codedMarks (e ω) (v ω)) (points ω)
        (arcStrip (Coding.projection (codedExcursion (e ω)) (aω ω))
          (Coding.projection (codedExcursion (e ω)) (bω ω)) (n : ℝ)) = 0 := by
      apply (geomMeasure_arcStrip_eq_zero_iff
        (Coding.fourPoint (codedExcursion (e ω)))
        (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
        (codedMarks (e ω) (v ω)) (points ω)
        (Coding.projection (codedExcursion (e ω)) (aω ω))
        (Coding.projection (codedExcursion (e ω)) (bω ω)) (n : ℝ)).mpr
      simpa only [cutSet, brownianCutLocations] using hdis
    simpa only [arcCount, aω, bω, Z] using harc0
  refine ⟨n, ?_⟩
  exact Set.not_disjoint_iff_nonempty_inter.mp (by simpa only [aω, bω, Z] using hnd)

end EventualHit

section ArcGeometry

private lemma segment_coord_eq_image {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    {a b : X} {γ : ℝ → X} (hγ : RealTree.IsSegment a b γ) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (dist a b)) (ht' : t ∈ Set.Icc 0 (dist a b)) (hst : s ≤ t) :
    RealTree.segment (γ s) (γ t) = γ '' Set.Icc s t := by
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  ext c
  constructor
  · intro hc
    have hγt_ab : γ t ∈ RealTree.segment a b := by
      rw [RealTree.segment_eq_image h4 hγ]
      exact ⟨t, ht', rfl⟩
    have hγs_aγt : γ s ∈ RealTree.segment a (γ t) := by
      rw [RealTree.mem_segment_iff, hγ.dist_left hs, hγ.dist_left ht']
      have hdist : dist (γ s) (γ t) = |s - t| := hγ.2.2 s hs t ht'
      rw [hdist, abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    have hc_ab : c ∈ RealTree.segment a b :=
      segment_prefix ht hγt_ab (segment_suffix ht hγs_aγt hc)
    rw [RealTree.segment_eq_image h4 hγ] at hc_ab
    obtain ⟨u, hu, rfl⟩ := hc_ab
    have hc' := hc
    rw [RealTree.mem_segment_iff] at hc'
    have hsu : dist (γ s) (γ u) = |s - u| := hγ.2.2 s hs u hu
    have hut : dist (γ u) (γ t) = |u - t| := hγ.2.2 u hu t ht'
    have hst_dist : dist (γ s) (γ t) = |s - t| := hγ.2.2 s hs t ht'
    rw [hsu, hut, hst_dist, abs_of_nonpos (sub_nonpos.mpr hst)] at hc'
    have hsu_le : s ≤ u := by
      by_contra hnot
      have hus : u < s := lt_of_not_ge hnot
      have h1 : |s - u| = s - u := abs_of_nonneg (sub_nonneg.mpr hus.le)
      have h2 : |u - t| = t - u := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hus.le.trans hst))]
        ring
      rw [h1, h2] at hc'
      linarith
    have hu_le : u ≤ t := by
      by_contra hnot
      have htu : t < u := lt_of_not_ge hnot
      have h1 : |u - t| = u - t := abs_of_nonneg (sub_nonneg.mpr htu.le)
      have h2 : |s - u| = u - s := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hst.trans htu.le))]
        ring
      rw [h1, h2] at hc'
      linarith
    exact ⟨u, ⟨hsu_le, hu_le⟩, rfl⟩
  · rintro ⟨u, ⟨hsu, hut⟩, rfl⟩
    rw [RealTree.mem_segment_iff]
    have hu : u ∈ Set.Icc 0 (dist a b) := ⟨hs.1.trans hsu, hut.trans ht'.2⟩
    rw [hγ.2.2 s hs u hu, hγ.2.2 u hu t ht', hγ.2.2 s hs t ht']
    have h1 : |s - u| = u - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hsu)]
      ring
    have h2 : |u - t| = t - u := by
      rw [abs_of_nonpos (sub_nonpos.mpr hut)]
      ring
    have h3 : |s - t| = t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    rw [h1, h2, h3]
    ring

private lemma segment_subset_of_mem_segment {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) {a b x y : X}
    (hx : x ∈ RealTree.segment a b) (hy : y ∈ RealTree.segment a b) :
    RealTree.segment x y ⊆ RealTree.segment a b := by
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  obtain ⟨γ, hγ⟩ := (ht a b).1
  let dx := dist a x
  let dy := dist a y
  have hxcoord : γ dx = x := RealTree.eq_of_dist_add_dist h4 hγ hx
  have hycoord : γ dy = y := RealTree.eq_of_dist_add_dist h4 hγ hy
  have hdxI : dx ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hx
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := x) (y := b)]⟩
  have hdyI : dy ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hy
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := y) (y := b)]⟩
  rcases le_total dx dy with hle | hle
  · have hsub := segment_coord_eq_image ht hγ hdxI hdyI hle
    rw [hxcoord, hycoord] at hsub
    intro c hc
    rw [hsub] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨u, ⟨hdxI.1.trans hu.1, hu.2.trans hdyI.2⟩, rfl⟩
  · have hsub := segment_coord_eq_image ht hγ hdyI hdxI hle
    rw [hycoord, hxcoord] at hsub
    intro c hc
    rw [RealTree.segment_comm] at hc
    rw [hsub] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨u, ⟨hdyI.1.trans hu.1, hu.2.trans hdxI.2⟩, rfl⟩

private lemma segment_subset_openSegment {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) {a b z w : X}
    (hz : z ∈ RealTree.openSegment a b) (hw : w ∈ RealTree.openSegment a b) :
    RealTree.segment z w ⊆ RealTree.openSegment a b := by
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  obtain ⟨γ, hγ⟩ := (ht a b).1
  obtain ⟨hzseg, hza, hzb⟩ := RealTree.mem_openSegment_iff.mp hz
  obtain ⟨hwseg, hwa, hwb⟩ := RealTree.mem_openSegment_iff.mp hw
  let dz := dist a z
  let dw := dist a w
  have hzcoord : γ dz = z := RealTree.eq_of_dist_add_dist h4 hγ hzseg
  have hwcoord : γ dw = w := RealTree.eq_of_dist_add_dist h4 hγ hwseg
  have hdzI : dz ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hzseg
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := b)]⟩
  have hdwI : dw ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hwseg
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := w) (y := b)]⟩
  have hdz0 : 0 < dz := by
    dsimp [dz]
    exact dist_pos.mpr (Ne.symm hza)
  have hdw0 : 0 < dw := by
    dsimp [dw]
    exact dist_pos.mpr (Ne.symm hwa)
  have hdwd : dw < dist a b := by
    have hsum : dist a w + dist w b = dist a b := by simpa [RealTree.mem_segment_iff] using hwseg
    have hpos : 0 < dist w b := dist_pos.mpr hwb
    linarith
  have hdzd : dz < dist a b := by
    have hsum : dist a z + dist z b = dist a b := by simpa [RealTree.mem_segment_iff] using hzseg
    have hpos : 0 < dist z b := dist_pos.mpr hzb
    linarith
  rcases le_total dz dw with hle | hle
  · have hsub := segment_coord_eq_image ht hγ hdzI hdwI hle
    rw [hzcoord, hwcoord] at hsub
    intro c hc
    rw [hsub] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    have huI : u ∈ Set.Icc 0 (dist a b) := ⟨hdzI.1.trans hu.1, hu.2.trans hdwI.2⟩
    refine RealTree.mem_openSegment_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [RealTree.segment_eq_image h4 hγ]
      exact ⟨u, huI, rfl⟩
    · intro hca
      have hdist : dist a (γ u) = u := hγ.dist_left huI
      rw [hca, dist_self] at hdist
      linarith [hu.1, hdz0]
    · intro hcb
      have hdist : dist a (γ u) = u := hγ.dist_left huI
      rw [hcb] at hdist
      linarith [hu.2, hdwd]
  · have hsub := segment_coord_eq_image ht hγ hdwI hdzI hle
    rw [hwcoord, hzcoord] at hsub
    intro c hc
    rw [RealTree.segment_comm] at hc
    rw [hsub] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    have huI : u ∈ Set.Icc 0 (dist a b) := ⟨hdwI.1.trans hu.1, hu.2.trans hdzI.2⟩
    refine RealTree.mem_openSegment_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [RealTree.segment_eq_image h4 hγ]
      exact ⟨u, huI, rfl⟩
    · intro hca
      have hdist : dist a (γ u) = u := hγ.dist_left huI
      rw [hca, dist_self] at hdist
      linarith [hu.1, hdw0]
    · intro hcb
      have hdist : dist a (γ u) = u := hγ.dist_left huI
      rw [hcb] at hdist
      linarith [hu.2, hdzI.2, hdzd]

end ArcGeometry

section ArcProbeDeterministic

/-- P10: the countable family of rational-distance probes on a sampled arc. -/
def ProbeRange (f : C(I, ℝ)) (u : ℕ → I) (i j : ℕ) : Set (CRT f) :=
  range fun q : ℚ =>
    Coding.projection (codedExcursion f) (arcProbeTime i j q (f, u))

private lemma mem_openSegment_of_mem_openSegment_right {X : Type*} [MetricSpace X]
    (ht : RealTree.IsRealTree X) {a b z w : X}
    (hz : z ∈ RealTree.openSegment a b) (hw : w ∈ RealTree.openSegment z b) :
    w ∈ RealTree.openSegment a b := by
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  obtain ⟨γ, hγ⟩ := (ht a b).1
  obtain ⟨hzseg, hza, hzb⟩ := RealTree.mem_openSegment_iff.mp hz
  obtain ⟨hwseg, hwz, hwb⟩ := RealTree.mem_openSegment_iff.mp hw
  let dz := dist a z
  have hzcoord : γ dz = z := RealTree.eq_of_dist_add_dist h4 hγ hzseg
  have hdzI : dz ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hzseg
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := b)]⟩
  have hdI : dist a b ∈ Set.Icc 0 (dist a b) := ⟨dist_nonneg, le_rfl⟩
  have hsub := segment_coord_eq_image ht hγ hdzI hdI hdzI.2
  rw [hzcoord, hγ.2.1] at hsub
  have hw' := hwseg
  rw [hsub] at hw'
  obtain ⟨u, hu, rfl⟩ := hw'
  have hdzpos : 0 < dz := by
    dsimp [dz]
    exact dist_pos.mpr (Ne.symm hza)
  have hdu : dz < u := by
    apply lt_of_le_of_ne hu.1
    intro h
    apply hwz
    rw [← hzcoord, h]
  have hud : u < dist a b := by
    apply lt_of_le_of_ne hu.2
    intro h
    apply hwb
    rw [← hγ.2.1, h]
  refine RealTree.mem_openSegment_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨u, ⟨hdzI.1.trans hu.1, hu.2⟩, rfl⟩
  · intro hua
    have hdist : dist (γ u) (γ 0) = |u - 0| := hγ.2.2 u ⟨hdzI.1.trans hu.1, hu.2⟩ 0
      ⟨le_rfl, dist_nonneg⟩
    rw [hua, hγ.1, dist_self] at hdist
    have : |u| = 0 := by simpa using hdist.symm
    have hu0 : u = 0 := abs_eq_zero.mp this
    linarith [hdu, hdzpos]
  · intro hub
    have hdist : dist (γ u) (γ (dist a b)) = |u - dist a b| :=
      hγ.2.2 u ⟨hdzI.1.trans hu.1, hu.2⟩ (dist a b) hdI
    rw [hub, hγ.2.1, dist_self] at hdist
    have : |u - dist a b| = 0 := hdist.symm
    have : u = dist a b := sub_eq_zero.mp (abs_eq_zero.mp this)
    linarith

private lemma probe_between_of_coord_lt (f : C(I, ℝ)) (u : ℕ → I) (i j : ℕ)
    {x y : CRT f}
    (hx : x ∈ RealTree.segment (crtMark f u i) (crtMark f u j))
    (hy : y ∈ RealTree.segment (crtMark f u i) (crtMark f u j))
    (hxy : dist (crtMark f u i) x < dist (crtMark f u i) y) :
    ∃ z ∈ ProbeRange f u i j, z ∈ RealTree.openSegment x y := by
  let ht := Coding.isRealTree (codedExcursion f)
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  let a := crtMark f u i
  let b := crtMark f u j
  have hx' : x ∈ RealTree.segment a b := hx
  have hy' : y ∈ RealTree.segment a b := hy
  obtain ⟨γ, hγ⟩ := (ht a b).1
  let dx := dist a x
  let dy := dist a y
  have hxcoord : γ dx = x := RealTree.eq_of_dist_add_dist h4 hγ hx'
  have hycoord : γ dy = y := RealTree.eq_of_dist_add_dist h4 hγ hy'
  have hxI : dx ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hx'
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := x) (y := b)]⟩
  have hyI : dy ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hy'
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := y) (y := b)]⟩
  obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hxy
  let t := arcProbeTime i j q (f, u)
  let z := Coding.projection (codedExcursion f) t
  have hspec := arcProbeTime_spec f u i j q
  have hzarc : z ∈ RealTree.segment a b := hspec.1
  have hzdist0 : dist a z = max 0 (min (q : ℝ) (dist a b)) := hspec.2
  have hdy_le : dy ≤ dist a b := by linarith [hyI.2]
  have hqle : (q : ℝ) ≤ dist a b := hqy.le.trans hdy_le
  have hqge : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt dist_nonneg hqx)
  have hzdist : dist a z = (q : ℝ) := by
    rw [hzdist0, min_eq_left hqle, max_eq_right hqge]
  have hzcoord : γ (dist a z) = z := RealTree.eq_of_dist_add_dist h4 hγ hzarc
  have hdzI : dist a z ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hzarc
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := b)]⟩
  have hsub := segment_coord_eq_image ht hγ hxI hyI (le_of_lt hxy)
  rw [hxcoord, hycoord] at hsub
  have hzseg : z ∈ RealTree.segment x y := by
    rw [hsub]
    refine ⟨dist a z, ⟨?_, ?_⟩, hzcoord⟩
    · rw [hzdist]
      exact hqx.le
    · rw [hzdist]
      exact hqy.le
  have hzx : z ≠ x := by
    intro h
    have h' := congrArg (dist a) h
    rw [hzdist] at h'
    linarith [hqx]
  have hzy : z ≠ y := by
    intro h
    have h' := congrArg (dist a) h
    rw [hzdist] at h'
    linarith [hqy]
  exact ⟨z, ⟨q, rfl⟩, RealTree.mem_openSegment_iff.mpr ⟨hzseg, hzx, hzy⟩⟩

/-- P10: every open subarc of a sampled arc contains a rational probe. -/
theorem probe_between (f : C(I, ℝ)) (u : ℕ → I) (i j : ℕ) {x y : CRT f}
    (hx : x ∈ RealTree.segment (crtMark f u i) (crtMark f u j))
    (hy : y ∈ RealTree.segment (crtMark f u i) (crtMark f u j))
    (hne : x ≠ y) :
    ∃ z ∈ ProbeRange f u i j, z ∈ RealTree.openSegment x y := by
  let ht := Coding.isRealTree (codedExcursion f)
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  let a := crtMark f u i
  let b := crtMark f u j
  obtain ⟨γ, hγ⟩ := (ht a b).1
  have hxcoord : γ (dist a x) = x := RealTree.eq_of_dist_add_dist h4 hγ hx
  have hycoord : γ (dist a y) = y := RealTree.eq_of_dist_add_dist h4 hγ hy
  have hcoordne : dist a x ≠ dist a y := by
    intro heq
    apply hne
    rw [← hxcoord, ← hycoord, heq]
  rcases lt_or_gt_of_ne hcoordne with hlt | hgt
  · exact probe_between_of_coord_lt f u i j hx hy hlt
  · obtain ⟨z, hzRange, hzopen⟩ := probe_between_of_coord_lt f u i j hy hx hgt
    refine ⟨z, hzRange, ?_⟩
    rwa [RealTree.openSegment_symm] at hzopen

/-- The countable probe-pair hit event for a fixed sampled arc. -/
def ProbeHit (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) (i j : ℕ) : Prop :=
  ∀ q q' : ℚ,
    let x := Coding.projection (codedExcursion f) (arcProbeTime i j q (f, u))
    let y := Coding.projection (codedExcursion f) (arcProbeTime i j q' (f, u))
    x ≠ y → ∃ n : ℕ, (RealTree.segment x y ∩ cutSet f u p n).Nonempty

/-- P10: the countable rational probe-pair event implies eventual hits on every open
subarc of a sampled arc. -/
theorem probe_eventually_hit_subarc (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    {i j : ℕ} (hhit : ProbeHit f u p i j) {x y : CRT f}
    (hx : x ∈ RealTree.segment (crtMark f u i) (crtMark f u j))
    (hy : y ∈ RealTree.segment (crtMark f u i) (crtMark f u j))
    (hne : x ≠ y) :
    ∃ n : ℕ, (RealTree.openSegment x y ∩ cutSet f u p n).Nonempty := by
  let ht := Coding.isRealTree (codedExcursion f)
  obtain ⟨z, hzRange, hzopen⟩ := probe_between f u i j hx hy hne
  have hzseg_xy : z ∈ RealTree.segment x y := (RealTree.mem_openSegment_iff.mp hzopen).1
  have hzseg_ab : z ∈ RealTree.segment (crtMark f u i) (crtMark f u j) :=
    segment_subset_of_mem_segment ht hx hy hzseg_xy
  have hzy : z ≠ y := (RealTree.mem_openSegment_iff.mp hzopen).2.2
  obtain ⟨w, hwRange, hwopen⟩ := probe_between f u i j hzseg_ab hy hzy
  have hwopen_xy : w ∈ RealTree.openSegment x y :=
    mem_openSegment_of_mem_openSegment_right ht hzopen hwopen
  obtain ⟨q, rfl⟩ := hzRange
  obtain ⟨q', rfl⟩ := hwRange
  have hzw : Coding.projection (codedExcursion f) (arcProbeTime i j q (f, u)) ≠
      Coding.projection (codedExcursion f) (arcProbeTime i j q' (f, u)) := by
    intro h
    exact (RealTree.mem_openSegment_iff.mp hwopen).2.1 h.symm
  have hhit' := hhit q q' hzw
  obtain ⟨n, hn⟩ := hhit'
  obtain ⟨c, hcseg, hcK⟩ := hn
  refine ⟨n, c, ?_, hcK⟩
  exact segment_subset_openSegment ht hzopen hwopen_xy hcseg

end ArcProbeDeterministic

section ArcEventAssembly

/-- P11: the simultaneous arc-event fields for a cut-rain source. -/
structure ArcGood (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab) : Prop where
  finite : ∀ i j n : ℕ, (ArcAtoms f u p i j n).Finite
  uncut : ∀ (i : ℕ) (s : ℝ), crtMark f u i ∉ cutSet f u p s
  near : ∀ i j : ℕ, ∀ z ∈ ProbeRange f u i j,
    ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ k : ℕ,
      dist z (crtMark f u (k + 1)) < ε ∧
      Disjoint (RealTree.segment z (crtMark f u (k + 1))) (cutSet f u p n)
  hit : ∀ i j : ℕ, ∀ x y : CRT f,
    x ∈ RealTree.segment (crtMark f u i) (crtMark f u j) →
    y ∈ RealTree.segment (crtMark f u i) (crtMark f u j) → x ≠ y →
    ∃ n : ℕ, (RealTree.openSegment x y ∩ cutSet f u p n).Nonempty

/-- P11: almost surely, all simultaneous arc-event fields hold. -/
theorem ae_arcGood {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ArcGood (e ω) (v ω) (points ω) := by
  have hnear : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ i j (q : ℚ) (n : ℕ) (ε : ℝ), 0 < ε →
      ∃ k : ℕ,
        dist (Coding.projection (codedExcursion (e ω)) (arcProbeTime i j q (e ω, v ω)))
            (crtMark (e ω) (v ω) (k + 1)) < ε ∧
        Disjoint
          (RealTree.segment
            (Coding.projection (codedExcursion (e ω)) (arcProbeTime i j q (e ω, v ω)))
            (crtMark (e ω) (v ω) (k + 1)))
          (cutSet (e ω) (v ω) (points ω) n) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro q
    filter_upwards [ae_probe_survivors hP (measurable_arcProbeTime i j q)] with ω hω
    dsimp only at hω
    intro n ε hε
    exact hω n ε hε
  have hhit : ∀ᵐ ω ∂(P : Measure Ω), ∀ i j (q q' : ℚ),
      let π := Coding.projection (codedExcursion (e ω))
      let x := π (arcProbeTime i j q (e ω, v ω))
      let y := π (arcProbeTime i j q' (e ω, v ω))
      x ≠ y → ∃ n : ℕ,
        (RealTree.segment x y ∩ cutSet (e ω) (v ω) (points ω) n).Nonempty := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro q'
    exact ae_probe_eventually_hit hP (measurable_arcProbeTime i j q)
      (measurable_arcProbeTime i j q')
  filter_upwards [ae_finite_arcAtoms hP, ae_marks_uncut hP, hnear, hhit]
    with ω hfin hunc hnearω hhitω
  refine ⟨fun i j n => hfin i j n, fun i s => hunc i s, ?_, ?_⟩
  · intro i j z hz n ε hε
    obtain ⟨q, rfl⟩ := hz
    exact hnearω i j q n ε hε
  · intro i j x y hx hy hne
    have hprobeHit : ProbeHit (e ω) (v ω) (points ω) i j := by
      intro q q'
      dsimp only
      intro hxy
      have h := hhitω i j q q'
      dsimp only at h
      exact h hxy
    exact probe_eventually_hit_subarc (e ω) (v ω) (points ω) (i := i) (j := j)
      hprobeHit hx hy hne

end ArcEventAssembly

end AdditiveCoalescentCoupling
