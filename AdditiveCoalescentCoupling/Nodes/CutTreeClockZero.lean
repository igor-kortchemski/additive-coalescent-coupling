module

public import AdditiveCoalescentCoupling.Nodes.CutTreeClockLaw
public import AdditiveCoalescentCoupling.Nodes.CutTreeClock
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.CutTreeMass
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLaw
public import BGW.Fragmentation.BrownianCutTree
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import BGW.ContinuumTrees.BrownianCRTGeometry

/-!
# The label-0 meet clock (Node B3c)

Under a Brownian cut-rain source, the clock at the meet of the initial target `L₀ = L 0` and
every positive label `L (i + 1)` is their first separation time.  The proof uses the height
formula for the positive label `L (i + 1)` together with a positive proxy in the forward side of
the meet containing `L₀`, and strict monotonicity of the cumulative component mass.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.CutTreeClock

open CutTreeGeometry BrownianCutDistanceLaw

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- First separation is symmetric in the two labels. -/
private theorem separation_comm_node (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (i j : ℕ) : separation f u p i j = separation f u p j i := by
  unfold separation
  exact firstSeparation_comm (cutSet f u p) (crtMark f u i) (crtMark f u j)

/-- Two points in two sides at `b` with a common point in `X \ {b}` give the same side. -/
private theorem side_eq_of_mem_side_diff {X : Type*} [MetricSpace X] {b x y z : X}
    (hyx : y ∈ side b x \ {b}) (hyz : y ∈ side b z \ {b}) :
    side b x = side b z := by
  have hyx' : y ∈ connectedComponentIn ({b}ᶜ) x := by
    rcases hyx.1 with h | h
    · exact (hyx.2 h).elim
    · exact h
  have hyz' : y ∈ connectedComponentIn ({b}ᶜ) z := by
    rcases hyz.1 with h | h
    · exact (hyz.2 h).elim
    · exact h
  have hx : connectedComponentIn ({b}ᶜ) x = connectedComponentIn ({b}ᶜ) y :=
    connectedComponentIn_eq hyx'
  have hz : connectedComponentIn ({b}ᶜ) z = connectedComponentIn ({b}ᶜ) y :=
    connectedComponentIn_eq hyz'
  rw [side, side, hx, hz]

/-- Distinct positive indices give distinct coding marks almost surely. -/
private theorem ae_coding_distinct_node (i j : ℕ) (hij : i ≠ j) :
    ∀ᵐ z ∂brownianMarkCoordinatesLaw.toMeasure,
      codingMark z (some i) ≠ codingMark z (some j) := by
  let L : Measure C(I, ℝ) := VervaatBridge.law
  let U : Measure I := volume
  have hf : Measurable (fun z : C(I, ℝ) × (ℕ → I) => (z.1, z.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hfibre : ∀ᵐ z ∂brownianMarkCoordinatesLaw.toMeasure,
      ∀ s : I, Coding.projection (codedExcursion z.1) s =
        Coding.projection (codedExcursion z.1) (z.2 i) → s = z.2 i :=
    ae_of_ae_map hf.aemeasurable (by
      rw [map_brownianMarkCoordinatesLaw_eval]
      exact (ae_degree_one_and_singleton_fibre_smul_vervaatBridge 2 (by norm_num)).mono
        fun _ h => h.2)
  have htimes : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => U), u i ≠ u j := by
    refine ae_of_ae_map (f := fun u : ℕ → I => (u i, u j))
      (p := fun z : I × I => z.1 ≠ z.2)
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable ?_
    rw [Measure.infinitePi_map_eval_prod hij]
    exact (Measure.ae_prod_iff_ae_ae (p := fun z : I × I => z.1 ≠ z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (ae_of_all _ fun x => (U.ae_ne x).mono fun _ h => Ne.symm h)
  have htimes' : ∀ᵐ z ∂brownianMarkCoordinatesLaw.toMeasure, z.2 i ≠ z.2 j :=
    (measurePreserving_snd (μ := L) (ν := Measure.infinitePi (fun _ : ℕ => U))).quasiMeasurePreserving.ae htimes
  filter_upwards [hfibre, htimes'] with z hz ht heq
  exact ht (hz (z.2 j) heq.symm).symm

/-- The initial target `L 0` differs from every positive label `L (i + 1)` almost surely. -/
private theorem ae_cutTree_zero_label_ne
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      cutLabel (e ω) (v ω) (points ω) 0 ≠
        cutLabel (e ω) (v ω) (points ω) (i + 1) := by
  have h : ∀ i : ℕ, ∀ᵐ ω ∂(P : Measure Ω),
      0 < brownianCutDistanceArray (e ω) (v ω) (points ω) (some 0) (some (i + 1)) := by
    intro i
    apply ae_of_ae_coding
      (measurableSet_lt measurable_const
        ((measurable_pi_apply (some (i + 1))).comp (measurable_pi_apply (some 0)))) hP
    filter_upwards [ae_coding_distinct_node 0 (i + 1) (by omega)] with z hz
    change 0 < codingArray z (some 0) (some (i + 1))
    rw [codingArray_eq_dist_codingMark]
    exact dist_pos.mpr hz
  filter_upwards [ae_all_iff.mpr h, ae_brownianCutTree_reconstructionGood hP] with ω hω hgood i
  have hD : IsRootedFourPointArray (brownianCutDistanceArray (e ω) (v ω) (points ω)) :=
    hgood.1.choose
  apply dist_pos.mp
  rw [dist_cutLabel (e ω) (v ω) (points ω) hD 0 (i + 1)]
  exact hω i

omit [StandardBorelSpace Ω] in
private theorem ae_crtMark_zero_ne_succ
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      crtMark (e ω) (v ω) 0 ≠ crtMark (e ω) (v ω) (i + 1) := by
  have hlaw := hP.independent_excursion_times.map_prod_eq_prod_map_map
    hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable
  have hcoord : (P : Measure Ω).map (fun ω => (e ω, v ω)) =
      brownianMarkCoordinatesLaw.toMeasure := by
    rw [hlaw, hP.excursion_law, hP.time_law]
    rfl
  have h := ae_of_ae_map (hP.measurable_excursion.prodMk hP.measurable_times).aemeasurable
    (by rw [hcoord]; exact ae_coding_marks_ne_root)
  filter_upwards [h] with ω hω i
  have hk := (hω i).symm
  simpa only [crtMark, codedMarks_zero, codedMarks_succ, codingMark, rootedIndex,
    Coding.root] using hk

/-- The first separation of the initial label and every positive label is finite almost surely. -/
private theorem ae_cutTree_zero_separation_ne_top
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      separation (e ω) (v ω) (points ω) 0 (i + 1) ≠ ⊤ := by
  have hne := ae_crtMark_zero_ne_succ hP
  have hhit : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ i : ℕ, crtMark (e ω) (v ω) 0 ≠ crtMark (e ω) (v ω) (i + 1) →
        ∃ n : ℕ, (RealTree.segment (crtMark (e ω) (v ω) 0)
          (crtMark (e ω) (v ω) (i + 1)) ∩
          cutSet (e ω) (v ω) (points ω) n).Nonempty := by
    filter_upwards [ae_all_iff.mpr fun i =>
      ae_probe_eventually_hit hP (a := fun _ => (0 : I)) (b := fun w => w.2 i)
        measurable_const ((measurable_pi_apply i).comp measurable_snd)] with ω hω i
    simpa only [crtMark, Coding.root, codedMarks_zero, codedMarks_succ] using hω i
  filter_upwards [hne, hhit, ae_brownianFirstSeparation_le_iff hP] with ω hneω hhitω hiff i
  obtain ⟨n, x, hx, hx'⟩ := hhitω i (hneω i)
  have hn := (hiff 0 (i + 1) (n : ℝ≥0)).2 (fun hd =>
    Set.disjoint_left.mp hd hx (by simpa only [NNReal.coe_natCast] using hx'))
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hn

/-- Almost surely, the clock at the meet of the initial target `L 0` and each positive label
`L (i + 1)` is their first separation time. -/
theorem ae_cutTree_meet_zero_clock
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ,
      (routedCutTree (e ω) (v ω) (points ω)).τ
        (meet (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) 0)
          (cutLabel (e ω) (v ω) (points ω) (i + 1))) =
        separation (e ω) (v ω) (points ω) 0 (i + 1) := by
  have hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ j : ℕ,
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) j) (Set.Ici 0) :=
    ae_all_iff.mpr (ae_integrableOn_brownianCutMass hP)
  filter_upwards [ae_brownianCutTree_reconstructionGood hP, ae_cutTree_geometry hP,
    ae_brownianCutMass_pos hP, ae_positive_separation_ne_top hP, ae_cutTree_pair_clock hP,
    ae_cutTree_zero_label_ne hP, ae_cutTree_zero_separation_ne_top hP, hint]
    with ω hgood hgeom hpos hsep_pos hpair hne0 hsep_zero hintω
  intro i
  let f := e ω
  let u := v ω
  let p := points ω
  let r := cutTreeRoot f u p
  let L : ℕ → CutTreeCarrier f u p := cutLabel f u p
  let T := routedCutTree f u p
  let a := i + 1
  have hD : IsRootedFourPointArray (brownianCutDistanceArray f u p) := hgood.1.choose
  obtain ⟨⟨-, ht⟩, -, -, hleaves, -, -, -⟩ := hgeom
  have hL0_leaf : RealTree.IsLeaf (L 0) := hleaves.1
  have hL0_ne_r : L 0 ≠ r := hleaves.2.1
  have hLa_leaf : RealTree.IsLeaf (L a) := (hleaves.2.2 i).1
  have hLa_ne_r : L a ≠ r := (hleaves.2.2 i).2
  have hL0_ne_La : L 0 ≠ L a := hne0 i
  have hL0_not_anc : ¬ IsAncestor r (L 0) (L a) := by
    intro hmem
    rcases hL0_leaf _ _ hmem with h | h
    · exact hL0_ne_r h
    · exact hL0_ne_La h
  have hLa_not_anc : ¬ IsAncestor r (L a) (L 0) := by
    intro hmem
    rcases hLa_leaf _ _ hmem with h | h
    · exact hLa_ne_r h
    · exact hL0_ne_La h.symm
  let b := meet r (L 0) (L a)
  have hstrict := meet_strictAncestors_of_not_isAncestor ht hL0_not_anc hLa_not_anc
  have hb_L0 : IsStrictAncestor r b (L 0) := hstrict.1
  have hb_La : IsStrictAncestor r b (L a) := hstrict.2.1
  have hLa_not_side0 : L a ∉ side b (L 0) := hstrict.2.2.1.2
  obtain ⟨hD_pos, hdense_pos⟩ := hgood.2.1
  have hDensePos : DenseRange (fun j : ℕ => L (j + 1)) := by
    change DenseRange (fun j : ℕ => rootedLabelPoint (cutArray f u p) (some (j + 1)))
    rw [cutArray_of_isRootedFourPointArray f u p hD_pos]
    exact hdense_pos
  have hL0_ne_b : L 0 ≠ b := hb_L0.2.symm
  have hopen : IsOpen (side b (L 0) \ {b}) := strict_side_open ht hb_L0
  have hL0_mem : L 0 ∈ side b (L 0) \ {b} := by
    refine ⟨?_, hL0_ne_b⟩
    rw [side]
    exact Or.inr (mem_connectedComponentIn (by simpa using hL0_ne_b))
  obtain ⟨j, hj⟩ := hDensePos.exists_mem_open hopen ⟨L 0, hL0_mem⟩
  let k := j + 1
  have hk_pos : 1 ≤ k := by omega
  have ha_pos : 1 ≤ a := by omega
  have hk_side : L k ∈ side b (L 0) \ {b} := hj
  have hk_ne_b : L k ≠ b := hk_side.2
  have hb_Lk : IsStrictAncestor r b (L k) :=
    ⟨side_subset_descendants ht hb_L0.1 hk_side.1, hk_ne_b.symm⟩
  have hk_ne_a : k ≠ a := by
    intro hka
    apply hLa_not_side0
    rw [← hka]
    exact hk_side.1
  have hLk_not_sidea : L k ∉ side b (L a) := by
    intro hmem
    have hmem' : L k ∈ side b (L a) \ {b} := ⟨hmem, hk_ne_b⟩
    have hside_eq : side b (L 0) = side b (L a) :=
      side_eq_of_mem_side_diff hk_side hmem'
    have hLa_side : L a ∈ side b (L a) := by
      rw [side]
      refine Or.inr (mem_connectedComponentIn ?_)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h => hb_La.2 h.symm
    have : L a ∈ side b (L 0) := by rwa [hside_eq]
    exact hLa_not_side0 this
  have hmeet_ak : meet r (L a) (L k) = b := by
    have hanc : IsAncestor r b (meet r (L a) (L k)) :=
      (isAncestor_meet_iff ht r b (L a) (L k)).mpr ⟨hb_La.1, hb_Lk.1⟩
    have hnot : ¬ IsStrictAncestor r b (meet r (L a) (L k)) := by
      intro h
      exact hLk_not_sidea ((same_side_iff ht hb_La hb_Lk).mpr h)
    by_contra hne
    exact hnot ⟨hanc, fun h => hne h.symm⟩
  have hsep0_ne : separation f u p 0 a ≠ ⊤ := by
    simpa [a] using hsep_zero i
  have hsepak_ne : separation f u p a k ≠ ⊤ :=
    hsep_pos a k ha_pos hk_pos hk_ne_a
  have hsep_a0 : SeparatedEventually (cutSet f u p) (crtMark f u a) (crtMark f u 0) :=
    (firstSeparation_ne_top_iff (cutSet f u p) (crtMark f u a) (crtMark f u 0)).mp (by
      change separation f u p a 0 ≠ ⊤
      rw [separation_comm_node f u p a 0]
      exact hsep0_ne)
  have hsep_ak : SeparatedEventually (cutSet f u p) (crtMark f u a) (crtMark f u k) :=
    (firstSeparation_ne_top_iff (cutSet f u p) (crtMark f u a) (crtMark f u k)).mp (by
      simpa [separation] using hsepak_ne)
  have hheight_a0 : dist r b = cumulativeMass f u p a (separation f u p 0 a).toReal := by
    have h := meet_height_eq_cumulativeMass f u p ht hD hintω hsep_a0
    have hmeet0 : meet r (L a) (L 0) = b := by
      rw [meet_comm ht r (L a) (L 0)]
    have hsep0 : separation f u p a 0 = separation f u p 0 a :=
      separation_comm_node f u p a 0
    rw [hmeet0, hsep0] at h
    exact h
  have hheight_ak : dist r b = cumulativeMass f u p a (separation f u p a k).toReal := by
    have h := meet_height_eq_cumulativeMass f u p ht hD hintω hsep_ak
    rw [hmeet_ak] at h
    exact h
  have hmono : StrictMonoOn (cumulativeMass f u p a) (Set.Ici 0) :=
    cumulativeMass_strictMonoOn f u p (hintω a) (hpos a ha_pos)
  have htoReal_eq : (separation f u p 0 a).toReal = (separation f u p a k).toReal :=
    hmono.injOn (show 0 ≤ (separation f u p 0 a).toReal from ENNReal.toReal_nonneg)
      (show 0 ≤ (separation f u p a k).toReal from ENNReal.toReal_nonneg)
      (by linarith [hheight_a0, hheight_ak])
  have hsep_eq : separation f u p 0 a = separation f u p a k := by
    rw [← ENNReal.ofReal_toReal hsep0_ne, ← ENNReal.ofReal_toReal hsepak_ne, htoReal_eq]
  have hij : i ≠ j := by
    intro h
    exact hk_ne_a (by simp [a, k, h])
  have hclock_b : T.τ b = separation f u p a k := by
    have h := hpair i j hij
    have h' : T.τ (meet r (L a) (L k)) = separation f u p a k := by
      simpa [T, r, L, a, k, f, u, p] using h
    rw [hmeet_ak] at h'
    exact h'
  calc T.τ b = separation f u p a k := hclock_b
    _ = separation f u p 0 a := hsep_eq.symm

end AdditiveCoalescentCoupling.CutTreeClock
