module

public import AdditiveCoalescentCoupling.Nodes.CutComponents

/-! # Conservation of mass for Proposition 3.11 -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval Function
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.CutConservation

open CutComponents

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "K" => cutSet f u p
local notation "U" => crtMark f u
local notation "ν" => ProbabilityMeasure.toMeasure (RoutedTree.ν (routedCutTree f u p))

private theorem component_family_disjoint (t : ℝ) :
    Pairwise (Disjoint on fun C : ComponentAt f u p t => (C : Set (CRT f))) := by
  intro C D hCD
  apply Set.disjoint_left.mpr
  intro z hzC hzD
  apply hCD
  exact Subtype.ext ((connectedComponentIn_eq_of_mem_componentsOf C.2.1 hzC).symm.trans
    (connectedComponentIn_eq_of_mem_componentsOf D.2.1 hzD))

open BGW.Fragmentation.BrownianCutDistanceLaw in
private theorem measurableSet_component {t : ℝ} {C : Set (CRT f)}
    (hC : C ∈ componentsOf (K t)ᶜ) : MeasurableSet C := by
  obtain ⟨x, _, rfl⟩ := hC
  let g := codedExcursion f
  simp_rw [show connectedComponentIn (K t)ᶜ x = fullComponent K t x from rfl,
    show fullComponent K t x =
        {y | Disjoint (RealTree.segment x y) (K t)} from
      Set.ext fun y => mem_fullComponent_iff_disjoint_segment (Coding.fourPoint g)
        (fun a b => (Coding.isRealTree g a b).1) K t x y]
  exact measurableSet_geomArcSurvivors (Coding.fourPoint g)
    (fun a b => (Coding.isRealTree g a b).1) (codedMarks f u) p x t

private theorem ranked_total_of_component_total (t : ℝ)
    (htotal : ∑' C : ComponentAt f u p t, crtMass f (C : Set (CRT f)) = 1) :
    ∑' k, componentMasses (crtMass f) (K t) k = 1 := by
  let m := fun C : componentsOf (K t)ᶜ => crtMass f (C : Set (CRT f))
  let s : Set (componentsOf (K t)ᶜ) := {C | 0 < m C}
  let equiv : ComponentAt f u p t ≃ s :=
    { toFun := fun C => ⟨⟨C.1, C.2.1⟩, C.2.2⟩
      invFun := fun C => ⟨C.1.1, C.1.2, C.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs : ∑' C : s, m C = 1 := (equiv.tsum_eq (fun C : s => m C)).symm.trans htotal
  have hm : ∑' C, m C = 1 := by
    rw [tsum_subtype s m, show s.indicator m = m from ?_] at hs
    · exact hs
    · funext C
      by_cases h : C ∈ s
      · exact indicator_of_mem h _
      · exact (indicator_of_notMem h _).trans (nonpos_iff_eq_zero.mp (not_lt.mp h)).symm
  change ∑' k, BGW.Probability.rankedMasses (ENNReal.toNNReal ∘ m) k = 1
  rw [BGW.Probability.tsum_rankedMasses
      (ENNReal.summable_toNNReal_of_tsum_ne_top (hm.trans_ne ENNReal.one_ne_top))]
  change (∑' C, (m C).toNNReal) = 1
  rw [← ENNReal.tsum_toNNReal_eq (f := m) (fun C => measure_ne_top _ _),
    hm, ENNReal.toNNReal_one]

private theorem side_union_mass_one (hb : BridgeData f u p) (t : ℝ)
    (hatom : ∀ x, ν {x} = 0)
    (hcount : Countable (ComponentAt f u p t))
    (hsum : ∑' C : ComponentAt f u p t, crtMass f (C : Set (CRT f)) = 1)
    (Φ : ComponentAt f u p t ≃ SideAt f u p t)
    (hmass : ∀ C, ν (Φ C : Set (CutTreeCarrier f u p)) = crtMass f (C : Set (CRT f)))
    (hlabel : ∀ (C : ComponentAt f u p t) (i : ℕ), U i ∈ (C : Set (CRT f)) ↔
      cutLabel f u p i ∈ (Φ C : Set (CutTreeCarrier f u p))) :
    ν (⋃ C : SideAt f u p t, (C : Set (CutTreeCarrier f u p))) = 1 := by
  classical
  let base (C : ComponentAt f u p t) := (Φ C).2.choose
  let target (C : ComponentAt f u p t) := (Φ C).2.choose_spec.choose
  have hspec (C : ComponentAt f u p t) :=
    (Φ C).2.choose_spec.choose_spec
  let A (C : ComponentAt f u p t) := side (base C) (target C) \ {base C}
  have hopen (C : ComponentAt f u p t) : IsOpen (A C) :=
    strict_side_open hb.tree (hspec C).2.1
  have hsub (C : ComponentAt f u p t) :
      A C ⊆ (Φ C : Set (CutTreeCarrier f u p)) := by
    rw [(hspec C).2.2]
    exact sdiff_subset
  have hd : Pairwise (Disjoint on A) := by
    intro C D hCD
    apply Set.disjoint_left.mpr
    intro z hzC hzD
    obtain ⟨k, hk⟩ := hb.dense.exists_mem_open ((hopen C).inter (hopen D))
      ⟨z, hzC, hzD⟩
    exact Set.disjoint_left.mp (component_family_disjoint t hCD)
      ((hlabel C (k + 1)).mpr (hsub C hk.1)) ((hlabel D (k + 1)).mpr (hsub D hk.2))
  have hm (C : ComponentAt f u p t) : ν (A C) = crtMass f (C : Set (CRT f)) := by
    rw [← hmass C, (hspec C).2.2]
    apply measure_sdiff_null'
    exact measure_mono_null inter_subset_right (hatom (base C))
  have hfull : ν (⋃ C, A C) = 1 := by
    rw [measure_iUnion hd (fun C => (hopen C).measurableSet), tsum_congr hm, hsum]
  apply le_antisymm prob_le_one
  rw [← hfull]
  apply measure_mono
  intro z hz
  obtain ⟨C, hC⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨Φ C, hsub C hC⟩

section AlmostSurely

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/- The integer-horizon coverage argument used for Lemma 2.2 also gives full CRT mass.
Its upstream implementation is private. -/
open BGW.Fragmentation.BrownianCutDistanceLaw in
private theorem arcCount_eq_zero_iff_survives (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (a : I) (k : ℕ) (s : ℝ) :
    arcCount f u p a (u k) s = 0 ↔
      Disjoint (RealTree.segment (Coding.projection (codedExcursion f) a)
        (crtMark f u (k + 1))) (cutSet f u p s) := by
  exact geomMeasure_arcStrip_eq_zero_iff _ _ _ _ _ _ _

open BGW.Fragmentation.BrownianCutDistanceLaw in
private theorem ae_integer_survivors (hP : IsBrownianCutRainSource P e v points ξ) (n : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ z ∂crtMass (e ω), ∃ k : ℕ,
      Disjoint (RealTree.segment z (crtMark (e ω) (v ω) (k + 1)))
        (cutSet (e ω) (v ω) (points ω) n) := by
  let G (z : Ω × I) := ∃ k : ℕ,
    arcCount (e z.1) (v z.1) (points z.1) z.2 (v z.1 k) (n : ℝ) = 0
  have hG : MeasurableSet {z | G z} := by
    simp only [G, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun
        (measurable_arcCount (hP.measurable_excursion.comp measurable_fst)
          (hP.measurable_times.comp measurable_fst)
          (fun q => (hP.measurable_points q).comp measurable_fst)
          measurable_snd ((measurable_pi_apply k).comp
            (hP.measurable_times.comp measurable_fst)) measurable_const) measurable_const
  have hsections : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ a ∂(volume : Measure I), G (ω, a) := by
    apply (Measure.ae_ae_comm hG).2
    refine ae_of_all _ fun a => ?_
    filter_upwards [ae_probe_survivors hP (a := fun _ => a) measurable_const] with ω hω
    obtain ⟨k, -, hk⟩ := hω n 1 zero_lt_one
    exact ⟨k, (arcCount_eq_zero_iff_survives _ _ _ _ _ _).mpr hk⟩
  filter_upwards [hsections] with ω hω
  let g := codedExcursion (e ω)
  let A (z : CRT (e ω)) := ∃ k : ℕ,
    Disjoint (RealTree.segment z (crtMark (e ω) (v ω) (k + 1)))
      (cutSet (e ω) (v ω) (points ω) n)
  have hA : MeasurableSet {z | A z} := by
    simp only [A, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    simp_rw [RealTree.segment_comm _ (crtMark (e ω) (v ω) (k + 1))]
    exact measurableSet_geomArcSurvivors (Coding.fourPoint g)
      (fun a b => (Coding.isRealTree g a b).1) (codedMarks (e ω) (v ω))
      (points ω) _ _
  change ∀ᵐ z ∂(volume : Measure I).map (Coding.projection g), A z
  apply (ae_map_iff (Coding.measurable_projection g).aemeasurable hA).2
  filter_upwards [hω] with a ha
  obtain ⟨k, hk⟩ := ha
  exact ⟨k, (arcCount_eq_zero_iff_survives _ _ _ _ _ _).mp hk⟩

/-- Almost surely, at every nonnegative time, the positive-mass components are countable,
their union has full CRT mass, and both the component sum and its ranked version equal one. -/
theorem ae_crt_mass_conservation (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
      Countable (ComponentAt (e ω) (v ω) (points ω) t) ∧
      crtMass (e ω) (⋃ C : ComponentAt (e ω) (v ω) (points ω) t, (C : Set (CRT (e ω)))) = 1 ∧
      (∑' C : ComponentAt (e ω) (v ω) (points ω) t, crtMass (e ω) (C : Set (CRT (e ω)))) = 1 ∧
      (∑' k, componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) k) = 1 := by
  filter_upwards [ae_all_iff.mpr (ae_integer_survivors hP), ae_arcGood hP,
    CutTreeClock.ae_brownianCutMass_pos hP] with ω hs ha hpos t ht
  classical
  let f := e ω
  let u := v ω
  let p := points ω
  let labelComponent (k : ℕ) : ComponentAt f u p t :=
    ⟨connectedComponentIn (cutSet f u p t)ᶜ (crtMark f u (k + 1)), connectedComponentIn_mem_componentsOf ha k t,
      crtMass_component_pos_of_posM hpos k ht⟩
  let A : Set (CRT f) := ⋃ C : ComponentAt f u p t, (C : Set (CRT f))
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hcover : ∀ᵐ z ∂crtMass f, ∃ k, z ∈ (labelComponent k : Set (CRT f)) := by
    filter_upwards [hs n] with z hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k, ?_⟩
    apply (mem_fullComponent_iff_disjoint_segment (Coding.fourPoint (codedExcursion f))
      (fun a b => (Coding.isRealTree (codedExcursion f) a b).1) (cutSet f u p) t (crtMark f u (k + 1)) z).mpr
    rw [RealTree.segment_comm]
    exact hk.mono_right (cutSet_mono f u p hn)
  have hcount : Countable (ComponentAt f u p t) := by
    apply Function.Surjective.countable (f := labelComponent)
    intro C
    by_contra hC
    apply C.2.2.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hcover] with z hz hzC
    obtain ⟨k, hk⟩ := hz
    exact hC ⟨k, Subtype.ext <| by
      exact (connectedComponentIn_eq_of_mem_componentsOf (labelComponent k).2.1 hk).symm.trans
        (connectedComponentIn_eq_of_mem_componentsOf C.2.1 hzC)⟩
  have hm (C : ComponentAt f u p t) : MeasurableSet (C : Set (CRT f)) :=
    measurableSet_component C.2.1
  have hA : crtMass f A = 1 := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hm)).mp
    filter_upwards [hcover] with z hz
    obtain ⟨k, hk⟩ := hz
    exact mem_iUnion.mpr ⟨labelComponent k, hk⟩
  have hsum : ∑' C : ComponentAt f u p t, crtMass f (C : Set (CRT f)) = 1 :=
    (measure_iUnion (component_family_disjoint t) hm).symm.trans hA
  exact ⟨hcount, hA, hsum, ranked_total_of_component_total t hsum⟩

/-- The cut-tree sides of every positive clock level carry full mass. -/
theorem ae_cutTree_side_union_mass_one (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t →
      Countable (SideAt (e ω) (v ω) (points ω) t) ∧
      ((routedCutTree (e ω) (v ω) (points ω)).ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
        (⋃ C : SideAt (e ω) (v ω) (points ω) t,
          (C : Set (CutTreeCarrier (e ω) (v ω) (points ω)))) = 1 := by
  filter_upwards [ae_crt_mass_conservation hP, ae_components_bijection hP,
    CutUniqueness.ae_bridgeData hP, ae_cutTree_noAtoms hP]
    with ω hcrt hbij hb hatom t ht
  obtain ⟨hcount, _, hsum, _⟩ := hcrt t ht.le
  obtain ⟨Φ, hmass, hlabel⟩ := hbij t ht
  exact ⟨Φ.surjective.countable, side_union_mass_one hb t hatom hcount hsum Φ hmass hlabel⟩

/-- Almost surely, simultaneously at all nonnegative finite times, the points whose
cut-tree clock has reached at most that time have zero mass. -/
theorem ae_cutTree_clock_sublevel_mass_zero (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
      let T := routedCutTree (e ω) (v ω) (points ω)
      (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
        {z | T.τ z ≤ ENNReal.ofReal t} = 0 := by
  filter_upwards [ae_cutTree_side_union_mass_one hP, CutUniqueness.ae_bridgeData hP]
    with ω hfull hb t ht
  let f := e ω
  let u := v ω
  let p := points ω
  let μ : Measure (CutTreeCarrier f u p) := (routedCutTree f u p).ν
  let B : Set (CutTreeCarrier f u p) := ⋃ C : SideAt f u p (t + 1), (C : Set _)
  obtain ⟨hcount, hfullB⟩ := hfull (t + 1) (by linarith)
  have hB : MeasurableSet B := by
    apply MeasurableSet.iUnion
    intro C
    obtain ⟨x, y, _, hxy, hC⟩ := C.2
    rw [hC]
    exact (side_closed hb.tree hxy).measurableSet
  have hnull : μ Bᶜ = 0 := by
    change μ B = 1 at hfullB
    rw [measure_compl hB (measure_ne_top _ _), hfullB, measure_univ,
      tsub_self]
  refine measure_mono_null ?_ hnull
  intro z hz
  change (routedCutTree f u p).τ z ≤ ENNReal.ofReal t at hz
  intro hzB
  obtain ⟨C, hC⟩ := mem_iUnion.mp hzB
  obtain ⟨x, y, hx, hxy, hEq⟩ := C.2
  rw [hEq] at hC
  have hle := hb.clock_mono x z (side_subset_descendants hb.tree hxy.1 hC)
  rw [hx] at hle
  have hlt : ENNReal.ofReal t < ENNReal.ofReal (t + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact hlt.not_ge (hle.trans hz)

/-- Almost surely, the cut-tree clock is infinite at almost every point for its mass measure. -/
theorem ae_cutTree_clock_eq_top_ae (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let tree := routedCutTree (e ω) (v ω) (points ω)
      ∀ᵐ z ∂(tree.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))), tree.τ z = ⊤ := by
  filter_upwards [ae_cutTree_clock_sublevel_mass_zero hP] with ω hzero
  let tree := routedCutTree (e ω) (v ω) (points ω)
  have hn : ∀ n : ℕ, ∀ᵐ z ∂(tree.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))),
      ¬ tree.τ z ≤ ENNReal.ofReal (n : ℝ) :=
    fun n => measure_eq_zero_iff_ae_notMem.mp (hzero n (Nat.cast_nonneg n))
  filter_upwards [ae_all_iff.mpr hn] with z hz
  by_contra hfin
  obtain ⟨n, hn⟩ := exists_nat_ge (tree.τ z).toReal
  exact hz n ((ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal hn))

end AlmostSurely

end AdditiveCoalescentCoupling.CutConservation
