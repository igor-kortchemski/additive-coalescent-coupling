module

public import AdditiveCoalescentCoupling.Nodes.CutTreeClock
public import AdditiveCoalescentCoupling.Nodes.FrozenRainLaw
public import AdditiveCoalescentCoupling.Nodes.CutTreeMass
public import Mathlib.Probability.StrongLaw

/-! # Almost-sure laws for the positive-label cut-tree clock -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling.CutTreeClock

open CutTreeGeometry BrownianCutDistanceLaw

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem ae_coding_distinct (i j : ℕ) (hij : i ≠ j) :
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

/-- Distinct positive indices give distinct leaves of the routed cut tree almost surely. -/
theorem ae_cutTree_positive_labels_distinct (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      cutLabel (e ω) (v ω) (points ω) (i + 1) ≠
        cutLabel (e ω) (v ω) (points ω) (j + 1) := by
  have h : ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      0 < brownianCutDistanceArray (e ω) (v ω) (points ω) (some (i + 1)) (some (j + 1)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ hne => (hne hij).elim
    · apply Eventually.mono _ (fun _ h _ => h)
      apply ae_of_ae_coding (measurableSet_lt measurable_const
        ((measurable_pi_apply (some (j + 1))).comp (measurable_pi_apply (some (i + 1))))) hP
      filter_upwards [ae_coding_distinct (i + 1) (j + 1) (by omega)] with z hz
      change 0 < codingArray z (some (i + 1)) (some (j + 1))
      rw [codingArray_eq_dist_codingMark]
      exact dist_pos.mpr hz
  filter_upwards [h, ae_brownianCutTree_reconstructionGood hP] with ω hω hgood i j hij
  apply dist_pos.mp
  rw [dist_cutLabel _ _ _ hgood.1.choose]
  exact hω i j hij

/-- First separation is finite for every pair of distinct positive indices almost surely. -/
theorem ae_positive_separation_ne_top (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i k : ℕ, 1 ≤ i → 1 ≤ k → k ≠ i →
      separation (e ω) (v ω) (points ω) i k ≠ ⊤ := by
  have hlaw := hP.independent_excursion_times.map_prod_eq_prod_map_map
    hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable
  have hcoord : (P : Measure Ω).map (fun ω => (e ω, v ω)) =
      brownianMarkCoordinatesLaw.toMeasure := by
    rw [hlaw, hP.excursion_law, hP.time_law]
    rfl
  have h : ∀ a b : ℕ, ∀ᵐ ω ∂(P : Measure Ω), a ≠ b →
      separation (e ω) (v ω) (points ω) (a + 1) (b + 1) ≠ ⊤ := by
    intro a b
    by_cases hab : a = b
    · exact ae_of_all _ fun _ hne => (hne hab).elim
    have hne := ae_of_ae_map (hP.measurable_excursion.prodMk hP.measurable_times).aemeasurable
      (by rw [hcoord]; exact ae_coding_distinct a b hab)
    filter_upwards [hne, ae_probe_eventually_hit hP
      (a := fun w => w.2 a) (b := fun w => w.2 b)
      ((measurable_pi_apply a).comp measurable_snd)
      ((measurable_pi_apply b).comp measurable_snd),
      ae_brownianFirstSeparation_le_iff hP] with ω hω hhit hiff _
    obtain ⟨n, x, hx, hx'⟩ := hhit hω
    have hn := (hiff (a + 1) (b + 1) (n : ℝ≥0)).2 (fun hd =>
      Set.disjoint_left.mp hd hx (by simpa only [NNReal.coe_natCast] using hx'))
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hn
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with ω hω i k hi hk hik
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact hω a b (by omega)

omit [StandardBorelSpace Ω] in
private theorem ae_dense_tail_times (hP : IsBrownianCutRainSource P e v points ξ) (a : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), DenseRange (fun k : ℕ => v ω (a + 1 + k)) := by
  let U : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  have hd : ∀ᵐ u ∂U, DenseRange u := ae_denseRange_uniform
  have hm : Measurable (fun ω k => v ω (a + 1 + k)) :=
    measurable_pi_iff.mpr fun k => (measurable_pi_apply _).comp hP.measurable_times
  apply ae_of_ae_map hm.aemeasurable
  have hshift : (P : Measure Ω).map (fun ω (k : ℕ) => v ω (a + 1 + k)) = U := by
    change (P : Measure Ω).map ((fun (u : ℕ → I) (k : ℕ) => u (a + 1 + k)) ∘ v) = U
    rw [← Measure.map_map (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
      hP.measurable_times, hP.time_law]
    exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_left_cancel h)
  rwa [hshift]

private theorem ae_positive_survives_with_other (hP : IsBrownianCutRainSource P e v points ξ)
    (a n : ℕ) : ∀ᵐ ω ∂(P : Measure Ω), ∃ k : ℕ, a + 1 < k ∧
      ENNReal.ofReal (n : ℝ) < separation (e ω) (v ω) (points ω) (a + 1) k := by
  classical
  let A : MarkInput → I := fun w => w.2 a
  let shift (u : ℕ → I) (k : ℕ) := u (a + 1 + k)
  let W : Ω → MarkInput := fun ω => (e ω, v ω)
  -- Search for a nearby mark in a tail that excludes the target index.
  let near (m : ℕ) (w : MarkInput) (k : ℕ) :=
    ArcEvent.codedDist w (A w) (shift w.2 k) < ArcEvent.nearRadius m
  have hnear (m k : ℕ) : MeasurableSet {w | near m w k} :=
    measurableSet_lt (ArcEvent.continuous_codedDist_three.measurable.comp
      (measurable_id.prodMk (((measurable_pi_apply a).comp measurable_snd).prodMk
        ((measurable_pi_apply (a + 1 + k)).comp measurable_snd)))) measurable_const
  let test (m : ℕ) (w : MarkInput) (k : ℕ) :=
    near m w k ∨ (k = 0 ∧ ¬ ∃ l, near m w l)
  have he (m : ℕ) (w : MarkInput) : ∃ k, test m w k := by
    by_cases h : ∃ k, near m w k
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  let J (m : ℕ) (w : MarkInput) := Nat.find (he m w)
  have ht (m k : ℕ) : MeasurableSet {w | test m w k} := by
    have hu : MeasurableSet {w | ∃ l, near m w l} := by
      simpa only [Set.ofPred_exists] using MeasurableSet.iUnion (hnear m)
    have h : {w | test m w k} =
        {w | near m w k} ∪ ({w : MarkInput | k = 0} ∩ {w | ∃ l, near m w l}ᶜ) := by
      ext w
      rfl
    rw [h]
    exact (hnear m k).union ((MeasurableSet.const _).inter hu.compl)
  have hJ (m : ℕ) : Measurable (J m) := by
    apply measurable_to_countable'
    intro k
    change MeasurableSet {w | J m w = k}
    have h : {w | J m w = k} =
        {w | test m w k} ∩ ⋂ l : Fin k, {w | test m w l.val}ᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      change Nat.find (he m w) = k ↔ _
      rw [Nat.find_eq_iff]
      exact ⟨fun ⟨hk, hl⟩ => ⟨hk, fun l => hl l l.isLt⟩,
        fun ⟨hk, hl⟩ => ⟨hk, fun l hlt => hl ⟨l, hlt⟩⟩⟩
    rw [h]
    exact (ht m k).inter (MeasurableSet.iInter fun l => (ht m l.val).compl)
  let B (m : ℕ) (w : MarkInput) := shift w.2 (J m w)
  have hB (m : ℕ) : Measurable (B m) :=
    (measurable_from_prod_countable_right
      (f := fun z : ℕ × (ℕ → I) => shift z.2 z.1)
      (fun k => measurable_pi_apply (a + 1 + k))).comp ((hJ m).prodMk measurable_snd)
  have hW : Measurable W := hP.measurable_excursion.prodMk hP.measurable_times
  have hA : Measurable A := (measurable_pi_apply a).comp measurable_snd
  have hfibre (F : MarkInput → I) : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ᵐ ω' ∂BrownianCutDistanceLaw.sourceKernel P e v ω, F (W ω') = F (W ω) := by
    filter_upwards [MarkedPoissonCuts.ae_condExpKernel_comap_eq (P : Measure Ω)
      (Z := W) hW] with ω hω
    exact hω.mono fun _ h => congrArg F h
  let E (m : ℕ) := {ω | BrownianCutDistanceLaw.arcCount (e ω) (v ω) (points ω)
    (A (W ω)) (B m (W ω)) (n : ℝ) = 0}
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_eq_fun
    (BrownianCutDistanceLaw.measurable_arcCount hP.measurable_excursion hP.measurable_times
      hP.measurable_points (hA.comp hW) ((hB m).comp hW) measurable_const) measurable_const
  have hclose (m : ℕ) : ∀ᵐ ω ∂(P : Measure Ω), ArcEvent.codedDist (W ω)
      (A (W ω)) (B m (W ω)) < ArcEvent.nearRadius m := by
    filter_upwards [ae_dense_tail_times hP a] with ω hd
    have hproj := (Coding.projection_surjective (codedExcursion (e ω))).denseRange.comp hd
      (Coding.continuous_projection (codedExcursion (e ω)))
    obtain ⟨k, hk⟩ := hproj.exists_dist_lt (Coding.projection (codedExcursion (e ω))
      (A (W ω))) (show 0 < ArcEvent.nearRadius m by unfold ArcEvent.nearRadius; positivity)
    have hex : ∃ k, near m (W ω) k := ⟨k, by
      simpa only [near, W, shift, Function.comp_def, ArcEvent.codedDist, Coding.dist_projection] using hk⟩
    exact (Nat.find_spec (he m (W ω))).resolve_right (fun h => h.2 hex)
  have hlower (m : ℕ) :
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ArcEvent.nearRadius m)) ≤
        (P : Measure Ω) (⋃ m, E m) := by
    refine le_trans ?_ (measure_mono (subset_iUnion E m))
    have h := BrownianCutDistanceLaw.measure_arcCount_zero hP
      (hA.comp hW) ((hB m).comp hW) (hfibre A) (hfibre (B m)) (n : ℝ≥0)
    simp only [NNReal.coe_natCast] at h
    rw [show (P : Measure Ω) (E m) = _ from h]
    calc
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ArcEvent.nearRadius m)) =
          ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (-(n : ℝ) * ArcEvent.nearRadius m)) ∂(P : Measure Ω) := by
            simp
      _ ≤ _ := ?_
    apply lintegral_mono_ae
    filter_upwards [hclose m] with ω hw
    apply ENNReal.ofReal_le_ofReal
    rw [Coding.dist_projection]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw.le (neg_nonpos.mpr (Nat.cast_nonneg n)))
  have hlim : Tendsto (fun m => ENNReal.ofReal (Real.exp (-(n : ℝ) * ArcEvent.nearRadius m)))
      atTop (𝓝 1) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-(n : ℝ))
    have h1 : Tendsto (fun m => -(n : ℝ) * ArcEvent.nearRadius m) atTop (𝓝 0) := by
      simpa only [mul_zero, ArcEvent.nearRadius] using h0
    simpa only [Function.comp_def, Real.exp_zero, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h1)
  have hAlmost : ∀ᵐ ω ∂(P : Measure Ω), ω ∈ ⋃ m, E m :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hE)).2
      (le_antisymm prob_le_one (le_of_tendsto' hlim hlower))
  filter_upwards [hAlmost, ae_brownianFirstSeparation_le_iff hP] with ω hω hiff
  obtain ⟨m, hm⟩ := mem_iUnion.mp hω
  let k := a + 1 + J m (W ω) + 1
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  have hd : Disjoint (RealTree.segment (crtMark (e ω) (v ω) (a + 1))
      (crtMark (e ω) (v ω) k)) (cutSet (e ω) (v ω) (points ω) n) := by
    apply (geomMeasure_arcStrip_eq_zero_iff _ _ _ _ _ _ _).mp
    exact hm
  have hh := (hiff (a + 1) k (n : ℝ≥0)).not
  push Not at hh
  simpa only [NNReal.coe_natCast, ENNReal.ofReal_natCast, ENNReal.coe_natCast, separation] using hh.mpr
    (by simpa only [NNReal.coe_natCast] using hd)

/-- Every positive mark has positive component mass at every finite nonnegative horizon,
almost surely. -/
theorem ae_brownianCutMass_pos (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r →
      0 < brownianCutMass (e ω) (v ω) (points ω) i r := by
  have hs := ae_all_iff.mpr (fun a => ae_all_iff.mpr (ae_positive_survives_with_other hP a))
  filter_upwards [hs, ae_cutTree_positive_labels_distinct hP,
    ae_brownianCutTree_reconstructionGood hP] with ω hsω hdist hgood i hi r hr
  let f := e ω
  let u := v ω
  let p := points ω
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨n, hn⟩ := exists_nat_ge r
  obtain ⟨k, hk, hsep⟩ := hsω a n
  by_contra hnpos
  have hzero : brownianCutMass f u p (a + 1) r = 0 :=
    le_antisymm (not_lt.mp hnpos) (brownianCutMass_nonneg f u p _ _)
  have hzero_n : brownianCutMass f u p (a + 1) n = 0 := by
    apply le_antisymm _ (brownianCutMass_nonneg f u p _ _)
    exact (brownianCutMass_antitone f u p _ hr (Nat.cast_nonneg n) hn).trans hzero.le
  have hzero_k : brownianCutMass f u p k n = 0 := by
    rw [← brownianCutMass_eq_of_lt_firstSeparation f u p (Nat.cast_nonneg n) hsep, hzero_n]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply hdist a b (by omega)
  apply dist_eq_zero.mp
  rw [dist_cutLabel _ _ _ hgood.1.choose]
  change (∫ s in {s : ℝ | 0 ≤ s ∧ separation f u p (a + 1) (b + 1) ≤ ENNReal.ofReal s},
    brownianCutMass f u p (a + 1) s + brownianCutMass f u p (b + 1) s) = 0
  have hset : MeasurableSet {s : ℝ | 0 ≤ s ∧
      separation f u p (a + 1) (b + 1) ≤ ENNReal.ofReal s} :=
    measurableSet_Ici.inter (measurableSet_le measurable_const measurable_id.ennreal_ofReal)
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hset] with s h
  obtain ⟨hs, hle⟩ := h
  have hns : (n : ℝ) ≤ s :=
    (ENNReal.ofReal_le_ofReal_iff hs).mp (hsep.le.trans hle)
  have hz (j : ℕ) (hj : brownianCutMass f u p j n = 0) : brownianCutMass f u p j s = 0 :=
    le_antisymm ((brownianCutMass_antitone f u p j (Nat.cast_nonneg n) hs hns).trans hj.le)
      (brownianCutMass_nonneg f u p _ _)
  simp only [hz _ hzero_n, hz _ hzero_k, add_zero, Pi.zero_apply]

private noncomputable def prefixAverage (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, x j

private theorem ae_prefixAverage_indicator (S : Set I) (hS : MeasurableSet S) :
    ∀ᵐ u ∂(probeLaw : Measure (ℕ → I)),
      Tendsto (prefixAverage (fun j => S.indicator (fun _ => (1 : ℝ)) (u j))) atTop
        (𝓝 ((volume : Measure I).real S)) := by
  let V : Measure I := volume
  let F : I → ℝ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => V) (X := fun _ x => F x) (fun _ => hF)
  have hlaw (j : ℕ) : IdentDistrib (fun u : ℕ → I => F (u j))
      (fun u : ℕ → I => F (u 0)) probeLaw probeLaw := by
    refine ⟨(hF.comp (measurable_pi_apply j)).aemeasurable,
      (hF.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change (Measure.infinitePi (fun _ : ℕ => V)).map (F ∘ fun u => u j) =
      (Measure.infinitePi (fun _ : ℕ => V)).map (F ∘ fun u => u 0)
    rw [← Measure.map_map hF (measurable_pi_apply j),
      ← Measure.map_map hF (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hpres : MeasurePreserving (fun u : ℕ → I => u 0) probeLaw V :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  have hInt : Integrable F V := (integrable_const (1 : ℝ)).indicator hS
  have hMean : (∫ u : ℕ → I, F (u 0) ∂probeLaw) = V.real S := by
    rw [← integral_map hpres.measurable.aemeasurable (by rw [hpres.map_eq]; exact hF.aestronglyMeasurable),
      hpres.map_eq]
    simp [F, integral_indicator hS, smul_eq_mul]
  unfold prefixAverage
  simpa only [hMean, smul_eq_mul, F, V] using
    strong_law_ae (fun j (u : ℕ → I) => F (u j)) (hpres.integrable_comp_of_integrable hInt)
      (fun _ _ h => hind.indepFun h) hlaw

private theorem map_eval_tail (a : ℕ) :
    (probeLaw : Measure (ℕ → I)).map (fun u => (u a, fun j : ℕ => u (a + 1 + j))) =
      (volume : Measure I).prod probeLaw := by
  let V : Measure I := volume
  let S : Set ℕ := {a}
  let T : Set ℕ := Set.Ioi a
  let hDisj : Disjoint S T := Set.disjoint_left.mpr (by simp [S, T])
  have hind := (iIndepFun_infinitePi (P := fun _ : ℕ => V) (X := fun _ x => x)
    (fun _ => measurable_id)).indepFun_set S T hDisj (fun j => measurable_pi_apply j)
  let aS : S := ⟨a, rfl⟩
  let jT (j : ℕ) : T := ⟨a + 1 + j, by change a < a + 1 + j; omega⟩
  have hleft : Measurable (fun x : S → I => x aS) := measurable_pi_apply _
  have hright : Measurable (fun x : T → I => fun j => x (jT j)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have h := (hind.comp hleft hright).map_prod_eq_prod_map_map
    (measurable_pi_apply (X := fun _ : ℕ => I) a).aemeasurable
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (X := fun _ : ℕ => I) (a + 1 + j)).aemeasurable
  change (Measure.infinitePi (fun _ : ℕ => V)).map (fun u => (u a, fun j : ℕ => u (a + 1 + j))) =
    ((Measure.infinitePi (fun _ : ℕ => V)).map (fun u => u a)).prod
      ((Measure.infinitePi (fun _ : ℕ => V)).map (fun (u : ℕ → I) (j : ℕ) => u (a + 1 + j))) at h
  change (Measure.infinitePi (fun _ : ℕ => V)).map _ = V.prod (Measure.infinitePi (fun _ : ℕ => V))
  rw [h, Measure.infinitePi_map_eval,
    Measure.map_infinitePi_infinitePi_of_inj (f := fun j : ℕ => a + 1 + j)
      (fun _ _ h => Nat.add_left_cancel h)]

private abbrev RainInput := C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab)

private def survives (z : RainInput) (a b : I) (s : ℝ) : Prop :=
  arcCount z.1 z.2.1 z.2.2 a b s = 0

private theorem measurableSet_survives {Y : Type*} [MeasurableSpace Y]
    {z : Y → RainInput} {a b : Y → I} {s : Y → ℝ}
    (hz : Measurable z) (ha : Measurable a) (hb : Measurable b) (hs : Measurable s) :
    MeasurableSet {y | survives (z y) (a y) (b y) (s y)} :=
  measurableSet_eq_fun
    (measurable_arcCount hz.fst hz.snd.fst (fun q => (measurable_pi_apply q).comp hz.snd.snd)
      ha hb hs) measurable_const

private noncomputable def survivalMass (z : RainInput) (a : I) (s : ℝ) : ℝ :=
  (volume : Measure I).real {b | survives z a b s}

private theorem measurable_survivalMass {Y : Type*} [MeasurableSpace Y]
    {z : Y → RainInput} {a : Y → I} {s : Y → ℝ}
    (hz : Measurable z) (ha : Measurable a) (hs : Measurable s) :
    Measurable (fun y => survivalMass (z y) (a y) (s y)) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure I))
    (measurableSet_survives (hz.comp measurable_fst) (ha.comp measurable_fst)
      measurable_snd (hs.comp measurable_fst))).ennreal_toReal

private noncomputable def survivalAverage (z : RainInput) (u : ℕ → I)
    (a : I) (s : ℝ) : ℕ → ℝ := by
  classical
  exact prefixAverage (fun j => if survives z a (u j) s then 1 else 0)

private theorem measurable_survivalAverage {Y : Type*} [MeasurableSpace Y]
    {z : Y → RainInput} {u : Y → ℕ → I} {a : Y → I} {s : Y → ℝ}
    (hz : Measurable z) (hu : Measurable u) (ha : Measurable a) (hs : Measurable s) (n : ℕ) :
    Measurable (fun y => survivalAverage (z y) (u y) (a y) (s y) n) := by
  classical
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_survives hz ha ((measurable_pi_apply j).comp hu) hs)
      measurable_const measurable_const)

private theorem prefixAverage_mono {x y : ℕ → ℝ} (h : x ≤ y) (n : ℕ) :
    prefixAverage x n ≤ prefixAverage y n :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) (by positivity)

private def UniformAverage {α : Type*} (F : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, |F n q - g q| < ε

private theorem UniformAverage.tendsto {α : Type*} {F : ℕ → α → ℝ} {g : α → ℝ}
    (h : UniformAverage F g) (q : α) : Tendsto (fun n => F n q) atTop (𝓝 (g q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  simpa only [Real.dist_eq] using (h ε hε).mono fun _ hn => hn q

private theorem UniformAverage.sub {α : Type*} {F G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : UniformAverage F f) (hG : UniformAverage G g) :
    UniformAverage (fun n q => F n q - G n q) (fun q => f q - g q) := by
  intro ε hε
  filter_upwards [hF (ε / 2) (by positivity), hG (ε / 2) (by positivity)] with n hn hm q
  specialize hn q
  specialize hm q
  rw [abs_lt] at hn hm ⊢
  constructor <;> linarith

private theorem UniformAverage.add {α : Type*} {F G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : UniformAverage F f) (hG : UniformAverage G g) :
    UniformAverage (fun n q => F n q + G n q) (fun q => f q + g q) := by
  intro ε hε
  filter_upwards [hF (ε / 2) (by positivity), hG (ε / 2) (by positivity)] with n hn hm q
  specialize hn q
  specialize hm q
  rw [abs_lt] at hn hm ⊢
  constructor <;> linarith

private theorem measurableSet_uniformAverage {α β : Type*} [Countable α] [MeasurableSpace β]
    {F : β → ℕ → α → ℝ} {g : β → α → ℝ}
    (hF : ∀ n q, Measurable (fun z => F z n q)) (hg : ∀ q, Measurable (fun z => g z q)) :
    MeasurableSet {z | UniformAverage (F z) (g z)} := by
  have he (z : β) : UniformAverage (F z) (g z) ↔
      ∀ ε : {q : ℚ // 0 < q}, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q,
        |F z n q - g z q| < (ε.val : ℝ) := by
    constructor
    · intro h ε
      exact eventually_atTop.mp (h ε.val (by exact_mod_cast ε.property))
    · intro h ε hε
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hε
      have hh := eventually_atTop.mpr (h ⟨r, by exact_mod_cast hr⟩)
      exact hh.mono fun _ hn q => (hn q).trans hr'
  simp only [he, Set.ofPred_forall, Set.ofPred_exists]
  exact MeasurableSet.iInter fun ε => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun q =>
        measurableSet_lt (continuous_abs.measurable.comp ((hF n q).sub (hg q))) measurable_const

private theorem ae_uniformPrefixAverage_indicator {α : Type*} [Countable α] [LinearOrder α]
    (S : α → Set I) (hS : ∀ q, MeasurableSet (S q)) (hanti : Antitone S) :
    ∀ᵐ u ∂(probeLaw : Measure (ℕ → I)),
      UniformAverage (fun n q => prefixAverage (fun j => (S q).indicator (fun _ => 1) (u j)) n)
        (fun q => (volume : Measure I).real (S q)) := by
  classical
  let V : Measure I := volume
  let Bin (d k : ℕ) := {q : α // V.real (S q) ∈ Icc ((k : ℝ) / d) ((k + 1 : ℝ) / d)}
  let Lower (d k : ℕ) := ⋂ q : Bin d k, S q.1
  let Upper (d k : ℕ) := ⋃ q : Bin d k, S q.1
  have hLower (d k : ℕ) : MeasurableSet (Lower d k) :=
    MeasurableSet.iInter fun q => hS q.1
  have hUpper (d k : ℕ) : MeasurableSet (Upper d k) :=
    MeasurableSet.iUnion fun q => hS q.1
  have hmass (d k : ℕ) (hd : 0 < d) (q : Bin d k) :
      (k : ℝ) / d ≤ V.real (Lower d k) ∧ V.real (Upper d k) ≤ (k + 1 : ℝ) / d := by
    let P (q : Bin d k) := S q.1
    have hu : Directed (· ⊆ ·) P := fun i j =>
      (le_total i.1 j.1).elim (fun h => ⟨i, Subset.rfl, hanti h⟩)
        (fun h => ⟨j, hanti h, Subset.rfl⟩)
    have hl : Directed (· ⊇ ·) P := fun i j =>
      (le_total i.1 j.1).elim (fun h => ⟨j, hanti h, Subset.rfl⟩)
        (fun h => ⟨i, Subset.rfl, hanti h⟩)
    have hne : ∃ q, V (P q) ≠ ⊤ := ⟨q, measure_ne_top _ _⟩
    constructor
    · apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top V _)).1
      change ENNReal.ofReal ((k : ℝ) / d) ≤ V (⋂ q, P q)
      rw [Directed.measure_iInter (μ := V) (s := P) (fun q => (hS q.1).nullMeasurableSet) hl hne]
      exact le_iInf fun q => ENNReal.ofReal_le_of_le_toReal q.property.1
    · apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top V _) (by positivity)).1
      change V (⋃ q, P q) ≤ ENNReal.ofReal ((k + 1 : ℝ) / d)
      rw [hu.measure_iUnion (μ := V)]
      exact iSup_le fun q => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top V _) (by positivity)).2
        q.property.2
  filter_upwards [ae_all_iff.mpr (fun d : ℕ => ae_all_iff.mpr fun k : ℕ =>
    ae_prefixAverage_indicator (Lower d k) (hLower d k)),
    ae_all_iff.mpr (fun d : ℕ => ae_all_iff.mpr fun k : ℕ =>
    ae_prefixAverage_indicator (Upper d k) (hUpper d k))] with u hu hl ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / ε)
  have hd0 : 0 < (d : ℝ) := lt_trans (by positivity) hd
  have hδ : 1 / (d : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hd0).2
    have hh := (div_lt_iff₀ hε).1 hd
    linarith
  have hlow (k : Fin (d + 1)) := Metric.tendsto_nhds.1 (hu d k.val) (ε / 2) (by positivity)
  have hupp (k : Fin (d + 1)) := Metric.tendsto_nhds.1 (hl d k.val) (ε / 2) (by positivity)
  filter_upwards [eventually_all.2 hlow, eventually_all.2 hupp]
    with n hnlo hnhi q
  let m := V.real (S q)
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hm1 : m ≤ 1 := by exact (measureReal_mono (subset_univ _)).trans (by simp [V])
  let k := ⌊m * d⌋₊
  have hk : (k : ℝ) ≤ m * d := Nat.floor_le (by positivity)
  have hk' : m * d < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkd : k ≤ d := by exact_mod_cast hk.trans (mul_le_of_le_one_left hd0.le hm1)
  let q' : Bin d k := ⟨q, ⟨(div_le_iff₀ hd0).2 hk, (le_div_iff₀ hd0).2 hk'.le⟩⟩
  let k' : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hkd⟩
  have h1 := hnlo k'
  have h2 := hnhi k'
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hd' : 0 < d := by exact_mod_cast hd0
  obtain ⟨hmlo, hmhi⟩ := hmass d k hd' q'
  have hsub₁ : Lower d k ⊆ S q := iInter_subset (fun j : Bin d k => S j.1) q'
  have hsub₂ : S q ⊆ Upper d k := subset_iUnion (fun j : Bin d k => S j.1) q'
  have hind {A B : Set I} (hAB : A ⊆ B) (b : I) :
      A.indicator (fun _ => (1 : ℝ)) b ≤ B.indicator (fun _ => (1 : ℝ)) b := by
    by_cases h : b ∈ A
    · simp [h, hAB h]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hle₁ := prefixAverage_mono (fun j => hind hsub₁ (u j)) n
  have hle₂ := prefixAverage_mono (fun j => hind hsub₂ (u j)) n
  have hb₁ := q'.property.1
  have hb₂ := q'.property.2
  change (k : ℝ) / d ≤ m at hb₁
  change m ≤ (k + 1 : ℝ) / d at hb₂
  dsimp only [k'] at h1 h2
  rw [abs_lt]
  change -(ε) < _ - m ∧ _ - m < ε
  rw [add_div, one_div] at hmhi hb₂
  rw [one_div] at hδ
  dsimp only [V] at hmlo hmhi
  constructor <;> linarith [h1.1, h2.2]

private theorem uniformAverage_of_tail {α : Type*} (x : ℕ → α → ℝ) (d : ℕ) {g : α → ℝ}
    (hx : ∀ j q, 0 ≤ x j q ∧ x j q ≤ 1)
    (h : UniformAverage (fun n q => prefixAverage (fun j => x (d + j) q) n) g) :
    UniformAverage (fun n q => prefixAverage (fun j => x j q) n) g := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * d) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (d : ℝ)
  filter_upwards [h (ε / 2) (by positivity), hlim.eventually (Iio_mem_nhds (half_pos hε))]
    with n hn hn' q
  specialize hn q
  have hdiff : |prefixAverage (fun j => x j q) n -
      prefixAverage (fun j => x (d + j) q) n| ≤ (n : ℝ)⁻¹ * d := by
    have hsum (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range d, x (k + j) q ∧
        ∑ j ∈ Finset.range d, x (k + j) q ≤ d :=
      ⟨Finset.sum_nonneg fun j _ => (hx (k + j) q).1, by
        simpa using Finset.sum_le_sum (s := Finset.range d) (fun j _ => (hx (k + j) q).2)⟩
    have he : (∑ j ∈ Finset.range n, x j q) - ∑ j ∈ Finset.range n, x (d + j) q =
        (∑ j ∈ Finset.range d, x j q) - ∑ j ∈ Finset.range d, x (n + j) q := by
      have hh := Finset.sum_range_add (fun j => x j q) n d
      rw [Nat.add_comm n d, Finset.sum_range_add] at hh
      linarith
    simp only [prefixAverage, ← mul_sub, he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    have h0 := hsum 0
    simp only [zero_add] at h0
    constructor <;> linarith [(hsum n).1, (hsum n).2, h0.1, h0.2]
  rw [abs_le] at hdiff
  rw [abs_lt] at hn ⊢
  change (n : ℝ)⁻¹ * d < ε / 2 at hn'
  constructor <;> linarith [hdiff.1, hdiff.2, hn.1, hn.2]

private theorem survives_antitone (z : RainInput) (a : I) :
    Antitone (fun s : ℝ => {b | survives z a b s}) := by
  intro s t hst b hb
  have hle : arcCount z.1 z.2.1 z.2.2 a b s ≤ arcCount z.1 z.2.1 z.2.2 a b t := by
    unfold arcCount
    exact measure_mono (fun _ hp => ⟨hp.1.trans hst, hp.2⟩)
  change arcCount z.1 z.2.1 z.2.2 a b s = 0
  exact le_antisymm (hle.trans_eq hb) bot_le

private theorem ae_fresh_uniformSurvivalAverage (z : RainInput) (b : I)
    (time : ℚ → ℝ) (htime : Monotone time) :
    ∀ᵐ w ∂(probeLaw : Measure (ℕ → I)),
      UniformAverage (fun n q => survivalAverage z w b (time q) n)
        (fun q => survivalMass z b (time q)) := by
  classical
  let S (q : ℚ) := {c | survives z b c (time q)}
  have hS (q : ℚ) : MeasurableSet (S q) :=
    measurableSet_survives measurable_const measurable_const measurable_id measurable_const
  have hanti : Antitone S := (survives_antitone z b).comp_monotone htime
  simpa only [survivalAverage, survivalMass, S, Set.indicator, Set.mem_ofPred_eq] using
    ae_uniformPrefixAverage_indicator S hS hanti

private theorem ae_frozen_uniformSurvivalAverage (f : C(I, ℝ)) (p : RainSlab → FiniteSlab)
    (a : ℕ) (time : ℚ → ℝ) (htime : Monotone time) :
    ∀ᵐ u ∂(probeLaw : Measure (ℕ → I)),
      UniformAverage (fun n q => survivalAverage (f, FrozenRainLaw.frozenTimes, p) u
        (u a) (time q) n) (fun q => survivalMass (f, FrozenRainLaw.frozenTimes, p) (u a) (time q)) := by
  classical
  let z : RainInput := (f, FrozenRainLaw.frozenTimes, p)
  let G (w : I × (ℕ → I)) := UniformAverage
    (fun n q => survivalAverage z w.2 w.1 (time q) n) (fun q => survivalMass z w.1 (time q))
  have hG : MeasurableSet {w | G w} :=
    measurableSet_uniformAverage (fun n _ => measurable_survivalAverage measurable_const
      measurable_snd measurable_fst measurable_const n)
      (fun _ => measurable_survivalMass measurable_const measurable_fst measurable_const)
  have h : ∀ᵐ w ∂(volume : Measure I).prod probeLaw, G w :=
    (Measure.ae_prod_iff_ae_ae hG).2 (ae_of_all _ fun b =>
      ae_fresh_uniformSurvivalAverage z b time htime)
  have h' := ae_of_ae_map (f := fun u : ℕ → I => (u a, fun j => u (a + 1 + j)))
    (p := G) (((measurable_pi_apply a).prodMk (measurable_pi_iff.mpr fun _ =>
      measurable_pi_apply _)).aemeasurable) (by rwa [map_eval_tail])
  filter_upwards [h'] with u hu
  let X (j : ℕ) (q : ℚ) : ℝ := if survives z (u a) (u j) (time q) then 1 else 0
  have hX (j : ℕ) (q : ℚ) : 0 ≤ X j q ∧ X j q ≤ 1 := by
    dsimp only [X]
    split_ifs <;> norm_num
  exact uniformAverage_of_tail X (a + 1) hX hu

private abbrev RainComparisonInput := C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab) × (ℕ → I)

omit [StandardBorelSpace Ω] in
private theorem ae_uniformSurvivalAverage_compare (hP : IsBrownianCutRainSource P e v points ξ)
    (a : ℕ) (time : ℚ → ℝ) (htime : Monotone time) :
    ∀ᵐ z ∂(P : Measure Ω).prod (probeLaw : Measure (ℕ → I)),
      UniformAverage (fun n q =>
        survivalAverage (e z.1, v z.1, points z.1) (v z.1) (v z.1 a) (time q) n -
        survivalAverage (e z.1, v z.1, points z.1) z.2 (v z.1 a) (time q) n) (fun _ => 0) := by
  classical
  let Q : Measure (RainSlab → FiniteSlab) := (P : Measure Ω).map points
  let L : Measure C(I, ℝ) := excursionLaw
  let U : Measure (ℕ → I) := probeLaw
  let Source : Ω → RainInput := fun ω => (e ω, v ω, points ω)
  let G (z : RainComparisonInput) := UniformAverage (fun n q =>
    survivalAverage (z.1, z.2.1, z.2.2.1) z.2.1 (z.2.1 a) (time q) n -
    survivalAverage (z.1, z.2.1, z.2.2.1) z.2.2.2 (z.2.1 a) (time q) n) (fun _ => 0)
  let H (z : RainComparisonInput) := UniformAverage (fun n q =>
    survivalAverage (z.1, FrozenRainLaw.frozenTimes, z.2.2.1) z.2.1 (z.2.1 a) (time q) n -
    survivalAverage (z.1, FrozenRainLaw.frozenTimes, z.2.2.1) z.2.2.2 (z.2.1 a) (time q) n) (fun _ => 0)
  have hQ : IsProbabilityMeasure Q := (FrozenRainLaw.IsSlabLaw.of_source hP).probability
  have hSource : Measurable Source := hP.measurable_excursion.prodMk
    (hP.measurable_times.prodMk (measurable_pi_iff.mpr hP.measurable_points))
  have hG : MeasurableSet {z | G z} := by
    refine measurableSet_uniformAverage (fun n q => ?_) (fun _ => measurable_const)
    have hZ : Measurable (fun z : RainComparisonInput => (z.1, z.2.1, z.2.2.1)) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
    have hA : Measurable (fun z : RainComparisonInput => z.2.1 a) :=
      (measurable_pi_apply a).comp measurable_snd.fst
    exact (measurable_survivalAverage hZ measurable_snd.fst hA measurable_const n).sub
      (measurable_survivalAverage hZ measurable_snd.snd.snd hA measurable_const n)
  have hH : MeasurableSet {z | H z} := by
    refine measurableSet_uniformAverage (fun n q => ?_) (fun _ => measurable_const)
    have hZ : Measurable (fun z : RainComparisonInput => (z.1, FrozenRainLaw.frozenTimes, z.2.2.1)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd.fst)
    have hA : Measurable (fun z : RainComparisonInput => z.2.1 a) :=
      (measurable_pi_apply a).comp measurable_snd.fst
    exact (measurable_survivalAverage hZ measurable_snd.fst hA measurable_const n).sub
      (measurable_survivalAverage hZ measurable_snd.snd.snd hA measurable_const n)
  have hsection : ∀ f : C(I, ℝ), ∀ u : ℕ → I, DenseRange u → ∀ w : ℕ → I,
      (∀ᵐ p ∂Q, H (f, u, p, w)) → ∀ᵐ p ∂Q, G (f, u, p, w) := by
    intro f u hd w hHae
    let A (R : Measure (ℝ≥0 × CRT f)) (x : ℕ → I) (q : ℚ) : ℕ → ℝ :=
      prefixAverage (fun j => if R (arcStrip (Coding.projection (codedExcursion f) (u a))
        (Coding.projection (codedExcursion f) (x j)) (time q)) = 0 then 1 else 0)
    let test (R : Measure (ℝ≥0 × CRT f)) := UniformAverage (fun n q => A R u q n - A R w q n) (fun _ => 0)
    have hAm (x : ℕ → I) (q : ℚ) (n : ℕ) : Measurable (fun R => A R x q n) :=
      measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        Measurable.ite (measurableSet_eq_fun
          (Measure.measurable_coe (measurableSet_arcStrip _ _ _)) measurable_const)
          measurable_const measurable_const)
    have hm : MeasurableSet {R | test R} :=
      measurableSet_uniformAverage (fun n q => (hAm u q n).sub (hAm w q n)) (fun _ => measurable_const)
    have hQ' := FrozenRainLaw.IsSlabLaw.of_source hP
    have hmeas (x : ℕ → I) (hx : DenseRange x) :
        Measurable (fun p => rainMeasure f x p) :=
      (FrozenRainLaw.rainMeasure_isPoissonRandomMeasure_of_isSlabLaw hQ' f x
        (FrozenRainLaw.dense_sampledSpan_of_denseRange f hx)).measurable
    have hmap := FrozenRainLaw.rainLaw_eq_frozenTimes hP f u
      (FrozenRainLaw.dense_sampledSpan_of_denseRange f hd)
    have hAv (y : ℕ → I) (p : RainSlab → FiniteSlab) (x : ℕ → I) (q : ℚ) :
        survivalAverage (f, y, p) x (u a) (time q) = A (rainMeasure f y p) x q := by
      unfold survivalAverage A
      congr 1
      funext j
      have he : survives (f, y, p) (u a) (x j) (time q) ↔
          rainMeasure f y p (arcStrip (Coding.projection (codedExcursion f) (u a))
            (Coding.projection (codedExcursion f) (x j)) (time q)) = 0 := Iff.rfl
      by_cases hj : survives (f, y, p) (u a) (x j) (time q)
      · rw [ite_eq_left hj, ite_eq_left (he.mp hj)]
      · rw [ite_eq_right hj, ite_eq_right (mt he.mpr hj)]
    have hfreeze : ∀ᵐ R ∂Q.map (fun p => rainMeasure f FrozenRainLaw.frozenTimes p), test R :=
            (ae_map_iff (hmeas _ FrozenRainLaw.denseRange_frozenTimes).aemeasurable hm).2 (by
        exact hHae.mono fun p hp => by simpa only [H, test, hAv] using hp)
    rw [← hmap] at hfreeze
    exact ((ae_map_iff (hmeas _ hd).aemeasurable hm).1 hfreeze).mono fun p hp => by
      simpa only [G, test, hAv] using hp
  have hfrozen : ∀ f : C(I, ℝ), ∀ᵐ z ∂(U.prod (Q.prod U)), H (f, z.1, z.2.1, z.2.2) := by
    intro f
    have hm : MeasurableSet {z : (ℕ → I) × (RainSlab → FiniteSlab) × (ℕ → I) |
        H (f, z.1, z.2.1, z.2.2)} :=
      (measurable_const.prodMk measurable_id) hH
    have hm' : MeasurableSet {z : (ℕ → I) × (RainSlab → FiniteSlab) |
        ∀ᵐ w ∂U, H (f, z.1, z.2, w)} := by
      simp only [ae_iff]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := U)
        ((measurable_const.prodMk (measurable_fst.fst.prodMk
          (measurable_fst.snd.prodMk measurable_snd))) hH.compl)) measurable_const
    apply (Measure.ae_prod_iff_ae_ae hm).2
    have ha : ∀ᵐ u ∂U, ∀ᵐ p ∂Q, ∀ᵐ w ∂U, H (f, u, p, w) := by
      apply (Measure.ae_ae_comm hm').2
      refine ae_of_all _ fun p => ?_
      filter_upwards [ae_frozen_uniformSurvivalAverage f p a time htime] with u hu
      filter_upwards [ae_fresh_uniformSurvivalAverage (f, FrozenRainLaw.frozenTimes, p) (u a) time htime] with w hw
      simpa only [sub_self] using hu.sub hw
    exact ha.mono fun u hu =>
      (Measure.ae_prod_iff_ae_ae ((measurable_const.prodMk
        (measurable_const.prodMk measurable_id)) hH)).2 hu
  have hprod : ∀ᵐ z ∂(L.prod (U.prod (Q.prod U))), G z := by
    apply (Measure.ae_prod_iff_ae_ae hG).2
    refine ae_of_all _ fun f => ?_
    have hmG : MeasurableSet {z : (ℕ → I) × (RainSlab → FiniteSlab) × (ℕ → I) |
        G (f, z.1, z.2.1, z.2.2)} := (measurable_const.prodMk measurable_id) hG
    have hmH : MeasurableSet {z : (ℕ → I) × (RainSlab → FiniteSlab) × (ℕ → I) |
        H (f, z.1, z.2.1, z.2.2)} := (measurable_const.prodMk measurable_id) hH
    apply (Measure.ae_prod_iff_ae_ae hmG).2
    filter_upwards [ae_denseRange_uniform, (Measure.ae_prod_iff_ae_ae hmH).1 (hfrozen f)] with u hdu hu
    have hswap (B : RainComparisonInput → Prop) (hB : MeasurableSet {z | B z}) :
        (∀ᵐ z ∂Q.prod U, B (f, u, z.1, z.2)) ↔ ∀ᵐ w ∂U, ∀ᵐ p ∂Q, B (f, u, p, w) := by
      have hm : MeasurableSet {z : (RainSlab → FiniteSlab) × (ℕ → I) | B (f, u, z.1, z.2)} :=
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hB
      exact (Measure.ae_prod_iff_ae_ae hm).trans (Measure.ae_ae_comm hm)
    apply (hswap G hG).2
    exact ((hswap H hH).1 hu).mono fun w hw => hsection f u hdu w hw
  have hd : (P : Measure Ω).map Source = L.prod (U.prod Q) :=
    FrozenRainLaw.map_source_triple_eq_prod hP
  have hremote : ∀ᵐ z ∂((P : Measure Ω).prod U).map (fun z => (Source z.1, z.2)),
      G (z.1.1, z.1.2.1, z.1.2.2, z.2) := by
    change ∀ᵐ z ∂((P : Measure Ω).prod U).map (Prod.map Source id), _
    rw [← Measure.map_prod_map _ _ hSource measurable_id, Measure.map_id, hd]
    have hassoc : (((L.prod (U.prod Q)).prod U).map
        (fun z : RainInput × (ℕ → I) => (z.1.1, z.1.2.1, z.1.2.2, z.2))) =
        L.prod (U.prod (Q.prod U)) := by
      -- Apply product associativity at the two nested right factors.
      change (((L.prod (U.prod Q)).prod U).map
        (Prod.map id MeasurableEquiv.prodAssoc ∘ MeasurableEquiv.prodAssoc)) = _
      rw [← Measure.map_map
        (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable)
        MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod,
        ← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.measurable,
        Measure.map_id, Measure.prodAssoc_prod]
    exact ae_of_ae_map (by fun_prop) (by rwa [hassoc])
  exact ae_of_ae_map (hSource.prodMap measurable_id).aemeasurable hremote

omit [StandardBorelSpace Ω] in
private theorem ae_uniformSurvivalAverage (hP : IsBrownianCutRainSource P e v points ξ) (a : ℕ)
    (time : ℚ → ℝ) (htime : Monotone time) :
    ∀ᵐ ω ∂(P : Measure Ω),
      UniformAverage (fun n q => survivalAverage (e ω, v ω, points ω) (v ω) (v ω a) (time q) n)
        (fun q => survivalMass (e ω, v ω, points ω) (v ω a) (time q)) := by
  classical
  let Z : Ω → RainInput := fun ω => (e ω, v ω, points ω)
  let A (ω : Ω) := v ω a
  let G (z : Ω × (ℕ → I)) := UniformAverage (fun n q =>
    survivalAverage (Z z.1) (v z.1) (A z.1) (time q) n -
    survivalAverage (Z z.1) z.2 (A z.1) (time q) n) (fun _ => 0)
  have hZ : Measurable Z := hP.measurable_excursion.prodMk
    (hP.measurable_times.prodMk (measurable_pi_iff.mpr hP.measurable_points))
  have hA : Measurable A := (measurable_pi_apply a).comp hP.measurable_times
  have hm : MeasurableSet {z | G z} := measurableSet_uniformAverage (g := fun _ _ => 0) (fun n q =>
    (measurable_survivalAverage (hZ.comp measurable_fst) (hP.measurable_times.comp measurable_fst)
      (hA.comp measurable_fst) measurable_const n).sub
      (measurable_survivalAverage (hZ.comp measurable_fst) measurable_snd
        (hA.comp measurable_fst) measurable_const n)) (fun _ => measurable_const)
  have h := (Measure.ae_prod_iff_ae_ae hm).1 (ae_uniformSurvivalAverage_compare hP a time htime)
  filter_upwards [h] with ω hω
  obtain ⟨w, hw, hmean⟩ :=
    (hω.and (ae_fresh_uniformSurvivalAverage (Z ω) (A ω) time htime)).exists
  have hh := hw.add hmean
  simpa only [G, zero_add, sub_add_cancel] using hh

/-- At each fixed nonnegative horizon the empirical positive-label survival frequency
converges almost surely to the CRT component mass. -/
theorem ae_empiricalOpenFreq (hP : IsBrownianCutRainSource P e v points ξ) (a : ℕ) (s : ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n => empiricalOpenFreq (e ω) (v ω) (points ω) (a + 1) s n) atTop
        (𝓝 (brownianCutMass (e ω) (v ω) (points ω) (a + 1) s)) := by
  classical
  let Z : Ω → RainInput := fun ω => (e ω, v ω, points ω)
  let A (ω : Ω) := v ω a
  have h := ae_uniformSurvivalAverage hP a (fun _ => (s : ℝ)) monotone_const
  filter_upwards [h, ae_brownianFirstSeparation_le_iff hP] with ω hω hsep
  have hAvg := hω.tendsto 0
  have heq (j : ℕ) :
      survives (Z ω) (A ω) (v ω j) s ↔
        ENNReal.ofReal (s : ℝ) < separation (e ω) (v ω) (points ω) (a + 1) (j + 1) := by
    rw [ENNReal.ofReal_coe_nnreal, separation, ← not_le]
    have hh := hsep (a + 1) (j + 1) s
    dsimp only at hh
    rw [hh, not_not]
    exact geomMeasure_arcStrip_eq_zero_iff _ _ _ _ _ _ _
  rw [brownianCutMass_eq_probe]
  refine (hAvg.comp (tendsto_add_atTop_nat 1)).congr ?_
  intro n
  unfold empiricalOpenFreq
  simp only [Function.comp_def, survivalAverage, prefixAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : survives (Z ω) (A ω) (v ω j) s
  · rw [ite_eq_left hj, ite_eq_left ((heq j).mp hj)]
  · rw [ite_eq_right hj, ite_eq_right (mt (heq j).mpr hj)]

section DeterministicClock

variable (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)

local notation "Y" => CutTreeCarrier f u p
local notation "ρ" => cutTreeRoot f u p
local notation "L" => cutLabel f u p
local notation "νcut" => ProbabilityMeasure.toMeasure (RoutedTree.ν (routedCutTree f u p))
local notation "M" => brownianCutMass f u p
local notation "H" => cumulativeMass f u p
local notation "Seg" => RealTree.segment

private theorem prefix_measure_apply {E : Set Y} (hE : MeasurableSet E) (n : ℕ) :
    (rootedEmpiricalPrefix (cutArray f u p) n : Measure Y) E =
      ENNReal.ofReal (prefixAverage (fun j => E.indicator (fun _ => (1 : ℝ)) (L (j + 1))) (n + 1)) := by
  classical
  rw [rootedEmpiricalPrefix_toMeasure, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hE, smul_eq_mul, prefixAverage]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg]
  · rw [← Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change E.indicator (fun _ => (1 : ℝ≥0∞)) (L (j.val + 1)) =
      ENNReal.ofReal (E.indicator (fun _ => (1 : ℝ)) (L (j.val + 1)))
    by_cases h : L (j.val + 1) ∈ E <;> simp [h]
  · intro j _
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem empiricalCone_bounds
    (hg : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (ht : RealTree.IsRealTree Y)
    (hiMass : ∀ i, IntegrableOn (M i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < M i r)
    {i : ℕ} (hi : 1 ≤ i)
    (hsep : ∀ k : ℕ, 1 ≤ k → k ≠ i → separation f u p i k ≠ ⊤)
    {x : Y} (hx : x ∈ Seg ρ (L i))
    {s : ℝ} (hs : 0 ≤ s) (hxs : dist ρ x = H i s)
    {q : ℝ} (hq : 0 ≤ q)
    (hfq : Tendsto (fun n => empiricalOpenFreq f u p i q n) atTop (𝓝 (M i q))) :
    (s ≤ q → cutMassAt f u p i q ≤ νcut (descendants ρ x)) ∧
      (q < s → νcut (descendants ρ x) ≤ cutMassAt f u p i q) := by
  classical
  let A := cutArray f u p
  let μ (n : ℕ) := (rootedEmpiricalPrefix A n : Measure Y)
  let E := descendants ρ x
  have hE := isClosed_descendants ht ρ x
  have hlim := tendsto_rootedEmpiricalPrefix_cutTreeMeasure_of_good f u p hg
  have hD := hg.1.choose
  have hfq' : Tendsto (fun n => ENNReal.ofReal (empiricalOpenFreq f u p i q n)) atTop
      (𝓝 (cutMassAt f u p i q)) := ENNReal.tendsto_ofReal hfq
  have hcompare {B : Set Y} (hB : MeasurableSet B) :
      ((∀ j : ℕ, ENNReal.ofReal q < separation f u p i (j + 1) → L (j + 1) ∈ B) →
        ∀ n : ℕ, ENNReal.ofReal (empiricalOpenFreq f u p i q n) ≤ μ n B) ∧
      ((∀ j : ℕ, L (j + 1) ∈ B → ENNReal.ofReal q < separation f u p i (j + 1)) →
        ∀ n : ℕ, μ n B ≤ ENNReal.ofReal (empiricalOpenFreq f u p i q n)) := by
    constructor
    · intro hj n
      rw [prefix_measure_apply f u p hB]
      apply ENNReal.ofReal_le_ofReal
      unfold empiricalOpenFreq
      unfold prefixAverage
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · simp [hj j h]
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro hj n
      rw [prefix_measure_apply f u p hB]
      apply ENNReal.ofReal_le_ofReal
      unfold empiricalOpenFreq
      unfold prefixAverage
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      by_cases h : L (j + 1) ∈ B
      · simp [h, hj j h]
      · simp only [Set.indicator_of_notMem h]
        split_ifs <;> norm_num
  constructor
  · intro hsq
    have hh := (hcompare hE.measurableSet).1 fun j hj =>
      (mem_descendants_iff_separation_ge f u p ht hD hiMass hpos hi hsep hx hs hxs
        (j + 1) (by omega)).2 ((ENNReal.ofReal_le_ofReal hsq).trans hj.le)
    rw [← hfq'.limsup_eq]
    exact (limsup_le_limsup (Eventually.of_forall hh)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hE)
  · intro hqs
    obtain ⟨t, hqt, hts⟩ := exists_between hqs
    have ht0 : 0 ≤ t := hq.trans hqt.le
    have hstrict := cumulativeMass_strictMonoOn f u p (hiMass i) (hpos i hi)
    have hht : H i t < H i s := hstrict ht0 hs hts
    have htN : 0 ≤ H i t := by
      rw [← cumulativeMass_zero f u p i]
      exact hstrict.monotoneOn (by simp) ht0 ht0
    obtain ⟨γ, hγ⟩ := (ht ρ x).1
    let y := γ (H i t)
    have hty : H i t ∈ Icc 0 (dist ρ x) := ⟨htN, hxs ▸ hht.le⟩
    have hdy : dist ρ y = H i t := hγ.dist_left hty
    have hy : y ∈ Seg ρ x := by
      rw [RealTree.segment_eq_image (RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ]
      exact ⟨_, hty, rfl⟩
    have hy' := segment_prefix ht hx hy
    let B := interior (descendants ρ y)
    have hEB : E ⊆ B := by
      intro z hz
      have hz' : z ∈ descendants ρ y := isAncestor_trans ht hy hz
      apply (mem_interior_iff_notMem_frontier hz').2
      intro hf
      have hzy : z = y := mem_singleton_iff.mp (frontier_descendants_subset ht ρ y hf)
      have hd := (isAncestor_iff_dist_le_of_mem_segment ht hx hy').1 (hzy ▸ hz)
      rw [hdy, hxs] at hd
      exact hht.not_ge hd
    have hh := (hcompare isOpen_interior.measurableSet).2 fun j hj =>
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq).2 hqt).trans_le
        ((mem_descendants_iff_separation_ge f u p ht hD hiMass hpos hi hsep hy' ht0 hdy
          (j + 1) (by omega)).1 (interior_subset hj))
    rw [← hfq'.liminf_eq]
    exact (measure_mono hEB).trans
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isOpen_interior).trans
        (liminf_le_liminf (Eventually.of_forall hh)))

private theorem cone_eq_at_continuity
    (hg : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (ht : RealTree.IsRealTree Y)
    (hiMass : ∀ i, IntegrableOn (M i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < M i r)
    {i : ℕ} (hi : 1 ≤ i)
    (hsep : ∀ k : ℕ, 1 ≤ k → k ≠ i → separation f u p i k ≠ ⊤)
    (hfq : ∀ q : ℚ, 0 ≤ q →
      Tendsto (fun n => empiricalOpenFreq f u p i (q : ℝ) n) atTop (𝓝 (M i q)))
    {x : Y} (hx : x ∈ Seg ρ (L i))
    {s : ℝ} (hs : 0 < s) (hxs : dist ρ x = H i s)
    (hc : ContinuousAt (M i) s) :
    νcut (descendants ρ x) = cutMassAt f u p i s := by
  let z := (νcut (descendants ρ x)).toReal
  have hw (q : ℚ) (hq : 0 ≤ (q : ℝ)) :=
    empiricalCone_bounds f u p hg ht hiMass hpos hi hsep hx hs.le hxs hq
      (hfq q (by exact_mod_cast hq))
  have hR (q : ℝ) : (ENNReal.ofReal (M i q)).toReal = M i q :=
    ENNReal.toReal_ofReal (brownianCutMass_nonneg f u p i q)
  have he : z = M i s := by
    apply le_antisymm
    · by_contra hn
      have hlt : M i s < z := lt_of_not_ge hn
      obtain ⟨δ, hδ, hδm⟩ := Metric.continuousAt_iff.mp hc (z - M i s) (sub_pos.mpr hlt)
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show max 0 (s - δ) < s by
        exact max_lt hs (sub_lt_self _ hδ))
      have hq0 : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq₁.le
      have hqq := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hw q hq0).2 hq₂)
      rw [hR] at hqq
      have hd : dist (q : ℝ) s < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [lt_of_le_of_lt (le_max_right 0 (s - δ)) hq₁], by linarith⟩
      have hδq := hδm hd
      rw [Real.dist_eq, abs_lt] at hδq
      change z ≤ M i q at hqq
      linarith [hδq.2]
    · by_contra hn
      have hlt : z < M i s := lt_of_not_ge hn
      obtain ⟨δ, hδ, hδm⟩ := Metric.continuousAt_iff.mp hc (M i s - z) (sub_pos.mpr hlt)
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right s hδ)
      have hq0 : 0 ≤ (q : ℝ) := hs.le.trans hq₁.le
      have hqq := ENNReal.toReal_mono (measure_ne_top νcut _)
        ((hw q hq0).1 hq₁.le)
      rw [cutMassAt, hR] at hqq
      have hd : dist (q : ℝ) s < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hδq := hδm hd
      rw [Real.dist_eq, abs_lt] at hδq
      change M i q ≤ z at hqq
      linarith [hδq.1]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top νcut _) ENNReal.ofReal_ne_top).mp
  rw [hR]
  exact he

private theorem clock_eq_of_cumulativeMass
    (hg : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (ht : RealTree.IsRealTree Y)
    (hiMass : ∀ i, IntegrableOn (M i) (Set.Ici 0))
    (hpos : ∀ i : ℕ, 1 ≤ i → ∀ r : ℝ, 0 ≤ r → 0 < M i r)
    {i : ℕ} (hi : 1 ≤ i)
    (hsep : ∀ k : ℕ, 1 ≤ k → k ≠ i → separation f u p i k ≠ ⊤)
    (hfq : ∀ q : ℚ, 0 ≤ q →
      Tendsto (fun n => empiricalOpenFreq f u p i (q : ℝ) n) atTop (𝓝 (M i q)))
    {x : Y} (hx : x ∈ Seg ρ (L i))
    {s : ℝ} (hs : 0 ≤ s) (hxs : dist ρ x = H i s) :
    (routedCutTree f u p).τ x = ENNReal.ofReal s := by
  let F (z : Y) := (νcut (descendants ρ z))⁻¹
  have hF : Measurable F := by
    have hm : MeasurableSet {z : Y × Y | z.2 ∈ descendants ρ z.1} := by
      change MeasurableSet {z : Y × Y | z.1 ∈ Seg ρ z.2}
      simp only [RealTree.mem_segment_iff]
      exact measurableSet_eq_fun
        ((measurable_const.dist measurable_fst).add (measurable_fst.dist measurable_snd))
        (measurable_const.dist measurable_snd)
    exact (measurable_measure_prodMk_left (ν := νcut) hm).inv
  obtain ⟨γ, hγ⟩ := (ht ρ x).1
  change (∫⁻ y in Seg ρ x, F y ∂(RealTree.lengthMeasure Y)) = _
  rw [lintegral_lengthMeasure_segment ht hγ hF, hxs]
  let D := {0} ∪ {t ∈ Ici (0 : ℝ) | ¬ ContinuousWithinAt (M i) (Ici 0) t}
  have hD : D.Countable := (countable_singleton 0).union
    (brownianCutMass_antitone f u p i).countable_not_continuousWithinAt
  let J := Icc 0 s \ D
  have hJ : MeasurableSet J := measurableSet_Icc.diff hD.measurableSet
  have hmono := (cumulativeMass_strictMonoOn f u p (hiMass i) (hpos i hi)).monotoneOn
  have hcont : ContinuousOn (H i) (Icc 0 s) := by
    have hm : IntegrableOn (M i) (uIcc 0 s) :=
      (hiMass i).mono_set (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)
    have hc := intervalIntegral.continuousOn_primitive_interval hm
    rw [uIcc_of_le hs] at hc
    exact hc.congr (fun t ht => cumulativeMass_eq_intervalIntegral f u p ht.1)
  have himage : H i '' Icc 0 s = Icc 0 (H i s) := by
    rw [hcont.image_Icc_of_monotoneOn hs (hmono.mono Icc_subset_Ici_self), cumulativeMass_zero]
  have hJae : J =ᵐ[volume] Icc 0 s := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hD.measure_zero volume)] with t ht
    simp [J, ht]
  have himageae : H i '' J =ᵐ[volume] Icc 0 (H i s) := by
    rw [← himage]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((hD.image (H i)).measure_zero volume)] with t ht
    apply propext
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb.1, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, ⟨hb, fun hd => ht ⟨b, hd, rfl⟩⟩, rfl⟩
  have hgood (t : ℝ) (htJ : t ∈ J) : 0 < t ∧ ContinuousAt (M i) t := by
    have ht0 : 0 < t := lt_of_le_of_ne htJ.1.1 fun h => htJ.2 (Or.inl h.symm)
    have hc : ContinuousWithinAt (M i) (Ici 0) t := by
      by_contra hn
      exact htJ.2 (Or.inr ⟨ht0.le, hn⟩)
    exact ⟨ht0, hc.continuousAt (Ici_mem_nhds ht0)⟩
  have hval (t : ℝ) (htJ : t ∈ J) :
      ENNReal.ofReal (M i t) * F (γ (H i t)) = 1 := by
    have hh := hgood t htJ
    have hmem : H i t ∈ Icc 0 (dist ρ x) := by
      rw [hxs, ← himage]
      exact ⟨t, htJ.1, rfl⟩
    have hgx : γ (H i t) ∈ Seg ρ x := by
      rw [RealTree.segment_eq_image (RootedSampledReconstruction.fourPoint_of_isRealTree ht) hγ]
      exact ⟨_, hmem, rfl⟩
    have hc := cone_eq_at_continuity f u p hg ht hiMass hpos hi hsep hfq
      (segment_prefix ht hx hgx) hh.1 (hγ.dist_left hmem) hh.2
    dsimp only [F]
    rw [hc]
    exact ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (hpos i hi t hh.1.le)))
      ENNReal.ofReal_ne_top
  change (∫⁻ t in Icc 0 (H i s), (F ∘ γ) t) = _
  rw [← setLIntegral_congr himageae,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hJ
      (fun t htJ => (hasDerivAt_cumulativeMass_of_continuousAt f u p
        (hgood t htJ).1 (hiMass i) (hgood t htJ).2).hasDerivWithinAt)
      (hmono.mono (sdiff_subset.trans Icc_subset_Ici_self)) (F ∘ γ)]
  simp only [Function.comp_def]
  rw [setLIntegral_congr_fun hJ hval, setLIntegral_congr hJae, setLIntegral_one, Real.volume_Icc]
  simp

private theorem exists_cumulativeMass_eq_height
    (hg : RootedReconstructionGood (brownianCutDistanceArray f u p))
    {i : ℕ} (hint : IntegrableOn (M i) (Set.Ici 0))
    (hpos : ∀ s : ℝ, 0 ≤ s → 0 < M i s)
    {x : Y} (hx : IsStrictAncestor ρ x (L i)) :
    ∃ s : ℝ, 0 ≤ s ∧ dist ρ x = H i s := by
  have htotal : Tendsto (H i) atTop (𝓝 (dist ρ (L i))) := by
    rw [dist_cutTreeRoot_cutLabel f u p hg.1.choose]
    change Tendsto (H i) atTop (𝓝 (∫ s in Ici 0, M i s))
    apply (tendsto_integral_Ico_integral_Ici 0 hint tendsto_id).congr
    intro t
    exact (integral_Icc_eq_integral_Ico (f := M i) (x := (0 : ℝ)) (y := t)).symm
  have hlt : dist ρ x < dist ρ (L i) := by
    have h := RealTree.mem_segment_iff.mp hx.1
    linarith [dist_pos.mpr hx.2]
  obtain ⟨T, hT, hT'⟩ := ((htotal.eventually (Ioi_mem_nhds hlt)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hcont : ContinuousOn (H i) (Icc 0 T) := by
    have hm : IntegrableOn (M i) (uIcc 0 T) :=
      hint.mono_set (by rw [uIcc_of_le hT']; exact Icc_subset_Ici_self)
    have hc := intervalIntegral.continuousOn_primitive_interval hm
    rw [uIcc_of_le hT'] at hc
    exact hc.congr (fun t ht => cumulativeMass_eq_intervalIntegral f u p ht.1)
  have himage := hcont.image_Icc_of_monotoneOn hT'
    ((cumulativeMass_strictMonoOn f u p hint hpos).monotoneOn.mono Icc_subset_Ici_self)
  rw [cumulativeMass_zero] at himage
  obtain ⟨s, hs, he⟩ := himage.symm ▸ (show dist ρ x ∈ Icc 0 (H i T) from ⟨dist_nonneg, hT.le⟩)
  exact ⟨s, hs.1, he.symm⟩

private theorem exists_positive_label_strict_descendant
    (hg : RootedReconstructionGood (brownianCutDistanceArray f u p))
    (ht : RealTree.IsRealTree Y) {x : Y} (hx : ¬ RealTree.IsLeaf x) :
    ∃ i : ℕ, 1 ≤ i ∧ IsStrictAncestor ρ x (L i) := by
  classical
  have hx' := hx
  unfold RealTree.IsLeaf at hx'
  push Not at hx'
  obtain ⟨a, b, hab, hxa, hxb⟩ := hx'
  have hy : ∃ y : Y, IsStrictAncestor ρ x y := by
    rcases segment_subset_union ht a b ρ hab with h | h
    · exact ⟨a, by rwa [RealTree.segment_comm a ρ] at h, hxa⟩
    · exact ⟨b, h, hxb⟩
  obtain ⟨y, hy⟩ := hy
  obtain ⟨hD, hd⟩ := hg.2.1
  have hDense : DenseRange (fun j : ℕ => L (j + 1)) := by
    change DenseRange (fun j : ℕ => rootedLabelPoint (cutArray f u p) (some (j + 1)))
    rw [cutArray_of_isRootedFourPointArray f u p hD]
    exact hd
  have hyS : y ∈ side x y \ {x} := by
    refine ⟨(mem_side_iff ht x y y).2 (Or.inr ?_), by simpa using hy.2.symm⟩
    rw [RealTree.mem_segment_iff, dist_self]
    intro h
    have hh : dist y x = 0 := by linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := x)]
    exact hy.2 (dist_eq_zero.mp hh).symm
  obtain ⟨j, hj⟩ := hDense.exists_mem_open (strict_side_open ht hy) ⟨y, hyS⟩
  exact ⟨j + 1, by omega, side_subset_descendants ht hy.1 hj.1, Ne.symm hj.2⟩

end DeterministicClock

private theorem ae_rationalOpenFreq (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ, 1 ≤ i → ∀ q : ℚ, 0 ≤ q →
      Tendsto (fun n => empiricalOpenFreq (e ω) (v ω) (points ω) i (q : ℝ) n) atTop
        (𝓝 (brownianCutMass (e ω) (v ω) (points ω) i (q : ℝ))) := by
  have h (a : ℕ) (q : ℚ) : ∀ᵐ ω ∂(P : Measure Ω), 0 ≤ q →
      Tendsto (fun n => empiricalOpenFreq (e ω) (v ω) (points ω) (a + 1) (q : ℝ) n) atTop
        (𝓝 (brownianCutMass (e ω) (v ω) (points ω) (a + 1) (q : ℝ))) := by
    by_cases hq : 0 ≤ q
    · exact (ae_empiricalOpenFreq hP a ⟨(q : ℝ), by exact_mod_cast hq⟩).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with ω hω i hi
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact hω a

private theorem ae_clock_parameter (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ, 1 ≤ i →
      ∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
        IsStrictAncestor (cutTreeRoot (e ω) (v ω) (points ω)) x
          (cutLabel (e ω) (v ω) (points ω) i) →
        ∃ s : ℝ, 0 ≤ s ∧
          dist (cutTreeRoot (e ω) (v ω) (points ω)) x =
            cumulativeMass (e ω) (v ω) (points ω) i s ∧
          (routedCutTree (e ω) (v ω) (points ω)).τ x = ENNReal.ofReal s := by
  have hint := ae_all_iff.mpr (ae_integrableOn_brownianCutMass hP)
  filter_upwards [ae_brownianCutTree_reconstructionGood hP, ae_cutTree_compact_realTree hP,
    hint, ae_brownianCutMass_pos hP, ae_positive_separation_ne_top hP, ae_rationalOpenFreq hP]
    with ω hg ht hm hp hs hf i hi x hx
  obtain ⟨s, hs0, hxs⟩ := exists_cumulativeMass_eq_height _ _ _ hg (hm i) (hp i hi) hx
  exact ⟨s, hs0, hxs, clock_eq_of_cumulativeMass _ _ _ hg ht.2 hm hp hi
    (fun k hk hki => hs i k hi hk hki) (hf i hi) hx.1 hs0 hxs⟩

/-- Almost surely the routed cut-tree clock is finite at every non-leaf. -/
theorem ae_cutTree_clock_ne_top (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
      ¬ RealTree.IsLeaf x → (routedCutTree (e ω) (v ω) (points ω)).τ x ≠ ⊤ := by
  filter_upwards [ae_brownianCutTree_reconstructionGood hP, ae_cutTree_compact_realTree hP,
    ae_clock_parameter hP] with ω hg ht hc x hx
  obtain ⟨i, hi, hxi⟩ := exists_positive_label_strict_descendant _ _ _ hg ht.2 hx
  obtain ⟨s, -, -, hs⟩ := hc i hi x hxi
  rw [hs]
  exact ENNReal.ofReal_ne_top

/-- On each positive-label ancestral segment the height of every non-leaf is the
cumulative CRT component mass at its clock time, almost surely. -/
theorem ae_cutTree_height (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ, 1 ≤ i →
      ∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
        x ∈ RealTree.segment (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) i) →
        ¬ RealTree.IsLeaf x →
        dist (cutTreeRoot (e ω) (v ω) (points ω)) x =
          cumulativeMass (e ω) (v ω) (points ω) i
            ((routedCutTree (e ω) (v ω) (points ω)).τ x).toReal := by
  filter_upwards [ae_clock_parameter hP, ae_cutTree_labels_leaves hP] with ω hc hl i hi x hx hn
  have hleaf : RealTree.IsLeaf (cutLabel (e ω) (v ω) (points ω) i) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (hl.2.2 a).1
  obtain ⟨s, hs, hdist, hclock⟩ := hc i hi x ⟨hx, fun h => hn (h ▸ hleaf)⟩
  rw [hclock, ENNReal.toReal_ofReal hs]
  exact hdist

/-- The clock of the meet of two distinct positive labels is their first separation time,
almost surely under a Brownian cut-rain source. -/
theorem ae_cutTree_pair_clock (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      (routedCutTree (e ω) (v ω) (points ω)).τ
        (meet (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))
          (cutLabel (e ω) (v ω) (points ω) (j + 1))) =
        separation (e ω) (v ω) (points ω) (i + 1) (j + 1) :=
  ae_cutTree_pair_clock_of_height hP (ae_cutTree_height hP) (ae_cutTree_clock_ne_top hP)
    (ae_brownianCutMass_pos hP) (ae_positive_separation_ne_top hP)
    (ae_cutTree_positive_labels_distinct hP)

private theorem ae_finite_probe_counts (hP : IsBrownianCutRainSource P e v points ξ) (a : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ b ∂(volume : Measure I), ∀ n : ℕ,
      arcCount (e ω) (v ω) (points ω) (v ω a) b n ≠ ⊤ := by
  have h (n : ℕ) : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ b ∂(volume : Measure I),
      arcCount (e ω) (v ω) (points ω) (v ω a) b n ≠ ⊤ := by
    have ha : Measurable (fun ω => v ω a) :=
      (measurable_pi_apply a).comp hP.measurable_times
    have hm : MeasurableSet {z : Ω × I |
        arcCount (e z.1) (v z.1) (points z.1) (v z.1 a) z.2 n ≠ ⊤} :=
      (measurableSet_eq_fun
        (measurable_arcCount (hP.measurable_excursion.comp measurable_fst)
          (hP.measurable_times.comp measurable_fst)
          (fun q => (hP.measurable_points q).comp measurable_fst)
          (ha.comp measurable_fst) measurable_snd measurable_const) measurable_const).compl
    apply (Measure.ae_ae_comm hm).2
    refine ae_of_all _ fun b => ?_
    have hf : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, v ω' a = v ω a :=
      ae_kernel_markTime hP (a + 1)
    simpa only [NNReal.coe_natCast] using ae_arcCount_ne_top hP ha
      (measurable_const (a := b)) hf (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) (n : ℝ≥0)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact ae_all_iff.mpr hω

private theorem survives_iff_exists_rat_above (z : RainInput) (a b : I) (s : ℝ)
    (hfin : ∀ n : ℕ, arcCount z.1 z.2.1 z.2.2 a b n ≠ ⊤) :
    survives z a b s ↔ ∃ q : {q : ℚ // s < (q : ℝ)}, survives z a b q.1 := by
  let Q := {q : ℚ // s < (q : ℝ)}
  let x := Coding.projection (codedExcursion z.1) a
  let y := Coding.projection (codedExcursion z.1) b
  let R := rainMeasure z.1 z.2.1 z.2.2
  let S (q : Q) := arcStrip x y (q.1 : ℝ)
  have he : (⋂ q, S q) = arcStrip x y s := by
    ext w
    simp only [Set.mem_iInter, S]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h q => ⟨h.1.trans q.property.le, h.2⟩⟩
    · by_contra hn
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_of_not_ge hn)
      exact hq'.not_ge (h ⟨q, hq⟩).1
    · obtain ⟨q, hq, -⟩ := exists_rat_btwn (lt_add_one s)
      exact (h ⟨q, hq⟩).2
  have hdir : Directed (· ⊇ ·) S := by
    intro q r
    rcases le_total (q.1 : ℝ) r.1 with h | h
    · exact ⟨q, Subset.rfl, fun _ hw => ⟨hw.1.trans h, hw.2⟩⟩
    · exact ⟨r, fun _ hw => ⟨hw.1.trans h, hw.2⟩, Subset.rfl⟩
  have hfinite : ∃ q, R (S q) ≠ ⊤ := by
    obtain ⟨q, hq, -⟩ := exists_rat_btwn (lt_add_one s)
    obtain ⟨n, hn⟩ := exists_nat_ge (q : ℝ)
    exact ⟨⟨q, hq⟩, ne_top_of_le_ne_top (hfin n)
      (measure_mono fun _ hw => ⟨hw.1.trans hn, hw.2⟩)⟩
  constructor
  · intro hs
    have hi := Directed.measure_iInter (μ := R) (s := S)
      (fun q => (measurableSet_arcStrip x y q.1).nullMeasurableSet) hdir hfinite
    rw [he] at hi
    change R (arcStrip x y s) = 0 at hs
    rw [hs] at hi
    by_contra hn
    have hn' (q : Q) : 1 ≤ R (S q) :=
      one_le_geomMeasure _ _ _ _ (measurableSet_arcStrip x y q.1)
        (fun h => hn ⟨q, h⟩)
    have hbad := le_iInf hn'
    rw [← hi] at hbad
    exact (by simp : ¬ (1 : ℝ≥0∞) ≤ 0) hbad
  · rintro ⟨q, hq⟩
    exact survives_antitone z a q.property.le hq

private theorem survivalMass_eq_iSup (z : RainInput) (a : I) (s : ℝ)
    (hfin : ∀ᵐ b ∂(volume : Measure I), ∀ n : ℕ,
      arcCount z.1 z.2.1 z.2.2 a b n ≠ ⊤) :
    ENNReal.ofReal (survivalMass z a s) =
      ⨆ q : {q : ℚ // s < (q : ℝ)}, ENNReal.ofReal (survivalMass z a q.1) := by
  let V : Measure I := volume
  let S (t : ℝ) := {b | survives z a b t}
  let Q := {q : ℚ // s < (q : ℝ)}
  have hae : S s =ᵐ[V] ⋃ q : Q, S q.1 := by
    filter_upwards [hfin] with b hb
    apply propext
    rw [Set.mem_iUnion]
    exact survives_iff_exists_rat_above z a b s hb
  have hdir : Directed (· ⊆ ·) (fun q : Q => S q.1) := by
    intro q r
    rcases le_total (q.1 : ℝ) r.1 with h | h
    · exact ⟨q, Subset.rfl, survives_antitone z a h⟩
    · exact ⟨r, survives_antitone z a h, Subset.rfl⟩
  simp only [survivalMass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (measure_congr hae).trans (hdir.measure_iUnion (μ := V))

private theorem empiricalMeasure_apply (x : ℕ → ℝ≥0∞) (n : ℕ) (E : Set ℝ≥0∞)
    (hE : MeasurableSet E) :
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (n + 1), Measure.dirac (x j.val) :
        Measure ℝ≥0∞) E =
      ENNReal.ofReal (prefixAverage (fun j => E.indicator (fun _ => 1) (x j)) (n + 1)) := by
  classical
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hE, smul_eq_mul, prefixAverage]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg]
  · rw [← Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x j.val ∈ E <;> simp [h]
  · intro j _
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem measure_Ioi_eq_iSup (μ : Measure ℝ≥0∞) (s : ℝ) (hs : 0 ≤ s) :
    μ (Ioi (ENNReal.ofReal s)) =
      ⨆ q : {q : ℚ // s < (q : ℝ)}, μ (Ioi (ENNReal.ofReal (q.1 : ℝ))) := by
  let Q := {q : ℚ // s < (q : ℝ)}
  let S (q : Q) := Ioi (ENNReal.ofReal (q.1 : ℝ))
  have he : Ioi (ENNReal.ofReal s) = ⋃ q : Q, S q := by
    ext x
    simp only [mem_Ioi, mem_iUnion, S]
    constructor
    · intro hx
      obtain ⟨q, -, hq, hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hx
      change ENNReal.ofReal s < ENNReal.ofReal (q : ℝ) at hq
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs] at hq
      exact ⟨⟨q, hq⟩, hq'⟩
    · rintro ⟨q, hq⟩
      exact (ENNReal.ofReal_le_ofReal q.property.le).trans_lt hq
  have hdir : Directed (· ⊆ ·) S := by
    intro q r
    rcases le_total (q.1 : ℝ) r.1 with h | h
    · exact ⟨q, Subset.rfl, Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal h)⟩
    · exact ⟨r, Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal h), Subset.rfl⟩
  exact (congrArg μ he).trans (hdir.measure_iUnion (μ := μ))

private theorem exists_rat_nonneg_lt {s : ℝ} (hs : 0 < s) :
    Nonempty {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < s} := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hs
  exact ⟨⟨q, hq.le, hq'⟩⟩

private theorem measure_Ici_eq_iInf (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] (s : ℝ) (hs : 0 < s) :
    μ (Ici (ENNReal.ofReal s)) =
      ⨅ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < s}, μ (Ioi (ENNReal.ofReal (q.1 : ℝ))) := by
  let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < s}
  let S (q : Q) := Ioi (ENNReal.ofReal (q.1 : ℝ))
  have he : Ici (ENNReal.ofReal s) = ⋂ q : Q, S q := by
    ext x
    simp only [mem_Ici, mem_iInter, mem_Ioi, S]
    constructor
    · intro hx q
      exact ((ENNReal.ofReal_lt_ofReal_iff hs).2 q.property.2).trans_le hx
    · intro hx
      by_contra hn
      obtain ⟨q, hq0, hq, hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_of_not_ge hn)
      change ENNReal.ofReal (q : ℝ) < ENNReal.ofReal s at hq'
      have hq'' := (ENNReal.ofReal_lt_ofReal_iff hs).1 hq'
      exact (not_lt_of_ge hq.le) (hx ⟨q, by exact_mod_cast hq0, hq''⟩)
  have hdir : Directed (· ⊇ ·) S := by
    intro q r
    rcases le_total (q.1 : ℝ) r.1 with h | h
    · exact ⟨r, Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal h), Subset.rfl⟩
    · exact ⟨q, Subset.rfl, Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal h)⟩
  obtain ⟨q⟩ := exists_rat_nonneg_lt hs
  exact (congrArg μ he).trans
    (Directed.measure_iInter (μ := μ) (s := S)
      (fun _ => measurableSet_Ioi.nullMeasurableSet) hdir ⟨q, measure_ne_top _ _⟩)

private theorem cutMassLeft_eq_iInf_rat (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (i : ℕ) {s : ℝ} (hs : 0 < s) :
    cutMassLeft f u p i s =
      ⨅ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < s}, cutMassAt f u p i q.1 := by
  rw [cutMassLeft, ite_eq_right hs.not_ge]
  apply le_antisymm
  · refine le_iInf fun q => ?_
    exact iInf_le (fun r : {r : ℝ // 0 ≤ r ∧ r < s} => cutMassAt f u p i r.1)
      ⟨(q.1 : ℝ), q.property⟩
  · apply le_iInf
    intro r
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn r.property.2
    have hq0 : 0 ≤ (q : ℝ) := r.property.1.trans hq.le
    exact (iInf_le (fun q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < s} =>
      cutMassAt f u p i q.1) ⟨q, hq0, hq'⟩).trans
      (ENNReal.ofReal_le_ofReal (brownianCutMass_antitone f u p i r.property.1 hq0 hq.le))

private theorem ae_uniform_empiricalOpenFreq_rat (hP : IsBrownianCutRainSource P e v points ξ)
    (a : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      UniformAverage (fun n (q : {q : ℚ // 0 ≤ (q : ℝ)}) =>
        empiricalOpenFreq (e ω) (v ω) (points ω) (a + 1) q.1 n)
        (fun q => brownianCutMass (e ω) (v ω) (points ω) (a + 1) q.1) := by
  classical
  have huv := ae_uniformSurvivalAverage hP a (fun q : ℚ => (q : ℝ))
    (fun _ _ h => Rat.cast_le.mpr h)
  filter_upwards [huv, ae_brownianFirstSeparation_le_iff hP] with ω hu hsep ε hε
  have hh := (tendsto_add_atTop_nat 1).eventually (hu ε hε)
  filter_upwards [hh] with n hn q
  specialize hn q.1
  have heq (j : ℕ) :
      survives (e ω, v ω, points ω) (v ω a) (v ω j) q.1 ↔
        ENNReal.ofReal (q.1 : ℝ) < separation (e ω) (v ω) (points ω) (a + 1) (j + 1) := by
    let s : ℝ≥0 := ⟨q.1, q.property⟩
    have he := hsep (a + 1) (j + 1) s
    dsimp only at he
    change survives (e ω, v ω, points ω) (v ω a) (v ω j) (s : ℝ) ↔ _
    change _ ↔ ENNReal.ofReal (s : ℝ) < _
    rw [separation, ← not_le, ENNReal.ofReal_coe_nnreal]
    rw [he, not_not]
    exact geomMeasure_arcStrip_eq_zero_iff _ _ _ _ _ _ _
  have hAvg : survivalAverage (e ω, v ω, points ω) (v ω) (v ω a) q.1 (n + 1) =
      empiricalOpenFreq (e ω) (v ω) (points ω) (a + 1) q.1 n := by
    unfold survivalAverage prefixAverage empiricalOpenFreq
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    by_cases hj : survives (e ω, v ω, points ω) (v ω a) (v ω j) q.1
    · rw [ite_eq_left hj, ite_eq_left ((heq j).mp hj)]
    · rw [ite_eq_right hj, ite_eq_right (mt (heq j).mpr hj)]
  rw [← hAvg, brownianCutMass_eq_probe]
  exact hn

private theorem abs_sub_lt_of_bounds {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε)
    (h₁ : ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal (ε / 2))
    (h₂ : ENNReal.ofReal b ≤ ENNReal.ofReal a + ENNReal.ofReal (ε / 2)) : |a - b| < ε := by
  rw [← ENNReal.ofReal_add hb (half_pos hε).le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁
  rw [← ENNReal.ofReal_add ha (half_pos hε).le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₂
  rw [abs_lt]
  constructor <;> linarith

private theorem separationFrequency_of_rat (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab)
    (hfin : ∀ a : ℕ, ∀ᵐ b ∂(volume : Measure I), ∀ n : ℕ, arcCount f u p (u a) b n ≠ ⊤)
    (hf : ∀ a : ℕ, UniformAverage (fun n (q : {q : ℚ // 0 ≤ (q : ℝ)}) =>
        empiricalOpenFreq f u p (a + 1) q.1 n)
        (fun q => brownianCutMass f u p (a + 1) q.1)) :
    SeparationFrequency f u p := by
  classical
  have hboth (a : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => empiricalOpenFreq f u p (a + 1) s n) atTop
        (𝓝 (brownianCutMass f u p (a + 1) s)) ∧
      Tendsto (fun n => empiricalClosedFreq f u p (a + 1) s n) atTop
        (𝓝 (cutMassLeftReal f u p (a + 1) s)) := by
    let x (j : ℕ) := separation f u p (a + 1) (j + 1)
    let μ (n : ℕ) : ProbabilityMeasure ℝ≥0∞ :=
      ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (n + 1), Measure.dirac (x j.val),
        ⟨by
          rw [empiricalMeasure_apply x n univ MeasurableSet.univ]
          simp only [prefixAverage, Set.indicator_univ, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
          rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩⟩
    let A (t : ℝ) (n : ℕ) := empiricalOpenFreq f u p (a + 1) t n
    let C (t : ℝ) (n : ℕ) := empiricalClosedFreq f u p (a + 1) t n
    let M (t : ℝ) := brownianCutMass f u p (a + 1) t
    let L (t : ℝ) := cutMassLeftReal f u p (a + 1) t
    have hA (t : ℝ) (n : ℕ) :
        (μ n : Measure ℝ≥0∞) (Ioi (ENNReal.ofReal t)) = ENNReal.ofReal (A t n) := by
      change ((_: ℝ≥0∞) • ∑ j : Fin (n + 1), Measure.dirac (x j.val) : Measure ℝ≥0∞) _ = _
      rw [empiricalMeasure_apply x n _ measurableSet_Ioi]
      simp only [Set.indicator, Set.mem_Ioi, A, prefixAverage, empiricalOpenFreq, x]
    have hC (t : ℝ) (n : ℕ) :
        (μ n : Measure ℝ≥0∞) (Ici (ENNReal.ofReal t)) = ENNReal.ofReal (C t n) := by
      change ((_: ℝ≥0∞) • ∑ j : Fin (n + 1), Measure.dirac (x j.val) : Measure ℝ≥0∞) _ = _
      rw [empiricalMeasure_apply x n _ measurableSet_Ici]
      simp only [Set.indicator, Set.mem_Ici, C, prefixAverage, empiricalClosedFreq, x]
    have hAnonneg t n : 0 ≤ A t n := by
      unfold A empiricalOpenFreq
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
    have hCnonneg t n : 0 ≤ C t n := by
      unfold C empiricalClosedFreq
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
    have hMnonneg t : 0 ≤ M t := brownianCutMass_nonneg f u p _ t
    have hLnonneg t : 0 ≤ L t := by
      unfold L cutMassLeftReal
      split_ifs with h
      · norm_num
      · have : Nonempty {r : ℝ // 0 ≤ r ∧ r < t} := ⟨⟨0, le_rfl, lt_of_not_ge h⟩⟩
        exact le_ciInf (fun _ => brownianCutMass_nonneg f u p _ _)
    have hrat (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ q : ℚ, 0 ≤ (q : ℝ) →
        ENNReal.ofReal (A q n) ≤ ENNReal.ofReal (M q) + ENNReal.ofReal (ε / 2) ∧
        ENNReal.ofReal (M q) ≤ ENNReal.ofReal (A q n) + ENNReal.ofReal (ε / 2) := by
      filter_upwards [hf a (ε / 2) (half_pos hε)] with n hn q hq
      have hh := abs_lt.mp (hn ⟨q, hq⟩)
      rw [← ENNReal.ofReal_add (hMnonneg q) (half_pos hε).le,
        ← ENNReal.ofReal_add (hAnonneg q n) (half_pos hε).le]
      exact ⟨ENNReal.ofReal_le_ofReal (by linarith [hh.2]),
        ENNReal.ofReal_le_ofReal (by linarith [hh.1])⟩
    constructor
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hrat ε hε] with n hn
      let Q := {q : ℚ // s < (q : ℝ)}
      have : Nonempty Q := by
        obtain ⟨q, hq, -⟩ := exists_rat_btwn (lt_add_one s)
        exact ⟨⟨q, hq⟩⟩
      have ha : ENNReal.ofReal (A s n) = ⨆ q : Q, ENNReal.ofReal (A q.1 n) := by
        simpa only [hA] using measure_Ioi_eq_iSup (μ n) s hs
      have hm : ENNReal.ofReal (M s) = ⨆ q : Q, ENNReal.ofReal (M q.1) := by
        simpa only [M, survivalMass, survives, brownianCutMass_eq_probe, BrownianCutDistanceLaw.markTime] using
          survivalMass_eq_iSup (f, u, p) (u a) s (hfin a)
      rw [Real.dist_eq]
      apply abs_sub_lt_of_bounds (hAnonneg s n) (hMnonneg s) hε
      · rw [ha, hm, ENNReal.iSup_add]
        exact iSup_mono fun q => (hn q.val (hs.trans q.property.le)).1
      · rw [ha, hm, ENNReal.iSup_add]
        exact iSup_mono fun q => (hn q.val (hs.trans q.property.le)).2
    · by_cases hs0 : s = 0
      · subst s
        have hzero (n : ℕ) : C 0 n = 1 := by
          simp only [C, empiricalClosedFreq, ENNReal.ofReal_zero, zero_le, ite_true,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (by positivity)
        change Tendsto (C 0) atTop (𝓝 (L 0))
        rw [show C 0 = (fun _ : ℕ => 1) from funext hzero]
        simpa only [L, cutMassLeftReal, le_rfl, ite_true] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
      have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < s}
      have : Nonempty Q := exists_rat_nonneg_lt hs'
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hrat ε hε] with n hn
      have ha : ENNReal.ofReal (C s n) = ⨅ q : Q, ENNReal.ofReal (A q.1 n) := by
        simpa only [hC, hA] using measure_Ici_eq_iInf (μ n) s hs'
      have hm : ENNReal.ofReal (L s) = ⨅ q : Q, ENNReal.ofReal (M q.1) := by
        dsimp only [L]
        rw [← cutMassLeft_eq_ofReal, cutMassLeft_eq_iInf_rat f u p _ hs']
        rfl
      rw [Real.dist_eq]
      apply abs_sub_lt_of_bounds (hCnonneg s n) (hLnonneg s) hε
      · rw [ha, hm, ENNReal.iInf_add]
        exact iInf_mono fun q => (hn q.val q.property.1).1
      · rw [ha, hm, ENNReal.iInf_add]
        exact iInf_mono fun q => (hn q.val q.property.1).2
  constructor
  · intro i hi s hs
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (hboth a s hs).1
  · intro i hi s hs
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (hboth a s hs).2

/-- Almost surely, the open and closed empirical separation frequencies converge at every
positive label and every nonnegative real horizon. -/
theorem ae_separationFrequency (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), SeparationFrequency (e ω) (v ω) (points ω) := by
  filter_upwards [ae_all_iff.mpr (ae_finite_probe_counts hP),
    ae_all_iff.mpr (ae_uniform_empiricalOpenFreq_rat hP)] with ω hfin hf
  exact separationFrequency_of_rat _ _ _ hfin hf

/-- The clock at each positive label is infinite almost surely. -/
theorem ae_cutTree_positive_label_clock_eq_top (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℕ, 1 ≤ i →
      (routedCutTree (e ω) (v ω) (points ω)).τ (cutLabel (e ω) (v ω) (points ω) i) = ⊤ := by
  have hs := ae_all_iff.mpr (fun a => ae_all_iff.mpr (ae_positive_survives_with_other hP a))
  filter_upwards [hs, ae_cutTree_pair_clock hP, ae_cutTree_compact_realTree hP]
    with ω hsurv hc ht i hi
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  apply iSup_le
  intro n
  obtain ⟨k, hk, hs⟩ := hsurv a n
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let T := routedCutTree (e ω) (v ω) (points ω)
  let r := cutTreeRoot (e ω) (v ω) (points ω)
  let L := cutLabel (e ω) (v ω) (points ω)
  let m := meet r (L (a + 1)) (L (b + 1))
  have hτ : T.τ m = separation (e ω) (v ω) (points ω) (a + 1) (b + 1) :=
    hc a b (by omega)
  have hle : T.τ m ≤ T.τ (L (a + 1)) := by
    change clock r (T.ν : Measure _) m ≤ clock r (T.ν : Measure _) (L (a + 1))
    unfold clock
    exact lintegral_mono_set (segment_prefix ht.2 (meet_mem_left ht.2 r _ _))
  rw [← hτ] at hs
  simpa only [ENNReal.ofReal_natCast] using hs.le.trans hle

private theorem cutMassAt_zero (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (i : ℕ) : cutMassAt f u p i 0 = 1 := by
  have hcomp : fullComponent (cutSet f u p) 0 (crtMark f u i) = univ := by
    ext x
    rw [mem_fullComponent_iff_disjoint_segment (Coding.fourPoint (codedExcursion f))
      (fun a b => (Coding.isRealTree (codedExcursion f) a b).1), cutSet_nonpos f u p le_rfl]
    simp
  unfold cutMassAt brownianCutMass fullComponentMass
  simp [hcomp]

/-- At the meet of distinct positive labels, the mass on the side of the first label is
its CRT component mass at their first separation. -/
theorem ae_cutTree_pair_side_mass (hP : IsBrownianCutRainSource P e v points ξ)
    (hnoatom : ∀ᵐ ω ∂(P : Measure Ω), ∀ z : CutTreeCarrier (e ω) (v ω) (points ω),
      ((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω))) {z} = 0) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      ((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
        (side (meet (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))
          (cutLabel (e ω) (v ω) (points ω) (j + 1)))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))) =
        cutMassAt (e ω) (v ω) (points ω) (i + 1)
          (separation (e ω) (v ω) (points ω) (i + 1) (j + 1)).toReal := by
  have hmass := ae_cutTree_mass_identities hP (ae_separationFrequency hP) hnoatom
    (ae_brownianCutMass_pos hP) (ae_positive_separation_ne_top hP)
  filter_upwards [hmass, ae_cutTree_pair_clock hP, ae_cutTree_height hP, ae_cutTree_geometry hP,
    ae_cutTree_meet_positive_labels hP, ae_cutTree_positive_labels_distinct hP]
    with ω hm hc hh hg hmeet hd i j hij
  let r := cutTreeRoot (e ω) (v ω) (points ω)
  let L := cutLabel (e ω) (v ω) (points ω)
  let x := meet r (L (i + 1)) (L (j + 1))
  obtain ⟨⟨-, ht⟩, -, -, hLeaves, -, -, -⟩ := hg
  let nodeCutTreeNontrivial : Nontrivial (CutTreeCarrier (e ω) (v ω) (points ω)) :=
    ⟨⟨L 0, r, hLeaves.2.1⟩⟩
  have hm' := hmeet i j hij (hd i j hij)
  have hn : ¬ RealTree.IsLeaf x := by
    intro hl
    have hdeg := (isLeaf_iff_degree_eq_one ht x).mp hl
    have hb : 3 ≤ RealTree.degree x := hm'.1
    rw [hdeg] at hb
    norm_num at hb
  have hx := hh (i + 1) (by omega) x hm'.2.1.1 hn
  rw [hc i j hij] at hx
  exact (hm (i + 1) (by omega) x hm'.2.1.1 _ ENNReal.toReal_nonneg hx).2 hm'.2.1 hn

/-- At every finite clock on a positive-label ancestral segment, the height is the cumulative
CRT mass, the cone has the left-limit mass, and the side has the closed-horizon mass. -/
theorem ae_cutTree_clock_mass_identities (hP : IsBrownianCutRainSource P e v points ξ)
    (hnoatom : ∀ᵐ ω ∂(P : Measure Ω), ∀ z : CutTreeCarrier (e ω) (v ω) (points ω),
      ((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω))) {z} = 0) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ), 1 ≤ i →
      ∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
        x ∈ RealTree.segment (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) i) →
        let T := routedCutTree (e ω) (v ω) (points ω)
        let s := (T.τ x).toReal
        T.τ x ≠ ⊤ →
        dist (cutTreeRoot (e ω) (v ω) (points ω)) x =
            cumulativeMass (e ω) (v ω) (points ω) i s ∧
          (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
            (descendants (cutTreeRoot (e ω) (v ω) (points ω)) x) =
              cutMassLeft (e ω) (v ω) (points ω) i s ∧
          (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
            (side x (cutLabel (e ω) (v ω) (points ω) i)) =
              cutMassAt (e ω) (v ω) (points ω) i s := by
  have hmass := ae_cutTree_mass_identities hP (ae_separationFrequency hP) hnoatom
    (ae_brownianCutMass_pos hP) (ae_positive_separation_ne_top hP)
  filter_upwards [hmass, ae_cutTree_height hP, ae_cutTree_positive_label_clock_eq_top hP,
    ae_cutTree_geometry hP]
    with ω hm hh hInf hg i hi x hx
  dsimp only
  intro hfin
  let T := routedCutTree (e ω) (v ω) (points ω)
  let r := cutTreeRoot (e ω) (v ω) (points ω)
  let L := cutLabel (e ω) (v ω) (points ω)
  obtain ⟨⟨-, ht⟩, -, hdeg, hLeaves, -, -, -⟩ := hg
  have hne : x ≠ L i := fun h => hfin (h.symm ▸ hInf i hi)
  by_cases hxr : x = r
  · have hl : L i ≠ r := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact (hLeaves.2.2 a).2
    let nodeCutTreeNontrivial : Nontrivial (CutTreeCarrier (e ω) (v ω) (points ω)) :=
      ⟨⟨L i, r, hl⟩⟩
    have hLeaf := (isLeaf_iff_degree_eq_one ht r).mpr hdeg
    have hs : side r (L i) = univ := by
      ext y
      rw [mem_side_iff ht]
      simp only [mem_univ, iff_true]
      by_cases hyr : y = r
      · exact Or.inl hyr
      · exact Or.inr fun h => (hLeaf y (L i) h).elim
          (fun h => hyr h.symm) (fun h => hl h.symm)
    have hτ : T.τ r = 0 := by
      change ∫⁻ y in RealTree.segment r r, _ ∂(RealTree.lengthMeasure _) = 0
      have hzero := RealTree.lengthMeasure_segment
        (RootedSampledReconstruction.fourPoint_of_isRealTree ht) (ht r r).1
      rw [dist_self, ENNReal.ofReal_zero] at hzero
      exact setLIntegral_measure_zero _ _ hzero
    rw [hxr, show (routedCutTree (e ω) (v ω) (points ω)).τ r = 0 from hτ,
      ENNReal.toReal_zero, dist_self, cumulativeMass_zero, descendants_root, hs,
      measure_univ, cutMassAt_zero]
    simp [cutMassLeft]
  · have hn : ¬ RealTree.IsLeaf x := fun h => (h r (L i) hx).elim hxr hne
    have hheight := hh i hi x hx hn
    obtain ⟨hcone, hside⟩ := hm i hi x hx _ ENNReal.toReal_nonneg hheight
    exact ⟨hheight, hcone, hside ⟨hx, hne⟩ hn⟩

/-- **B3, item 2, unconditional.** The side mass at the meet of two positive labels is the
closed-horizon component mass at their first separation. -/
theorem ae_cutTree_pair_side_mass_of_source (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j : ℕ, i ≠ j →
      ((routedCutTree (e ω) (v ω) (points ω)).ν :
        Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
        (side (meet (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))
          (cutLabel (e ω) (v ω) (points ω) (j + 1)))
          (cutLabel (e ω) (v ω) (points ω) (i + 1))) =
        cutMassAt (e ω) (v ω) (points ω) (i + 1)
          (separation (e ω) (v ω) (points ω) (i + 1) (j + 1)).toReal :=
  ae_cutTree_pair_side_mass hP (ae_cutTree_noAtoms hP)

/-- **B3, item 3, unconditional.** Height formula, left-limit cone mass and closed-horizon side
mass at every finite clock on a positive-label ancestral segment. -/
theorem ae_cutTree_clock_mass_identities_of_source
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ), 1 ≤ i →
      ∀ x : CutTreeCarrier (e ω) (v ω) (points ω),
        x ∈ RealTree.segment (cutTreeRoot (e ω) (v ω) (points ω))
          (cutLabel (e ω) (v ω) (points ω) i) →
        let T := routedCutTree (e ω) (v ω) (points ω)
        let s := (T.τ x).toReal
        T.τ x ≠ ⊤ →
        dist (cutTreeRoot (e ω) (v ω) (points ω)) x =
            cumulativeMass (e ω) (v ω) (points ω) i s ∧
          (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
            (descendants (cutTreeRoot (e ω) (v ω) (points ω)) x) =
              cutMassLeft (e ω) (v ω) (points ω) i s ∧
          (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
            (side x (cutLabel (e ω) (v ω) (points ω) i)) =
              cutMassAt (e ω) (v ω) (points ω) i s :=
  ae_cutTree_clock_mass_identities hP (ae_cutTree_noAtoms hP)

end AdditiveCoalescentCoupling.CutTreeClock
