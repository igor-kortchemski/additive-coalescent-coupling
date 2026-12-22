module

public import AdditiveCoalescentCoupling.Nodes.SampledPacGraphBridge
public import BGW.Probability.SkorokhodRepresentationLift
public import BGW.Probability.WeakConvergence
public import BGW.Skorokhod.Continuous
public import BGW.Skorokhod.PolishTightness
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # The excursion limit of the sampled Prim graph (Proposition 3.18) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal Topology unitInterval

namespace AdditiveCoalescentCoupling.SampledPacGraph

open AdditiveCoalescentCoupling.PrimTruncation
open AdditiveCoalescentCoupling.PrimDiscoveryLaw
open AdditiveCoalescentCoupling.PrimWalkLimit
open AdditiveCoalescentCoupling.SampledRankWeight
open BGW.Skorokhod
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Rounding down onto the grid of pre-visit times, with the endpoint assigned to the last cell. -/
private def quantize (n : ℕ) (u : I) : Fin (n + 1) :=
  ⟨min ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem measurable_quantize (n : ℕ) : Measurable (quantize n) :=
  (measurable_of_countable (fun j : ℕ => (⟨min j n, Nat.lt_succ_of_le
    (min_le_right _ _)⟩ : Fin (n + 1)))).comp
    ((measurable_const.mul measurable_subtype_coe).nat_floor)

private theorem quantize_val_of_lt_one {n : ℕ} {u : I} (hu : (u : ℝ) < 1) :
    (quantize n u).val = ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ := by
  apply min_eq_left
  apply Nat.le_of_lt_succ
  exact (Nat.floor_lt (mul_nonneg (by positivity) u.2.1)).2 (mul_lt_of_lt_one_right (by positivity) hu)

private theorem measurePreserving_quantize (n : ℕ) :
    MeasurePreserving (quantize n) volume (vertexLaw n) := by
  refine ⟨measurable_quantize n, ?_⟩
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply (measurable_quantize n) (measurableSet_singleton j)]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let a := gridTime j
  let b : I := ⟨((j.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ), by
    refine ⟨by positivity, (div_le_one hpos).2 ?_⟩
    exact_mod_cast Nat.succ_le_of_lt j.isLt⟩
  have hlt : ∀ᵐ u : I ∂volume, (u : ℝ) < 1 := by
    have hne : ∀ᵐ u : I ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu
    exact lt_of_le_of_ne u.2.2 (fun h => hu (Subtype.ext h))
  have hs : (quantize n ⁻¹' {j}) =ᵐ[(volume : Measure I)] Ico a b := by
    filter_upwards [hlt] with u hu
    apply propext
    change quantize n u = j ↔ (a : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (b : ℝ)
    rw [← Fin.val_eq_val, quantize_val_of_lt_one hu, Nat.floor_eq_iff (mul_nonneg hpos.le u.2.1)]
    change _ ↔ (j.val : ℝ) / _ ≤ (u : ℝ) ∧ (u : ℝ) < ((j.val : ℝ) + 1) / _
    rw [div_le_iff₀ hpos, lt_div_iff₀ hpos, mul_comm (u : ℝ)]
  rw [measure_congr hs, unitInterval.volume_Ico]
  change ENNReal.ofReal (((j.val : ℝ) + 1) / _ - (j.val : ℝ) / _) = _
  rw [← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hpos]
  simpa [vertexLaw, Nat.cast_add] using ENNReal.ofReal_natCast (n + 1)

private theorem tendsto_gridTime_quantize (u : I) :
    Tendsto (fun n => gridTime (quantize n u)) atTop (𝓝 u) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound (n : ℕ) : dist (gridTime (quantize n u)) u ≤ 1 / (n + 1 : ℝ) := by
    let N := ((n + 1 : ℕ) : ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    have hlo : (↑(quantize n u) : ℝ) ≤ N * (u : ℝ) := by
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hN.le u.2.1))
    have hhi : N * (u : ℝ) ≤ (↑(quantize n u) : ℝ) + 1 := by
      change N * (u : ℝ) ≤ (↑(min ⌊N * (u : ℝ)⌋₊ n) : ℝ) + 1
      rw [Nat.cast_min, ← min_add_add_right]
      exact le_min (Nat.lt_floor_add_one _).le
        (by simpa [N, Nat.cast_add] using mul_le_of_le_one_right hN.le u.2.2)
    change dist ((↑(quantize n u) : ℝ) / N) (u : ℝ) ≤ _
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hN).2
      (by rw [mul_comm]; exact hlo)))]
    rw [show (n + 1 : ℝ) = N by simp [N, Nat.cast_add], neg_sub, sub_div' hN.ne',
      div_le_div_iff_of_pos_right hN]
    linarith
  refine squeeze_zero (fun _ => dist_nonneg) hbound ?_
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private theorem tendsto_eval_of_continuous_limit {X : ℕ → D 1 ℝ} {e : C(I, ℝ)}
    (hX : Tendsto X atTop (𝓝 (ofContinuous e))) {t : ℕ → I} {u : I}
    (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun n => X n (t n)) atTop (𝓝 (e u)) := by
  have hsup := tendsto_iSup_dist_of_tendsto_ofContinuous hX
  have hdist : Tendsto (fun n => dist (e (t n)) (e u)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (e.continuous.continuousAt.tendsto.comp ht)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hsup.add hdist)
  refine (dist_triangle _ (e (t n)) _).trans (add_le_add_left ?_ _)
  have hb : BddAbove (range fun v : I => dist (X n v) (e v)) := by
    exact bddAbove_comp_dist (T := 1) zero_le_one (X n) (ofContinuous e) (OrderIso.refl I)
  exact le_ciSup hb (t n)

/-- Evaluate a continuous path at sampled times, retaining the time coordinates. -/
def excursionGraph {ι : Type*} (p : C(I, ℝ) × (ι → I)) : ι → ℝ × ℝ :=
  fun i => (p.2 i, p.1 (p.2 i))

theorem measurable_excursionGraph {ι : Type*} : Measurable (excursionGraph (ι := ι)) := by
  apply measurable_pi_iff.mpr
  intro i
  have ht := (measurable_pi_apply i).comp
    (measurable_snd : Measurable (Prod.snd : C(I, ℝ) × (ι → I) → (ι → I)))
  exact (measurable_subtype_coe.comp ht).prodMk
    (continuous_eval.measurable.comp (measurable_fst.prodMk ht))

/-- The Brownian-excursion graph law at finitely many independent uniform times. -/
def excursionGraphLaw (k : ℕ) : ProbabilityMeasure (Fin k → ℝ × ℝ) :=
  (((excursionLaw : Measure C(I, ℝ)).prod
    (Measure.pi fun _ : Fin k => (volume : Measure I))).toProbabilityMeasure).map excursionGraph

private def cadlagGridGraph (n k : ℕ) (p : D 1 ℝ × (Fin k → Fin (n + 1))) :
    Fin k → ℝ × ℝ :=
  fun i => (gridTime (p.2 i), p.1 (gridTime (p.2 i)))

private theorem measurable_cadlagGridGraph (n k : ℕ) : Measurable (cadlagGridGraph n k) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have ht : Measurable (fun p : D 1 ℝ × (Fin k → Fin (n + 1)) => gridTime (p.2 i)) :=
    (measurable_of_countable gridTime).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_subtype_coe.comp ht).prodMk (measurable_eval₂.comp (measurable_fst.prodMk ht))

private theorem map_cadlagGridGraph (n k : ℕ) :
    ((primWalkLaw n : Measure (D 1 ℝ)).prod (positionLaw n k)).map (cadlagGridGraph n k) =
      ((poissonExcursionLaw n).prod (positionLaw n k)).map (gridGraph n k) := by
  simp only [primWalkLaw, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  have hprod := Measure.map_prod_map (poissonExcursionLaw n) (positionLaw n k)
    (measurable_of_countable (primWalkPath n)) (measurable_id (α := Fin k → Fin (n + 1)))
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map (measurable_cadlagGridGraph n k)
      ((measurable_of_countable (primWalkPath n)).prodMap measurable_id)]
  congr 1

/-- J3 gives the excursion limit for the same finite sampled graph laws as K3–K5. -/
theorem tendsto_sampled_walk_excursionGraph (k : ℕ) :
    Tendsto (fun n => (sampleLaw n k).map (sampleWalk k)) atTop (𝓝 (excursionGraphLaw k)) := by
  obtain ⟨η, X, hX, hXlaw, helaw, hlim⟩ :=
    BGW.Probability.exists_representation_with_lift primWalkLaw excursionLaw
      (ofContinuous (T := 1) (E := ℝ)) lipschitzWith_one_ofContinuous.continuous.measurable
      tendsto_primWalk_law
  let U := Measure.pi fun _ : Fin k => (volume : Measure I)
  let μ := ((η : Measure (I × C(I, ℝ))).prod U).toProbabilityMeasure
  let q (n : ℕ) (u : Fin k → I) : Fin k → Fin (n + 1) := fun i => quantize n (u i)
  have hq (n : ℕ) : MeasurePreserving (q n) U (positionLaw n k) := by
    let _ := primTruncationVertexIsProbabilityMeasure n
    exact measurePreserving_pi _ _ (fun _ => measurePreserving_quantize n)
  let g (n : ℕ) : (I × C(I, ℝ)) × (Fin k → I) → Fin k → ℝ × ℝ :=
    cadlagGridGraph n k ∘ Prod.map (X n) (q n)
  let f : (I × C(I, ℝ)) × (Fin k → I) → Fin k → ℝ × ℝ :=
    excursionGraph ∘ Prod.map Prod.snd id
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_cadlagGridGraph n k).comp ((hX n).prodMap (hq n).measurable)
  have hf : Measurable f := measurable_excursionGraph.comp (measurable_snd.prodMap measurable_id)
  have hae : ∀ᵐ p : (I × C(I, ℝ)) × (Fin k → I) ∂(μ : Measure _), Tendsto (fun n => X n p.1) atTop (𝓝 (ofContinuous p.1.2)) := by
    have hfst : (μ : Measure ((I × C(I, ℝ)) × (Fin k → I))).map Prod.fst = (η : Measure (I × C(I, ℝ))) := by
      dsimp [μ]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hpull : ∀ᵐ p : I × C(I, ℝ)
        ∂(μ : Measure ((I × C(I, ℝ)) × (Fin k → I))).map Prod.fst,
        Tendsto (fun n => X n p) atTop (𝓝 (ofContinuous p.2)) := by
      rwa [hfst]
    exact ae_of_ae_map measurable_fst.aemeasurable hpull
  have hconv : ∀ᵐ p : (I × C(I, ℝ)) × (Fin k → I) ∂(μ : Measure _), Tendsto (fun n => g n p) atTop (𝓝 (f p)) := by
    filter_upwards [hae] with p hp
    apply tendsto_pi_nhds.mpr
    intro i
    have ht := tendsto_gridTime_quantize (p.2 i)
    exact (continuous_subtype_val.continuousAt.tendsto.comp ht).prodMk_nhds
      (tendsto_eval_of_continuous_limit hp ht)
  have hglaw (n : ℕ) : μ.map (g n) = (sampleLaw n k).map (sampleWalk k) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, show (μ : Measure ((I × C(I, ℝ)) × (Fin k → I))) = (η : Measure (I × C(I, ℝ))).prod U from rfl]
    rw [show g n = cadlagGridGraph n k ∘ Prod.map (X n) (q n) from rfl,
      ← Measure.map_map (measurable_cadlagGridGraph n k) ((hX n).prodMap (hq n).measurable),
      ← Measure.map_prod_map _ _ (hX n) (hq n).measurable, hXlaw n, (hq n).map_eq,
      map_cadlagGridGraph, sampleWalk_law_eq]
  have hflaw : μ.map f = excursionGraphLaw k := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change ((η : Measure (I × C(I, ℝ))).prod U).map (excursionGraph ∘ Prod.map Prod.snd id) =
      ((excursionLaw : Measure _).prod U).map excursionGraph
    rw [← Measure.map_map measurable_excursionGraph (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map _ _ measurable_snd measurable_id, helaw, Measure.map_id]
  have h := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto μ hg hf hconv
  simpa only [hglaw, hflaw] using h

end

end AdditiveCoalescentCoupling.SampledPacGraph
