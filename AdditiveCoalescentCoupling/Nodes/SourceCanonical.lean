module

public import AdditiveCoalescentCoupling.Nodes.SourcePullback
public import AdditiveCoalescentCoupling.Nodes.KernelRandomization
public import BGW.Fragmentation.SkeletonPoissonCuts
public import BGW.Fragmentation.CodedTreeCuts
public import BGW.Fragmentation.BrownianMarkedCutsAux
public import BGW.Fragmentation.BrownianMarkedCutsAuxSlab
public import BGW.Fragmentation.BrownianMarkedCutsAuxRain
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Source canonicalization by a single unit stick (B12b)

This file proves the canonical law and invariance properties of the normalized slab
coordinates of a Brownian cut-rain source, following Theorem 4.1 of
[KortchemskiThevenin2023]. The main results are:

* B12b.1: `map_slabIntensity_insertStick`, `slabLaw` and `map_eq_slabLaw`: the law of one
  local slab is the canonical single-unit-stick Poisson cut law pushed forward by forgetting the
  stick index;
* B12b.2: `normalizedCoordinates` and `map_normalizedCoordinates`: the joint law of the
  excursion, the uniform times and all normalized slab measures is the canonical product law;
* B12b.3: `rainMeasure_congr_slabMeasures`, `cutSet_congr_slabMeasures` and
  `brownianCutTree_congr_slabMeasures`: the rain measure, the cumulative cut set and the cut
  tree depend on the slab configurations only through their normalized slab measures;
* B12b.4: `slabTests`, `measurable_slabTests` and `slabTests_eq_iff`: a countable measurable
  code determines the normalized slab measures;
* B12b.5: `map_eq_of_common_code`: a common measurable code whose equality is measurable
  transfers the joint law of almost-everywhere measurable observables between two probability
  spaces, without requiring global measurability of those observables.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.Fragmentation.MarkedPoissonCuts
open BGW.MetricMeasure BGW.Probability
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

/-! ### B12b.1. Canonical law of one local slab -/

/-- The length sequence of a single unit stick: only stick `0` has length `1`. -/
def unitStick : ℕ → ℝ := fun k => if k = 0 then 1 else 0

/-- View a point of the local slab as a point on stick `0`. -/
def insertStick (p : ℝ≥0 × ℝ) : ℝ≥0 × (ℕ × ℝ) := (p.1, 0, p.2)

/-- Forget the stick index and offset of a globally coded point. -/
def forgetStick (p : ℝ≥0 × (ℕ × ℝ)) : ℝ≥0 × ℝ := (p.1, p.2.2)

theorem measurable_insertStick : Measurable insertStick :=
  measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

theorem measurable_forgetStick : Measurable forgetStick :=
  measurable_fst.prodMk measurable_snd.snd

theorem forgetStick_insertStick : forgetStick ∘ insertStick = id := by
  funext p
  rfl

/-- Pushing the local slab intensity along `insertStick` gives the stick-exhaustion intensity
of the single unit stick. -/
theorem map_slabIntensity_insertStick :
    slabIntensity.map insertStick = stickExhaustionIntensity 1 unitStick := by
  ext A hA
  let μ : Measure ℝ≥0 := lebNN.restrict (Ioc 0 1)
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  have hmap : slabIntensity.map insertStick A = (μ.prod ((Measure.dirac (0 : ℕ)).prod ν)) A := by
    have hJ : insertStick = Prod.map id (fun x : ℝ => ((0 : ℕ), x)) := by
      funext p
      rfl
    calc
      slabIntensity.map insertStick A
          = ((μ.prod ν).map (Prod.map id (fun x : ℝ => ((0 : ℕ), x)))) A := by
              rw [slabIntensity, hJ]
      _ = ((μ.map id).prod (ν.map (fun x : ℝ => ((0 : ℕ), x)))) A := by
              rw [← Measure.map_prod_map μ ν (f := id) (g := fun x : ℝ => ((0 : ℕ), x))
                measurable_id (measurable_const.prodMk measurable_id)]
      _ = (μ.prod ((Measure.dirac (0 : ℕ)).prod ν)) A := by
              simp only [Measure.map_id]
              rw [← Measure.dirac_prod (x := (0 : ℕ)) (ν := ν)]
  rw [hmap, stickExhaustionIntensity, Measure.sum_apply _ hA, tsum_eq_single 0]
  · simp only [unitStick, ite_true]
    rfl
  · intro k hk
    simp [unitStick, hk]

/-- The canonical law of one normalized local slab, obtained from the single-unit-stick
Poisson cut law by forgetting the stick index and offset. -/
noncomputable def slabLaw : Measure (Measure (ℝ≥0 × ℝ)) :=
  (stickExhaustionCutLaw 1 unitStick).map (fun μ => μ.map forgetStick)

instance sourceCanonicalIsProbabilityMeasureSlabLaw : IsProbabilityMeasure slabLaw := by
  have := stickExhaustionCutLaw_isProbability 1 unitStick
  unfold slabLaw
  infer_instance

/-- Every Poisson random measure on the local slab has the canonical law `slabLaw`. -/
theorem map_eq_slabLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × ℝ)}
    (hξ : IsPoissonRandomMeasure P ξ slabIntensity) :
    P.map ξ = slabLaw := by
  have hJ := MarkedPoissonCuts.prm_map hξ insertStick measurable_insertStick
  rw [map_slabIntensity_insertStick] at hJ
  have hlaw := map_isPoissonRandomMeasure_stickExhaustion hJ
  have hF := congrArg (fun ν : Measure (Measure (ℝ≥0 × (ℕ × ℝ))) =>
    ν.map (fun μ => μ.map forgetStick)) hlaw
  rw [Measure.map_map (f := fun ω => (ξ ω).map insertStick)
    (g := fun μ : Measure (ℝ≥0 × (ℕ × ℝ)) => μ.map forgetStick)
    (Measure.measurable_map _ measurable_forgetStick)
    ((Measure.measurable_map _ measurable_insertStick).comp hξ.measurable)] at hF
  have hcomp : (fun μ : Measure (ℝ≥0 × (ℕ × ℝ)) => μ.map forgetStick) ∘
      (fun ω : Ω => (ξ ω).map insertStick) = fun ω => ξ ω := by
    funext ω
    rw [Function.comp_apply, Measure.map_map measurable_forgetStick measurable_insertStick,
      forgetStick_insertStick, Measure.map_id]
  rw [hcomp] at hF
  exact hF

/-! ### B12b.2. Canonical law of all normalized coordinates -/

/-- The excursion, the uniform times and all normalized slab measures of a source. -/
noncomputable def normalizedCoordinates {Ω : Type*} (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I)
    (points : Ω → RainSlab → FiniteSlab) :
    Ω → (C(I, ℝ) × (ℕ → I)) × (RainSlab → Measure (ℝ≥0 × ℝ)) :=
  fun ω => ((e ω, v ω), slabMeasures (points ω))

private theorem sourceCanonical_markCoordinates_map {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (fun ω => (e ω, v ω)) = brownianMarkCoordinatesLaw.toMeasure := by
  rw [hP.independent_excursion_times.map_prod_eq_prod_map_map
    hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable,
    hP.excursion_law, hP.time_law]
  rfl

/-- The joint law of the excursion, the uniform times and all normalized slab measures is the
canonical product law. -/
theorem map_normalizedCoordinates {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (normalizedCoordinates e v points) =
      brownianMarkCoordinatesLaw.toMeasure.prod
        (Measure.infinitePi (fun _ : RainSlab => slabLaw)) := by
  have hSlabMeas : ∀ q, Measurable (fun ω => slabMeasures (points ω) q) :=
    fun q => SourcePullback.measurable_slabMeasures_comp hP.measurable_points q
  have hSlabMeasFun : Measurable (slabMeasures : (RainSlab → FiniteSlab) →
      (RainSlab → Measure (ℝ≥0 × ℝ))) :=
    measurable_pi_iff.mpr SourcePullback.measurable_slabMeasures
  have hSlabMeasComp : Measurable (fun ω : Ω => slabMeasures (points ω)) :=
    measurable_pi_iff.mpr hSlabMeas
  have hIndep : IndepFun (fun ω => (e ω, v ω)) (fun ω => slabMeasures (points ω))
      (P : Measure Ω) :=
    hP.independent_marks_slabs.comp measurable_id hSlabMeasFun
  have hZ : (P : Measure Ω).map (fun ω => (e ω, v ω)) = brownianMarkCoordinatesLaw.toMeasure :=
    sourceCanonical_markCoordinates_map hP
  have hSlabLaw (q : RainSlab) :
      (P : Measure Ω).map (fun ω => slabMeasures (points ω) q) = slabLaw := by
    have hrepr : (fun ω => slabMeasures (points ω) q) =ᵐ[(P : Measure Ω)] fun ω => ξ ω q := by
      filter_upwards [hP.representation q] with ω hω
      exact hω.symm
    rw [Measure.map_congr hrepr]
    exact map_eq_slabLaw (hP.poisson_slabs q)
  have hSlabs : (P : Measure Ω).map (fun ω => slabMeasures (points ω)) =
      Measure.infinitePi (fun _ : RainSlab => slabLaw) := by
    have hindep : iIndepFun (fun q ω => slabMeasures (points ω) q) (P : Measure Ω) :=
      hP.independent_slabs.comp (fun _ => finiteSlabMeasure)
        (fun _ => measurable_finiteSlabMeasure)
    calc
      (P : Measure Ω).map (fun ω => slabMeasures (points ω))
          = (P : Measure Ω).map (fun ω (q : RainSlab) => slabMeasures (points ω) q) := rfl
      _ = Measure.infinitePi (fun q : RainSlab =>
            (P : Measure Ω).map (fun ω => slabMeasures (points ω) q)) :=
            iIndepFun.map_fun_eq_infinitePi_map hSlabMeas hindep
      _ = Measure.infinitePi (fun _ : RainSlab => slabLaw) := by
            simp only [hSlabLaw]
  calc
    (P : Measure Ω).map (normalizedCoordinates e v points)
        = (P : Measure Ω).map (fun ω => ((e ω, v ω), slabMeasures (points ω))) := rfl
    _ = ((P : Measure Ω).map (fun ω => (e ω, v ω))).prod
          ((P : Measure Ω).map (fun ω => slabMeasures (points ω))) :=
          hIndep.map_prod_eq_prod_map_map
            (hP.measurable_excursion.prodMk hP.measurable_times).aemeasurable
            hSlabMeasComp.aemeasurable
    _ = brownianMarkCoordinatesLaw.toMeasure.prod
          (Measure.infinitePi (fun _ : RainSlab => slabLaw)) := by
          rw [hZ, hSlabs]

/-! ### B12b.3. The cut-tree is invariant under slab permutations -/

private theorem slabMeasures_apply (p : RainSlab → FiniteSlab) (q : RainSlab)
    {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) :
    slabMeasures p q B = ∑ i : Fin (p q).1, B.indicator (fun _ => (1 : ℝ≥0∞)) ((p q).2 i) := by
  simp only [slabMeasures, List.map_ofFn, List.sum_ofFn, Measure.coe_finsetSum,
    Finset.sum_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => Measure.dirac_apply' _ hB

/-- The rain measure on the CRT depends on the slab configurations only through their
normalized slab measures. -/
theorem rainMeasure_congr_slabMeasures {e : C(I, ℝ)} {v : ℕ → I}
    {p p' : RainSlab → FiniteSlab} (h : slabMeasures p = slabMeasures p') :
    rainMeasure e v p = rainMeasure e v p' := by
  classical
  let g := codedExcursion e
  let x := codedMarks e v
  let h4 := Coding.fourPoint g
  let hseg := fun a b : Coding.Space g => (Coding.isRealTree g a b).1
  let ℓ := sampledStickSequence x
  let Φ (q : RainSlab) (a : ℝ≥0 × ℝ) : ℝ≥0 × Coding.Space g :=
    (⟨(q.2.1 : ℝ) + (a.1 : ℝ), add_nonneg (Nat.cast_nonneg _) a.1.2⟩,
      realizedCutPoint h4 hseg x q.1 ((q.2.2 : ℝ) + a.2))
  have hΦ (q : RainSlab) : Measurable (Φ q) := by
    apply Measurable.prodMk
    · apply Measurable.subtype_mk
      exact measurable_const.add (measurable_subtype_coe.comp measurable_fst)
    · exact (measurable_realizedCutPoint h4 hseg x).comp
        (measurable_const.prodMk (measurable_const.add measurable_snd))
  have hBmeas (q : RainSlab) (A : Set (ℝ≥0 × Coding.Space g)) (hA : MeasurableSet A) :
      MeasurableSet {a : ℝ≥0 × ℝ | 0 < a.1 ∧ a.1 ≤ 1 ∧ 0 < a.2 ∧ a.2 < 1 ∧
        0 < (q.2.2 : ℝ) + a.2 ∧ (q.2.2 : ℝ) + a.2 < ℓ q.1 ∧ Φ q a ∈ A} := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt (f := fun _ : ℝ≥0 × ℝ => (0 : ℝ≥0))
        (g := fun a : ℝ≥0 × ℝ => a.1) measurable_const measurable_fst
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_le (f := fun a : ℝ≥0 × ℝ => a.1)
        (g := fun _ : ℝ≥0 × ℝ => (1 : ℝ≥0)) measurable_fst measurable_const
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const measurable_snd
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_snd measurable_const
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const (measurable_const.add measurable_snd)
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt (measurable_const.add measurable_snd) measurable_const
    · exact hA.preimage (hΦ q)
  have hsum (points : RainSlab → FiniteSlab) (A : Set (ℝ≥0 × Coding.Space g))
      (hA : MeasurableSet A) (q : RainSlab) :
      (∑ i : Fin (points q).1,
        let a := (points q).2 i
        if 0 < a.1 ∧ a.1 ≤ 1 ∧ 0 < a.2 ∧ a.2 < 1 ∧
            0 < (q.2.2 : ℝ) + a.2 ∧ (q.2.2 : ℝ) + a.2 < ℓ q.1 then
          A.indicator (fun _ => (1 : ℝ≥0∞)) (Φ q a)
        else 0) =
      slabMeasures points q {a : ℝ≥0 × ℝ | 0 < a.1 ∧ a.1 ≤ 1 ∧ 0 < a.2 ∧ a.2 < 1 ∧
        0 < (q.2.2 : ℝ) + a.2 ∧ (q.2.2 : ℝ) + a.2 < ℓ q.1 ∧ Φ q a ∈ A} := by
    rw [slabMeasures_apply points q (hBmeas q A hA)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    by_cases hv : 0 < ((points q).2 i).1 ∧ ((points q).2 i).1 ≤ 1 ∧
        0 < ((points q).2 i).2 ∧ ((points q).2 i).2 < 1 ∧
        0 < (q.2.2 : ℝ) + ((points q).2 i).2 ∧
        (q.2.2 : ℝ) + ((points q).2 i).2 < ℓ q.1
    · by_cases hmem : Φ q ((points q).2 i) ∈ A <;> simp [hv, hmem]
    · simp [hv, Set.indicator_apply]
      tauto
  ext A hA
  change geometricRainMeasure h4 hseg x p A = geometricRainMeasure h4 hseg x p' A
  rw [geometricRainMeasure_apply h4 hseg x p A hA,
    geometricRainMeasure_apply h4 hseg x p' A hA]
  apply tsum_congr
  intro q
  rw [hsum p A hA q, hsum p' A hA q]
  rw [h]

/-- The cumulative cut set depends on the slab configurations only through their normalized
slab measures. -/
theorem cutSet_congr_slabMeasures {e : C(I, ℝ)} {v : ℕ → I}
    {p p' : RainSlab → FiniteSlab} (h : slabMeasures p = slabMeasures p') :
    cutSet e v p = cutSet e v p' := by
  let g := codedExcursion e
  let h4 := Coding.fourPoint g
  let hseg := fun a b : Coding.Space g => (Coding.isRealTree g a b).1
  funext t
  change brownianCutLocations e v p t = brownianCutLocations e v p' t
  rw [brownianCutLocations, brownianCutLocations,
    geometricRain_eq_rainCuts h4 hseg (codedMarks e v) p,
    geometricRain_eq_rainCuts h4 hseg (codedMarks e v) p']
  have hμ : geometricRainMeasure h4 hseg (codedMarks e v) p =
      geometricRainMeasure h4 hseg (codedMarks e v) p' :=
    rainMeasure_congr_slabMeasures h
  rw [hμ]

/-- The Brownian cut tree depends on the slab configurations only through their normalized
slab measures. -/
theorem brownianCutTree_congr_slabMeasures {e : C(I, ℝ)} {v : ℕ → I}
    {p p' : RainSlab → FiniteSlab} (h : slabMeasures p = slabMeasures p') :
    brownianCutTree e v p = brownianCutTree e v p' := by
  have hcuts : brownianCutLocations e v p = brownianCutLocations e v p' := by
    funext t
    exact congrFun (cutSet_congr_slabMeasures h) t
  simp only [brownianCutTree, brownianCutDistanceArray, hcuts]

/-! ### B12b.4. A countable code for the normalized slab measures -/

namespace SourceCanonical

/-- The intersection of the generating sets indexed by a finite set `s`. -/
def slabTestSet (s : Finset ℕ) : Set (ℝ≥0 × ℝ) :=
  ⋂ n ∈ s, MeasurableSpace.natGeneratingSequence (ℝ≥0 × ℝ) n

theorem measurableSet_slabTestSet (s : Finset ℕ) : MeasurableSet (slabTestSet s) :=
  MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    MeasurableSpace.measurableSet_natGeneratingSequence n

end SourceCanonical

/-- The countable code `slabTests p q s` of the normalized slab measure at `q`, evaluated on
the generating-set intersection indexed by the finite set `s`. -/
noncomputable def slabTests (p : RainSlab → FiniteSlab) (q : RainSlab) (s : Finset ℕ) : ℝ≥0∞ :=
  slabMeasures p q (SourceCanonical.slabTestSet s)

theorem measurable_slabTests : Measurable slabTests := by
  apply measurable_pi_iff.mpr
  intro q
  apply measurable_pi_iff.mpr
  intro s
  exact (Measure.measurable_coe (SourceCanonical.measurableSet_slabTestSet s)).comp
    (SourcePullback.measurable_slabMeasures q)

instance sourceCanonicalIsFiniteMeasure_slabMeasures (p : RainSlab → FiniteSlab) (q : RainSlab) :
    IsFiniteMeasure (slabMeasures p q) := by
  constructor
  rw [slabMeasures_apply p q MeasurableSet.univ]
  simp

/-- Two slab configurations have the same normalized slab measures iff they have the same
countable code. -/
theorem slabTests_eq_iff (p p' : RainSlab → FiniteSlab) :
    slabTests p = slabTests p' ↔ slabMeasures p = slabMeasures p' := by
  constructor
  · intro h
    funext q
    have hq : slabTests p q = slabTests p' q := congrFun h q
    let C : Set (Set (ℝ≥0 × ℝ)) := Set.range SourceCanonical.slabTestSet
    have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (ℝ≥0 × ℝ)) := by
      apply le_antisymm
      · apply MeasurableSpace.generateFrom_le
        rintro _ ⟨s, rfl⟩
        exact SourceCanonical.measurableSet_slabTestSet s
      · rw [← MeasurableSpace.generateFrom_natGeneratingSequence (ℝ≥0 × ℝ)]
        apply MeasurableSpace.generateFrom_mono
        intro A hA
        rcases hA with ⟨n, rfl⟩
        refine ⟨{n}, ?_⟩
        simp [SourceCanonical.slabTestSet]
    have hC : IsPiSystem C := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
      refine ⟨s ∪ t, ?_⟩
      ext x
      simp only [SourceCanonical.slabTestSet, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union]
      constructor
      · intro h
        exact ⟨fun n hn => h n (Or.inl hn), fun n hn => h n (Or.inr hn)⟩
      · rintro ⟨hs, ht⟩ n (hn | hn)
        · exact hs n hn
        · exact ht n hn
    refine MeasureTheory.ext_of_generate_finite C hgen.symm hC ?_ ?_
    · intro A hA
      rcases hA with ⟨s, rfl⟩
      exact congrFun hq s
    · simpa [slabTests, SourceCanonical.slabTestSet] using congrFun hq ∅
  · intro h
    funext q s
    change slabMeasures p q (SourceCanonical.slabTestSet s) = slabMeasures p' q (SourceCanonical.slabTestSet s)
    rw [h]

/-! ### B12b.5. Transfer of the joint law by a common measurable code -/

/-- If two probability spaces carry the same measurable code `Z` (with measurable equality in
the code space), and the almost-everywhere measurable observables `Y₁`, `Y₂` are compatible
with that code, then `Y₁` and `Y₂` have the same law. The second source space is standard
Borel and nonempty, so kernel randomization applies to it. -/
theorem map_eq_of_common_code
    {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [StandardBorelSpace Ω₂] [Nonempty Ω₂] [MeasurableEq α]
    {Z₁ : Ω₁ → α} {Z₂ : Ω₂ → α} {Y₁ : Ω₁ → β} {Y₂ : Ω₂ → β}
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hZ : P₁.map Z₁ = P₂.map Z₂)
    (hY₁ : AEMeasurable Y₁ P₁) (hY₂ : AEMeasurable Y₂ P₂)
    (hcompat : ∀ ω₁ ω₂, Z₁ ω₁ = Z₂ ω₂ → Y₁ ω₁ = Y₂ ω₂) :
    P₁.map Y₁ = P₂.map Y₂ := by
  obtain ⟨G, hG, hGmap⟩ :=
    exists_measurable_map_eq_prod_volume P₂ Z₂ id hZ₂.aemeasurable aemeasurable_id
  let Q : Measure (Ω₁ × unitInterval) := P₁.prod (volume : Measure unitInterval)
  let W : Ω₁ × unitInterval → Ω₂ := fun p => G (Z₁ p.1, p.2)
  have hWmeas : Measurable W := hG.comp ((hZ₁.comp measurable_fst).prodMk measurable_snd)
  have hQpair : Q.map (fun p : Ω₁ × unitInterval => (Z₁ p.1, p.2)) =
      (P₂.map Z₂).prod (volume : Measure unitInterval) := by
    rw [← hZ]
    have h := (Measure.map_prod_map P₁ (volume : Measure unitInterval) hZ₁ measurable_id).symm
    rw [Measure.map_id] at h
    rw [show (fun p : Ω₁ × unitInterval => (Z₁ p.1, p.2)) = Prod.map Z₁ id from rfl, h]
  have hpair : Q.map (fun p : Ω₁ × unitInterval => (Z₁ p.1, W p)) =
      P₂.map (fun ω => (Z₂ ω, ω)) := by
    calc
      Q.map (fun p : Ω₁ × unitInterval => (Z₁ p.1, W p))
          = Q.map ((fun q : α × unitInterval => (q.1, G q)) ∘
              (fun p : Ω₁ × unitInterval => (Z₁ p.1, p.2))) := rfl
      _ = (Q.map (fun p : Ω₁ × unitInterval => (Z₁ p.1, p.2))).map
            (fun q : α × unitInterval => (q.1, G q)) :=
            (Measure.map_map (measurable_fst.prodMk hG)
              ((hZ₁.comp measurable_fst).prodMk measurable_snd)).symm
      _ = ((P₂.map Z₂).prod (volume : Measure unitInterval)).map
            (fun q : α × unitInterval => (q.1, G q)) := by rw [hQpair]
      _ = P₂.map (fun ω => (Z₂ ω, ω)) := hGmap
  have hWlaw : Q.map W = P₂ := by
    have h2 := congrArg (fun ν : Measure (α × Ω₂) => ν.map Prod.snd) hpair
    have hFmeas : Measurable (fun p : Ω₁ × unitInterval => (Z₁ p.1, W p)) :=
      Measurable.prodMk (hZ₁.comp measurable_fst) hWmeas
    have hZmeas : Measurable (fun ω : Ω₂ => (Z₂ ω, ω)) :=
      Measurable.prodMk hZ₂ measurable_id
    rw [Measure.map_map measurable_snd hFmeas] at h2
    rw [Measure.map_map measurable_snd hZmeas] at h2
    simpa [W, Function.comp_def] using h2
  have hS : MeasurableSet {q : α × Ω₂ | q.1 = Z₂ q.2} :=
    measurableSet_eq_fun measurable_fst (hZ₂.comp measurable_snd)
  have hgraph : ∀ᵐ p ∂Q, Z₁ p.1 = Z₂ (W p) := by
    have hmem : ∀ᵐ q ∂(P₂.map (fun ω => (Z₂ ω, ω))), q ∈ {q : α × Ω₂ | q.1 = Z₂ q.2} :=
      (ae_map_iff (hZ₂.prodMk measurable_id).aemeasurable hS).mpr
        (Filter.Eventually.of_forall fun ω => rfl)
    rw [← hpair] at hmem
    have hFmeas : AEMeasurable (fun p : Ω₁ × unitInterval => (Z₁ p.1, W p)) Q :=
      ((hZ₁.comp measurable_fst).prodMk hWmeas).aemeasurable
    exact (ae_map_iff hFmeas hS).mp hmem
  have hYeq : ∀ᵐ p ∂Q, Y₁ p.1 = Y₂ (W p) :=
    hgraph.mono fun p hp => hcompat p.1 (W p) hp
  have hQfst : Q.map Prod.fst = P₁ := by
    change (P₁.prod (volume : Measure unitInterval)).map Prod.fst = P₁
    rw [Measure.map_fst_prod]
    simp
  have hWqmp : QuasiMeasurePreserving W Q P₂ :=
    ⟨hWmeas, by rw [hWlaw]⟩
  have hmap1 : Q.map (Y₁ ∘ Prod.fst) = P₁.map Y₁ := by
    rw [Measure.map_congr (Measure.quasiMeasurePreserving_fst.ae_eq_comp hY₁.ae_eq_mk)]
    rw [← Measure.map_map hY₁.measurable_mk measurable_fst, hQfst]
    rw [← Measure.map_congr hY₁.ae_eq_mk]
  have hmap2 : Q.map (Y₂ ∘ W) = P₂.map Y₂ := by
    rw [Measure.map_congr (hWqmp.ae_eq_comp hY₂.ae_eq_mk)]
    rw [← Measure.map_map hY₂.measurable_mk hWmeas, hWlaw]
    rw [← Measure.map_congr hY₂.ae_eq_mk]
  calc
    P₁.map Y₁ = Q.map (Y₁ ∘ Prod.fst) := hmap1.symm
    _ = Q.map (Y₂ ∘ W) := Measure.map_congr hYeq
    _ = P₂.map Y₂ := hmap2

end AdditiveCoalescentCoupling
