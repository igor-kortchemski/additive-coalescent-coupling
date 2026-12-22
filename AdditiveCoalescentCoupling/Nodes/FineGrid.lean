module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Nodes.ArcCountIdentities
public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.SourceKernelTransfer
public import BGW.ContinuumTrees.LengthMeasure
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawConditional
public import BGW.Fragmentation.BrownianMarkedCuts
public import BGW.Fragmentation.BrownianMarkedCutsAuxCounts
public import BGW.Probability.PoissonRandomMeasure
public import BGW.StableTrees.ExcursionMeasureIntensity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# A measurable spatial grid with unit cell counts (Node R1e, Theorem 4.2)

For a cut-rain source `(e, v, points, ξ)`, we define the rational grid on the sampled arc
`⟦U_i, U_j⟧` by mapping the coding time `arcProbeTime i j (k / m)` to the CRT.  The first
section records the deterministic grid geometry.  The main theorem `ae_exists_fine_grid`
shows that, almost surely, for every sampled arc, every integer horizon `n`, and every grid
length parameter `K`, some mesh `1 / m` has at most one rain atom through `n` in each cell.
The proof conditions on `(e, v)`, where the rain is a Poisson random measure, bounds each
cell's probability of containing at least two atoms by the square of its intensity, applies
the union bound, and transfers the resulting measurable event back to the source.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric unitInterval
open scoped NNReal ENNReal Topology
open BGW.ContinuumTrees BGW.Fragmentation BGW.Fragmentation.BrownianCutDistanceLaw BGW.Probability
open BGW.MetricMeasure

namespace AdditiveCoalescentCoupling.FineGrid

/-- The rational probe on `⟦U_i, U_j⟧` at clipped distance `k / m` from `U_i`. -/
noncomputable def gridPoint (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ) : CRT f :=
  Coding.projection (codedExcursion f)
    (arcProbeTime i j ((k : ℚ) / (m : ℚ)) (f, u))

/-- Every grid point lies in the countable family of rational probes. -/
theorem gridPoint_mem_probeRange (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ) :
    gridPoint f u i j m k ∈ ProbeRange f u i j :=
  ⟨(k : ℚ) / (m : ℚ), rfl⟩

private lemma gridPoint_spec (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ) :
    gridPoint f u i j m k ∈ RealTree.segment (crtMark f u i) (crtMark f u j) ∧
      dist (crtMark f u i) (gridPoint f u i j m k) =
        max 0 (min ((((k : ℚ) / (m : ℚ)) : ℚ) : ℝ)
          (dist (crtMark f u i) (crtMark f u j))) := by
  simpa [gridPoint] using arcProbeTime_spec f u i j ((k : ℚ) / (m : ℚ))

/-- Every grid point lies on the sampled arc `⟦U_i, U_j⟧`. -/
theorem gridPoint_mem_segment (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ) :
    gridPoint f u i j m k ∈ RealTree.segment (crtMark f u i) (crtMark f u j) :=
  (gridPoint_spec f u i j m k).1

/-- The radial coordinate of a grid point is the clipped rational distance `k / m`. -/
theorem gridPoint_dist_eq (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ) :
    dist (crtMark f u i) (gridPoint f u i j m k) =
      max 0 (min ((((k : ℚ) / (m : ℚ)) : ℚ) : ℝ)
        (dist (crtMark f u i) (crtMark f u j))) :=
  (gridPoint_spec f u i j m k).2

/-- The grid starts at `U_i`. -/
theorem gridPoint_zero (f : C(I, ℝ)) (u : ℕ → I) (i j m : ℕ) :
    gridPoint f u i j m 0 = crtMark f u i := by
  have h := (gridPoint_spec f u i j m 0).2
  simp only [Nat.cast_zero, zero_div, Rat.cast_zero, min_eq_left dist_nonneg, max_eq_left le_rfl]
    at h
  exact (dist_eq_zero.mp h).symm

/-- When `K ≥ d(U_i, U_j)`, the grid ends at `U_j`. -/
theorem gridPoint_end (f : C(I, ℝ)) (u : ℕ → I) (i j m K : ℕ) (hm : 0 < m)
    (hK : dist (crtMark f u i) (crtMark f u j) ≤ (K : ℝ)) :
    gridPoint f u i j m (K * m) = crtMark f u j := by
  let z := gridPoint f u i j m (K * m)
  have hspec := gridPoint_spec f u i j m (K * m)
  have hq : (((((K * m : ℕ) : ℚ) / (m : ℚ)) : ℚ) : ℝ) = (K : ℝ) := by
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp [hmq]
  have hdist : dist (crtMark f u i) z = dist (crtMark f u i) (crtMark f u j) := by
    rw [show dist (crtMark f u i) z = _ from hspec.2, hq, min_eq_right hK,
      max_eq_right dist_nonneg]
  have hseg := hspec.1
  rw [RealTree.mem_segment_iff] at hseg
  have hzero : dist z (crtMark f u j) = 0 := by
    linarith [dist_nonneg (x := z) (y := crtMark f u j), hdist, hseg]
  exact dist_eq_zero.mp hzero

/-- The distance from `U_i` to the `k`-th grid point is monotone in `k`. -/
theorem gridPoint_coord_mono (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ) (hm : 0 < m) :
    dist (crtMark f u i) (gridPoint f u i j m k) ≤
      dist (crtMark f u i) (gridPoint f u i j m (k + 1)) := by
  rw [(gridPoint_spec f u i j m k).2, (gridPoint_spec f u i j m (k + 1)).2]
  have hq : ((((k : ℚ) / (m : ℚ)) : ℚ) : ℝ) ≤
      (((((k + 1 : ℕ) : ℚ) / (m : ℚ)) : ℚ) : ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  exact max_le_max le_rfl (min_le_min hq le_rfl)

/-- In a real tree, two points of a common segment with ordered radial coordinates are ordered
along that segment, and their distance is the difference of the radial coordinates. -/
private lemma segment_order_data {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X)
    {a b x y : X} (hx : x ∈ RealTree.segment a b) (hy : y ∈ RealTree.segment a b)
    (hxy : dist a x ≤ dist a y) :
    x ∈ RealTree.segment a y ∧ y ∈ RealTree.segment x b ∧
      dist x y = dist a y - dist a x := by
  let h4 := BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht
  obtain ⟨γ, hγ⟩ := (ht a b).1
  have hxcoord : γ (dist a x) = x := RealTree.eq_of_dist_add_dist h4 hγ hx
  have hycoord : γ (dist a y) = y := RealTree.eq_of_dist_add_dist h4 hγ hy
  have hxI : dist a x ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hx
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := x) (y := b)]⟩
  have hyI : dist a y ∈ Set.Icc 0 (dist a b) := by
    rw [RealTree.mem_segment_iff] at hy
    exact ⟨dist_nonneg, by linarith [dist_nonneg (x := y) (y := b)]⟩
  have hd : dist x y = dist a y - dist a x := by
    calc dist x y = dist (γ (dist a x)) (γ (dist a y)) := by rw [hxcoord, hycoord]
      _ = |dist a x - dist a y| := hγ.2.2 _ hxI _ hyI
      _ = |dist a y - dist a x| := abs_sub_comm _ _
      _ = dist a y - dist a x := abs_of_nonneg (sub_nonneg.mpr hxy)
  have hxseg : x ∈ RealTree.segment a y := by
    rw [RealTree.mem_segment_iff, hd]
    linarith
  have hyseg : y ∈ RealTree.segment x b := by
    have hxsum : dist a x + dist x b = dist a b := hx
    have hysum : dist a y + dist y b = dist a b := hy
    rw [RealTree.mem_segment_iff]
    linarith
  exact ⟨hxseg, hyseg, hd⟩

/-- Consecutive grid points preserve the orientation on the sampled arc. -/
theorem gridPoint_consecutive_mem_segment (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ)
    (hm : 0 < m) :
    gridPoint f u i j m k ∈
        RealTree.segment (crtMark f u i) (gridPoint f u i j m (k + 1)) ∧
      gridPoint f u i j m (k + 1) ∈
        RealTree.segment (gridPoint f u i j m k) (crtMark f u j) := by
  have hx := (gridPoint_spec f u i j m k).1
  have hy := (gridPoint_spec f u i j m (k + 1)).1
  have hxy := gridPoint_coord_mono f u i j m k hm
  have hdata := segment_order_data (Coding.isRealTree (codedExcursion f)) hx hy hxy
  exact ⟨hdata.1, hdata.2.1⟩

private lemma clipped_sub_le (m k : ℕ) (hm : 0 < m) (D : ℝ) :
    min ((((k + 1 : ℕ) : ℝ) / (m : ℝ))) D -
        min (((k : ℕ) : ℝ) / (m : ℝ)) D ≤ 1 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk0 : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
  have hk1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  have hstep : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) = (k : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
    rw [hk1]
    field_simp [hmpos.ne']
  rw [hstep]
  by_cases hD : D ≤ (k : ℝ) / (m : ℝ)
  · have hD' : D ≤ (k : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith
    rw [min_eq_right hD', min_eq_right hD, sub_self]
    positivity
  · have hkD : (k : ℝ) / (m : ℝ) ≤ D := le_of_not_ge hD
    rw [min_eq_left hkD]
    have hmin : min ((k : ℝ) / (m : ℝ) + 1 / (m : ℝ)) D ≤
        (k : ℝ) / (m : ℝ) + 1 / (m : ℝ) := min_le_left _ _
    linarith

/-- Consecutive grid points have distance at most `1 / m`. -/
theorem gridPoint_dist_consecutive_le (f : C(I, ℝ)) (u : ℕ → I) (i j m k : ℕ)
    (hm : 0 < m) :
    dist (gridPoint f u i j m k) (gridPoint f u i j m (k + 1)) ≤ 1 / (m : ℝ) := by
  have hx := (gridPoint_spec f u i j m k).1
  have hy := (gridPoint_spec f u i j m (k + 1)).1
  have hxy := gridPoint_coord_mono f u i j m k hm
  have hdata := segment_order_data (Coding.isRealTree (codedExcursion f)) hx hy hxy
  have hspec := (gridPoint_spec f u i j m k).2
  have hspec' := (gridPoint_spec f u i j m (k + 1)).2
  have hk0 : 0 ≤ ((((k : ℚ) / (m : ℚ)) : ℚ) : ℝ) := by positivity
  have hk1 : 0 ≤ (((((k + 1 : ℕ) : ℚ) / (m : ℚ)) : ℚ) : ℝ) := by positivity
  rw [hdata.2.2, hspec', hspec,
    max_eq_right (le_min hk1 dist_nonneg), max_eq_right (le_min hk0 dist_nonneg)]
  have hcast : ((((k : ℚ) / (m : ℚ)) : ℚ) : ℝ) = (k : ℝ) / (m : ℝ) := by norm_num
  have hcast' : (((((k + 1 : ℕ) : ℚ) / (m : ℚ)) : ℚ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by norm_num
  rw [hcast, hcast']
  exact clipped_sub_le m k hm (dist (crtMark f u i) (crtMark f u j))


/-- The coding-time arc count agrees with `N` at the projected endpoints. -/
private lemma arcCount_codingTime_eq_N (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (a b : I) (n : ℕ) :
    arcCount f u p a b (n : ℝ) =
      ArcCountIdentities.N f u p (n : ℝ≥0)
        (Coding.projection (codedExcursion f) a)
        (Coding.projection (codedExcursion f) b) := by
  simp only [arcCount, ArcCountIdentities.N, rainMeasure]
  congr 1
  have hIcc : Icc (0 : ℝ≥0) (n : ℝ≥0) = Iic (n : ℝ≥0) := by
    ext t
    simp
  rw [hIcc]
  ext r
  simp only [arcStrip, mem_prod, mem_Iic, mem_ofPred_eq]
  norm_cast

/-- The count `N` on a grid cell equals the library coding-time arc count. -/
private lemma N_gridPoint_eq_arcCount (f : C(I, ℝ)) (u : ℕ → I)
    (p : RainSlab → FiniteSlab) (i j m k n : ℕ) :
    ArcCountIdentities.N f u p (n : ℝ≥0)
        (gridPoint f u i j m k) (gridPoint f u i j m (k + 1)) =
      arcCount f u p
        (arcProbeTime i j ((k : ℚ) / (m : ℚ)) (f, u))
        (arcProbeTime i j (((k + 1 : ℕ) : ℚ) / (m : ℚ)) (f, u)) (n : ℝ) :=
  (arcCount_codingTime_eq_N f u p _ _ n).symm

/-- The elementary Poisson tail bound `P(Pois(r) ≥ 2) ≤ r^2`. -/
private lemma poissonMeasure_Ici_two_le_sq (r : ℝ≥0) :
    poissonMeasure r (Ici 2) ≤ (r : ℝ≥0∞) ^ 2 := by
  have hsingle (n : ℕ) :
      poissonMeasure r {n + 2} ≤ (r : ℝ≥0∞) ^ 2 * poissonMeasure r {n} := by
    simp only [poissonMeasure_singleton]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (show 0 ≤ (r : ℝ) by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ (r : ℝ) ^ 2 by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_add]
    have hle : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (show n ≤ n + 2 by omega)
    calc
      _ ≤ Real.exp (-(r : ℝ)) * ((r : ℝ) ^ n * (r : ℝ) ^ 2) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      _ = _ := by ring
  have hu : (Ici (2 : ℕ)) = ⋃ n : ℕ, ({n + 2} : Set ℕ) := by
    ext k
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    constructor
    · intro hk
      exact ⟨k - 2, by omega⟩
    · rintro ⟨n, rfl⟩
      omega
  have hd : Pairwise (fun i j : ℕ => Disjoint ({i + 2} : Set ℕ) {j + 2}) := by
    intro i j hij
    exact Set.disjoint_singleton.2 (fun h => hij (Nat.add_right_cancel h))
  rw [hu, measure_iUnion hd (fun _ => measurableSet_singleton _)]
  calc
    _ ≤ ∑' n : ℕ, (r : ℝ≥0∞) ^ 2 * poissonMeasure r {n} := ENNReal.tsum_le_tsum hsingle
    _ = _ := by
      have hs : ∑' n : ℕ, poissonMeasure r {n} = 1 := by
        rw [← measure_iUnion (fun _ _ hij => Set.disjoint_singleton.mpr hij)
            (fun _ => measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
      rw [ENNReal.tsum_mul_left, hs, mul_one]

/-- A Poisson random measure has probability at most `C^2` of giving mass `> 1` to a
measurable finite-intensity set whose intensity is at most `C`. -/
private lemma prm_gt_one_meas_le {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {μ : Measure Ω} {ζ : Ω → Measure M} {η : Measure M}
    (hζ : IsPoissonRandomMeasure μ ζ η) {S : Set M} (hS : MeasurableSet S)
    (hfin : η S < ⊤) (C : ℝ≥0) (hC : (η S).toNNReal ≤ C) :
    μ {ω | 1 < ζ ω S} ≤ (C : ℝ≥0∞) ^ 2 := by
  classical
  have hnat : Measurable (fun ω => MarkedPoissonCuts.prmCount (ζ ω) S) := by
    simpa [MarkedPoissonCuts.prmCount] using
      (((Measure.measurable_coe hS).comp hζ.measurable).ennreal_toNNReal).nat_floor
  have hae := MarkedPoissonCuts.ae_natCount_cast hζ hS hfin
  have hset : {ω | 1 < ζ ω S} =ᵐ[μ]
      {ω | 2 ≤ MarkedPoissonCuts.prmCount (ζ ω) S} := by
    filter_upwards [hae] with ω hω
    apply propext
    rw [← hω]
    constructor <;> intro h <;> exact_mod_cast h
  calc
    μ {ω | 1 < ζ ω S} = μ {ω | 2 ≤ MarkedPoissonCuts.prmCount (ζ ω) S} :=
      measure_congr hset
    _ = (μ.map (fun ω => MarkedPoissonCuts.prmCount (ζ ω) S)) (Ici 2) := by
      rw [Measure.map_apply hnat measurableSet_Ici]
      rfl
    _ = poissonMeasure (η S).toNNReal (Ici 2) := by
      change (μ.map (fun ω => ⌊ENNReal.toNNReal (ζ ω S)⌋₊)) (Ici 2) =
        poissonMeasure (η S).toNNReal (Ici 2)
      rw [hζ.poisson S hS hfin]
    _ ≤ (((η S).toNNReal : ℝ≥0∞) ^ 2) := poissonMeasure_Ici_two_le_sq _
    _ ≤ (C : ℝ≥0∞) ^ 2 := by
      gcongr


/-- One grid cell has probability at most `(n / m)^2` of containing at least two rain
atoms through time `n`. -/
private lemma grid_cell_bad_meas_le
    {A : Type*} [MeasurableSpace A]
    {f : C(I, ℝ)} {u : ℕ → I}
    {μ : Measure A} {ζ : A → Measure (ℝ≥0 × CRT f)}
    (hζ : IsPoissonRandomMeasure μ ζ
      (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT f))))
    (i j m k n : ℕ) (hm : 0 < m) :
    μ {ω' | 1 < ζ ω' (Icc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ
      RealTree.segment (gridPoint f u i j m k) (gridPoint f u i j m (k + 1)))} ≤
      ((((n : ℝ≥0) / (m : ℝ≥0)) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  let x := gridPoint f u i j m k
  let y := gridPoint f u i j m (k + 1)
  let S : Set (ℝ≥0 × CRT f) := Icc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ RealTree.segment x y
  have hS : MeasurableSet S :=
    measurableSet_Icc.prod (RealTree.measurableSet_segment x y)
  have hIcc : Icc (0 : ℝ≥0) (n : ℝ≥0) = Iic (n : ℝ≥0) := by
    ext t
    simp
  have fineGridLengthMeasure_sigmaFinite : SigmaFinite (RealTree.lengthMeasure (CRT f)) :=
    RealTree.sigmaFinite_lengthMeasure (Coding.fourPoint (codedExcursion f))
      (fun a b => (Coding.isRealTree (codedExcursion f) a b).1)
  have hη : (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT f))) S =
      (n : ℝ≥0∞) * ENNReal.ofReal (dist x y) := by
    dsimp [S]
    rw [hIcc, Measure.prod_prod,
      RealTree.lengthMeasure_segment (Coding.fourPoint (codedExcursion f))
        ((Coding.isRealTree (codedExcursion f) x y).1)]
    exact congrArg (fun t => t * ENNReal.ofReal (dist x y))
      (BGW.StableTrees.lebNN_Iic (n : ℝ≥0))
  let C : ℝ≥0 := (n : ℝ≥0) / (m : ℝ≥0)
  have hdist : dist x y ≤ 1 / (m : ℝ) := gridPoint_dist_consecutive_le f u i j m k hm
  have hηle : (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT f))) S ≤
      (C : ℝ≥0∞) := by
    rw [hη]
    have hdist' : ENNReal.ofReal (dist x y) ≤ ((1 / (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      simpa [one_div] using hdist
    calc
      (n : ℝ≥0∞) * ENNReal.ofReal (dist x y) ≤
          (n : ℝ≥0∞) * ((1 / (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = (C : ℝ≥0∞) := by
        dsimp [C]
        norm_num [ENNReal.coe_mul, div_eq_mul_inv, mul_assoc]
  have hfin : (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT f))) S < ⊤ :=
    lt_of_le_of_lt hηle ENNReal.coe_lt_top
  have hC : ((BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT f))) S).toNNReal ≤ C := by
    rw [← ENNReal.coe_le_coe]
    rw [ENNReal.coe_toNNReal hfin.ne]
    exact hηle
  simpa [S, x, y, C] using prm_gt_one_meas_le hζ hS hfin C hC


/-- Conditional form of the fine-grid theorem, for a Poisson random measure on the CRT. -/
private lemma ae_exists_fine_grid_at
    {A : Type*} [MeasurableSpace A]
    (f : C(I, ℝ)) (u : ℕ → I) {points : A → RainSlab → FiniteSlab}
    {μ : Measure A} {ζ : A → Measure (ℝ≥0 × CRT f)}
    (hζ : IsPoissonRandomMeasure μ ζ
      (BGW.Probability.lebNN.prod (RealTree.lengthMeasure (CRT f))))
    (hζ_eq : ∀ ω', ζ ω' = rainMeasure f u (points ω')) :
    ∀ᵐ ω' ∂μ, ∀ i j n K : ℕ, ∃ m : ℕ, 0 < m ∧
      ∀ k : ℕ, k < K * m →
        ArcCountIdentities.N f u (points ω') (n : ℝ≥0)
          (gridPoint f u i j m k) (gridPoint f u i j m (k + 1)) ≤ 1 := by
  classical
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro K
  rw [ae_iff]
  let x : ℕ → ℕ → CRT f := fun m k => gridPoint f u i j m k
  let S : ℕ → ℕ → Set (ℝ≥0 × CRT f) := fun m k =>
    Icc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ RealTree.segment (x m k) (x m (k + 1))
  let Bad : ℕ → Set A := fun m =>
    {ω' | ∃ k : ℕ, k < K * m ∧ 1 < ζ ω' (S m k)}
  have hNζ : ∀ ω' m k,
      ArcCountIdentities.N f u (points ω') (n : ℝ≥0) (x m k) (x m (k + 1)) =
        ζ ω' (S m k) := by
    intro ω' m k
    rw [hζ_eq ω']
    rfl
  have hBad_bound (m : ℕ) (hm : 0 < m) :
      μ (Bad m) ≤
        ((((K * n ^ 2 : ℕ) : ℝ≥0) / (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have hBad_eq : Bad m = ⋃ k ∈ Finset.range (K * m),
        {ω' | 1 < ζ ω' (S m k)} := by
      ext ω'
      simp [Bad]
    calc
      μ (Bad m) = μ (⋃ k ∈ Finset.range (K * m), {ω' | 1 < ζ ω' (S m k)}) := by
        rw [hBad_eq]
      _ ≤ ∑ k ∈ Finset.range (K * m), μ {ω' | 1 < ζ ω' (S m k)} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (K * m),
          ((((n : ℝ≥0) / (m : ℝ≥0)) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro k _hk
        exact grid_cell_bad_meas_le hζ i j m k n hm
      _ = ((((K * m : ℕ) : ℝ≥0) * (((n : ℝ≥0) / (m : ℝ≥0)) ^ 2) : ℝ≥0) : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow]
      _ = ((((K * n ^ 2 : ℕ) : ℝ≥0) / (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
        norm_cast
        have hm0 : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
        push_cast
        field_simp [hm0]
  have hEsub (m : ℕ) (hm : 0 < m) :
      {ω' : A | ¬ ∃ m : ℕ, 0 < m ∧
        ∀ k : ℕ, k < K * m →
          ArcCountIdentities.N f u (points ω') (n : ℝ≥0) (x m k) (x m (k + 1)) ≤ 1} ⊆
        Bad m := by
    intro ω' hω'
    by_contra hbad
    have hgood : ∀ k : ℕ, k < K * m →
        ArcCountIdentities.N f u (points ω') (n : ℝ≥0) (x m k) (x m (k + 1)) ≤ 1 := by
      intro k hk
      have hle : ¬ 1 < ζ ω' (S m k) := by
        intro hgt
        exact hbad ⟨k, hk, hgt⟩
      rw [hNζ ω' m k]
      exact le_of_not_gt hle
    exact hω' ⟨m, hm, hgood⟩
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _
  simp only [zero_add]
  let C : ℝ≥0 := (K * n ^ 2 : ℕ)
  obtain ⟨m0, hm0_gt⟩ := exists_nat_gt ((C : ℝ) / (ε : ℝ))
  have hm0 : 0 < m0 := by
    have hnonneg : 0 ≤ (C : ℝ) / (ε : ℝ) := by positivity
    exact_mod_cast (lt_of_le_of_lt hnonneg hm0_gt)
  have hEbound := (measure_mono (hEsub m0 hm0)).trans (hBad_bound m0 hm0)
  have hEbound' : μ {ω' : A | ¬ ∃ m : ℕ, 0 < m ∧
      ∀ k : ℕ, k < K * m →
        ArcCountIdentities.N f u (points ω') (n : ℝ≥0) (x m k) (x m (k + 1)) ≤ 1} ≤
      ((C / (m0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simpa [C] using hEbound
  have hle : C / (m0 : ℝ≥0) ≤ ε := by
    have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hreal : (C : ℝ) ≤ (ε : ℝ) * (m0 : ℝ) := by
      have := (div_lt_iff₀ hεpos).mp hm0_gt
      nlinarith
    rw [div_le_iff₀ (show (0 : ℝ≥0) < (m0 : ℝ≥0) by exact_mod_cast hm0)]
    exact_mod_cast hreal
  exact hEbound'.trans (ENNReal.coe_le_coe.mpr hle)

/-- Measurability of the simultaneous fine-grid event. -/
private lemma measurableSet_exists_fine_grid
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    MeasurableSet {ω | ∀ i j n K : ℕ, ∃ m : ℕ, 0 < m ∧
      ∀ k : ℕ, k < K * m →
        ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
          (gridPoint (e ω) (v ω) i j m k)
          (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} := by
  have hev : Measurable (fun ω => (e ω, v ω)) :=
    hP.measurable_excursion.prodMk hP.measurable_times
  have hcountMeas (i j n m k : ℕ) :
      MeasurableSet {ω : Ω | ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
        (gridPoint (e ω) (v ω) i j m k)
        (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} := by
    let qk : ℚ := (k : ℚ) / (m : ℚ)
    let qk1 : ℚ := ((k + 1 : ℕ) : ℚ) / (m : ℚ)
    let ta : Ω → I := fun ω => arcProbeTime i j qk (e ω, v ω)
    let tb : Ω → I := fun ω => arcProbeTime i j qk1 (e ω, v ω)
    have ha : Measurable ta := (measurable_arcProbeTime i j qk).comp hev
    have hb : Measurable tb := (measurable_arcProbeTime i j qk1).comp hev
    have hc : Measurable (fun ω =>
        arcCount (e ω) (v ω) (points ω) (ta ω) (tb ω) (n : ℝ)) :=
      measurable_arcCount hP.measurable_excursion hP.measurable_times
        hP.measurable_points ha hb measurable_const
    have hset : MeasurableSet {ω : Ω |
        arcCount (e ω) (v ω) (points ω) (ta ω) (tb ω) (n : ℝ) ≤ 1} :=
      measurableSet_le hc measurable_const
    have hEq : {ω : Ω | ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
        (gridPoint (e ω) (v ω) i j m k)
        (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} =
        {ω : Ω | arcCount (e ω) (v ω) (points ω) (ta ω) (tb ω) (n : ℝ) ≤ 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [N_gridPoint_eq_arcCount]
    rw [hEq]
    exact hset
  have houter (i j n K : ℕ) :
      MeasurableSet {ω : Ω | ∃ m : ℕ, 0 < m ∧
        ∀ k : ℕ, k < K * m →
          ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
            (gridPoint (e ω) (v ω) i j m k)
            (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} := by
    have hEq : {ω : Ω | ∃ m : ℕ, 0 < m ∧
        ∀ k : ℕ, k < K * m →
          ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
            (gridPoint (e ω) (v ω) i j m k)
            (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} =
        ⋃ m : ℕ, {ω : Ω | 0 < m} ∩
          ⋂ k : ℕ, {ω : Ω | k < K * m →
            ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
              (gridPoint (e ω) (v ω) i j m k)
              (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    rw [hEq]
    apply MeasurableSet.iUnion
    intro m
    apply MeasurableSet.inter
    · by_cases hm : 0 < m <;> simp [hm]
    · apply MeasurableSet.iInter
      intro k
      by_cases hk : k < K * m
      · simpa [hk] using hcountMeas i j n m k
      · simp [hk]
  rw [show {ω : Ω | ∀ i j n K : ℕ, ∃ m : ℕ, 0 < m ∧
        ∀ k : ℕ, k < K * m →
          ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
            (gridPoint (e ω) (v ω) i j m k)
            (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} =
      ⋂ i : ℕ, ⋂ j : ℕ, ⋂ n : ℕ, ⋂ K : ℕ, {ω : Ω | ∃ m : ℕ, 0 < m ∧
        ∀ k : ℕ, k < K * m →
          ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
            (gridPoint (e ω) (v ω) i j m k)
            (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1} by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun K => houter i j n K

/-- Almost surely, for every sampled arc, every integer horizon `n`, and every grid length
parameter `K`, there is a positive mesh `1 / m` such that every grid cell of length `k < K * m`
contains at most one rain atom through time `n`. -/
theorem ae_exists_fine_grid
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ i j n K : ℕ, ∃ m : ℕ, 0 < m ∧
      ∀ k : ℕ, k < K * m →
        ArcCountIdentities.N (e ω) (v ω) (points ω) (n : ℝ≥0)
          (gridPoint (e ω) (v ω) i j m k)
          (gridPoint (e ω) (v ω) i j m (k + 1)) ≤ 1 := by
  refine ae_of_sourceKernel_ae hP (measurableSet_exists_fine_grid hP) ?_
  filter_upwards [ae_sourceKernel_eq hP,
    conditional_brownianGeometricRain_isPoissonRandomMeasure (P : Measure Ω) e v
      hP.measurable_excursion hP.measurable_times hP.excursion_law hP.time_law
      hP.independent_excursion_times points ξ
      (fun q => hP.measurable_points q) hP.poisson_slabs hP.representation
      hP.independent_slabs hP.independent_marks_slabs] with ω₀ hfib hprm
  let ζ : Ω → Measure (ℝ≥0 × CRT (e ω₀)) := fun ω' =>
    geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω₀)))
      (fun a b => (Coding.isRealTree (codedExcursion (e ω₀)) a b).1)
      (codedMarks (e ω₀) (v ω₀)) (points ω')
  have hζ : IsPoissonRandomMeasure (sourceKernel P e v ω₀) ζ
      (BGW.Probability.lebNN.prod
        (RealTree.lengthMeasure (CRT (e ω₀)))) := hprm
  have hζ_eq : ∀ ω', ζ ω' = rainMeasure (e ω₀) (v ω₀) (points ω') := fun _ => rfl
  have hgood := ae_exists_fine_grid_at (e ω₀) (v ω₀) (points := points) hζ hζ_eq
  filter_upwards [hfib, hgood] with ω' hfiber hgoodω'
  obtain ⟨heq, hveq⟩ := Prod.mk.inj hfiber
  rw [heq, hveq]
  exact hgoodω'

end AdditiveCoalescentCoupling.FineGrid
