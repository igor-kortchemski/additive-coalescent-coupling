module

public import AdditiveCoalescentCoupling.Defs.Source
public import AdditiveCoalescentCoupling.Defs.CutTree
public import AdditiveCoalescentCoupling.Nodes.ArcCountIdentities
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import BGW.Fragmentation.BrownianMarkedCutsAuxRain
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawArcs

/-!
# Deterministic consequences of a fine grid (Node R1f, Theorem 4.2)

Fix a cut-rain source `(f, u, p)` and a finite grid `g 0, ..., g M` along the closed arc
`⟦x, y⟧`. Assume that consecutive grid points are in order along `⟦x, y⟧`, that every grid
point is uncut through a horizon `n`, that each grid point has a positive mark with a clean
closed segment to it through `n` (the conclusion of `ArcGood.near`), and that every cell count
through `n` is at most one. For every `q ≤ n`, we prove:

* `count_nat`: the count `N q x y` is a natural number (sum of `0/1` cell counts);
* `count_eq_one_iff`: `N q x y = 1` iff `⟦x, y⟧ ∩ P_q` is a singleton;
* `exists_one_cut_prefix`: if `N q x y ≠ 0`, the first occupied cell yields a positive proxy
  mark `U (k+1)` with `N q x (U (k+1)) = 1` and `N q x y = 1 + N q (U (k+1)) y`.

The abstract finite-sum lemma `exists_prefix_sum_eq_one` is proved first.
-/

@[expose] public section

open MeasureTheory Set
open BGW.ContinuumTrees BGW.Fragmentation BGW.Fragmentation.BrownianCutDistanceLaw
open AdditiveCoalescentCoupling.ArcCountIdentities
open scoped unitInterval NNReal ENNReal

namespace AdditiveCoalescentCoupling.GridConsequences

/-! ## Abstract finite sums of `0/1` counts -/

/-- A finite sum of terms that are each `0` or `1` is a natural number. -/
theorem sum_eq_nat_of_zero_or_one {M : ℕ} {c : ℕ → ℝ≥0∞}
    (hc : ∀ k < M, c k = 0 ∨ c k = 1) :
    ∃ n : ℕ, ∑ k ∈ Finset.range M, c k = (n : ℝ≥0∞) := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
      obtain ⟨n, hn⟩ := ih (fun k hk => hc k (by omega))
      rcases hc M (by omega) with h0 | h1
      · refine ⟨n, ?_⟩
        rw [Finset.sum_range_succ, hn, h0, add_zero]
      · refine ⟨n + 1, ?_⟩
        rw [Finset.sum_range_succ, hn, h1, Nat.cast_add, Nat.cast_one]

/-- The first nonzero term of a finite sum. -/
theorem exists_first_nonzero {M : ℕ} {c : ℕ → ℝ≥0∞}
    (hsum : ∑ k ∈ Finset.range M, c k ≠ 0) :
    ∃ m < M, c m ≠ 0 ∧ ∀ j < m, c j = 0 := by
  have hex : ∃ m, m < M ∧ c m ≠ 0 := by
    by_contra h
    push Not at h
    apply hsum
    exact Finset.sum_eq_zero (fun k hk => by
      rw [Finset.mem_range] at hk
      exact h k hk)
  let P : ℕ → Prop := fun m => m < M ∧ c m ≠ 0
  have hP : ∃ m, P m := hex
  refine ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2, fun j hj => ?_⟩
  by_contra hcj
  exact Nat.find_min hP hj ⟨lt_trans hj (Nat.find_spec hP).1, hcj⟩

/-- Abstract first occupied cell for a finite sum of `0/1` terms: the first nonzero term equals
`1`, and the prefix sum up to it (including it) equals `1`. -/
theorem exists_prefix_sum_eq_one {M : ℕ} {c : ℕ → ℝ≥0∞}
    (hle : ∀ k < M, c k ≤ 1)
    (hpos : ∀ k < M, c k ≠ 0 → 1 ≤ c k)
    (hsum : ∑ k ∈ Finset.range M, c k ≠ 0) :
    ∃ m < M, c m = 1 ∧ (∑ k ∈ Finset.range m, c k) = 0 ∧
      (∑ k ∈ Finset.range (m + 1), c k) = 1 := by
  obtain ⟨m, hmM, hmne, hbefore⟩ := exists_first_nonzero hsum
  have hcm : c m = 1 := le_antisymm (hle m hmM) (hpos m hmM hmne)
  refine ⟨m, hmM, hcm, ?_, ?_⟩
  · exact Finset.sum_eq_zero (fun j hj => hbefore j (Finset.mem_range.mp hj))
  · rw [Finset.sum_range_succ, hcm,
      Finset.sum_eq_zero (fun j hj => hbefore j (Finset.mem_range.mp hj)), zero_add]

/-- A finite sum of `0/1` terms equals `1` iff exactly one term equals `1`. -/
theorem sum_eq_one_iff_exists_unique {M : ℕ} {c : ℕ → ℝ≥0∞}
    (hle : ∀ k < M, c k ≤ 1)
    (hpos : ∀ k < M, c k ≠ 0 → 1 ≤ c k) :
    (∑ k ∈ Finset.range M, c k = 1) ↔
      ∃ m < M, c m = 1 ∧ ∀ j < M, j ≠ m → c j = 0 := by
  constructor
  · intro hsum
    have hne : ∑ k ∈ Finset.range M, c k ≠ 0 := by
      rw [hsum]
      exact one_ne_zero
    obtain ⟨m, hmM, hmne, hbefore⟩ := exists_first_nonzero hne
    have hcm : c m = 1 := le_antisymm (hle m hmM) (hpos m hmM hmne)
    refine ⟨m, hmM, hcm, fun j hjM hjm => ?_⟩
    by_contra hcj
    have hcj1 : 1 ≤ c j := hpos j hjM hcj
    have hsplit : c m + ∑ k ∈ (Finset.range M).erase m, c k = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_range.mpr hmM), hsum]
    have hjmem : j ∈ (Finset.range M).erase m :=
      Finset.mem_erase.mpr ⟨hjm, Finset.mem_range.mpr hjM⟩
    have hjle : c j ≤ ∑ k ∈ (Finset.range M).erase m, c k :=
      Finset.single_le_sum (fun _ _ => zero_le) hjmem
    rw [hcm] at hsplit
    have hrest : ∑ k ∈ (Finset.range M).erase m, c k = 0 := by
      have h : (1 : ℝ≥0∞) + ∑ k ∈ (Finset.range M).erase m, c k =
          (1 : ℝ≥0∞) + 0 := by
        simpa using hsplit
      exact (ENNReal.add_right_inj (by simp)).mp h
    have : c j = 0 := le_antisymm (hjle.trans_eq hrest) (zero_le)
    exact hcj this
  · rintro ⟨m, hmM, hcm, hother⟩
    rw [Finset.sum_eq_single m]
    · exact hcm
    · intro j hjM hjm
      exact hother j (Finset.mem_range.mp hjM) hjm
    · intro hmnot
      exact absurd (Finset.mem_range.mpr hmM) hmnot

/-! ## Elementary geometry and rain facts -/

section FixedData

variable (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)

/-- Cut horizons are monotone. -/
theorem cutSet_mono_node : Monotone (cutSet f u p) := by
  intro s t hst z hz
  unfold cutSet brownianCutLocations at hz ⊢
  exact geometricRain_mono _ _ _ _ hst hz

/-- A degenerate closed arc is a singleton. -/
theorem segment_self_eq_singleton {X : Type*} [MetricSpace X] (x : X) :
    RealTree.segment x x = {x} := by
  ext y
  rw [mem_singleton_iff, RealTree.mem_segment_iff]
  constructor
  · intro hy
    rw [dist_self] at hy
    have h0 : dist x y = 0 := by
      linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := x)]
    exact (dist_eq_zero.mp h0).symm
  · intro hy
    rw [hy]
    simp

/-- The two closed subsegments of `⟦x, y⟧` cut at an intermediate point `z` meet in `{z}`. -/
theorem segment_inter_split_eq_singleton {X : Type*} [MetricSpace X] {x y z : X}
    (hz : z ∈ RealTree.segment x y) :
    RealTree.segment x z ∩ RealTree.segment z y = {z} := by
  ext w
  constructor
  · intro hw
    rw [mem_singleton_iff]
    rw [mem_inter_iff, RealTree.mem_segment_iff, RealTree.mem_segment_iff] at hw
    rw [RealTree.mem_segment_iff] at hz
    have hw2 : dist w z + dist w y = dist z y := by
      rw [dist_comm w z]
      exact hw.2
    have htri : dist x y ≤ dist x w + dist w y := dist_triangle x w y
    have h0 : dist w z = 0 := by
      linarith [dist_nonneg (x := w) (y := z)]
    exact dist_eq_zero.mp h0
  · intro hw
    rw [mem_singleton_iff] at hw
    rw [hw]
    exact ⟨RealTree.right_mem_segment x z, RealTree.left_mem_segment z y⟩

/-- Closed segments in a real tree are convex. -/
theorem segment_subset_of_mem_segment {x y a b : CRT f}
    (ha : a ∈ RealTree.segment x y) (hb : b ∈ RealTree.segment x y) :
    RealTree.segment a b ⊆ RealTree.segment x y := by
  let g := codedExcursion f
  let h4 := Coding.fourPoint g
  let ht := Coding.isRealTree g
  obtain ⟨γ, hγ⟩ := (ht x y).1
  have hxy : RealTree.segment x y = γ '' Icc 0 (dist x y) :=
    RealTree.segment_eq_image h4 hγ
  obtain ⟨s, hs, rfl⟩ := (hxy ▸ ha : a ∈ γ '' Icc 0 (dist x y))
  obtain ⟨t, ht_mem, rfl⟩ := (hxy ▸ hb : b ∈ γ '' Icc 0 (dist x y))
  have ha_seg : γ s ∈ RealTree.segment x y := by
    rw [hxy]
    exact ⟨s, hs, rfl⟩
  have hb_seg : γ t ∈ RealTree.segment x y := by
    rw [hxy]
    exact ⟨t, ht_mem, rfl⟩
  rcases le_total s t with hst | hts
  · have ha_mem : γ s ∈ RealTree.segment x (γ t) := by
      rw [RealTree.mem_segment_iff]
      rw [hγ.dist_left hs, hγ.dist_left ht_mem, hγ.2.2 s hs t ht_mem,
        abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    have hsub : RealTree.segment (γ s) (γ t) ⊆ RealTree.segment x (γ t) := by
      rw [segment_split ht ha_mem]
      exact subset_union_right
    exact hsub.trans (segment_prefix ht hb_seg)
  · have hb_mem : γ t ∈ RealTree.segment x (γ s) := by
      rw [RealTree.mem_segment_iff]
      rw [hγ.dist_left ht_mem, hγ.dist_left hs, dist_comm (γ t) (γ s),
        hγ.2.2 s hs t ht_mem, abs_of_nonneg (sub_nonneg.mpr hts)]
      ring
    have hsub : RealTree.segment (γ s) (γ t) ⊆ RealTree.segment x (γ s) := by
      rw [RealTree.segment_comm (γ s) (γ t), segment_split ht hb_mem]
      exact subset_union_right
    exact hsub.trans (segment_prefix ht ha_seg)

/-- Chaining two segment memberships in a real tree. -/
theorem mem_segment_of_mem_segment_of_mem_segment {X : Type*} [MetricSpace X]
    {a b c d : X} (hbc : b ∈ RealTree.segment a c) (hcd : d ∈ RealTree.segment b c) :
    b ∈ RealTree.segment a d := by
  rw [RealTree.mem_segment_iff] at hbc hcd ⊢
  have h1 : dist a d ≤ dist a b + dist b d := dist_triangle a b d
  have h2 : dist a c ≤ dist a d + dist d c := dist_triangle a d c
  linarith

/-- Characterisation of zero arc count by disjointness from the cut set. -/
theorem N_eq_zero_iff_disjoint (q : ℝ≥0) (a b : CRT f) :
    N f u p q a b = 0 ↔ Disjoint (RealTree.segment a b) (cutSet f u p (q : ℝ)) := by
  let g := codedExcursion f
  let h4 := Coding.fourPoint g
  let hseg : ∀ c d : CRT f, ∃ γ, RealTree.IsSegment c d γ :=
    fun c d => (Coding.isRealTree g c d).1
  have h := geomMeasure_arcStrip_eq_zero_iff h4 hseg (codedMarks f u) p a b (q : ℝ)
  have hset : Icc 0 q ×ˢ RealTree.segment a b = arcStrip a b (q : ℝ) := by
    ext ⟨t, z⟩
    simp [arcStrip, NNReal.coe_le_coe]
  change rainMeasure f u p (Icc 0 q ×ˢ RealTree.segment a b) = 0 ↔
    Disjoint (RealTree.segment a b) (geometricRain h4 hseg (codedMarks f u) p (q : ℝ))
  rw [hset, h]

/-- Every nonzero rain count is at least `1`. -/
theorem one_le_rainMeasure {A : Set (ℝ≥0 × CRT f)} (hA : MeasurableSet A)
    (hne : rainMeasure f u p A ≠ 0) : 1 ≤ rainMeasure f u p A := by
  let g := codedExcursion f
  let h4 := Coding.fourPoint g
  let hseg : ∀ c d : CRT f, ∃ γ, RealTree.IsSegment c d γ :=
    fun c d => (Coding.isRealTree g c d).1
  exact one_le_geomMeasure h4 hseg (codedMarks f u) p hA hne

/-- Every nonzero arc count through `q` is at least `1`. -/
theorem one_le_N_of_ne_zero (q : ℝ≥0) (a b : CRT f)
    (hne : N f u p q a b ≠ 0) : 1 ≤ N f u p q a b :=
  one_le_rainMeasure f u p
    (measurableSet_Icc.prod (RealTree.measurableSet_segment a b)) hne

/-- An uncut point supports a zero self-count. -/
theorem N_self_eq_zero (q : ℝ≥0) (z : CRT f)
    (hz : z ∉ cutSet f u p (q : ℝ)) : N f u p q z z = 0 := by
  rw [N_eq_zero_iff_disjoint, segment_self_eq_singleton]
  exact Set.disjoint_singleton_left.mpr hz

/-- Membership in the cut set is membership of a nonzero singleton atom. -/
theorem mem_cutSet_iff_atom (s : ℝ) (z : CRT f) :
    z ∈ cutSet f u p s ↔
      ∃ t : ℝ≥0, (t : ℝ) ≤ s ∧ rainMeasure f u p {(t, z)} ≠ 0 := by
  rw [cutSet, brownianCutLocations, geometricRain_eq_rainCuts]
  simp [rainCuts]

/-- Two distinct cut locations on an arc give count at least `2`. -/
theorem two_le_N_of_two_cuts {q : ℝ≥0} {a b c₁ c₂ : CRT f}
    (hc₁ : c₁ ∈ RealTree.segment a b) (hc₁K : c₁ ∈ cutSet f u p (q : ℝ))
    (hc₂ : c₂ ∈ RealTree.segment a b) (hc₂K : c₂ ∈ cutSet f u p (q : ℝ))
    (hne : c₁ ≠ c₂) : 2 ≤ N f u p q a b := by
  obtain ⟨t₁, ht₁, hatom₁⟩ := (mem_cutSet_iff_atom f u p (q : ℝ) c₁).mp hc₁K
  obtain ⟨t₂, ht₂, hatom₂⟩ := (mem_cutSet_iff_atom f u p (q : ℝ) c₂).mp hc₂K
  have hmeas₁ : MeasurableSet ({(t₁, c₁)} : Set (ℝ≥0 × CRT f)) := measurableSet_singleton _
  have hmeas₂ : MeasurableSet ({(t₂, c₂)} : Set (ℝ≥0 × CRT f)) := measurableSet_singleton _
  have hle₁ : 1 ≤ rainMeasure f u p {(t₁, c₁)} := one_le_rainMeasure f u p hmeas₁ hatom₁
  have hle₂ : 1 ≤ rainMeasure f u p {(t₂, c₂)} := one_le_rainMeasure f u p hmeas₂ hatom₂
  have hdisj : Disjoint ({(t₁, c₁)} : Set (ℝ≥0 × CRT f)) {(t₂, c₂)} := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_singleton_iff] at hx₁ hx₂
    rw [hx₁] at hx₂
    exact hne (congrArg Prod.snd hx₂)
  have ht₁q : t₁ ≤ q := NNReal.coe_le_coe.mp ht₁
  have ht₂q : t₂ ≤ q := NNReal.coe_le_coe.mp ht₂
  have hsub : ({(t₁, c₁)} ∪ {(t₂, c₂)} : Set (ℝ≥0 × CRT f)) ⊆
      Icc 0 q ×ˢ RealTree.segment a b := by
    intro x hx
    rcases hx with hx | hx
    · simp only [mem_singleton_iff] at hx
      rw [hx]
      exact ⟨⟨zero_le, ht₁q⟩, hc₁⟩
    · simp only [mem_singleton_iff] at hx
      rw [hx]
      exact ⟨⟨zero_le, ht₂q⟩, hc₂⟩
  calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
    _ ≤ rainMeasure f u p {(t₁, c₁)} + rainMeasure f u p {(t₂, c₂)} := add_le_add hle₁ hle₂
    _ = rainMeasure f u p ({(t₁, c₁)} ∪ {(t₂, c₂)}) := (measure_union hdisj hmeas₂).symm
    _ ≤ rainMeasure f u p (Icc 0 q ×ˢ RealTree.segment a b) := measure_mono hsub
    _ = N f u p q a b := rfl

/-- The clean-segment datum extracted from `ArcGood.near`: from the `ε`-form at any positive
radius (e.g. `ε = 1`) one obtains a positive mark with a clean closed segment through `n`. -/
theorem near_of_arcGood (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    {z : CRT f} {n : ℕ}
    (hnear : ∀ ε > (0 : ℝ), ∃ k : ℕ,
      dist z (crtMark f u (k + 1)) < ε ∧
      Disjoint (RealTree.segment z (crtMark f u (k + 1))) (cutSet f u p (n : ℝ))) :
    ∃ k : ℕ,
      Disjoint (RealTree.segment z (crtMark f u (k + 1))) (cutSet f u p (n : ℝ)) := by
  obtain ⟨k, _, hdisj⟩ := hnear 1 zero_lt_one
  exact ⟨k, hdisj⟩

/-! ## Grids and their cell decomposition -/

/-- A finite grid `g 0, ..., g M` on `⟦x, y⟧`, clean through horizon `n`, with cell counts at
most one. The field `near` is the clean-segment conclusion of `ArcGood.near` (at any small
radius, e.g. `ε = 1`): every grid point has a positive mark `U (j+1)` with a clean closed
segment to it through `n`. -/
structure Grid (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)
    (x y : CRT f) (n : ℕ) where
  M : ℕ
  g : ℕ → CRT f
  left : g 0 = x
  right : g M = y
  step : ∀ k < M, g (k + 1) ∈ RealTree.segment (g k) y
  uncut : ∀ k ≤ M, g k ∉ cutSet f u p (n : ℝ)
  near : ∀ k ≤ M, ∃ j : ℕ,
    Disjoint (RealTree.segment (g k) (crtMark f u (j + 1))) (cutSet f u p (n : ℝ))
  cell_le_one : ∀ k < M, N f u p (n : ℝ≥0) (g k) (g (k + 1)) ≤ 1

namespace Grid

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}
  {x y : CRT f} {n : ℕ}

/-- The grid is in order along `⟦x, y⟧`: `g m ∈ ⟦g j, y⟧` for `j ≤ m ≤ M`. -/
theorem mem_segment_of_le (G : Grid f u p x y n) :
    ∀ {j m : ℕ}, j ≤ m → m ≤ G.M → G.g m ∈ RealTree.segment (G.g j) y := by
  intro j m hjm hm
  induction m with
  | zero =>
      have h : j = 0 := by omega
      subst h
      exact RealTree.left_mem_segment _ _
  | succ m ih =>
      by_cases h_eq : j = m + 1
      · subst h_eq
        exact RealTree.left_mem_segment _ _
      · have hjm' : j ≤ m := by omega
        have hmM : m < G.M := by omega
        have hprev : G.g m ∈ RealTree.segment (G.g j) y := ih hjm' (by omega)
        have hstep : G.g (m + 1) ∈ RealTree.segment (G.g m) y := G.step m hmM
        exact segment_suffix (Coding.isRealTree (codedExcursion f)) hprev hstep

/-- Every grid point lies on `⟦x, y⟧`. -/
theorem mem_segment_x (G : Grid f u p x y n) {k : ℕ} (hk : k ≤ G.M) :
    G.g k ∈ RealTree.segment x y := by
  have h := G.mem_segment_of_le (j := 0) (m := k) (by omega) hk
  simpa [G.left] using h

/-- Grid points are uncut through any horizon `q ≤ n`. -/
theorem uncut_of_le (G : Grid f u p x y n) {q : ℝ≥0} (hqn : q ≤ (n : ℝ≥0))
    {k : ℕ} (hk : k ≤ G.M) : G.g k ∉ cutSet f u p (q : ℝ) := by
  intro hmem
  exact G.uncut k hk (cutSet_mono_node f u p (NNReal.coe_le_coe.mpr hqn) hmem)

/-- If `M = 0`, the grid endpoints coincide. -/
theorem x_eq_y_of_M_zero (G : Grid f u p x y n) (hM : G.M = 0) : x = y := by
  have h0 := G.left
  have h1 := G.right
  rw [hM] at h1
  exact h0.symm.trans h1

/-- Every cell is contained in `⟦x, y⟧`. -/
theorem cell_subset_segment (G : Grid f u p x y n) {k : ℕ} (hk : k < G.M) :
    RealTree.segment (G.g k) (G.g (k + 1)) ⊆ RealTree.segment x y :=
  segment_subset_of_mem_segment f (G.mem_segment_x (by omega)) (G.mem_segment_x (by omega))

/-- Two distinct cells of a nonempty grid meet only at grid points (and thus at points uncut
through `q ≤ n`). -/
theorem cell_inter_subset_gridpoint (G : Grid f u p x y n) {l m : ℕ}
    (hl : l < G.M) (hm : m < G.M) (hlm : l < m) :
    RealTree.segment (G.g l) (G.g (l + 1)) ∩
      RealTree.segment (G.g m) (G.g (m + 1)) ⊆ {G.g (l + 1)} := by
  intro w hw
  rw [mem_singleton_iff]
  have ht := Coding.isRealTree (codedExcursion f)
  have hstep_l : G.g (l + 1) ∈ RealTree.segment (G.g l) y := G.step l hl
  have hm_lm : G.g m ∈ RealTree.segment (G.g (l + 1)) y :=
    G.mem_segment_of_le (j := l + 1) (m := m) (by omega) (by omega)
  have hm_step : G.g (m + 1) ∈ RealTree.segment (G.g m) y := G.step m hm
  have hm_lm' : G.g (m + 1) ∈ RealTree.segment (G.g (l + 1)) y :=
    segment_suffix ht hm_lm hm_step
  have hcell_m_sub : RealTree.segment (G.g m) (G.g (m + 1)) ⊆
      RealTree.segment (G.g (l + 1)) y :=
    segment_subset_of_mem_segment f hm_lm hm_lm'
  have hw_m : w ∈ RealTree.segment (G.g (l + 1)) y := hcell_m_sub hw.2
  have hcell_l_sub : RealTree.segment (G.g l) (G.g (l + 1)) ⊆
      RealTree.segment (G.g l) y :=
    segment_subset_of_mem_segment f (RealTree.left_mem_segment _ _) hstep_l
  have hw_l : w ∈ RealTree.segment (G.g l) y := hcell_l_sub hw.1
  have hinter : w ∈ RealTree.segment (G.g l) (G.g (l + 1)) ∩
      RealTree.segment (G.g (l + 1)) y := ⟨hw.1, hw_m⟩
  have hsing := segment_inter_split_eq_singleton hstep_l
  rwa [hsing] at hinter

end Grid


variable {x y : CRT f} {n : ℕ}

/-- Membership in a union of cells indexed by a range. -/
theorem mem_iUnion_range_iff {α : Type*} {M : ℕ} {f : ℕ → Set α} {z : α} :
    z ∈ (⋃ k ∈ Finset.range M, f k) ↔ ∃ k < M, z ∈ f k := by
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]

/-- Splitting an arc count along a grid: `N q x y` is the sum of the cell counts. -/
theorem sum_cells_eq_N {x y : CRT f} {M : ℕ} {g : ℕ → CRT f}
    (hg0 : g 0 = x) (hgM : g M = y)
    (hstep : ∀ k < M, g (k + 1) ∈ RealTree.segment (g k) y)
    {q : ℝ≥0} (huncut : ∀ k ≤ M, g k ∉ cutSet f u p (q : ℝ)) :
    N f u p q x y =
      ∑ k ∈ Finset.range M, N f u p q (g k) (g (k + 1)) := by
  induction M generalizing x g with
  | zero =>
      have hxy : x = y := hg0.symm.trans hgM
      subst hxy
      rw [Finset.range_zero, Finset.sum_empty]
      have hx : x ∉ cutSet f u p (q : ℝ) := by
        simpa [hg0] using huncut 0 (by omega)
      exact N_self_eq_zero f u p q x hx
  | succ M ih =>
      have hg1 : g 1 ∈ RealTree.segment x y := by
        have h := hstep 0 (by omega)
        simpa [hg0] using h
      have hg1_uncut : g 1 ∉ cutSet f u p (q : ℝ) := huncut 1 (by omega)
      have hsplit := arcCount_split f u p hg1 hg1_uncut
      have hih := ih (x := g 1) (g := fun k => g (k + 1)) rfl (by simpa using hgM)
        (fun k hk => by
          have h := hstep (k + 1) (by omega)
          simpa [Nat.add_assoc] using h)
        (fun k hk => huncut (k + 1) (by omega))
      calc N f u p q x y
          = N f u p q x (g 1) + N f u p q (g 1) y := hsplit
        _ = N f u p q (g 0) (g 1) + N f u p q (g 1) y := by rw [hg0]
        _ = N f u p q (g 0) (g 1) +
              ∑ k ∈ Finset.range M, N f u p q (g (k + 1)) (g (k + 1 + 1)) := by rw [hih]
        _ = ∑ k ∈ Finset.range (M + 1), N f u p q (g k) (g (k + 1)) := by
              rw [Finset.sum_range_succ']
              ring

/-- The cells of a nonempty grid cover `⟦x, y⟧`. -/
theorem segment_subset_iUnion_cells {x y : CRT f} {M : ℕ} {g : ℕ → CRT f}
    (hg0 : g 0 = x) (hgM : g M = y)
    (hstep : ∀ k < M, g (k + 1) ∈ RealTree.segment (g k) y)
    (hM : 0 < M) :
    RealTree.segment x y ⊆
      ⋃ k ∈ Finset.range M, RealTree.segment (g k) (g (k + 1)) := by
  induction M generalizing x g with
  | zero => omega
  | succ M ih =>
      cases M with
      | zero =>
          intro z hz
          rw [mem_iUnion_range_iff]
          refine ⟨0, by omega, ?_⟩
          rw [hg0, hgM]
          exact hz
      | succ M' =>
          intro z hz
          have hg1 : g 1 ∈ RealTree.segment x y := by
            have h := hstep 0 (by omega)
            simpa [hg0] using h
          have hsplit := segment_split (Coding.isRealTree (codedExcursion f)) hg1
          have hz' : z ∈ RealTree.segment x (g 1) ∪ RealTree.segment (g 1) y := by
            rwa [hsplit] at hz
          rcases hz' with hz1 | hz2
          · rw [mem_iUnion_range_iff]
            refine ⟨0, by omega, ?_⟩
            simpa [hg0] using hz1
          · have hih := ih (x := g 1) (g := fun k => g (k + 1)) rfl (by simpa using hgM)
              (fun k hk => by
                have h := hstep (k + 1) (by omega)
                simpa [Nat.add_assoc] using h)
              (by omega)
            obtain ⟨k, hk, hmem⟩ := mem_iUnion_range_iff.mp (hih hz2)
            rw [mem_iUnion_range_iff]
            exact ⟨k + 1, by omega, hmem⟩

/-! ## Main deterministic consequences -/

/-- **R1f (`count_nat`).** Through any horizon `q ≤ n`, the arc count is the sum of the cell
counts, each `0` or `1`, hence a natural number. -/
theorem count_nat (G : Grid f u p x y n) {q : ℝ≥0} (hqn : q ≤ (n : ℝ≥0)) :
    ∃ k : ℕ, N f u p q x y = (k : ℝ≥0∞) := by
  by_cases hM : G.M = 0
  · have hxy : x = y := G.x_eq_y_of_M_zero hM
    have hxq : x ∉ cutSet f u p (q : ℝ) := by
      have hx : x ∉ cutSet f u p (n : ℝ) := by
        rw [← G.left]
        exact G.uncut 0 (by omega)
      exact fun hmem => hx (cutSet_mono_node f u p (NNReal.coe_le_coe.mpr hqn) hmem)
    refine ⟨0, ?_⟩
    rw [← hxy]
    simpa using N_self_eq_zero f u p q x hxq
  · have hsum := sum_cells_eq_N f u p G.left G.right G.step (fun k hk => G.uncut_of_le hqn hk)
    have h01 : ∀ k < G.M, N f u p q (G.g k) (G.g (k + 1)) = 0 ∨
        N f u p q (G.g k) (G.g (k + 1)) = 1 := by
      intro k hk
      have hle1 : N f u p q (G.g k) (G.g (k + 1)) ≤ 1 :=
        (arcCount_mono f u p hqn (G.g k) (G.g (k + 1))).trans (G.cell_le_one k hk)
      by_cases hzero : N f u p q (G.g k) (G.g (k + 1)) = 0
      · exact Or.inl hzero
      · exact Or.inr (le_antisymm hle1 (one_le_N_of_ne_zero f u p q _ _ hzero))
    obtain ⟨k, hk⟩ := sum_eq_nat_of_zero_or_one (M := G.M)
      (c := fun k => N f u p q (G.g k) (G.g (k + 1))) (by
        intro j hj
        exact h01 j hj)
    exact ⟨k, by rw [hsum, hk]⟩

/-- A count one means a single cut location on the arc (no grid needed). -/
theorem eq_one_imp_exists_cut {q : ℝ≥0} {a b : CRT f}
    (h : N f u p q a b = 1) :
    ∃ c : CRT f, RealTree.segment a b ∩ cutSet f u p (q : ℝ) = {c} := by
  have hne : N f u p q a b ≠ 0 := by
    rw [h]
    exact one_ne_zero
  have hnonempty : (RealTree.segment a b ∩ cutSet f u p (q : ℝ)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    apply hne
    exact (N_eq_zero_iff_disjoint f u p q a b).mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  obtain ⟨c, hc⟩ := hnonempty
  refine ⟨c, ?_⟩
  apply Set.Subset.antisymm
  · intro d hd
    rw [mem_singleton_iff]
    by_contra hdc
    have h2 : 2 ≤ N f u p q a b :=
      two_le_N_of_two_cuts f u p hd.1 hd.2 hc.1 hc.2 hdc
    rw [h] at h2
    norm_num at h2
  · intro d hd
    rw [mem_singleton_iff] at hd
    subst hd
    exact hc

/-- A single cut location on the arc gives count one, using the grid to localise it to one cell
and to bound the count by one. -/
theorem exists_cut_imp_eq_one (G : Grid f u p x y n) {q : ℝ≥0} (hqn : q ≤ (n : ℝ≥0))
    {c : CRT f} (hc : RealTree.segment x y ∩ cutSet f u p (q : ℝ) = {c}) :
    N f u p q x y = 1 := by
  by_cases hM : G.M = 0
  · exfalso
    have hxy : x = y := G.x_eq_y_of_M_zero hM
    have hxq : x ∉ cutSet f u p (q : ℝ) := by
      have hx : x ∉ cutSet f u p (n : ℝ) := by
        rw [← G.left]
        exact G.uncut 0 (by omega)
      exact fun hmem => hx (cutSet_mono_node f u p (NNReal.coe_le_coe.mpr hqn) hmem)
    have hc_mem : c ∈ RealTree.segment x y ∩ cutSet f u p (q : ℝ) := by
      rw [hc]
      exact mem_singleton c
    have hcx : c = x := by
      have hmem : c ∈ RealTree.segment x y := hc_mem.1
      rw [← hxy, segment_self_eq_singleton] at hmem
      exact mem_singleton_iff.mp hmem
    exact hxq (hcx ▸ hc_mem.2)
  · have hMpos : 0 < G.M := Nat.pos_of_ne_zero hM
    have hc_mem : c ∈ RealTree.segment x y ∩ cutSet f u p (q : ℝ) := by
      rw [hc]
      exact mem_singleton c
    have hc_seg : c ∈ RealTree.segment x y := hc_mem.1
    have hcK : c ∈ cutSet f u p (q : ℝ) := hc_mem.2
    have hcover := segment_subset_iUnion_cells (f := f) G.left G.right G.step hMpos
    obtain ⟨m, hm, hcm⟩ := mem_iUnion_range_iff.mp (hcover hc_seg)
    have hsum := sum_cells_eq_N f u p G.left G.right G.step (fun k hk => G.uncut_of_le hqn hk)
    rw [hsum]
    have hterm : ∀ k < G.M,
        N f u p q (G.g k) (G.g (k + 1)) = if k = m then (1 : ℝ≥0∞) else 0 := by
      intro k hk
      by_cases hkm : k = m
      · subst hkm
        have hpos : N f u p q (G.g k) (G.g (k + 1)) ≠ 0 := by
          intro hzero
          rw [N_eq_zero_iff_disjoint f u p q (G.g k) (G.g (k + 1))] at hzero
          rw [Set.disjoint_left] at hzero
          exact hzero hcm hcK
        have hle1 : N f u p q (G.g k) (G.g (k + 1)) ≤ 1 :=
          (arcCount_mono f u p hqn (G.g k) (G.g (k + 1))).trans (G.cell_le_one k hk)
        simp only [↓reduceIte]
        exact le_antisymm hle1 (one_le_N_of_ne_zero f u p q _ _ hpos)
      · have hc_not_cell : c ∉ RealTree.segment (G.g k) (G.g (k + 1)) := by
          intro hck
          rcases lt_or_gt_of_ne hkm with hlt | hgt
          · have hinter := G.cell_inter_subset_gridpoint hk hm hlt
            have hcg : c = G.g (k + 1) := by
              have hmem : c ∈ RealTree.segment (G.g k) (G.g (k + 1)) ∩
                  RealTree.segment (G.g m) (G.g (m + 1)) := ⟨hck, hcm⟩
              simpa using hinter hmem
            exact G.uncut_of_le hqn (by omega) (hcg ▸ hcK)
          · have hinter := G.cell_inter_subset_gridpoint hm hk hgt
            have hcg : c = G.g (m + 1) := by
              have hmem : c ∈ RealTree.segment (G.g m) (G.g (m + 1)) ∩
                  RealTree.segment (G.g k) (G.g (k + 1)) := ⟨hcm, hck⟩
              simpa using hinter hmem
            exact G.uncut_of_le hqn (by omega) (hcg ▸ hcK)
        have hdisj : Disjoint (RealTree.segment (G.g k) (G.g (k + 1)))
            (cutSet f u p (q : ℝ)) := by
          rw [Set.disjoint_left]
          intro z hzk hzK
          have hz_eq_c : z = c := by
            have hz_in : z ∈ RealTree.segment x y ∩ cutSet f u p (q : ℝ) :=
              ⟨G.cell_subset_segment hk hzk, hzK⟩
            rw [hc] at hz_in
            exact mem_singleton_iff.mp hz_in
          exact hc_not_cell (hz_eq_c ▸ hzk)
        simp only [hkm, ↓reduceIte]
        rw [N_eq_zero_iff_disjoint f u p q (G.g k) (G.g (k + 1))]
        exact hdisj
    calc ∑ k ∈ Finset.range G.M, N f u p q (G.g k) (G.g (k + 1))
        = ∑ k ∈ Finset.range G.M, if k = m then (1 : ℝ≥0∞) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hterm k (Finset.mem_range.mp hk)
      _ = 1 := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro k hk hkm
            simp [hkm]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hm) hnot

/-- **R1f (`count_eq_one_iff`).** Through `q ≤ n`, the arc count equals one iff the arc meets
the cut set `P_q` in a single point. -/
theorem count_eq_one_iff (G : Grid f u p x y n) {q : ℝ≥0} (hqn : q ≤ (n : ℝ≥0)) :
    N f u p q x y = 1 ↔
      ∃ c : CRT f, RealTree.segment x y ∩ cutSet f u p (q : ℝ) = {c} := by
  constructor
  · exact eq_one_imp_exists_cut f u p
  · rintro ⟨c, hc⟩
    exact exists_cut_imp_eq_one f u p G hqn hc

/-- **R1f (`exists_one_cut_prefix`).** If the count through `q ≤ n` is nonzero, the right
endpoint of the first occupied cell has a positive proxy mark `U (k+1)` with clean segment to
it through `n`, and the count splits at that mark as `1 + N q (U (k+1)) y`. -/
theorem exists_one_cut_prefix (G : Grid f u p x y n) {q : ℝ≥0} (hqn : q ≤ (n : ℝ≥0))
    (h : N f u p q x y ≠ 0) :
    ∃ k : ℕ,
      N f u p q x (crtMark f u (k + 1)) = 1 ∧
      N f u p q x y = 1 + N f u p q (crtMark f u (k + 1)) y := by
  by_cases hM : G.M = 0
  · exfalso
    have hxy : x = y := G.x_eq_y_of_M_zero hM
    have hxq : x ∉ cutSet f u p (q : ℝ) := by
      have hx : x ∉ cutSet f u p (n : ℝ) := by
        rw [← G.left]
        exact G.uncut 0 (by omega)
      exact fun hmem => hx (cutSet_mono_node f u p (NNReal.coe_le_coe.mpr hqn) hmem)
    apply h
    rw [← hxy]
    exact N_self_eq_zero f u p q x hxq
  · have hsum := sum_cells_eq_N f u p G.left G.right G.step (fun k hk => G.uncut_of_le hqn hk)
    have hsum_ne : ∑ k ∈ Finset.range G.M,
        N f u p q (G.g k) (G.g (k + 1)) ≠ 0 := by
      rw [← hsum]
      exact h
    have hle : ∀ k < G.M, N f u p q (G.g k) (G.g (k + 1)) ≤ 1 := fun k hk =>
      (arcCount_mono f u p hqn (G.g k) (G.g (k + 1))).trans (G.cell_le_one k hk)
    have hpos : ∀ k < G.M, N f u p q (G.g k) (G.g (k + 1)) ≠ 0 →
        1 ≤ N f u p q (G.g k) (G.g (k + 1)) := fun _ _ hne =>
      one_le_N_of_ne_zero f u p q _ _ hne
    obtain ⟨m, hmM, _hcm, _hbefore, hupto⟩ :=
      exists_prefix_sum_eq_one hle hpos hsum_ne
    let z := G.g (m + 1)
    have hzm : z ∈ RealTree.segment x y := G.mem_segment_x (by omega)
    have hzq : z ∉ cutSet f u p (q : ℝ) := G.uncut_of_le hqn (by omega)
    have hstep_prefix : ∀ k < m + 1, G.g (k + 1) ∈ RealTree.segment (G.g k) z := by
      intro k hk
      have h1 : G.g (k + 1) ∈ RealTree.segment (G.g k) y := G.step k (by omega)
      have h2 : G.g (m + 1) ∈ RealTree.segment (G.g (k + 1)) y :=
        G.mem_segment_of_le (j := k + 1) (m := m + 1) (by omega) (by omega)
      exact mem_segment_of_mem_segment_of_mem_segment h1 h2
    have hprefix : N f u p q x z = 1 := by
      have hpre := sum_cells_eq_N f u p (x := x) (y := z) (M := m + 1) (g := G.g)
        G.left (by simp [z]) hstep_prefix (fun k hk => G.uncut_of_le hqn (by omega))
      rw [hpre]
      exact hupto
    have hsplit : N f u p q x y = N f u p q x z + N f u p q z y :=
      arcCount_split f u p hzm hzq
    obtain ⟨j, hdisj⟩ := G.near (m + 1) (by omega)
    have hzero_n : N f u p (n : ℝ≥0) z (crtMark f u (j + 1)) = 0 :=
      (N_eq_zero_iff_disjoint f u p (n : ℝ≥0) z (crtMark f u (j + 1))).mpr hdisj
    have hzero_q : N f u p q z (crtMark f u (j + 1)) = 0 :=
      le_antisymm
        ((arcCount_mono f u p hqn z (crtMark f u (j + 1))).trans_eq hzero_n)
        (zero_le)
    have hcongr_right : N f u p q x z = N f u p q x (crtMark f u (j + 1)) :=
      arcCount_congr_right f u p (x := x) (y := z) (y' := crtMark f u (j + 1)) hzero_q
    have hcongr_left : N f u p q z y = N f u p q (crtMark f u (j + 1)) y :=
      arcCount_congr_left f u p (x := z) (x' := crtMark f u (j + 1)) (y := y) hzero_q
    refine ⟨j, ?_, ?_⟩
    · rw [← hcongr_right]
      exact hprefix
    · rw [hsplit, hprefix, hcongr_left]

end FixedData

end AdditiveCoalescentCoupling.GridConsequences
