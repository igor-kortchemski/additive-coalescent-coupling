module

public import AdditiveCoalescentCoupling.Nodes.PacManCrossing
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Pac-Man exhaustion, convergence and normalization (Node F4.2)

The deterministic Pac-Man facts on a good routed tree `T.IsGood`:
* algebraic identities for the remaining appetite `H_k` and the meals;
* exhaustion of the appetite by the meals, both for a finite stop and for an infinite run;
* convergence of the positions `B_k` to `pacPoint`;
* normalization `pacPoint 0 = L₀` and `F(0) = F(1) = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace PacManExhaustion

open RoutedTree PacManCrossing

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ## Pac-Man state algebra -/

section StateAlgebra

variable {T : RoutedTree X}

omit [BorelSpace X] in
/-- The meals of Pac-Man are finite measures. -/
theorem pacState_meal_ne_top (h : ℝ) (n : ℕ) : (T.pacState h n).meal ≠ ⊤ := by
  cases n with
  | zero => simp
  | succ n =>
      by_cases hstop : (T.pacState h n).stopped = true
      · rw [T.pacState_succ_of_stopped h n hstop]
        simp
      · have hact : (T.pacState h n).stopped = false := Bool.eq_false_iff.mpr hstop
        rw [pacState_succ_meal hact]
        exact measure_ne_top _ _

omit [BorelSpace X] in
/-- A stopped Pac-Man state has zero remaining appetite. -/
theorem pacState_H_eq_zero_of_stopped (h : ℝ) {n : ℕ}
    (hs : (T.pacState h n).stopped = true) : (T.pacState h n).H = 0 := by
  induction n with
  | zero => simp at hs
  | succ n ih =>
      by_cases hstop : (T.pacState h n).stopped = true
      · rw [T.pacState_succ_of_stopped h n hstop]
        simpa using ih hstop
      · have hact : (T.pacState h n).stopped = false := Bool.eq_false_iff.mpr hstop
        have hsub := (pacState_succ_stopped_iff hact).mp hs
        rw [pacState_succ_H hact, hsub]

omit [BorelSpace X] in
/-- A stopped Pac-Man state has zero meal at the next step and stays stopped. -/
theorem pacState_succ_meal_eq_zero_of_not_stopped
    (h : ℝ) {n : ℕ} (hs : (T.pacState h n).stopped = true) :
    (T.pacState h (n + 1)).meal = 0 := by
  rw [T.pacState_succ_of_stopped h n hs]

omit [BorelSpace X] in
/-- The remaining appetite is the initial appetite minus the sum of the meals eaten so far. -/
theorem pacState_H_eq_sub_sum (h : ℝ) (n : ℕ) :
    (T.pacState h n).H =
      h - ∑ i ∈ Finset.range n, ((T.pacState h (i + 1)).meal).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : (T.pacState h (n + 1)).H =
          (T.pacState h n).H - ((T.pacState h (n + 1)).meal).toReal := by
        by_cases hstop : (T.pacState h n).stopped = true
        · rw [T.pacState_succ_of_stopped h n hstop]
          simp
        · have hact : (T.pacState h n).stopped = false := Bool.eq_false_iff.mpr hstop
          rw [pacState_succ_H hact, pacState_succ_meal hact]
      rw [hstep, ih]
      ring

omit [BorelSpace X] in
/-- The finite sum of meals is an `ENNReal.ofReal` of the consumed appetite. -/
theorem pacState_meal_sum_eq_ofReal (h : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (T.pacState h (i + 1)).meal) =
      ENNReal.ofReal (h - (T.pacState h n).H) := by
  have hH := pacState_H_eq_sub_sum (T := T) h n
  have hsub : h - (T.pacState h n).H =
      ∑ i ∈ Finset.range n, ((T.pacState h (i + 1)).meal).toReal := by
    rw [hH]
    ring
  rw [hsub, ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (ENNReal.ofReal_toReal (pacState_meal_ne_top h (i + 1))).symm

omit [BorelSpace X] in
/-- The finite sum of real meals is the consumed appetite. -/
theorem pacState_meal_sum_toReal_eq (h : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((T.pacState h (i + 1)).meal).toReal) =
      h - (T.pacState h n).H := by
  have hH := pacState_H_eq_sub_sum (T := T) h n
  rw [hH]
  ring

end StateAlgebra

/-! ## Elementary geometry helpers -/

section GeometryHelpers

omit [MeasurableSpace X] [BorelSpace X]

/-- A metric segment is contained in the side above either endpoint. -/
theorem segment_subset_side (ht : RealTree.IsRealTree X) {x y z : X}
    (hz : z ∈ RealTree.segment x y) : z ∈ side x y := by
  rw [mem_side_iff ht]
  by_cases hzx : z = x
  · exact Or.inl hzx
  · right
    intro hxzy
    exact hzx (eq_of_mem_segment_swap hz hxzy)

/-- Points above a non-base point of a side stay in the side. -/
theorem mem_side_of_mem_side_of_isAncestor (ht : RealTree.IsRealTree X) {r x y z w : X}
    (hxz : IsAncestor r x z) (hzw : IsAncestor r z w) (hz : z ∈ side x y) (hzx : z ≠ x) :
    w ∈ side x y := by
  rw [mem_side_iff ht] at hz ⊢
  rcases hz with rfl | hz
  · exact (hzx rfl).elim
  · right
    intro hxwy
    have hwx : w ≠ x := by
      intro hwx
      subst hwx
      exact hzx (isAncestor_antisymm ht hxz hzw).symm
    have hzwseg : z ∈ RealTree.segment x w := mem_segment_of_isAncestor_trans hxz hzw
    rw [RealTree.mem_segment_iff] at hzwseg hxwy
    have hzxy : x ∈ RealTree.segment z y := by
      rw [RealTree.mem_segment_iff]
      have htri1 : dist w y ≤ dist w z + dist z y := dist_triangle w z y
      have htri2 : dist z y ≤ dist z x + dist x y := dist_triangle z x y
      have hsym1 : dist w z = dist z w := dist_comm w z
      have hsym2 : dist z x = dist x z := dist_comm z x
      have hsym3 : dist w x = dist x w := dist_comm w x
      have hsym4 : dist w y = dist y w := dist_comm w y
      have hsym5 : dist z y = dist y z := dist_comm z y
      linarith [dist_nonneg (x := z) (y := w)]
    exact hz hzxy

/-- The intersection of the two subsegments from a point of a segment is a singleton. -/
theorem segment_inter_eq_singleton_of_mem_segment (_ht : RealTree.IsRealTree X) {x y z : X}
    (hz : z ∈ RealTree.segment x y) :
    RealTree.segment z x ∩ RealTree.segment z y = {z} := by
  ext w
  constructor
  · intro hw
    rw [mem_singleton_iff]
    have hwx : w ∈ RealTree.segment z x := hw.1
    have hwy : w ∈ RealTree.segment z y := hw.2
    rw [RealTree.mem_segment_iff] at hwx hwy hz
    have htri : dist x y ≤ dist x w + dist w y := dist_triangle x w y
    have hsym1 : dist x w = dist w x := dist_comm x w
    have hsym2 : dist w y = dist y w := dist_comm w y
    have hsym3 : dist x z = dist z x := dist_comm x z
    have hsym4 : dist y z = dist z y := dist_comm y z
    have hzw : dist z w = 0 := by
      linarith [dist_nonneg (x := z) (y := w)]
    exact dist_eq_zero.mp (by simpa [dist_comm] using hzw)
  · intro hw
    rw [mem_singleton_iff] at hw
    rw [hw]
    exact ⟨RealTree.left_mem_segment z x, RealTree.left_mem_segment z y⟩

/-- If `z` is a common ancestor of `x` and `y` lying on `⟦x, y⟧`, then `meet r x y = z`. -/
theorem meet_eq_of_isAncestor_of_mem_segment (ht : RealTree.IsRealTree X) {r x y z : X}
    (hzx : IsAncestor r z x) (hzy : IsAncestor r z y) (hz : z ∈ RealTree.segment x y) :
    meet r x y = z := by
  set m := meet r x y
  have hzm : IsAncestor r z m :=
    (isAncestor_meet_iff ht r z x y).mpr ⟨hzx, hzy⟩
  have hmx : IsAncestor r m x := meet_le_left ht r x y
  have hmy : IsAncestor r m y := meet_le_right ht r x y
  have hmz : IsAncestor r m z := by
    rcases isAncestor_total_of_ancestor ht hmx hzx with hmz | hzm'
    · exact hmz
    · have hm_seg_zx : m ∈ RealTree.segment z x :=
        mem_segment_of_isAncestor_trans hzm' hmx
      have hm_seg_zy : m ∈ RealTree.segment z y :=
        mem_segment_of_isAncestor_trans hzm' hmy
      have hinter := segment_inter_eq_singleton_of_mem_segment ht hz
      have : m ∈ ({z} : Set X) := by rw [← hinter]; exact ⟨hm_seg_zx, hm_seg_zy⟩
      rw [mem_singleton_iff] at this
      rw [this]
      exact isAncestor_refl r z
  exact isAncestor_antisymm ht hmz hzm

end GeometryHelpers

/-! ## Monotonicity and convergence of the Pac-Man positions -/

section Convergence

variable {T : RoutedTree X}

/-- The positions of Pac-Man are nondecreasing in the genealogical order. -/
theorem pacState_B_mono_ancestor (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) :
    IsAncestor T.root (T.pacState h n).B (T.pacState h (n + 1)).B := by
  by_cases hstop : (T.pacState h n).stopped = true
  · rw [T.pacState_succ_of_stopped h n hstop]
    exact isAncestor_refl T.root (T.pacState h n).B
  · have hact : (T.pacState h n).stopped = false := Bool.eq_false_iff.mpr hstop
    have hgood := pacState_good hT h0 h1 n
    have hBmem : (T.pacState h (n + 1)).B ∈
        RealTree.segment (T.pacState h n).B (T.pacState h n).L := by
      rw [pacState_succ_B hact]
      exact firstCrossing_mem_segment hT _ _ hgood.hH0
    exact mem_segment_of_mem_segment_left_of_mid (hgood.hactive hact).1 hBmem

/-- The positions of Pac-Man are nondecreasing in the genealogical order for any pair of
indices. -/
theorem pacState_B_mono_ancestor_of_le (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    {n m : ℕ} (hnm : n ≤ m) :
    IsAncestor T.root (T.pacState h n).B (T.pacState h m).B := by
  induction m, hnm using Nat.le_induction with
  | base => exact isAncestor_refl T.root (T.pacState h n).B
  | succ m hnm ih =>
      exact isAncestor_trans hT.tree ih (pacState_B_mono_ancestor hT h0 h1 m)

/-- Consecutive active positions are strictly increasing in the genealogical order. -/
theorem pacState_B_strictAncestor (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    {n : ℕ} (hact : (T.pacState h n).stopped = false)
    (hact' : (T.pacState h (n + 1)).stopped = false) :
    IsStrictAncestor T.root (T.pacState h n).B (T.pacState h (n + 1)).B :=
  ⟨pacState_B_mono_ancestor hT h0 h1 n,
    (pacState_succ_B_ne_of_not_stopped hT h0 h1 hact hact').symm⟩

/-- The distance between two Pac-Man positions is the difference of their root distances. -/
theorem dist_pacState_B (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n m : ℕ}
    (hnm : n ≤ m) :
    dist (T.pacState h n).B (T.pacState h m).B =
      dist T.root (T.pacState h m).B - dist T.root (T.pacState h n).B := by
  have hmem := pacState_B_mono_ancestor_of_le hT h0 h1 hnm
  change (T.pacState h n).B ∈ RealTree.segment T.root (T.pacState h m).B at hmem
  rw [RealTree.mem_segment_iff] at hmem
  have hcomm : dist (T.pacState h n).B (T.pacState h m).B =
      dist (T.pacState h m).B (T.pacState h n).B := dist_comm _ _
  linarith

/-- The sequence of Pac-Man positions is Cauchy in a compact real tree. -/
theorem pacState_B_cauchySeq (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    CauchySeq (fun n => (T.pacState h n).B) := by
  let d : ℕ → ℝ := fun n => dist T.root (T.pacState h n).B
  have hmono : Monotone d := by
    intro n m hnm
    have hdist := dist_pacState_B hT h0 h1 hnm
    have hnonneg : 0 ≤ dist (T.pacState h n).B (T.pacState h m).B := dist_nonneg
    dsimp [d]
    linarith
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hT.compact.isBounded
  have hbdd : BddAbove (Set.range d) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [d] using hC (mem_univ T.root) (mem_univ (T.pacState h n).B)
  have hd_tendsto : Tendsto d atTop (𝓝 (⨆ n, d n)) := tendsto_atTop_ciSup hmono hbdd
  rw [Metric.cauchySeq_iff']
  intro ε hε
  rw [Metric.tendsto_atTop] at hd_tendsto
  obtain ⟨N, hN⟩ := hd_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hdN : d N ≤ d n := hmono hn
  have h1d : dist (d n) (⨆ m, d m) < ε / 2 := hN n hn
  have h2d : dist (d N) (⨆ m, d m) < ε / 2 := hN N le_rfl
  have h3 : dist (d n) (d N) < ε := by
    calc dist (d n) (d N) ≤ dist (d n) (⨆ m, d m) + dist (⨆ m, d m) (d N) :=
          dist_triangle _ _ _
      _ = dist (d n) (⨆ m, d m) + dist (d N) (⨆ m, d m) := by
            rw [dist_comm (⨆ m, d m) (d N)]
      _ < ε := by linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hdN)] at h3
  have hdist := dist_pacState_B hT h0 h1 hn
  rw [dist_comm, hdist]
  exact h3

/-- The positions of Pac-Man converge to `pacPoint`. -/
theorem pacState_tendsto_B (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Tendsto (fun n => (T.pacState h n).B) atTop (𝓝 (T.pacPoint ⟨h, h0, h1⟩)) := by
  have : CompactSpace X := isCompact_univ_iff.mp hT.compact
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (pacState_B_cauchySeq hT h0 h1)
  have hpx : T.pacPoint ⟨h, h0, h1⟩ = x := T.pacPoint_of_tendsto ⟨h, h0, h1⟩ x hx
  rwa [hpx]

/-- The `m`-th Pac-Man position lies in the remaining side of an earlier active state. -/
theorem pacState_B_mem_remaining_side_of_le (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    {n m : ℕ} (hnm : n ≤ m) :
    (T.pacState h m).B ∈ side (T.pacState h n).B (T.pacState h n).L := by
  have hsub := pacState_remaining_side_subset_of_le hT h0 h1 hnm
  exact hsub (by simp [side])

/-- If Pac-Man never stops, `pacPoint` is a descendant of every position. -/
theorem isAncestor_pacState_B_pacPoint (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (n : ℕ) :
    IsAncestor T.root (T.pacState h n).B (T.pacPoint ⟨h, h0, h1⟩) := by
  have hclosed := isClosed_descendants hT.tree T.root (T.pacState h n).B
  refine hclosed.mem_of_tendsto (pacState_tendsto_B hT h0 h1) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact pacState_B_mono_ancestor_of_le hT h0 h1 hm

/-- If Pac-Man never stops, `pacPoint` lies in every remaining side. -/
theorem pacPoint_mem_remaining_side_of_all_active (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (hact : ∀ n, (T.pacState h n).stopped = false) (n : ℕ) :
    T.pacPoint ⟨h, h0, h1⟩ ∈ side (T.pacState h n).B (T.pacState h n).L := by
  have hclosed := side_closed hT.tree ((pacState_good hT h0 h1 n).hactive (hact n))
  refine hclosed.mem_of_tendsto (pacState_tendsto_B hT h0 h1) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact pacState_B_mem_remaining_side_of_le hT h0 h1 hm

/-- The intersection of the remaining sides is the singleton of `pacPoint` when it is a leaf. -/
theorem iInter_remaining_side_eq_singleton_of_isLeaf (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (hact : ∀ n, (T.pacState h n).stopped = false)
    (huleaf : RealTree.IsLeaf (T.pacPoint ⟨h, h0, h1⟩)) :
    (⋂ n, side (T.pacState h n).B (T.pacState h n).L) = {T.pacPoint ⟨h, h0, h1⟩} := by
  set u := T.pacPoint ⟨h, h0, h1⟩
  have huroot : u ≠ T.root := by
    intro huroot
    have h1anc : IsAncestor T.root (T.pacState h 1).B u :=
      isAncestor_pacState_B_pacPoint hT h0 h1 1
    have h1anc' : IsAncestor T.root (T.pacState h 1).B T.root := by
      simpa [huroot] using h1anc
    have hB1eq : (T.pacState h 1).B = T.root := by
      change (T.pacState h 1).B ∈ RealTree.segment T.root T.root at h1anc'
      rw [RealTree.mem_segment_iff, dist_self] at h1anc'
      have hzero : dist (T.pacState h 1).B T.root = 0 := by
        linarith [dist_nonneg (x := T.root) (y := (T.pacState h 1).B),
          dist_nonneg (x := (T.pacState h 1).B) (y := T.root)]
      exact dist_eq_zero.mp hzero
    have hne := pacState_succ_B_ne_of_not_stopped hT h0 h1 (hact 0) (hact 1)
    exact hne (by simpa using hB1eq)
  ext z
  constructor
  · intro hz
    have hz_desc : ∀ n, IsAncestor T.root (T.pacState h n).B z := by
      intro n
      have hmem := Set.mem_iInter.mp hz n
      exact side_subset_descendants hT.tree ((pacState_good hT h0 h1 n).hactive (hact n)).1 hmem
    have hu_seg : u ∈ RealTree.segment T.root z := by
      refine (RealTree.isClosed_segment T.root z).mem_of_tendsto (pacState_tendsto_B hT h0 h1) ?_
      exact Filter.Eventually.of_forall hz_desc
    rcases huleaf T.root z hu_seg with h | h
    · exact (huroot h).elim
    · exact mem_singleton_iff.mpr h.symm
  · intro hz
    rw [mem_singleton_iff] at hz
    rw [hz]
    exact Set.mem_iInter.mpr (fun n => pacPoint_mem_remaining_side_of_all_active hT h0 h1 hact n)

/-- The measure of a set is carried by its leaf points. -/
theorem measure_inter_leaves (hT : T.IsGood) (s : Set X) :
    (T.ν : Measure X) (s ∩ {x | RealTree.IsLeaf x}) = (T.ν : Measure X) s := by
  apply measure_eq_measure_of_null_sdiff inter_subset_left
  apply measure_mono_null _ hT.leaf_mass
  intro z hz
  exact fun hzleaf => hz.2 ⟨hz.1, hzleaf⟩

/-- A non-leaf either is a branchpoint or has a branchpoint strictly above it. -/
theorem exists_isBranchpoint_of_not_isLeaf (hT : T.IsGood) {u : X} (hu : ¬ RealTree.IsLeaf u) :
    IsBranchpoint u ∨ ∃ b, IsStrictAncestor T.root u b ∧ IsBranchpoint b := by
  by_cases hbr : IsBranchpoint u
  · exact Or.inl hbr
  · right
    have hpos : 0 < (T.ν : Measure X) (descendants T.root u) := hT.descendants_mass_pos hu
    have hpos_leaves : 0 < (T.ν : Measure X) (descendants T.root u ∩ {x | RealTree.IsLeaf x}) := by
      rwa [measure_inter_leaves hT]
    have hne : (descendants T.root u ∩ {x | RealTree.IsLeaf x}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hpos_leaves
      simp at hpos_leaves
    obtain ⟨ℓ, hℓmem, hℓleaf⟩ := hne
    have huℓ : IsStrictAncestor T.root u ℓ := by
      refine ⟨hℓmem, ?_⟩
      intro h
      exact hu (h ▸ hℓleaf)
    by_contra hno
    have hno' : ∀ b, IsStrictAncestor T.root u b → ¬ IsBranchpoint b := by
      intro b hb hbr
      exact hno ⟨b, hb, hbr⟩
    let U : Set X := side u ℓ \ {u}
    have hUopen : IsOpen U := strict_side_open hT.tree huℓ
    have hUne : U.Nonempty := by
      refine ⟨ℓ, ?_, fun h => huℓ.2 h.symm⟩
      exact segment_subset_side hT.tree (RealTree.right_mem_segment u ℓ)
    have hνUpos : 0 < (T.ν : Measure X) U := hT.full_support U hUopen hUne
    have hsub_singleton : U ∩ {x | RealTree.IsLeaf x} ⊆ {ℓ} := by
      intro z hz
      rcases hz with ⟨hzU, hzleaf⟩
      have hzside : z ∈ side u ℓ := hzU.1
      have hzu : z ≠ u := by
        intro h
        exact hzU.2 (by simpa using h)
      have hzdesc : IsAncestor T.root u z :=
        side_subset_descendants hT.tree huℓ.1 hzside
      by_contra hzℓ
      have hzneq : z ≠ ℓ := by simpa using hzℓ
      have hnot1 : ¬ IsAncestor u z ℓ := by
        intro hzℓ'
        rcases hzleaf u ℓ hzℓ' with h | h
        · exact hzu h
        · exact hzneq h
      have hnot2 : ¬ IsAncestor u ℓ z := by
        intro hℓz
        rcases hℓleaf u z hℓz with h | h
        · exact huℓ.2 h.symm
        · exact hzneq h.symm
      have hm_ne_u : meet u z ℓ ≠ u := by
        intro hm
        have hm_seg : meet u z ℓ ∈ RealTree.segment z ℓ := meet_mem_segment_xy hT.tree u z ℓ
        rw [hm] at hm_seg
        rcases (mem_side_iff hT.tree u ℓ z).mp hzside with h | h
        · exact hzu h
        · exact h hm_seg
      have hmbranch : IsBranchpoint (meet u z ℓ) :=
        meet_branch_of_not_isAncestor hT.tree hnot1 hnot2 hm_ne_u
      have hm_anc : IsAncestor T.root u (meet u z ℓ) :=
        mem_segment_of_mem_segment_left_of_mid hzdesc (meet_mem_left hT.tree u z ℓ)
      exact hno' (meet u z ℓ) ⟨hm_anc, hm_ne_u.symm⟩ hmbranch
    have hνUle : (T.ν : Measure X) U ≤ (T.ν : Measure X) {ℓ} := by
      calc (T.ν : Measure X) U
          = (T.ν : Measure X) (U ∩ {x | RealTree.IsLeaf x}) := (measure_inter_leaves hT U).symm
        _ ≤ (T.ν : Measure X) {ℓ} := measure_mono hsub_singleton
    have hzero : (T.ν : Measure X) {ℓ} = 0 := hT.no_atoms ℓ
    have hle0 : (T.ν : Measure X) U ≤ 0 := by simpa [hzero] using hνUle
    exact (not_lt_of_ge hle0) hνUpos

/-- A record sequence agrees with an all-active Pac-Man run up to the branchpoint condition. -/
theorem recordState_eq_pacState_of_meet (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hact : ∀ n, (T.pacState h n).stopped = false) {x : X}
    (hxne : ∀ n, x ≠ (T.pacState h n).B)
    (hmeet : ∀ n, meet (T.pacState h n).B x (T.pacState h n).L =
      (T.pacState h (n + 1)).B) :
    ∀ n, (T.recordState x n).B = (T.pacState h n).B ∧
      (T.recordState x n).L = (T.pacState h n).L ∧
      (T.recordState x n).stopped = false := by
  classical
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rcases ih with ⟨hB, hL, hstop⟩
      have hbr := pacState_succ_B_isBranchpoint_of_not_stopped hT h0 h1 (hact n) (hact (n + 1))
      have hLnext := pacState_succ_L_eq_Λ_oppSide (T := T) (h := h) (n := n)
        (hact n) (hact (n + 1))
      have hmeetn := hmeet n
      have hrecstep : T.recordState x (n + 1) =
          ⟨(T.pacState h (n + 1)).B,
            if IsBranchpoint (T.pacState h (n + 1)).B then
              T.Λ (oppSide T.root (T.pacState h (n + 1)).B (T.pacState h n).L)
            else (T.pacState h (n + 1)).B,
            (T.ν : Measure X) (side (T.pacState h (n + 1)).B (T.pacState h n).L),
            decide ((T.pacState h (n + 1)).B = x)⟩ := by
        rw [T.recordState_succ, T.recordStep_of_not_stopped x (T.recordState x n) hstop]
        rw [hB, hL, hmeetn]
      have hiff : (if IsBranchpoint (T.pacState h (n + 1)).B then
            T.Λ (oppSide T.root (T.pacState h (n + 1)).B (T.pacState h n).L)
          else (T.pacState h (n + 1)).B) = (T.pacState h (n + 1)).L := by
        rw [ite_eq_left hbr]
        exact hLnext.symm
      have hdec : decide ((T.pacState h (n + 1)).B = x) = false := by
        rw [decide_eq_false_iff_not]
        exact Ne.symm (hxne (n + 1))
      refine ⟨?_, ?_, ?_⟩
      · rw [hrecstep]
      · rw [hrecstep]
        simpa only [T.pacState_succ] using hiff
      · rw [hrecstep]
        simpa only [T.pacState_succ] using hdec

/-- A point whose record sequence agrees with an all-active Pac-Man run has infinite
record length. -/
theorem recordLength_eq_top_of_meet (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hact : ∀ n, (T.pacState h n).stopped = false) {x : X}
    (hxne : ∀ n, x ≠ (T.pacState h n).B)
    (hmeet : ∀ n, meet (T.pacState h n).B x (T.pacState h n).L =
      (T.pacState h (n + 1)).B) :
    T.recordLength x = ⊤ := by
  have hmatch := recordState_eq_pacState_of_meet hT h0 h1 hact hxne hmeet
  apply T.recordLength_eq_top
  rintro ⟨n, hn⟩
  have hfalse := (hmatch n).2.2
  rw [hfalse] at hn
  exact Bool.noConfusion hn

/-- The remaining appetite tends to zero. -/
theorem pacState_H_tendsto_zero (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Tendsto (fun n => (T.pacState h n).H) atTop (𝓝 0) := by
  have hanti := pacState_H_antitone hT h0 h1
  have hbdd : BddBelow (Set.range fun n => (T.pacState h n).H) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact pacState_H_nonneg hT h0 h1 n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hcnonneg : 0 ≤ ⨅ n, (T.pacState h n).H :=
    le_ciInf (fun n => pacState_H_nonneg hT h0 h1 n)
  have hc0 : (⨅ n, (T.pacState h n).H) = 0 := by
    refine le_antisymm ?_ hcnonneg
    by_contra hc
    have hcpos : 0 < ⨅ n, (T.pacState h n).H := not_le.mp hc
    have hact : ∀ n, (T.pacState h n).stopped = false := by
      intro n
      cases hval : (T.pacState h n).stopped with
      | false => rfl
      | true =>
          have hH0 := pacState_H_eq_zero_of_stopped (T := T) h hval
          have hle := ciInf_le hbdd n
          linarith
    let u := T.pacPoint ⟨h, h0, h1⟩
    have hBlt_u : ∀ n, IsStrictAncestor T.root (T.pacState h n).B u := by
      intro n
      refine ⟨isAncestor_pacState_B_pacPoint hT h0 h1 n, ?_⟩
      intro hEq
      have h1anc : IsAncestor T.root (T.pacState h (n + 1)).B (T.pacState h n).B := by
        rw [hEq]
        exact isAncestor_pacState_B_pacPoint hT h0 h1 (n + 1)
      have h2anc := pacState_B_mono_ancestor_of_le hT h0 h1 (Nat.le_succ n)
      exact (pacState_succ_B_ne_of_not_stopped hT h0 h1 (hact n) (hact (n + 1)))
        (isAncestor_antisymm hT.tree h1anc h2anc)
    have hu_side : ∀ n, u ∈ side (T.pacState h n).B (T.pacState h n).L :=
      fun n => pacPoint_mem_remaining_side_of_all_active hT h0 h1 hact n
    have hmeet_u : ∀ n, meet (T.pacState h n).B u (T.pacState h n).L =
        (T.pacState h (n + 1)).B := by
      intro n
      have hBmem : (T.pacState h (n + 1)).B ∈
          RealTree.segment (T.pacState h n).B (T.pacState h n).L := by
        rw [pacState_succ_B (hact n)]
        exact firstCrossing_mem_segment hT _ _ (pacState_good hT h0 h1 n).hH0
      have hu_seg_side : u ∉ side (T.pacState h (n + 1)).B (T.pacState h n).L := by
        have hmem := hu_side (n + 1)
        rw [side_eq_oppSide_of_pacState hT h0 h1 (hact n) (hact (n + 1))] at hmem
        have hmem' : u = (T.pacState h (n + 1)).B ∨
            (u ∈ descendants T.root (T.pacState h (n + 1)).B ∧
              u ∉ side (T.pacState h (n + 1)).B (T.pacState h n).L) := by
          simpa [oppSide, mem_insert_iff, Set.mem_sdiff] using hmem
        rcases hmem' with h | ⟨_, hnot⟩
        · exact ((hBlt_u (n + 1)).2 h.symm).elim
        · exact hnot
      have hseg_u : (T.pacState h (n + 1)).B ∈
          RealTree.segment u (T.pacState h n).L := by
        by_contra hnot
        exact hu_seg_side ((mem_side_iff hT.tree _ _ _).mpr (Or.inr hnot))
      refine meet_eq_of_isAncestor_of_mem_segment hT.tree
        (r := (T.pacState h n).B) (x := u) (y := (T.pacState h n).L)
        (z := (T.pacState h (n + 1)).B) ?_ hBmem hseg_u
      exact mem_segment_of_isAncestor_trans
        (pacState_B_mono_ancestor_of_le hT h0 h1 (Nat.le_succ n))
        (isAncestor_pacState_B_pacPoint hT h0 h1 (n + 1))
    have hu_not_leaf : ¬ RealTree.IsLeaf u := by
      intro huleaf
      have hinter := iInter_remaining_side_eq_singleton_of_isLeaf hT h0 h1 hact huleaf
      have hSanti : Antitone (fun n => side (T.pacState h n).B (T.pacState h n).L) :=
        fun n m hnm => pacState_remaining_side_subset_of_le hT h0 h1 hnm
      have hSmeas : ∀ n, NullMeasurableSet (side (T.pacState h n).B (T.pacState h n).L)
          (T.ν : Measure X) := fun n => (measurableSet_side hT.tree _ _).nullMeasurableSet
      have hνlim := tendsto_measure_iInter_atTop (μ := (T.ν : Measure X)) hSmeas hSanti
        ⟨0, measure_ne_top _ _⟩
      rw [hinter] at hνlim
      have hmasslim : Tendsto (fun n => T.mass (side (T.pacState h n).B (T.pacState h n).L))
          atTop (𝓝 (T.mass {u})) := by
        have hcomp := (ENNReal.tendsto_toReal (measure_ne_top (T.ν : Measure X) {u})).comp hνlim
        simpa [RoutedTree.mass, MeasureTheory.Measure.real, Function.comp_def] using hcomp
      rw [mass_singleton hT u] at hmasslim
      have hev : ∀ᶠ n in atTop, T.mass (side (T.pacState h n).B (T.pacState h n).L) <
          ⨅ n, (T.pacState h n).H := (tendsto_order.mp hmasslim).2 _ hcpos
      obtain ⟨n, hn⟩ := hev.exists
      have hle1 := ciInf_le hbdd n
      have hle2 := (pacState_good hT h0 h1 n).hHle (hact n)
      linarith
    rcases exists_isBranchpoint_of_not_isLeaf hT hu_not_leaf with hubr | ⟨b, hb, hbbr⟩
    · have hxne : ∀ n, u ≠ (T.pacState h n).B := fun n => (hBlt_u n).2.symm
      exact hT.record_finite u hubr (recordLength_eq_top_of_meet hT h0 h1 hact hxne hmeet_u)
    · have hb_side : ∀ n, b ∈ side (T.pacState h n).B (T.pacState h n).L := by
        intro n
        exact mem_side_of_mem_side_of_isAncestor hT.tree (hBlt_u n).1 hb.1 (hu_side n)
          (hBlt_u n).2.symm
      have hbne : ∀ n, b ≠ (T.pacState h n).B := by
        intro n hbn
        have hbu := (hBlt_u n).1
        have hbu' : IsAncestor T.root u (T.pacState h n).B := by
          rw [← hbn]
          exact hb.1
        exact (hBlt_u n).2 (isAncestor_antisymm hT.tree hbu hbu')
      have hmeet_b : ∀ n, meet (T.pacState h n).B b (T.pacState h n).L =
          (T.pacState h (n + 1)).B := by
        intro n
        have hBmem : (T.pacState h (n + 1)).B ∈
            RealTree.segment (T.pacState h n).B (T.pacState h n).L := by
          rw [pacState_succ_B (hact n)]
          exact firstCrossing_mem_segment hT _ _ (pacState_good hT h0 h1 n).hH0
        have hb_seg_side : b ∉ side (T.pacState h (n + 1)).B (T.pacState h n).L := by
          have hmem := hb_side (n + 1)
          rw [side_eq_oppSide_of_pacState hT h0 h1 (hact n) (hact (n + 1))] at hmem
          have hmem' : b = (T.pacState h (n + 1)).B ∨
              (b ∈ descendants T.root (T.pacState h (n + 1)).B ∧
                b ∉ side (T.pacState h (n + 1)).B (T.pacState h n).L) := by
            simpa [oppSide, mem_insert_iff, Set.mem_sdiff] using hmem
          rcases hmem' with h | ⟨_, hnot⟩
          · exact (hbne (n + 1) h).elim
          · exact hnot
        have hseg_b : (T.pacState h (n + 1)).B ∈
            RealTree.segment b (T.pacState h n).L := by
          by_contra hnot
          exact hb_seg_side ((mem_side_iff hT.tree _ _ _).mpr (Or.inr hnot))
        refine meet_eq_of_isAncestor_of_mem_segment hT.tree
          (r := (T.pacState h n).B) (x := b) (y := (T.pacState h n).L)
          (z := (T.pacState h (n + 1)).B) ?_ hBmem hseg_b
        exact mem_segment_of_isAncestor_trans
          (pacState_B_mono_ancestor_of_le hT h0 h1 (Nat.le_succ n))
          (isAncestor_trans hT.tree (hBlt_u (n + 1)).1 hb.1)
      exact hT.record_finite b hbbr
        (recordLength_eq_top_of_meet hT h0 h1 hact hbne hmeet_b)
  simpa [hc0] using hlim

/-! ## Exhaustion of the appetite -/

section Exhaustion

variable {T : RoutedTree X}

/-- The finite partial sums of the real meals tend to the initial appetite. -/
theorem pacState_meal_prefix_tendsto (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((T.pacState h (i + 1)).meal).toReal)
      atTop (𝓝 h) := by
  have hsub : Tendsto (fun n : ℕ => h - (T.pacState h n).H) atTop (𝓝 h) := by
    simpa using tendsto_const_nhds.sub (pacState_H_tendsto_zero hT h0 h1)
  refine hsub.congr (fun n => ?_)
  exact (pacState_meal_sum_toReal_eq (T := T) h n).symm

/-- Exhaustion in real form: the total mass eaten by Pac-Man is the appetite `h`. -/
theorem pacState_meal_tsum_toReal (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∑' n : ℕ, ((T.pacState h (n + 1)).meal).toReal = h := by
  have hsum : HasSum (fun n : ℕ => ((T.pacState h (n + 1)).meal).toReal) h :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun _ => ENNReal.toReal_nonneg) h).mpr
      (pacState_meal_prefix_tendsto hT h0 h1)
  exact hsum.tsum_eq

/-- Exhaustion in `ℝ≥0∞` form: the total mass eaten by Pac-Man is `h`. -/
theorem pacState_meal_tsum (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∑' n : ℕ, (T.pacState h (n + 1)).meal = ENNReal.ofReal h := by
  have hsub : Tendsto (fun n : ℕ => h - (T.pacState h n).H) atTop (𝓝 h) := by
    simpa using tendsto_const_nhds.sub (pacState_H_tendsto_zero hT h0 h1)
  have hof := ENNReal.tendsto_ofReal hsub
  have hprefix : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (T.pacState h (i + 1)).meal)
      atTop (𝓝 (ENNReal.ofReal h)) := by
    convert hof using 1
    ext n
    exact pacState_meal_sum_eq_ofReal (T := T) h n
  exact ((ENNReal.hasSum_iff_tendsto_nat (ENNReal.ofReal h)).mpr hprefix).tsum_eq

/-- Exhaustion when Pac-Man stops at time `N`: the finite sum of the meals equals `h`. -/
theorem pacState_meal_sum_eq_of_stopped (_hT : T.IsGood) {h : ℝ} (_h0 : 0 ≤ h) (_h1 : h ≤ 1)
    {N : ℕ} (hN : (T.pacState h N).stopped = true) :
    (∑ i ∈ Finset.range N, (T.pacState h (i + 1)).meal) = ENNReal.ofReal h := by
  rw [pacState_meal_sum_eq_ofReal (T := T) h N, pacState_H_eq_zero_of_stopped (T := T) h hN]
  simp

/-- Exhaustion in real form when Pac-Man stops at time `N`. -/
theorem pacState_meal_sum_toReal_eq_of_stopped (_hT : T.IsGood) {h : ℝ} (_h0 : 0 ≤ h) (_h1 : h ≤ 1)
    {N : ℕ} (hN : (T.pacState h N).stopped = true) :
    (∑ i ∈ Finset.range N, ((T.pacState h (i + 1)).meal).toReal) = h := by
  rw [pacState_meal_sum_toReal_eq (T := T) h N, pacState_H_eq_zero_of_stopped (T := T) h hN]
  simp

/-- In an infinite run (`N = ∞`), the remaining appetite tends to zero and the meals exhaust
`h`. -/
theorem pacState_infinite_exhaustion (hT : T.IsGood) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (_hact : ∀ n, (T.pacState h n).stopped = false) :
    Tendsto (fun n => (T.pacState h n).H) atTop (𝓝 0) ∧
      (∑' n : ℕ, (T.pacState h (n + 1)).meal) = ENNReal.ofReal h :=
  ⟨pacState_H_tendsto_zero hT h0 h1, pacState_meal_tsum hT h0 h1⟩

end Exhaustion

/-! ## Normalization at the endpoints `0` and `1` -/

section Normalization

variable {T : RoutedTree X}

/-- The clock of the root vanishes. -/
theorem τ_root (hT : T.IsGood) : T.τ T.root = 0 := by
  rw [RoutedTree.τ_def, clock]
  have hseg : RealTree.segment T.root T.root = {T.root} := by
    ext z
    rw [RealTree.mem_segment_iff]
    constructor
    · intro hz
      rw [mem_singleton_iff]
      have h0 : dist z T.root = 0 := by
        simp only [dist_self] at hz
        have hcomm : dist T.root z = dist z T.root := dist_comm T.root z
        linarith [dist_nonneg (x := z) (y := T.root)]
      exact dist_eq_zero.mp h0
    · intro hz
      rw [mem_singleton_iff] at hz
      rw [hz]
      simp
  rw [hseg]
  have h4 : RealTree.FourPoint X :=
    BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree hT.tree
  have hlen : RealTree.lengthMeasure X ({T.root} : Set X) = 0 := by
    rw [← hseg, RealTree.lengthMeasure_segment h4 (hT.tree T.root T.root).1]
    simp
  rw [Measure.restrict_eq_zero.mpr hlen]
  simp

/-- The first crossing for appetite `0` is the target leaf. -/
theorem firstCrossing_root_zero (hT : T.IsGood) :
    T.firstCrossing T.root T.initialTarget 0 = T.initialTarget := by
  set x := T.firstCrossing T.root T.initialTarget 0
  have hxmem : x ∈ RealTree.segment T.root T.initialTarget :=
    firstCrossing_mem_segment hT _ _ (le_refl (0 : ℝ))
  have hxmass : T.mass (side x T.initialTarget) ≤ 0 :=
    firstCrossing_mass_le hT _ _ (le_refl (0 : ℝ))
  have hxmass0 : T.mass (side x T.initialTarget) = 0 :=
    le_antisymm hxmass (mass_nonneg T _)
  by_contra hxne
  have hstrict : IsStrictAncestor T.root x T.initialTarget := ⟨hxmem, hxne⟩
  have hpos := mass_side_pos_of_isStrictAncestor hT hstrict
  linarith

/-- The first crossing for appetite `1` is the root. -/
theorem firstCrossing_root_one (hT : T.IsGood) :
    T.firstCrossing T.root T.initialTarget 1 = T.root := by
  have hu1 : (1 : ℝ) ≤ T.mass (side T.root T.initialTarget) := by
    rw [mass_side_root_initialTarget hT]
  refine (firstCrossing_eq_iff hT (RealTree.left_mem_segment T.root T.initialTarget)
    (RealTree.left_mem_segment T.root T.initialTarget) zero_le_one hu1).mpr ⟨?_, ?_⟩
  · rw [crossingLower_def, mass_side_root_initialTarget hT]
  · rw [crossingUpper_of_eq, mass_side_root_initialTarget hT]

/-- At appetite `0`, the first meal is zero. -/
theorem pacState_one_meal_zero (hT : T.IsGood) :
    (T.pacState (0 : ℝ) 1).meal = 0 := by
  have hact : (T.pacState (0 : ℝ) 0).stopped = false := by simp
  rw [pacState_succ_meal (T := T) (h := 0) (n := 0) hact]
  simp only [RoutedTree.pacState_zero_B, RoutedTree.pacState_zero_L, RoutedTree.pacState_zero_H]
  rw [firstCrossing_root_zero hT, side_self]
  exact hT.no_atoms T.initialTarget

/-- At appetite `0`, Pac-Man stops after the first step. -/
theorem pacState_zero_stopped_one (hT : T.IsGood) :
    (T.pacState (0 : ℝ) 1).stopped = true := by
  have hact : (T.pacState (0 : ℝ) 0).stopped = false := by simp
  refine (pacState_succ_stopped_iff (T := T) (h := 0) (n := 0) hact).mpr ?_
  simp only [RoutedTree.pacState_zero_B, RoutedTree.pacState_zero_L, RoutedTree.pacState_zero_H]
  rw [firstCrossing_root_zero hT, side_self, hT.no_atoms T.initialTarget]
  simp

/-- At appetite `1`, Pac-Man stops after the first step. -/
theorem pacState_one_stopped_one (hT : T.IsGood) :
    (T.pacState (1 : ℝ) 1).stopped = true := by
  have hact : (T.pacState (1 : ℝ) 0).stopped = false := by simp
  refine (pacState_succ_stopped_iff (T := T) (h := 1) (n := 0) hact).mpr ?_
  simp only [RoutedTree.pacState_zero_B, RoutedTree.pacState_zero_L, RoutedTree.pacState_zero_H]
  rw [firstCrossing_root_one hT]
  change 1 - T.mass (side T.root T.initialTarget) = 0
  rw [mass_side_root_initialTarget hT]
  simp

/-- Normalization at `0`: the Pac-Man point is the initial target leaf. -/
theorem pacPoint_zero (hT : T.IsGood) : T.pacPoint (0 : I) = T.initialTarget := by
  have hstop : (T.pacState ((0 : I) : ℝ) 1).stopped = true := by
    simpa using pacState_zero_stopped_one hT
  have hpoint := T.pacPoint_of_stopped (0 : I) 1 hstop
  have hB : (T.pacState ((0 : I) : ℝ) 1).B = T.initialTarget := by
    have hact : (T.pacState ((0 : I) : ℝ) 0).stopped = false := by simp
    rw [pacState_succ_B hact]
    exact firstCrossing_root_zero hT
  rw [hpoint, hB]

/-- Normalization at `1`: the Pac-Man point is the root. -/
theorem pacPoint_one (hT : T.IsGood) : T.pacPoint (1 : I) = T.root := by
  have hstop : (T.pacState ((1 : I) : ℝ) 1).stopped = true := by
    simpa using pacState_one_stopped_one hT
  have hpoint := T.pacPoint_of_stopped (1 : I) 1 hstop
  have hB : (T.pacState ((1 : I) : ℝ) 1).B = T.root := by
    have hact : (T.pacState ((1 : I) : ℝ) 0).stopped = false := by simp
    rw [pacState_succ_B hact]
    exact firstCrossing_root_one hT
  rw [hpoint, hB]

/-- `F(0) = 0`. -/
theorem pacValue_zero (hT : T.IsGood) : T.pacValue (0 : I) = 0 := by
  have hmeal : ∀ n : ℕ, (T.pacState ((0 : I) : ℝ) (n + 1)).meal = 0 := by
    intro n
    cases n with
    | zero => simpa using pacState_one_meal_zero hT
    | succ n =>
        have hstop : (T.pacState ((0 : I) : ℝ) 1).stopped = true := by
          simpa using pacState_zero_stopped_one hT
        exact T.pacState_meal_eq_zero_of_stopped_of_lt ((0 : I) : ℝ) hstop (by omega)
  have htsum : T.pacValueENN (0 : I) = 0 := by
    rw [RoutedTree.pacValueENN_def]
    exact ENNReal.tsum_eq_zero.mpr (fun n => by rw [hmeal n, mul_zero])
  rw [RoutedTree.pacValue_def, htsum]
  simp

/-- `F(1) = 0`. -/
theorem pacValue_one (hT : T.IsGood) : T.pacValue (1 : I) = 0 := by
  have hstop : (T.pacState ((1 : I) : ℝ) 1).stopped = true := by
    simpa using pacState_one_stopped_one hT
  have hterm : ∀ n : ℕ,
      T.τ (T.pacState ((1 : I) : ℝ) (n + 1)).B * (T.pacState ((1 : I) : ℝ) (n + 1)).meal = 0 := by
    intro n
    cases n with
    | zero =>
        have hB : (T.pacState ((1 : I) : ℝ) 1).B = T.root := by
          have hact : (T.pacState ((1 : I) : ℝ) 0).stopped = false := by simp
          rw [pacState_succ_B hact]
          exact firstCrossing_root_one hT
        rw [hB, τ_root hT]
        simp
    | succ n =>
        have hzero : (T.pacState ((1 : I) : ℝ) (n + 2)).meal = 0 :=
          T.pacState_meal_eq_zero_of_stopped_of_lt ((1 : I) : ℝ) hstop (by omega)
        rw [hzero, mul_zero]
  have htsum : T.pacValueENN (1 : I) = 0 := by
    rw [RoutedTree.pacValueENN_def]
    exact ENNReal.tsum_eq_zero.mpr hterm
  rw [RoutedTree.pacValue_def, htsum]
  simp

/-- The continuous Pac-Man path is normalized at `0`. -/
theorem pacPath_zero (hT : T.IsGood) : T.pacPath (0 : I) = 0 := by
  by_cases hc : Continuous T.pacValue
  · rw [T.pacPath_of_continuous hc]
    simpa using pacValue_zero hT
  · rw [T.pacPath_of_not_continuous hc]
    rfl

/-- The continuous Pac-Man path is normalized at `1`. -/
theorem pacPath_one (hT : T.IsGood) : T.pacPath (1 : I) = 0 := by
  by_cases hc : Continuous T.pacValue
  · rw [T.pacPath_of_continuous hc]
    simpa using pacValue_one hT
  · rw [T.pacPath_of_not_continuous hc]
    rfl

end Normalization

/-! ## The backward record sequence of a leaf and the bound `h₁ ≤ 1` -/

section RecordLeaf

variable {T : RoutedTree X}

/-- A branchpoint is not a leaf. -/
theorem not_isBranchpoint_of_isLeaf (hT : T.IsGood) {x : X} (hx : RealTree.IsLeaf x) :
    ¬ IsBranchpoint x := by
  intro hbr
  have hnt : Nontrivial X := ⟨T.initialTarget, T.root, hT.initialTarget_leaf.2⟩
  have hdeg1 : RealTree.degree x = 1 := (isLeaf_iff_degree_eq_one hT.tree x).mp hx
  have hdeg3 : RealTree.degree x = 3 :=
    (isBranchpoint_iff_degree_eq_three hT.binary x).mp hbr
  norm_num [hdeg1] at hdeg3

/-- The root of a good routed tree is not a branchpoint. -/
theorem root_not_isBranchpoint (hT : T.IsGood) : ¬ IsBranchpoint T.root := by
  intro hbr
  have hdeg3 : RealTree.degree T.root = 3 :=
    (isBranchpoint_iff_degree_eq_three hT.binary T.root).mp hbr
  norm_num [hT.root_degree] at hdeg3

/-- One step of the record sequence of a leaf `x ≠ root`: either it stops at `x`, or it reaches
a branchpoint and turns to the opposite side. -/
theorem recordState_leaf_step (hT : T.IsGood) {x : X} (hxleaf : RealTree.IsLeaf x)
    (_hxroot : x ≠ T.root) {n : ℕ}
    (hact : (T.recordState x n).stopped = false)
    (hBltx : IsStrictAncestor T.root (T.recordState x n).B x)
    (hLleaf : RealTree.IsLeaf (T.recordState x n).L)
    (hBltL : IsStrictAncestor T.root (T.recordState x n).B (T.recordState x n).L)
    (hxside : x ∈ side (T.recordState x n).B (T.recordState x n).L) :
    (T.recordState x (n + 1)).B = meet (T.recordState x n).B x (T.recordState x n).L ∧
    (T.recordState x (n + 1)).meal =
      (T.ν : Measure X) (side (T.recordState x (n + 1)).B (T.recordState x n).L) ∧
    IsStrictAncestor T.root (T.recordState x n).B (T.recordState x (n + 1)).B ∧
    IsAncestor T.root (T.recordState x (n + 1)).B x ∧
    (((T.recordState x (n + 1)).stopped = true ∧
        (T.recordState x (n + 1)).B = x ∧ (T.recordState x (n + 1)).L = x) ∨
      ((T.recordState x (n + 1)).stopped = false ∧
        IsBranchpoint (T.recordState x (n + 1)).B ∧
        IsStrictAncestor T.root (T.recordState x (n + 1)).B x ∧
        IsStrictAncestor T.root (T.recordState x (n + 1)).B (T.recordState x n).L ∧
        x ∈ oppSide T.root (T.recordState x (n + 1)).B (T.recordState x n).L ∧
        (T.recordState x (n + 1)).L =
          T.Λ (oppSide T.root (T.recordState x (n + 1)).B (T.recordState x n).L) ∧
        RealTree.IsLeaf (T.recordState x (n + 1)).L ∧
        IsStrictAncestor T.root (T.recordState x (n + 1)).B (T.recordState x (n + 1)).L ∧
        x ∈ side (T.recordState x (n + 1)).B (T.recordState x (n + 1)).L ∧
        side (T.recordState x (n + 1)).B (T.recordState x (n + 1)).L =
          oppSide T.root (T.recordState x (n + 1)).B (T.recordState x n).L)) := by
  classical
  set Bn := (T.recordState x n).B
  set Ln := (T.recordState x n).L
  set B' := meet Bn x Ln
  have hBmem_x : B' ∈ RealTree.segment Bn x := meet_mem_left hT.tree Bn x Ln
  have hBmem_L : B' ∈ RealTree.segment Bn Ln := meet_mem_right hT.tree Bn x Ln
  have hBmem_xL : B' ∈ RealTree.segment x Ln := meet_mem_segment_xy hT.tree Bn x Ln
  have hBn_not_seg_xL : Bn ∉ RealTree.segment x Ln := by
    rcases (mem_side_iff hT.tree Bn Ln x).mp hxside with h | h
    · exact (hBltx.2 h.symm).elim
    · exact h
  have hB'ne_Bn : B' ≠ Bn := by
    intro h
    exact hBn_not_seg_xL (h ▸ hBmem_xL)
  have hBn_lt_B' : IsStrictAncestor T.root Bn B' := by
    refine ⟨mem_segment_of_mem_segment_left_of_mid hBltx.1 hBmem_x, hB'ne_Bn.symm⟩
  have hB'anc_x : IsAncestor T.root B' x :=
    mem_segment_of_mem_segment_right hBltx.1 hBmem_x
  have hstep : (T.recordState x (n + 1)).B = B' := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped x (T.recordState x n) hact]
  have hstepL : (T.recordState x (n + 1)).L =
      if IsBranchpoint B' then T.Λ (oppSide T.root B' Ln) else B' := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped x (T.recordState x n) hact]
  have hstepstop : (T.recordState x (n + 1)).stopped = decide (B' = x) := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped x (T.recordState x n) hact]
  have hstepmeal : (T.recordState x (n + 1)).meal = (T.ν : Measure X) (side B' Ln) := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped x (T.recordState x n) hact]
  have hBnext : (T.recordState x (n + 1)).B = B' := hstep
  have hmealnext : (T.recordState x (n + 1)).meal =
      (T.ν : Measure X) (side (T.recordState x (n + 1)).B (T.recordState x n).L) := by
    rw [hstep, hstepmeal]
  refine ⟨by simpa [B', Bn, Ln] using hstep, hmealnext,
    by simpa [← hstep] using hBn_lt_B', by simpa [← hstep] using hB'anc_x, ?_⟩
  by_cases hB'eqx : B' = x
  · left
    have hxnotbr : ¬ IsBranchpoint x := not_isBranchpoint_of_isLeaf hT hxleaf
    have hB'notbr : ¬ IsBranchpoint B' := by simpa [hB'eqx] using hxnotbr
    have hLx : (T.recordState x (n + 1)).L = x := by
      rw [hstepL, ite_eq_right hB'notbr]
      exact hB'eqx
    refine ⟨?_, ?_, hLx⟩
    · rw [hstepstop, hB'eqx]
      simp
    · exact hstep.trans hB'eqx
  · right
    have hnot1 : ¬ IsAncestor Bn x Ln := by
      intro hmem
      rcases hxleaf Bn Ln hmem with h | h
      · exact hBltx.2 h.symm
      · apply hB'eqx
        change meet Bn x Ln = x
        rw [h]
        exact meet_self hT.tree Bn Ln
    have hnot2 : ¬ IsAncestor Bn Ln x := by
      intro hmem
      rcases hLleaf Bn x hmem with h | h
      · exact hBltL.2 h.symm
      · apply hB'eqx
        change meet Bn x Ln = x
        rw [h]
        exact meet_self hT.tree Bn x
    have hB'branch : IsBranchpoint B' :=
      meet_branch_of_not_isAncestor hT.tree hnot1 hnot2 hB'ne_Bn
    have hB'ne_self_Ln : B' ≠ Ln := by
      intro h
      rcases hLleaf Bn x (h ▸ hBmem_x) with h1 | h1
      · exact hBltL.2 h1.symm
      · exact hB'eqx (h.trans h1)
    have hB'Ln_strict : IsStrictAncestor T.root B' Ln := by
      refine ⟨mem_segment_of_mem_segment_right hBltL.1 hBmem_L, hB'ne_self_Ln⟩
    have hB'ne_root : B' ≠ T.root := fun h => root_not_isBranchpoint hT (h ▸ hB'branch)
    have hx_opp_side : x ∉ side B' Ln := by
      rw [mem_side_iff hT.tree]
      rintro (h | h)
      · exact hB'eqx h.symm
      · exact h hBmem_xL
    have hx_opp : x ∈ oppSide T.root B' Ln := by
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff]
      exact Or.inr ⟨hB'anc_x, hx_opp_side⟩
    have hB'eqx' : B' ≠ x := hB'eqx
    have hstepstop' : (T.recordState x (n + 1)).stopped = false := by
      rw [hstepstop, decide_eq_false_iff_not]
      exact hB'eqx'
    have hstepL' : (T.recordState x (n + 1)).L = T.Λ (oppSide T.root B' Ln) := by
      rw [hstepL, ite_eq_left hB'branch]
    have hB'ltx : IsStrictAncestor T.root B' x := ⟨hB'anc_x, hB'eqx'⟩
    have hsideimg := hT.side_image B' Ln hB'branch hB'Ln_strict
    have hLnext_opp : (T.recordState x (n + 1)).L ∈ oppSide T.root B' Ln \ {B'} := by
      rw [hstepL']
      exact hsideimg.2.2.1
    have hLnext_leaf : RealTree.IsLeaf (T.recordState x (n + 1)).L := by
      rw [hstepL']
      exact hsideimg.2.2.2
    have hB'ltLnext : IsStrictAncestor T.root B' (T.recordState x (n + 1)).L := by
      refine ⟨oppSide_subset_descendants T.root B' Ln hLnext_opp.1, ?_⟩
      exact fun h => hLnext_opp.2 h.symm
    have hsep : (T.recordState x (n + 1)).L ∉ side B' Ln := by
      have h := hLnext_opp.1
      simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at h
      rcases h with h | ⟨_, hnot⟩
      · exact (hLnext_opp.2 h).elim
      · exact hnot
    have hoppeq : oppSide T.root B' Ln = side B' (T.recordState x (n + 1)).L :=
      oppSide_eq_side hT.tree hT.binary hB'ne_root hB'branch hB'Ln_strict hB'ltLnext hsep
    have hxside_next : x ∈ side B' (T.recordState x (n + 1)).L := by
      rw [← hoppeq]
      exact hx_opp
    have hside_next_eq : side (T.recordState x (n + 1)).B (T.recordState x (n + 1)).L =
        oppSide T.root (T.recordState x (n + 1)).B (T.recordState x n).L := by
      rw [hstep, hoppeq.symm]
    refine ⟨hstepstop', ?_, by simpa [← hstep] using hB'ltx, ?_, ?_,
      by simpa [← hstep] using hstepL', hLnext_leaf, by simpa [← hstep] using hB'ltLnext,
      by simpa [← hstep] using hxside_next, hside_next_eq⟩
    · simpa [← hstep] using hB'branch
    · simpa [← hstep] using hB'Ln_strict
    · simpa [← hstep] using hx_opp


/-- The geometric invariant of the backward record sequence of a leaf `x ≠ root`. -/
def RecordLeafInvariant (T : RoutedTree X) (x : X) (n : ℕ) : Prop :=
  (T.recordState x n).stopped = false →
    IsStrictAncestor T.root (T.recordState x n).B x ∧
    RealTree.IsLeaf (T.recordState x n).L ∧
    IsStrictAncestor T.root (T.recordState x n).B (T.recordState x n).L ∧
    x ∈ side (T.recordState x n).B (T.recordState x n).L

/-- The initial record state of a non-root leaf satisfies the leaf invariant. -/
theorem recordLeafInvariant_zero (hT : T.IsGood) {x : X} (hxroot : x ≠ T.root) :
    RecordLeafInvariant T x 0 := by
  intro _
  refine ⟨?_, hT.initialTarget_leaf.1, root_strictAncestor_initialTarget hT, ?_⟩
  · exact ⟨RealTree.left_mem_segment T.root x, fun h => hxroot h.symm⟩
  · simp only [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
    rw [side_root_eq_univ hT T.initialTarget hT.initialTarget_leaf.2.symm]
    exact mem_univ x

/-- The leaf invariant is preserved by one backward record step. -/
theorem recordLeafInvariant_succ (hT : T.IsGood) {x : X} (hxleaf : RealTree.IsLeaf x)
    (hxroot : x ≠ T.root) {n : ℕ} (hinv : RecordLeafInvariant T x n) :
    RecordLeafInvariant T x (n + 1) := by
  classical
  by_cases hstop : (T.recordState x n).stopped = true
  · intro hcontr
    have hsucc := T.recordState_stopped_add_one x n hstop 0
    rw [hsucc] at hcontr
    simp [hstop] at hcontr
  · have hact : (T.recordState x n).stopped = false := Bool.eq_false_iff.mpr hstop
    obtain ⟨hBltx, hLleaf, hBltL, hxside⟩ := hinv hact
    have hstep := recordState_leaf_step hT hxleaf hxroot hact hBltx hLleaf hBltL hxside
    rcases hstep with ⟨hB, hmeal, hBnltB', hB'anc, hdisj⟩
    intro hact'
    rcases hdisj with ⟨hstop', _, _⟩ | ⟨_, _, hB'ltx, _, _, _, hLnextleaf, hB'ltLnext, hxnext, _⟩
    · rw [hact'] at hstop'
      exact Bool.noConfusion hstop'
    · refine ⟨by simpa [← hB] using hB'ltx, hLnextleaf, by simpa [← hB] using hB'ltLnext, ?_⟩
      simpa [← hB] using hxnext

/-- Every record state of a non-root leaf satisfies the leaf invariant. -/
theorem recordLeafInvariant_all (hT : T.IsGood) {x : X} (hxleaf : RealTree.IsLeaf x)
    (hxroot : x ≠ T.root) (n : ℕ) : RecordLeafInvariant T x n := by
  induction n with
  | zero => exact recordLeafInvariant_zero hT hxroot
  | succ n ih => exact recordLeafInvariant_succ hT hxleaf hxroot ih

/-- One-step side control for the record sequence of a leaf: in an active state, the new meal
side and the new remaining side lie in the old remaining side and meet only at the new
position. -/
theorem recordState_leaf_side_step (hT : T.IsGood) {x : X} (hxleaf : RealTree.IsLeaf x)
    (hxroot : x ≠ T.root) (n : ℕ) :
    ((T.recordState x n).stopped = true ∧
        (T.recordState x (n + 1)).stopped = true ∧
        (T.recordState x (n + 1)).meal = 0 ∧
        (T.recordState x (n + 1)).B = (T.recordState x n).B ∧
        (T.recordState x (n + 1)).L = (T.recordState x n).L) ∨
      ((T.recordState x n).stopped = false ∧
        (T.recordState x (n + 1)).meal =
          (T.ν : Measure X) (side (T.recordState x (n + 1)).B (T.recordState x n).L) ∧
        side (T.recordState x (n + 1)).B (T.recordState x (n + 1)).L ⊆
          side (T.recordState x n).B (T.recordState x n).L ∧
        side (T.recordState x (n + 1)).B (T.recordState x n).L ⊆
          side (T.recordState x n).B (T.recordState x n).L ∧
        side (T.recordState x (n + 1)).B (T.recordState x n).L ∩
          side (T.recordState x (n + 1)).B (T.recordState x (n + 1)).L ⊆
            {(T.recordState x (n + 1)).B}) := by
  classical
  by_cases hstop : (T.recordState x n).stopped = true
  · left
    have hsucc := T.recordState_stopped_add_one x n hstop 0
    refine ⟨hstop, ?_, ?_, ?_, ?_⟩
    all_goals rw [hsucc]
    all_goals simp [hstop]
  · have hact : (T.recordState x n).stopped = false := Bool.eq_false_iff.mpr hstop
    have hinv := recordLeafInvariant_all hT hxleaf hxroot n
    obtain ⟨hBltx, hLleaf, hBltL, hxside⟩ := hinv hact
    have hstep := recordState_leaf_step hT hxleaf hxroot hact hBltx hLleaf hBltL hxside
    rcases hstep with ⟨hB, hmeal, hBnltB', hB'anc, hdisj⟩
    set B' := meet (T.recordState x n).B x (T.recordState x n).L
    have hB'def : B' = meet (T.recordState x n).B x (T.recordState x n).L := rfl
    have hBmem_L : (T.recordState x (n + 1)).B ∈
        RealTree.segment (T.recordState x n).B (T.recordState x n).L := by
      rw [hB]
      exact meet_mem_right hT.tree _ _ _
    have hB'Ln_anc : IsAncestor T.root (T.recordState x (n + 1)).B (T.recordState x n).L := by
      have hmem := mem_segment_of_mem_segment_right hBltL.1 hBmem_L
      exact hmem
    have hmeal_side : (T.recordState x (n + 1)).meal =
        (T.ν : Measure X) (side (T.recordState x (n + 1)).B (T.recordState x n).L) := hmeal
    right
    refine ⟨hact, hmeal_side, ?_, ?_, ?_⟩
    · rcases hdisj with ⟨_, hBx, hLx⟩ | ⟨_, _, _, _, _, _, _, _, _, hside_next_eq⟩
      · intro z hz
        rw [hBx, hLx, side_self, mem_singleton_iff] at hz
        rw [hz]
        exact hxside
      · intro z hz
        rw [hside_next_eq] at hz
        exact descendants_subset_side_of_isStrictAncestor hT.tree
          (by simpa [← hB] using hBnltB') hB'Ln_anc
          (oppSide_subset_descendants _ _ _ hz)
    · exact side_subset_side_of_mem_segment hT.tree hBmem_L
    · rcases hdisj with ⟨_, hBx, hLx⟩ | ⟨_, _, _, _, _, _, _, _, _, hside_next_eq⟩
      · intro z hz
        rw [hBx, hLx, side_self] at hz
        rcases hz with ⟨_, hz⟩
        rw [mem_singleton_iff] at hz
        rw [hz, mem_singleton_iff]
        exact hBx.symm
      · intro z hz
        rcases hz with ⟨hzs, hzo⟩
        rw [hside_next_eq] at hzo
        simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hzo
        rcases hzo with hzB | ⟨_, hznot⟩
        · exact mem_singleton_iff.mpr hzB
        · exact (hznot hzs).elim


/-- The sum of the first `N` record meals plus the mass of the current remaining side is at most
`1`. -/
theorem recordState_meal_sum_add_side_le (hT : T.IsGood) {x : X} (hxleaf : RealTree.IsLeaf x)
    (hxroot : x ≠ T.root) (N : ℕ) :
    (∑ i ∈ Finset.range N, ((T.recordState x (i + 1)).meal).toReal) +
      T.mass (side (T.recordState x N).B (T.recordState x N).L) ≤ 1 := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      simp only [RoutedTree.recordState_zero_B, RoutedTree.recordState_zero_L]
      rw [mass_side_root_initialTarget hT]
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rcases recordState_leaf_side_step hT hxleaf hxroot N with
        ⟨_, _, hmeal0, hBsucc, hLsucc⟩ | ⟨_, hmeal, hsub_next, hsub_meal, hinter⟩
      · rw [hmeal0, ENNReal.toReal_zero, hBsucc, hLsucc, add_zero]
        exact ih
      · have hmeal_eq : ((T.recordState x (N + 1)).meal).toReal =
            T.mass (side (T.recordState x (N + 1)).B (T.recordState x N).L) := by
          rw [hmeal]
          rfl
        have hmass_union : T.mass (side (T.recordState x (N + 1)).B (T.recordState x N).L ∪
            side (T.recordState x (N + 1)).B (T.recordState x (N + 1)).L) =
            T.mass (side (T.recordState x (N + 1)).B (T.recordState x N).L) +
              T.mass (side (T.recordState x (N + 1)).B (T.recordState x (N + 1)).L) :=
          mass_union_of_inter_subset_singleton hT
            (measurableSet_side hT.tree _ _) hinter
        have hmass_le : T.mass (side (T.recordState x (N + 1)).B (T.recordState x N).L) +
            T.mass (side (T.recordState x (N + 1)).B (T.recordState x (N + 1)).L) ≤
            T.mass (side (T.recordState x N).B (T.recordState x N).L) := by
          rw [← hmass_union]
          exact mass_mono T (Set.union_subset hsub_meal hsub_next)
        rw [hmeal_eq]
        linarith

/-- The finite partial sums of the real record meals of a non-root leaf are at most `1`. -/
theorem recordState_meal_sum_toReal_le_one (hT : T.IsGood) {x : X} (hxleaf : RealTree.IsLeaf x)
    (hxroot : x ≠ T.root) (N : ℕ) :
    (∑ i ∈ Finset.range N, ((T.recordState x (i + 1)).meal).toReal) ≤ 1 := by
  have h := recordState_meal_sum_add_side_le hT hxleaf hxroot N
  have hnonneg : 0 ≤ T.mass (side (T.recordState x N).B (T.recordState x N).L) :=
    mass_nonneg T _
  linarith

omit [BorelSpace X] in
/-- The sum `h₁` is nonnegative. -/
theorem h₁_nonneg (T : RoutedTree X) (x : X) : 0 ≤ T.h₁ x := by
  rw [T.h₁_eq_tsum_toReal]
  exact tsum_nonneg (fun _ => ENNReal.toReal_nonneg)

/-- At the root, `h₁` equals `1`. -/
theorem h₁_root (hT : T.IsGood) : T.h₁ T.root = 1 := by
  classical
  have hmeet : meet T.root T.root T.initialTarget = T.root :=
    (meet_eq_left_iff hT.tree T.root T.root T.initialTarget).mpr
      (RealTree.left_mem_segment T.root T.initialTarget)
  have hB1 : (T.recordState T.root 1).B = T.root := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped _ _ (by simp)]
    exact hmeet
  have hstop1 : (T.recordState T.root 1).stopped = true := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped _ _ (by simp)]
    change decide (meet T.root T.root T.initialTarget = T.root) = true
    exact decide_eq_true hmeet
  have hmeal1 : (T.recordState T.root 1).meal = 1 := by
    rw [T.recordState_succ, T.recordStep_of_not_stopped _ _ (by simp)]
    change (T.ν : Measure X) (side (meet T.root T.root T.initialTarget) T.initialTarget) = 1
    rw [hmeet]
    have h := mass_side_root_initialTarget hT
    change ((T.ν : Measure X) (side T.root T.initialTarget)).toReal = 1 at h
    have hne : (T.ν : Measure X) (side T.root T.initialTarget) ≠ ⊤ := measure_ne_top _ _
    have h1 : ((T.ν : Measure X) (side T.root T.initialTarget)).toReal = (1 : ℝ≥0∞).toReal := by
      simpa using h
    exact (ENNReal.toReal_eq_toReal_iff' hne (by simp)).mp h1
  rw [T.h₁_eq_sum_range_of_stopped T.root hstop1]
  simp only [Finset.range_one, Finset.sum_singleton, zero_add]
  simpa using congrArg ENNReal.toReal hmeal1

/-- For a leaf `x`, the value `h₁ x` lies in `[0, 1]`. -/
theorem h₁_mem_Icc_of_isLeaf (hT : T.IsGood) {x : X} (hxleaf : RealTree.IsLeaf x) :
    0 ≤ T.h₁ x ∧ T.h₁ x ≤ 1 := by
  refine ⟨h₁_nonneg T x, ?_⟩
  by_cases hxroot : x = T.root
  · rw [hxroot, h₁_root hT]
  · rw [T.h₁_eq_tsum_toReal]
    exact Real.tsum_le_of_sum_range_le (fun _ => ENNReal.toReal_nonneg)
      (fun N => recordState_meal_sum_toReal_le_one hT hxleaf hxroot N)


omit [BorelSpace X] in
/-- Exhaustion when Pac-Man stops at `N`, expressed as a finite sum. -/
theorem pacState_meal_tsum_eq_sum_range_of_stopped {T : RoutedTree X} {h : ℝ} {N : ℕ}
    (hN : (T.pacState h N).stopped = true) :
    (∑' n : ℕ, (T.pacState h (n + 1)).meal) =
      ∑ i ∈ Finset.range N, (T.pacState h (i + 1)).meal := by
  apply tsum_eq_sum
  intro b hb
  rw [Finset.mem_range, not_lt] at hb
  exact T.pacState_meal_eq_zero_of_stopped_of_lt h hN (by omega)

/-- Exhaustion at `h = h₁ x` for a leaf `x`. -/
theorem pacState_meal_tsum_at_h₁ (hT : T.IsGood) {x : X} (hx : RealTree.IsLeaf x) :
    (∑' n : ℕ, (T.pacState (T.h₁ x) (n + 1)).meal) = ENNReal.ofReal (T.h₁ x) := by
  have hI := h₁_mem_Icc_of_isLeaf hT hx
  exact pacState_meal_tsum hT hI.1 hI.2

/-- Real exhaustion at `h = h₁ x` for a leaf `x`. -/
theorem pacState_meal_tsum_toReal_at_h₁ (hT : T.IsGood) {x : X} (hx : RealTree.IsLeaf x) :
    (∑' n : ℕ, ((T.pacState (T.h₁ x) (n + 1)).meal).toReal) = T.h₁ x := by
  have hI := h₁_mem_Icc_of_isLeaf hT hx
  exact pacState_meal_tsum_toReal hT hI.1 hI.2

/-- The remaining appetite at `h = h₁ x` tends to zero. -/
theorem pacState_H_tendsto_zero_at_h₁ (hT : T.IsGood) {x : X} (hx : RealTree.IsLeaf x) :
    Tendsto (fun n => (T.pacState (T.h₁ x) n).H) atTop (𝓝 0) := by
  have hI := h₁_mem_Icc_of_isLeaf hT hx
  exact pacState_H_tendsto_zero hT hI.1 hI.2

/-- Combined exhaustion statement at `h = h₁ x` for a leaf `x`. -/
theorem pacState_exhaustion_at_h₁ (hT : T.IsGood) {x : X} (hx : RealTree.IsLeaf x) :
    Tendsto (fun n => (T.pacState (T.h₁ x) n).H) atTop (𝓝 0) ∧
      (∑' n : ℕ, (T.pacState (T.h₁ x) (n + 1)).meal) = ENNReal.ofReal (T.h₁ x) :=
  ⟨pacState_H_tendsto_zero_at_h₁ hT hx, pacState_meal_tsum_at_h₁ hT hx⟩

end RecordLeaf

end Convergence

end PacManExhaustion

end AdditiveCoalescentCoupling
