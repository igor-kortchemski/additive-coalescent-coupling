module

public import AdditiveCoalescentCoupling.Defs.CutTree
public import BGW.ContinuumTrees.RootedSampledReconstructionAuxTripod
public import BGW.ContinuumTrees.GluingSeparation
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Tactic.FinCases

/-!
# Real-tree genealogy API (Node F2)

Deterministic facts about metric segments, the genealogical order, closest common ancestors
(`meet`), sides (`side`), descendant cones (`descendants`) and branchpoints in a real tree.
-/

public section

open Set Filter Topology Metric
open BGW.ContinuumTrees

namespace AdditiveCoalescentCoupling

variable {X : Type*} [MetricSpace X]

private theorem f2_fourPoint (ht : RealTree.IsRealTree X) : RealTree.FourPoint X :=
  BGW.MetricMeasure.RootedSampledReconstruction.fourPoint_of_isRealTree ht

/-! ## Segments in a real tree -/

theorem segment_subset_union (ht : RealTree.IsRealTree X) (x y z : X) :
    RealTree.segment x y ⊆ RealTree.segment x z ∪ RealTree.segment z y := by
  intro c hc
  simp only [RealTree.mem_segment_iff_gromovProduct_eq_zero, mem_union] at hc ⊢
  have hmin := RealTree.gromovProduct_ge_min (f2_fourPoint ht) c x y z
  rw [hc] at hmin
  have hxz := Metric.gromovProduct_nonneg c x z
  have hzy := Metric.gromovProduct_nonneg c z y
  have hzero : min (Metric.gromovProduct c x z) (Metric.gromovProduct c z y) = 0 :=
    le_antisymm hmin (le_min hxz hzy)
  rcases le_total (Metric.gromovProduct c x z) (Metric.gromovProduct c z y) with hle | hle
  · exact Or.inl (by rwa [min_eq_left hle] at hzero)
  · exact Or.inr (by rwa [min_eq_right hle] at hzero)

theorem segment_prefix (ht : RealTree.IsRealTree X) {x y z : X}
    (hz : z ∈ RealTree.segment x y) : RealTree.segment x z ⊆ RealTree.segment x y := by
  have _ := ht
  intro c hc
  rw [RealTree.mem_segment_iff] at hc hz ⊢
  have h1 : dist x y = dist x c + dist c z + dist z y := by
    calc dist x y = dist x z + dist z y := by linarith
      _ = (dist x c + dist c z) + dist z y := by rw [hc]
      _ = dist x c + dist c z + dist z y := by ring
  have h2 : dist x y ≤ dist x c + dist c y := dist_triangle x c y
  have h3 : dist c y ≤ dist c z + dist z y := dist_triangle c z y
  linarith

theorem segment_suffix (ht : RealTree.IsRealTree X) {x y z : X}
    (hz : z ∈ RealTree.segment x y) : RealTree.segment z y ⊆ RealTree.segment x y := by
  intro c hc
  rw [RealTree.segment_comm z y] at hc
  have hz' : z ∈ RealTree.segment y x := by rwa [RealTree.segment_comm y x]
  have h := segment_prefix ht hz' hc
  rwa [RealTree.segment_comm y x] at h

theorem segment_split (ht : RealTree.IsRealTree X) {x y z : X}
    (hz : z ∈ RealTree.segment x y) :
    RealTree.segment x y = RealTree.segment x z ∪ RealTree.segment z y := by
  apply Subset.antisymm (segment_subset_union ht x y z)
  exact union_subset (segment_prefix ht hz) (segment_suffix ht hz)

/-! ## The genealogical order -/

theorem isAncestor_refl (r x : X) : IsAncestor r x x :=
  RealTree.right_mem_segment r x

theorem isAncestor_trans (ht : RealTree.IsRealTree X) {r x y z : X}
    (hxy : IsAncestor r x y) (hyz : IsAncestor r y z) : IsAncestor r x z :=
  segment_prefix ht hyz hxy

theorem isAncestor_antisymm (ht : RealTree.IsRealTree X) {r x y : X}
    (hxy : IsAncestor r x y) (hyx : IsAncestor r y x) : x = y := by
  have _ := ht
  change x ∈ RealTree.segment r y at hxy
  change y ∈ RealTree.segment r x at hyx
  rw [RealTree.mem_segment_iff] at hxy hyx
  have hsym : dist y x = dist x y := dist_comm y x
  have h0 : dist x y = 0 := by linarith
  exact dist_eq_zero.mp h0

theorem isAncestor_total_of_ancestor (ht : RealTree.IsRealTree X) {r x y z : X}
    (hxz : IsAncestor r x z) (hyz : IsAncestor r y z) :
    IsAncestor r x y ∨ IsAncestor r y x := by
  have hmem : y ∈ RealTree.segment r x ∪ RealTree.segment x z := by
    rw [← segment_split ht hxz]
    exact hyz
  rcases hmem with hy | hy
  · exact Or.inr hy
  · left
    change x ∈ RealTree.segment r y
    change x ∈ RealTree.segment r z at hxz
    change y ∈ RealTree.segment x z at hy
    rw [RealTree.mem_segment_iff] at hxz hy ⊢
    have h1 : dist r z ≤ dist r y + dist y z := dist_triangle r y z
    have h2 : dist r y ≤ dist r x + dist x y := dist_triangle r x y
    linarith

theorem isStrictAncestor_trans (ht : RealTree.IsRealTree X) {r x y z : X}
    (hxy : IsStrictAncestor r x y) (hyz : IsStrictAncestor r y z) :
    IsStrictAncestor r x z := by
  refine ⟨isAncestor_trans ht hxy.1 hyz.1, fun hxz => ?_⟩
  subst hxz
  exact hyz.2 (isAncestor_antisymm ht hyz.1 hxy.1)

theorem isStrictAncestor_irrefl (r x : X) : ¬ IsStrictAncestor r x x :=
  fun h => h.2 rfl

theorem isStrictAncestor_asymm (ht : RealTree.IsRealTree X) {r x y : X}
    (hxy : IsStrictAncestor r x y) : ¬ IsStrictAncestor r y x :=
  fun hyx => hxy.2 (isAncestor_antisymm ht hxy.1 hyx.1)

/-! ## Closest common ancestor `meet` -/

private theorem exists_meet_point (ht : RealTree.IsRealTree X) (r x y : X) :
    ∃ m : X, m ∈ RealTree.segment r x ∧ m ∈ RealTree.segment r y ∧
      m ∈ RealTree.segment x y ∧ dist r m = Metric.gromovProduct r x y ∧
      RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r m := by
  obtain ⟨γ, hγ⟩ := (ht r x).1
  set t := Metric.gromovProduct r x y with htdef
  have ht0 : 0 ≤ t := Metric.gromovProduct_nonneg r x y
  have ht1 : t ≤ dist r x := Metric.gromovProduct_le_dist_left r x y
  have htmem : t ∈ Icc (0 : ℝ) (dist r x) := ⟨ht0, ht1⟩
  let m := γ t
  have hmem_rx : m ∈ RealTree.segment r x := by
    rw [RealTree.segment_eq_image (f2_fourPoint ht) hγ]
    exact ⟨t, htmem, rfl⟩
  have hrm : dist r m = t := hγ.dist_left htmem
  have hmx : dist m x = dist r x - t := hγ.dist_right htmem
  have hmy : dist m y = dist r y - t := by
    apply le_antisymm
    · have h4 := f2_fourPoint ht m y r x
      have hle : dist m r + dist y x ≤ dist m x + dist y r := by
        rw [dist_comm m r, hrm, dist_comm y x, hmx, dist_comm y r]
        simp only [htdef, Metric.gromovProduct_eq]
        linarith
      rw [max_eq_right hle] at h4
      rw [hmx, dist_comm y r] at h4
      linarith
    · have htri := dist_triangle r m y
      rw [hrm] at htri
      linarith
  have hmem_ry : m ∈ RealTree.segment r y := by
    rw [RealTree.mem_segment_iff, hrm, hmy]
    linarith [dist_nonneg (x := m) (y := y)]
  have hmem_xy : m ∈ RealTree.segment x y := by
    rw [RealTree.mem_segment_iff, dist_comm x m, hmx, hmy]
    simp only [htdef, Metric.gromovProduct_eq]
    ring
  have hinter : RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r m := by
    refine Subset.antisymm ?_ ?_
    · intro c hc
      have hcx : c ∈ RealTree.segment r x := hc.1
      have hcy : c ∈ RealTree.segment r y := hc.2
      have hbound : dist r c ≤ t := by
        have htri : dist x y ≤ dist x c + dist c y := dist_triangle x c y
        rw [dist_comm x c] at htri
        rw [RealTree.mem_segment_iff] at hcx hcy
        simp only [htdef, Metric.gromovProduct_eq]
        linarith
      have hbound' : dist r c ≤ dist r m := by rwa [hrm]
      rcases isAncestor_total_of_ancestor ht hc.1 hmem_rx with hc_m | hm_c
      · exact hc_m
      · change m ∈ RealTree.segment r c at hm_c
        rw [RealTree.mem_segment_iff] at hm_c
        have hge : dist r m ≤ dist r c := by linarith [dist_nonneg (x := m) (y := c)]
        have heq : dist r c = dist r m := le_antisymm hbound' hge
        have hzero : dist m c = 0 := by linarith
        have hmc : m = c := dist_eq_zero.mp hzero
        rw [← hmc]
        exact RealTree.right_mem_segment r m
    · intro c hc
      exact ⟨segment_prefix ht hmem_rx hc, segment_prefix ht hmem_ry hc⟩
  exact ⟨m, hmem_rx, hmem_ry, hmem_xy, hrm, hinter⟩

theorem meet_exists (ht : RealTree.IsRealTree X) (r x y : X) :
    ∃ z : X, RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r z := by
  obtain ⟨m, _, _, _, _, h⟩ := exists_meet_point ht r x y
  exact ⟨m, h⟩

theorem meet_spec (ht : RealTree.IsRealTree X) (r x y : X) :
    RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r (meet r x y) := by
  classical
  have hex : ∃ z, RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r z :=
    meet_exists ht r x y
  unfold meet
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem meet_unique (ht : RealTree.IsRealTree X) {r x y z : X}
    (hz : RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r z) :
    z = meet r x y := by
  have hspec := meet_spec ht r x y
  have h1 : z ∈ RealTree.segment r (meet r x y) := by
    rw [← hspec, hz]
    exact RealTree.right_mem_segment r z
  have h2 : meet r x y ∈ RealTree.segment r z := by
    rw [← hz, hspec]
    exact RealTree.right_mem_segment r (meet r x y)
  exact isAncestor_antisymm ht h1 h2

theorem meet_existsUnique (ht : RealTree.IsRealTree X) (r x y : X) :
    ∃! z : X, RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r z :=
  ⟨meet r x y, meet_spec ht r x y, fun _ hz => meet_unique ht hz⟩

theorem meet_mem_left (ht : RealTree.IsRealTree X) (r x y : X) :
    meet r x y ∈ RealTree.segment r x := by
  have hmem : meet r x y ∈ RealTree.segment r x ∩ RealTree.segment r y := by
    rw [meet_spec ht r x y]
    exact RealTree.right_mem_segment r (meet r x y)
  exact hmem.1

theorem meet_mem_right (ht : RealTree.IsRealTree X) (r x y : X) :
    meet r x y ∈ RealTree.segment r y := by
  have hmem : meet r x y ∈ RealTree.segment r x ∩ RealTree.segment r y := by
    rw [meet_spec ht r x y]
    exact RealTree.right_mem_segment r (meet r x y)
  exact hmem.2

theorem meet_le_left (ht : RealTree.IsRealTree X) (r x y : X) :
    IsAncestor r (meet r x y) x := meet_mem_left ht r x y

theorem meet_le_right (ht : RealTree.IsRealTree X) (r x y : X) :
    IsAncestor r (meet r x y) y := meet_mem_right ht r x y

theorem meet_mem_segment_xy (ht : RealTree.IsRealTree X) (r x y : X) :
    meet r x y ∈ RealTree.segment x y := by
  obtain ⟨m, _, _, hmxy, _, hinter⟩ := exists_meet_point ht r x y
  have hm : meet r x y = m := (meet_unique ht hinter).symm
  rwa [hm]

theorem dist_meet (ht : RealTree.IsRealTree X) (r x y : X) :
    dist r (meet r x y) = Metric.gromovProduct r x y := by
  obtain ⟨m, _, _, _, hdm, hinter⟩ := exists_meet_point ht r x y
  have hm : meet r x y = m := (meet_unique ht hinter).symm
  rwa [hm]

theorem meet_height (ht : RealTree.IsRealTree X) (r x y : X) :
    2 * dist r (meet r x y) = dist r x + dist r y - dist x y := by
  rw [dist_meet ht r x y, Metric.gromovProduct_eq]
  ring

theorem meet_comm (ht : RealTree.IsRealTree X) (r x y : X) :
    meet r x y = meet r y x := by
  have h : RealTree.segment r x ∩ RealTree.segment r y =
      RealTree.segment r (meet r y x) := by
    rw [inter_comm, meet_spec ht r y x]
  exact (meet_unique ht h).symm

theorem meet_eq_left_iff (ht : RealTree.IsRealTree X) (r x y : X) :
    meet r x y = x ↔ IsAncestor r x y := by
  constructor
  · intro h
    have hmem := meet_mem_right ht r x y
    rwa [h] at hmem
  · intro hxy
    have h : RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r x := by
      apply Subset.antisymm
      · exact inter_subset_left
      · intro c hc
        exact ⟨hc, segment_prefix ht hxy hc⟩
    exact (meet_unique ht h).symm

theorem meet_eq_right_iff (ht : RealTree.IsRealTree X) (r x y : X) :
    meet r x y = y ↔ IsAncestor r y x := by
  rw [meet_comm ht r x y]
  exact meet_eq_left_iff ht r y x

theorem meet_self (ht : RealTree.IsRealTree X) (r x : X) : meet r x x = x :=
  (meet_eq_left_iff ht r x x).2 (isAncestor_refl r x)

theorem isAncestor_meet_iff (ht : RealTree.IsRealTree X) (r z x y : X) :
    IsAncestor r z (meet r x y) ↔ IsAncestor r z x ∧ IsAncestor r z y := by
  constructor
  · intro hz
    exact ⟨isAncestor_trans ht hz (meet_le_left ht r x y),
      isAncestor_trans ht hz (meet_le_right ht r x y)⟩
  · rintro ⟨hzx, hzy⟩
    have hmem : z ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨hzx, hzy⟩
    rw [meet_spec ht r x y] at hmem
    exact hmem


/-! ## Components and `side` -/

theorem mem_component_iff (ht : RealTree.IsRealTree X) (x y z : X) :
    y ∈ connectedComponentIn ({z}ᶜ) x ↔ z ∉ RealTree.segment x y := by
  have h := BGW.Fragmentation.mem_fullComponent_iff_disjoint_segment
    (f2_fourPoint ht) (fun a b => (ht a b).1) (fun _ : ℝ => {z}) 0 x y
  change y ∈ connectedComponentIn ((fun _ : ℝ => ({z} : Set X)) 0)ᶜ x ↔
    Disjoint (RealTree.segment x y) ((fun _ : ℝ => ({z} : Set X)) 0) at h
  simpa only [Set.disjoint_singleton_right] using h

private theorem mk_eq_mk_iff_mem {F : Set X} {a b : X} (ha : a ∈ F) (hb : b ∈ F) :
    ConnectedComponents.mk (⟨a, ha⟩ : F) = ConnectedComponents.mk (⟨b, hb⟩ : F) ↔
      b ∈ connectedComponentIn F a := by
  rw [ConnectedComponents.coe_eq_coe, connectedComponentIn_eq_image ha]
  constructor
  · intro hEq
    exact ⟨⟨b, hb⟩, by rw [hEq]; exact mem_connectedComponent, rfl⟩
  · rintro ⟨c, hc, hcb⟩
    have hceq : c = ⟨b, hb⟩ := Subtype.ext hcb
    rw [connectedComponent_eq hc, hceq]

theorem mem_side_iff (ht : RealTree.IsRealTree X) (x y z : X) :
    z ∈ side x y ↔ z = x ∨ x ∉ RealTree.segment z y := by
  rw [side, mem_insert_iff]
  constructor
  · rintro (rfl | hz)
    · exact Or.inl rfl
    · right
      have hy_mem : y ∈ ({x}ᶜ : Set X) := connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩
      have hyz : y ∈ connectedComponentIn ({x}ᶜ) z := by
        have hEq := connectedComponentIn_eq hz
        rw [← hEq]
        exact mem_connectedComponentIn hy_mem
      exact (mem_component_iff ht z y x).mp hyz
  · rintro (rfl | hx)
    · exact Or.inl rfl
    · right
      have hzx : z ≠ x := by
        intro h
        apply hx
        rw [h]
        exact RealTree.left_mem_segment x y
      have hcomp : z ∈ connectedComponentIn ({x}ᶜ) y := by
        rw [mem_component_iff ht y z x]
        simpa only [RealTree.segment_comm z y] using hx
      exact hcomp

/-! ## Rebase and comparison of meets -/

private theorem eq_of_mem_segment_of_mem_segment (ht : RealTree.IsRealTree X) {r a x c : X}
    (ha : a ∈ RealTree.segment r x) (hca : c ∈ RealTree.segment r a)
    (hac : c ∈ RealTree.segment a x) : c = a := by
  have hcx : c ∈ RealTree.segment r x := segment_suffix ht ha hac
  rw [RealTree.mem_segment_iff] at ha hca hac hcx
  have hsym : dist a c = dist c a := dist_comm a c
  have hzero : dist c a = 0 := by linarith
  exact dist_eq_zero.mp hzero

private theorem mem_segment_of_mem_segment_of_mem_segment (ht : RealTree.IsRealTree X)
    {a b c d : X} (hbc : b ∈ RealTree.segment a c) (hcd : c ∈ RealTree.segment a d) :
    c ∈ RealTree.segment b d := by
  have hbd : b ∈ RealTree.segment a d := segment_prefix ht hcd hbc
  rw [RealTree.mem_segment_iff] at hbc hcd hbd ⊢
  linarith

theorem meet_rebase (ht : RealTree.IsRealTree X) {r a x y : X}
    (ha : IsAncestor r a x) (hb : IsAncestor r a y) :
    meet a x y = meet r x y := by
  set m := meet r x y
  have ha_m : a ∈ RealTree.segment r m := by
    have : a ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨ha, hb⟩
    rwa [meet_spec ht r x y] at this
  have hm_x : m ∈ RealTree.segment r x := meet_mem_left ht r x y
  have hm_y : m ∈ RealTree.segment r y := meet_mem_right ht r x y
  have hm_ax : m ∈ RealTree.segment a x := by
    have hc := (segment_split ht ha ▸ hm_x : m ∈ RealTree.segment r a ∪ RealTree.segment a x)
    rcases hc with h | h
    · have ham : a = m := isAncestor_antisymm ht ha_m h
      rw [← ham]
      exact RealTree.left_mem_segment a x
    · exact h
  have hm_ay : m ∈ RealTree.segment a y := by
    have hc := (segment_split ht hb ▸ hm_y : m ∈ RealTree.segment r a ∪ RealTree.segment a y)
    rcases hc with h | h
    · have ham : a = m := isAncestor_antisymm ht ha_m h
      rw [← ham]
      exact RealTree.left_mem_segment a y
    · exact h
  have hinter : RealTree.segment a x ∩ RealTree.segment a y = RealTree.segment a m := by
    apply Subset.antisymm
    · intro c hc
      have hc_rx : c ∈ RealTree.segment r x := segment_suffix ht ha hc.1
      have hc_ry : c ∈ RealTree.segment r y := segment_suffix ht hb hc.2
      have hc_rm : c ∈ RealTree.segment r m := by
        have : c ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨hc_rx, hc_ry⟩
        rwa [meet_spec ht r x y] at this
      have hsplit : c ∈ RealTree.segment r a ∪ RealTree.segment a m := by
        rw [← segment_split ht ha_m]
        exact hc_rm
      rcases hsplit with h | h
      · have hca : c = a := eq_of_mem_segment_of_mem_segment ht ha h hc.1
        rw [hca]
        exact RealTree.left_mem_segment a m
      · exact h
    · intro c hc
      exact ⟨segment_prefix ht hm_ax hc, segment_prefix ht hm_ay hc⟩
  exact (meet_unique ht hinter).symm

theorem meet_eq_of_meet_lt (ht : RealTree.IsRealTree X) {r x y z : X}
    (h : IsStrictAncestor r (meet r x y) (meet r y z)) :
    meet r x z = meet r x y := by
  set m := meet r x y
  set n := meet r y z
  have hm_n : m ∈ RealTree.segment r n := h.1
  have hmn_ne : m ≠ n := h.2
  have hm_x : m ∈ RealTree.segment r x := meet_mem_left ht r x y
  have hn_y : n ∈ RealTree.segment r y := meet_mem_left ht r y z
  have hn_z : n ∈ RealTree.segment r z := meet_mem_right ht r y z
  have hm_z : m ∈ RealTree.segment r z := segment_prefix ht hn_z hm_n
  have hspec : RealTree.segment r x ∩ RealTree.segment r z = RealTree.segment r m := by
    apply Subset.antisymm
    · intro c hc
      have hcx : c ∈ RealTree.segment r x := hc.1
      have hcz : c ∈ RealTree.segment r z := hc.2
      rcases isAncestor_total_of_ancestor ht hcx hm_x with hcm | hmc
      · exact hcm
      · have hcmx : c ∈ RealTree.segment m x :=
          mem_segment_of_mem_segment_of_mem_segment ht hmc hcx
        have hcmz : c ∈ RealTree.segment m z :=
          mem_segment_of_mem_segment_of_mem_segment ht hmc hcz
        have hnmz : n ∈ RealTree.segment m z :=
          mem_segment_of_mem_segment_of_mem_segment ht hm_n hn_z
        rcases isAncestor_total_of_ancestor ht hcmz hnmz with hcn | hnc
        · have hc_rn : c ∈ RealTree.segment r n := segment_suffix ht hm_n hcn
          have hc_ry : c ∈ RealTree.segment r y := segment_prefix ht hn_y hc_rn
          have : c ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨hcx, hc_ry⟩
          rwa [meet_spec ht r x y] at this
        · have hnmx : n ∈ RealTree.segment m x := segment_prefix ht hcmx hnc
          have hn_rx : n ∈ RealTree.segment r x := segment_suffix ht hm_x hnmx
          have hn_rm : n ∈ RealTree.segment r m := by
            have : n ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨hn_rx, hn_y⟩
            rwa [meet_spec ht r x y] at this
          exact (hmn_ne (isAncestor_antisymm ht hm_n hn_rm)).elim
    · intro c hc
      exact ⟨segment_prefix ht hm_x hc, segment_prefix ht hm_z hc⟩
  exact (meet_unique ht hspec).symm

/-! ## Continuity of `meet` in one argument -/

private theorem dist_eq_abs_dist_of_mem_segment (ht : RealTree.IsRealTree X) {r x a b : X}
    (ha : a ∈ RealTree.segment r x) (hb : b ∈ RealTree.segment r x) :
    dist a b = |dist r a - dist r b| := by
  rcases isAncestor_total_of_ancestor ht ha hb with hab | hba
  · have hab' : a ∈ RealTree.segment r b := hab
    rw [RealTree.mem_segment_iff] at hab'
    rw [abs_of_nonpos (by linarith [dist_nonneg (x := a) (y := b)])]
    linarith [dist_comm a b]
  · have hba' : b ∈ RealTree.segment r a := hba
    rw [RealTree.mem_segment_iff] at hba'
    rw [abs_of_nonneg (by linarith [dist_nonneg (x := b) (y := a)])]
    linarith [dist_comm b a]

theorem meet_continuous_right (ht : RealTree.IsRealTree X) (r x : X) :
    Continuous (fun y : X => meet r x y) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  have hcont : Continuous (fun z : X => dist r (meet r x z)) := by
    have hfun : (fun z : X => dist r (meet r x z)) =
        fun z => (dist r x + dist r z - dist x z) / 2 := by
      funext z
      have h := meet_height ht r x z
      linarith
    rw [hfun]
    fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont y ε hε
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have hdist := dist_eq_abs_dist_of_mem_segment ht
    (meet_mem_left ht r x y) (meet_mem_left ht r x z)
  have hdz := hball z hz
  rw [Real.dist_eq] at hdz
  rw [dist_comm (meet r x z) (meet r x y), hdist, abs_sub_comm]
  exact hdz

/-! ## Sides at a strict ancestor -/

theorem same_side_iff (ht : RealTree.IsRealTree X) {r b x y : X}
    (hx : IsStrictAncestor r b x) (hy : IsStrictAncestor r b y) :
    y ∈ side b x ↔ IsStrictAncestor r b (meet r x y) := by
  have hbx : b ∈ RealTree.segment r x := hx.1
  have hby : b ∈ RealTree.segment r y := hy.1
  have hbm : b ∈ RealTree.segment r (meet r x y) := by
    have : b ∈ RealTree.segment r x ∩ RealTree.segment r y := ⟨hbx, hby⟩
    rwa [meet_spec ht r x y] at this
  have hkey : b ∈ RealTree.segment x y ↔ b = meet r x y := by
    constructor
    · intro hbxy
      set m := meet r x y
      have hmx : m ∈ RealTree.segment r x := meet_mem_left ht r x y
      have hmy : m ∈ RealTree.segment r y := meet_mem_right ht r x y
      have hmxy : m ∈ RealTree.segment x y := meet_mem_segment_xy ht r x y
      have hbx_m : m ∈ RealTree.segment b x :=
        mem_segment_of_mem_segment_of_mem_segment ht hbm hmx
      have hby_m : m ∈ RealTree.segment b y :=
        mem_segment_of_mem_segment_of_mem_segment ht hbm hmy
      rw [RealTree.mem_segment_iff] at hbxy hmxy hbx_m hby_m
      have hxm : dist x m = dist m x := dist_comm x m
      have hxb : dist x b = dist b x := dist_comm x b
      have hmb : dist m b = dist b m := dist_comm m b
      have hzero : dist m b = 0 := by linarith
      exact (dist_eq_zero.mp hzero).symm
    · intro hb_eq
      rw [hb_eq]
      exact meet_mem_segment_xy ht r x y
  rw [mem_side_iff ht b x y, RealTree.segment_comm y x, hkey]
  constructor
  · rintro (rfl | hne)
    · exact (hy.2 rfl).elim
    · exact ⟨hbm, hne⟩
  · rintro ⟨_, hne⟩
    exact Or.inr hne

/-! ## Topology of sides and cones -/

private theorem isPreconnected_ball (ht : RealTree.IsRealTree X) (c : X) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r) := by
  have _ := hr
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  obtain ⟨γ, hγ⟩ := (ht a b).1
  refine ⟨γ '' Icc 0 (dist a b), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, htmem, rfl⟩
    have hseg : γ t ∈ RealTree.segment a b := by
      rw [RealTree.segment_eq_image (f2_fourPoint ht) hγ]
      exact ⟨t, htmem, rfl⟩
    rcases segment_subset_union ht a b c hseg with h | h
    · rw [RealTree.mem_segment_iff] at h
      have : dist c (γ t) ≤ dist c a := by
        rw [dist_comm c (γ t), dist_comm c a]
        linarith [dist_nonneg (x := a) (y := γ t)]
      exact Metric.mem_ball'.mpr (lt_of_le_of_lt this (Metric.mem_ball'.mp ha))
    · rw [RealTree.mem_segment_iff] at h
      have : dist c (γ t) ≤ dist c b := by
        linarith [dist_nonneg (x := γ t) (y := b)]
      exact Metric.mem_ball'.mpr (lt_of_le_of_lt this (Metric.mem_ball'.mp hb))
  · exact ⟨0, left_mem_Icc.mpr dist_nonneg, hγ.1⟩
  · exact ⟨dist a b, right_mem_Icc.mpr dist_nonneg, hγ.2.1⟩
  · exact isPreconnected_Icc.image γ hγ.continuousOn

private theorem locallyConnectedSpace_of_isRealTree (ht : RealTree.IsRealTree X) :
    LocallyConnectedSpace X := by
  apply locallyConnectedSpace_of_connected_bases (fun x (r : ℝ) => Metric.ball x r)
    (fun _ r => 0 < r)
  · intro x
    exact Metric.nhds_basis_ball
  · intro x r hr
    exact isPreconnected_ball ht x hr

private theorem isOpen_connectedComponentIn_compl (ht : RealTree.IsRealTree X) (b x : X) :
    IsOpen (connectedComponentIn ({b}ᶜ) x) := by
  have := locallyConnectedSpace_of_isRealTree ht
  exact isOpen_compl_singleton.connectedComponentIn

private theorem isClosed_side (ht : RealTree.IsRealTree X) (b x : X) : IsClosed (side b x) := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyb : y ≠ b := by
    intro h
    apply hy
    rw [h]
    simp [side]
  have hyc : y ∉ connectedComponentIn ({b}ᶜ) x := by
    intro h
    apply hy
    simp only [side, mem_insert_iff]
    exact Or.inr h
  have hdy : y ∈ ({b}ᶜ : Set X) := by simpa using hyb
  have hopen : IsOpen (connectedComponentIn ({b}ᶜ) y) := isOpen_connectedComponentIn_compl ht b y
  have hsub : connectedComponentIn ({b}ᶜ) y ⊆ (side b x)ᶜ := by
    intro z hz
    rw [mem_compl_iff, side, mem_insert_iff, not_or]
    constructor
    · intro hzb
      have hzmem : z ∈ ({b}ᶜ : Set X) := connectedComponentIn_subset _ _ hz
      exact hzmem (by simpa using hzb)
    · intro hzx
      have hyz : y ∈ connectedComponentIn ({b}ᶜ) z := by
        have hEq := connectedComponentIn_eq hz
        rw [← hEq]
        exact mem_connectedComponentIn hdy
      have hcompz : connectedComponentIn ({b}ᶜ) z = connectedComponentIn ({b}ᶜ) x :=
        (connectedComponentIn_eq hzx).symm
      rw [hcompz] at hyz
      exact hyc hyz
  exact Filter.mem_of_superset (hopen.mem_nhds (mem_connectedComponentIn hdy)) hsub

theorem side_closed (ht : RealTree.IsRealTree X) {r b x : X}
    (hx : IsStrictAncestor r b x) : IsClosed (side b x) := by
  have _ := hx
  exact isClosed_side ht b x

private theorem isOpen_side_diff (ht : RealTree.IsRealTree X) (b x : X) :
    IsOpen (side b x \ {b}) := by
  have h : side b x \ {b} = connectedComponentIn ({b}ᶜ) x := by
    ext z
    rw [side, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz | hz, hzb⟩
      · exact (hzb hz).elim
      · exact hz
    · intro hz
      refine ⟨Or.inr hz, ?_⟩
      have hzmem := connectedComponentIn_subset ({b}ᶜ) x hz
      simpa using hzmem
  rw [h]
  exact isOpen_connectedComponentIn_compl ht b x

theorem strict_side_open (ht : RealTree.IsRealTree X) {r b x : X}
    (hx : IsStrictAncestor r b x) : IsOpen (side b x \ {b}) := by
  have _ := hx
  exact isOpen_side_diff ht b x

/-! ## Branchpoints -/

private theorem three_le_degree_of_three_distinct {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (hab : (a : ConnectedComponents Y) ≠ (b : ConnectedComponents Y))
    (hac : (a : ConnectedComponents Y) ≠ (c : ConnectedComponents Y))
    (hbc : (b : ConnectedComponents Y) ≠ (c : ConnectedComponents Y)) :
    3 ≤ ENat.card (ConnectedComponents Y) := by
  let f : Fin 3 → ConnectedComponents Y := fun i =>
    if i = 0 then a else if i = 1 then b else c
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hcard : ENat.card (Fin 3) ≤ ENat.card (ConnectedComponents Y) :=
    ENat.card_le_card_of_injective hinj
  simpa using hcard

theorem meet_branch (ht : RealTree.IsRealTree X) {r x y : X}
    (hx : IsStrictAncestor r (meet r x y) x)
    (hy : IsStrictAncestor r (meet r x y) y)
    (hne : meet r x y ≠ r) : IsBranchpoint (meet r x y) := by
  set m := meet r x y
  have hm_x : m ∈ RealTree.segment r x := meet_mem_left ht r x y
  have hm_y : m ∈ RealTree.segment r y := meet_mem_right ht r x y
  have hm_xy : m ∈ RealTree.segment x y := meet_mem_segment_xy ht r x y
  have hxm : x ≠ m := fun h => hx.2 h.symm
  have hym : y ≠ m := fun h => hy.2 h.symm
  have hrm : r ≠ m := fun h => hne h.symm
  have hx_mem : x ∈ ({m}ᶜ : Set X) := by simpa using hxm
  have hy_mem : y ∈ ({m}ᶜ : Set X) := by simpa using hym
  have hr_mem : r ∈ ({m}ᶜ : Set X) := by simpa using hrm
  have hrx : (ConnectedComponents.mk (⟨r, hr_mem⟩ : ↥(({m}ᶜ : Set X))) : ConnectedComponents ↥(({m}ᶜ : Set X))) ≠
      ConnectedComponents.mk (⟨x, hx_mem⟩ : ↥(({m}ᶜ : Set X))) := by
    intro h
    have hmem : x ∈ connectedComponentIn ({m}ᶜ) r := (mk_eq_mk_iff_mem hr_mem hx_mem).mp h
    exact (mem_component_iff ht r x m).mp hmem hm_x
  have hry : (ConnectedComponents.mk (⟨r, hr_mem⟩ : ↥(({m}ᶜ : Set X))) : ConnectedComponents ↥(({m}ᶜ : Set X))) ≠
      ConnectedComponents.mk (⟨y, hy_mem⟩ : ↥(({m}ᶜ : Set X))) := by
    intro h
    have hmem : y ∈ connectedComponentIn ({m}ᶜ) r := (mk_eq_mk_iff_mem hr_mem hy_mem).mp h
    exact (mem_component_iff ht r y m).mp hmem hm_y
  have hxy : (ConnectedComponents.mk (⟨x, hx_mem⟩ : ↥(({m}ᶜ : Set X))) : ConnectedComponents ↥(({m}ᶜ : Set X))) ≠
      ConnectedComponents.mk (⟨y, hy_mem⟩ : ↥(({m}ᶜ : Set X))) := by
    intro h
    have hmem : y ∈ connectedComponentIn ({m}ᶜ) x := (mk_eq_mk_iff_mem hx_mem hy_mem).mp h
    exact (mem_component_iff ht x y m).mp hmem hm_xy
  have hdeg : 3 ≤ ENat.card (ConnectedComponents ↥(({m}ᶜ : Set X))) :=
    three_le_degree_of_three_distinct (a := ⟨r, hr_mem⟩) (b := ⟨x, hx_mem⟩) (c := ⟨y, hy_mem⟩)
      hrx hry hxy
  simpa [IsBranchpoint, RealTree.degree] using hdeg


/-! ## Descendant cones -/

theorem descendants_root (r : X) : descendants r r = univ := by
  ext z
  simp [descendants, IsAncestor]

theorem descendants_eq_compl_component_root (ht : RealTree.IsRealTree X) {r x : X} (hx : x ≠ r) :
    descendants r x = (connectedComponentIn ({x}ᶜ) r)ᶜ := by
  ext z
  by_cases hzx : z = x
  · subst hzx
    change z ∈ RealTree.segment r z ↔ z ∉ connectedComponentIn ({z}ᶜ) r
    refine ⟨fun _ h => ?_, fun _ => RealTree.right_mem_segment r z⟩
    exact (connectedComponentIn_subset ({z}ᶜ) r h) (by simp)
  · have hrx : r ∈ ({x}ᶜ : Set X) := by simpa using hx.symm
    have hzmem : z ∈ ({x}ᶜ : Set X) := by simpa using hzx
    have hcomp : z ∈ connectedComponentIn ({x}ᶜ) r ↔ r ∈ connectedComponentIn ({x}ᶜ) z := by
      constructor
      · intro h
        have hEq := connectedComponentIn_eq h
        rw [← hEq]
        exact mem_connectedComponentIn hrx
      · intro h
        have hEq := connectedComponentIn_eq h
        rw [← hEq]
        exact mem_connectedComponentIn hzmem
    have hiff : z ∈ connectedComponentIn ({x}ᶜ) r ↔ x ∉ RealTree.segment r z := by
      rw [hcomp, mem_component_iff ht z r x, RealTree.segment_comm z r]
    simp only [descendants, IsAncestor, mem_compl_iff]
    rw [hiff]
    simp

theorem isClosed_descendants (ht : RealTree.IsRealTree X) (r x : X) :
    IsClosed (descendants r x) := by
  by_cases hx : x = r
  · subst hx
    rw [descendants_root]
    exact isClosed_univ
  · rw [descendants_eq_compl_component_root ht hx]
    exact (isOpen_connectedComponentIn_compl ht x r).isClosed_compl

private theorem segment_subset_descendants (ht : RealTree.IsRealTree X) {r x a b : X}
    (ha : a ∈ descendants r x) (hb : b ∈ descendants r x) :
    RealTree.segment a b ⊆ descendants r x := by
  intro z hz
  have ha' : x ∈ RealTree.segment r a := ha
  have hb' : x ∈ RealTree.segment r b := hb
  have hz' := segment_subset_union ht a b x hz
  change x ∈ RealTree.segment r z
  rcases hz' with h | h
  · rw [RealTree.mem_segment_iff] at ha' h ⊢
    have htri1 : dist r a ≤ dist r z + dist z a := dist_triangle r z a
    have htri2 : dist r z ≤ dist r x + dist x z := dist_triangle r x z
    have hxa : dist x a = dist a x := dist_comm x a
    have hzx : dist z x = dist x z := dist_comm z x
    have hza : dist z a = dist a z := dist_comm z a
    linarith
  · rw [RealTree.segment_comm x b] at h
    rw [RealTree.mem_segment_iff] at hb' h ⊢
    have htri1 : dist r b ≤ dist r z + dist z b := dist_triangle r z b
    have htri2 : dist r z ≤ dist r x + dist x z := dist_triangle r x z
    have hxb : dist x b = dist b x := dist_comm x b
    have hzx : dist z x = dist x z := dist_comm z x
    have hzb : dist z b = dist b z := dist_comm z b
    linarith

theorem isPreconnected_descendants (ht : RealTree.IsRealTree X) (r x : X) :
    IsPreconnected (descendants r x) := by
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  obtain ⟨γ, hγ⟩ := (ht a b).1
  refine ⟨γ '' Icc 0 (dist a b), ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply segment_subset_descendants ht ha hb
    rw [RealTree.segment_eq_image (f2_fourPoint ht) hγ]
    exact hz
  · exact ⟨0, left_mem_Icc.mpr dist_nonneg, hγ.1⟩
  · exact ⟨dist a b, right_mem_Icc.mpr dist_nonneg, hγ.2.1⟩
  · exact isPreconnected_Icc.image γ hγ.continuousOn

theorem isConnected_descendants (ht : RealTree.IsRealTree X) (r x : X) :
    IsConnected (descendants r x) :=
  ⟨⟨x, RealTree.right_mem_segment r x⟩, isPreconnected_descendants ht r x⟩

theorem side_self (x : X) : side x x = {x} := by
  rw [side, connectedComponentIn_eq_empty (by simp)]
  simp

theorem side_subset_descendants (ht : RealTree.IsRealTree X) {r x y : X}
    (hxy : IsAncestor r x y) : side x y ⊆ descendants r x := by
  intro z hz
  by_cases hxr : x = r
  · rw [hxr, descendants_root]
    exact mem_univ z
  · rw [descendants_eq_compl_component_root ht hxr, mem_compl_iff]
    by_cases hzx : z = x
    · rw [hzx]
      intro h
      exact (connectedComponentIn_subset ({x}ᶜ) r h) (by simp)
    · have hzcomp : z ∈ connectedComponentIn ({x}ᶜ) y := by
        rw [mem_side_iff ht x y z] at hz
        rcases hz with h | h
        · exact (hzx h).elim
        · rw [mem_component_iff ht y z x]
          simpa only [RealTree.segment_comm z y] using h
      intro hzr
      have hycomp : y ∈ connectedComponentIn ({x}ᶜ) r := by
        have h1 : connectedComponentIn ({x}ᶜ) z = connectedComponentIn ({x}ᶜ) y :=
          (connectedComponentIn_eq hzcomp).symm
        have h2 : connectedComponentIn ({x}ᶜ) z = connectedComponentIn ({x}ᶜ) r :=
          (connectedComponentIn_eq hzr).symm
        have hyx : y ∈ ({x}ᶜ : Set X) := connectedComponentIn_nonempty_iff.mp ⟨z, hzcomp⟩
        rw [← h2, h1]
        exact mem_connectedComponentIn hyx
      exact (mem_component_iff ht r y x).mp hycomp hxy

theorem self_mem_oppSide (r x y : X) : x ∈ oppSide r x y := by
  simp [oppSide]

theorem oppSide_subset_descendants (r x y : X) : oppSide r x y ⊆ descendants r x := by
  intro z hz
  simp only [oppSide, mem_insert_iff, Set.mem_sdiff] at hz
  rcases hz with hzx | ⟨h, _⟩
  · rw [hzx]
    exact isAncestor_refl r x
  · exact h

/-! ## Branchpoint decomposition in a binary tree -/

private theorem eq_one_of_three_components {Y : Type*} [TopologicalSpace Y]
    {a b c d : ConnectedComponents Y}
    (hdeg : ENat.card (ConnectedComponents Y) = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d = a ∨ d = b ∨ d = c := by
  by_contra h
  have hda : d ≠ a := fun h' => h (Or.inl h')
  have hdb : d ≠ b := fun h' => h (Or.inr (Or.inl h'))
  have hdc : d ≠ c := fun h' => h (Or.inr (Or.inr h'))
  let f : Fin 4 → ConnectedComponents Y := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hcard : ENat.card (Fin 4) ≤ ENat.card (ConnectedComponents Y) :=
    ENat.card_le_card_of_injective hinj
  have h4le : (4 : ℕ∞) ≤ ENat.card (ConnectedComponents Y) := by simpa using hcard
  rw [hdeg] at h4le
  norm_num at h4le

private theorem branch_decomp_aux (ht : RealTree.IsRealTree X) (binary : RealTree.IsBinary X)
    {r x y y' : X}
    (hx_ne : x ≠ r)
    (hx_branch : IsBranchpoint x)
    (hy : IsStrictAncestor r x y)
    (hy' : IsStrictAncestor r x y')
    (hsep : y' ∉ side x y) :
    descendants r x = side x y ∪ side x y' ∧ side x y ∩ side x y' = {x} := by
  set F : Set X := ({x}ᶜ)
  have hdeg : RealTree.degree x = 3 := le_antisymm (binary x) hx_branch
  have hcard : ENat.card (ConnectedComponents ↥F) = 3 := by
    simpa [RealTree.degree, F] using hdeg
  have hrx : r ≠ x := hx_ne.symm
  have hyx : y ≠ x := hy.2.symm
  have hy'x : y' ≠ x := hy'.2.symm
  let mkComp : (z : X) → z ≠ x → ConnectedComponents ↥F :=
    fun z hz => ConnectedComponents.mk (⟨z, by simpa [F] using hz⟩ : ↥F)
  let cr : ConnectedComponents ↥F := mkComp r hrx
  let cy : ConnectedComponents ↥F := mkComp y hyx
  let cy' : ConnectedComponents ↥F := mkComp y' hy'x
  have hr_mem : r ∈ F := by simpa [F] using hrx
  have hy_mem : y ∈ F := by simpa [F] using hyx
  have hy'_mem : y' ∈ F := by simpa [F] using hy'x
  have hry : cr ≠ cy := by
    intro h
    have hmem : y ∈ connectedComponentIn F r := (mk_eq_mk_iff_mem hr_mem hy_mem).mp h
    exact (mem_component_iff ht r y x).mp hmem hy.1
  have hry' : cr ≠ cy' := by
    intro h
    have hmem : y' ∈ connectedComponentIn F r := (mk_eq_mk_iff_mem hr_mem hy'_mem).mp h
    exact (mem_component_iff ht r y' x).mp hmem hy'.1
  have hyy' : cy ≠ cy' := by
    intro h
    have hmem : y' ∈ connectedComponentIn F y := (mk_eq_mk_iff_mem hy_mem hy'_mem).mp h
    apply hsep
    simp only [side, mem_insert_iff]
    exact Or.inr hmem
  have hcover : ∀ z (hz : z ≠ x), mkComp z hz = cr ∨ mkComp z hz = cy ∨ mkComp z hz = cy' := by
    intro z hz
    exact eq_one_of_three_components hcard hry hry' hyy'
  have hdesc_iff : ∀ z (hz : z ≠ x), z ∈ descendants r x ↔ mkComp z hz ≠ cr := by
    intro z hz
    have hzF : z ∈ F := by simpa [F] using hz
    rw [descendants_eq_compl_component_root ht hx_ne, mem_compl_iff]
    rw [← mk_eq_mk_iff_mem hr_mem hzF]
    exact ne_comm
  have hside_iff : ∀ z (hz : z ≠ x), z ∈ side x y ↔ mkComp z hz = cy := by
    intro z hz
    have hzF : z ∈ F := by simpa [F] using hz
    rw [mem_side_iff ht x y z]
    simp only [hz, false_or]
    rw [RealTree.segment_comm z y, ← mem_component_iff ht y z x,
      ← mk_eq_mk_iff_mem hy_mem hzF, eq_comm]
  have hside'_iff : ∀ z (hz : z ≠ x), z ∈ side x y' ↔ mkComp z hz = cy' := by
    intro z hz
    have hzF : z ∈ F := by simpa [F] using hz
    rw [mem_side_iff ht x y' z]
    simp only [hz, false_or]
    rw [RealTree.segment_comm z y', ← mem_component_iff ht y' z x,
      ← mk_eq_mk_iff_mem hy'_mem hzF, eq_comm]
  constructor
  · ext z
    by_cases hzx : z = x
    · rw [hzx]
      simp [descendants, IsAncestor, side]
    · rw [mem_union, hdesc_iff z hzx, hside_iff z hzx, hside'_iff z hzx]
      rcases hcover z hzx with h | h | h
      · rw [h]; simp [hry, hry']
      · rw [h]; simp [Ne.symm hry, hyy']
      · rw [h]; simp [Ne.symm hry', Ne.symm hyy']
  · ext z
    by_cases hzx : z = x
    · subst hzx
      simp [side]
    · rw [mem_inter_iff, hside_iff z hzx, hside'_iff z hzx, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact (hyy' (h1.symm.trans h2)).elim
      · intro h
        exact (hzx h).elim

theorem descendants_eq_side_union (ht : RealTree.IsRealTree X) (binary : RealTree.IsBinary X)
    {r x y y' : X}
    (hx_ne : x ≠ r)
    (hx_branch : IsBranchpoint x)
    (hy : IsStrictAncestor r x y)
    (hy' : IsStrictAncestor r x y')
    (hsep : y' ∉ side x y) :
    descendants r x = side x y ∪ side x y' :=
  (branch_decomp_aux ht binary hx_ne hx_branch hy hy' hsep).1

theorem side_inter_side (ht : RealTree.IsRealTree X) (binary : RealTree.IsBinary X)
    {r x y y' : X}
    (hx_ne : x ≠ r)
    (hx_branch : IsBranchpoint x)
    (hy : IsStrictAncestor r x y)
    (hy' : IsStrictAncestor r x y')
    (hsep : y' ∉ side x y) :
    side x y ∩ side x y' = {x} :=
  (branch_decomp_aux ht binary hx_ne hx_branch hy hy' hsep).2

theorem oppSide_eq_side (ht : RealTree.IsRealTree X) (binary : RealTree.IsBinary X)
    {r x y y' : X}
    (hx_ne : x ≠ r)
    (hx_branch : IsBranchpoint x)
    (hy : IsStrictAncestor r x y)
    (hy' : IsStrictAncestor r x y')
    (hsep : y' ∉ side x y) :
    oppSide r x y = side x y' := by
  have hdesc := descendants_eq_side_union ht binary hx_ne hx_branch hy hy' hsep
  have hinter := side_inter_side ht binary hx_ne hx_branch hy hy' hsep
  ext z
  rw [oppSide, mem_insert_iff, Set.mem_sdiff, hdesc]
  constructor
  · rintro (rfl | ⟨hzy | hzy', hnot⟩)
    · simp [side]
    · exact (hnot hzy).elim
    · exact hzy'
  · intro hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    · refine Or.inr ⟨Or.inr hz, ?_⟩
      intro hzy
      have : z ∈ side x y ∩ side x y' := ⟨hzy, hz⟩
      rw [hinter] at this
      exact hzx (by simpa using this)

theorem descendants_eq_side_union_of_meet (ht : RealTree.IsRealTree X) (binary : RealTree.IsBinary X)
    {r x y y' : X}
    (hx_ne : x ≠ r)
    (hx_branch : IsBranchpoint x)
    (hy : IsStrictAncestor r x y)
    (hy' : IsStrictAncestor r x y')
    (hmeet : meet r y y' = x) :
    descendants r x = side x y ∪ side x y' ∧
      side x y ∩ side x y' = {x} ∧ oppSide r x y = side x y' := by
  have hsep : y' ∉ side x y := by
    have hxy' : x ∈ RealTree.segment y y' := by
      rw [← hmeet]
      exact meet_mem_segment_xy ht r y y'
    have hy'x : y' ≠ x := hy'.2.symm
    intro hmem
    rw [mem_side_iff ht x y y'] at hmem
    rcases hmem with h | h
    · exact hy'x h
    · exact h (by rwa [RealTree.segment_comm y y'] at hxy')
  exact ⟨descendants_eq_side_union ht binary hx_ne hx_branch hy hy' hsep,
    side_inter_side ht binary hx_ne hx_branch hy hy' hsep,
    oppSide_eq_side ht binary hx_ne hx_branch hy hy' hsep⟩

/-! ## Incomparable pairs and their meet -/

theorem meet_strictAncestors_of_not_isAncestor (ht : RealTree.IsRealTree X) {r x y : X}
    (hxy : ¬ IsAncestor r x y) (hyx : ¬ IsAncestor r y x) :
    IsStrictAncestor r (meet r x y) x ∧ IsStrictAncestor r (meet r x y) y ∧
      y ∈ descendants r (meet r x y) \ side (meet r x y) x ∧
      x ∈ descendants r (meet r x y) \ side (meet r x y) y := by
  set m := meet r x y
  have hm_x : IsAncestor r m x := meet_le_left ht r x y
  have hm_y : IsAncestor r m y := meet_le_right ht r x y
  have hmx_ne : m ≠ x := by
    intro h
    apply hxy
    have : x ∈ RealTree.segment r y := by rwa [h] at hm_y
    exact this
  have hmy_ne : m ≠ y := by
    intro h
    apply hyx
    have : y ∈ RealTree.segment r x := by rwa [h] at hm_x
    exact this
  have hm_xy : m ∈ RealTree.segment x y := meet_mem_segment_xy ht r x y
  have hy_not_side : y ∉ side m x := by
    rw [mem_side_iff ht m x y]
    rintro (hym | hnot)
    · exact hmy_ne hym.symm
    · apply hnot
      rwa [RealTree.segment_comm x y] at hm_xy
  have hx_not_side : x ∉ side m y := by
    rw [mem_side_iff ht m y x]
    rintro (hxm | hnot)
    · exact hmx_ne hxm.symm
    · exact hnot hm_xy
  exact ⟨⟨hm_x, hmx_ne⟩, ⟨hm_y, hmy_ne⟩, ⟨hm_y, hy_not_side⟩, ⟨hm_x, hx_not_side⟩⟩

theorem meet_branch_of_not_isAncestor (ht : RealTree.IsRealTree X) {r x y : X}
    (hxy : ¬ IsAncestor r x y) (hyx : ¬ IsAncestor r y x)
    (hne : meet r x y ≠ r) : IsBranchpoint (meet r x y) := by
  have h := meet_strictAncestors_of_not_isAncestor ht hxy hyx
  exact meet_branch ht h.1 h.2.1 hne

theorem meet_ne_root_of_isLeaf (ht : RealTree.IsRealTree X) {r x y : X}
    (hr : RealTree.IsLeaf r) (hx : x ≠ r) (hy : y ≠ r) : meet r x y ≠ r := by
  intro h
  have hm := meet_mem_segment_xy ht r x y
  rw [h] at hm
  rcases hr x y hm with h1 | h1
  · exact hx h1.symm
  · exact hy h1.symm

theorem meet_branch_of_not_isAncestor_of_isLeaf (ht : RealTree.IsRealTree X) {r x y : X}
    (hr : RealTree.IsLeaf r) (hx : x ≠ r) (hy : y ≠ r)
    (hxy : ¬ IsAncestor r x y) (hyx : ¬ IsAncestor r y x) :
    IsBranchpoint (meet r x y) :=
  meet_branch_of_not_isAncestor ht hxy hyx (meet_ne_root_of_isLeaf ht hr hx hy)

/-! ## Trichotomy and the cone π-system -/

theorem isLeaf_iff_degree_eq_one (ht : RealTree.IsRealTree X) [Nontrivial X] (x : X) :
    RealTree.IsLeaf x ↔ RealTree.degree x = 1 :=
  RealTree.isLeaf_iff_degree_eq_one (f2_fourPoint ht) (fun a b => (ht a b).1) x

theorem isBranchpoint_iff_degree_eq_three (binary : RealTree.IsBinary X) (x : X) :
    IsBranchpoint x ↔ RealTree.degree x = 3 := by
  constructor
  · intro h
    exact le_antisymm (binary x) h
  · intro h
    show 3 ≤ RealTree.degree x
    rw [h]

theorem paperSkeleton_trichotomy (ht : RealTree.IsRealTree X) [Nontrivial X] (x : X) :
    (x ∈ paperSkeleton X ∧ ¬ RealTree.IsLeaf x ∧ ¬ IsBranchpoint x) ∨
    (RealTree.IsLeaf x ∧ ¬ IsBranchpoint x ∧ x ∉ paperSkeleton X) ∨
    (IsBranchpoint x ∧ ¬ RealTree.IsLeaf x ∧ x ∉ paperSkeleton X) := by
  by_cases hleaf : RealTree.IsLeaf x
  · have hnb : ¬ IsBranchpoint x := by
      intro hb
      have h1 : RealTree.degree x = 1 := (isLeaf_iff_degree_eq_one ht x).mp hleaf
      have h3 : 3 ≤ RealTree.degree x := hb
      rw [h1] at h3
      norm_num at h3
    exact Or.inr (Or.inl ⟨hleaf, hnb, fun h => h.1 hleaf⟩)
  · by_cases hb : IsBranchpoint x
    · exact Or.inr (Or.inr ⟨hb, hleaf, fun h => h.2 hb⟩)
    · exact Or.inl ⟨⟨hleaf, hb⟩, hleaf, hb⟩

theorem descendants_inter_eq_of_isAncestor (ht : RealTree.IsRealTree X) {r x y : X}
    (hxy : IsAncestor r x y) : descendants r x ∩ descendants r y = descendants r y := by
  apply Subset.antisymm
  · exact inter_subset_right
  · intro z hz
    exact ⟨isAncestor_trans ht hxy hz, hz⟩

theorem descendants_inter_eq_empty (ht : RealTree.IsRealTree X) {r x y : X}
    (hxy : ¬ IsAncestor r x y) (hyx : ¬ IsAncestor r y x) :
    descendants r x ∩ descendants r y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (isAncestor_total_of_ancestor ht hz.1 hz.2).elim hxy hyx

theorem isPiSystem_descendants_range (ht : RealTree.IsRealTree X) (r : X) :
    IsPiSystem (Set.range (fun x : X => descendants r x)) := by
  intro s hs t htmem hne
  rcases hs with ⟨x, rfl⟩
  rcases htmem with ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := hne
  rcases isAncestor_total_of_ancestor ht hz.1 hz.2 with hxy | hyx
  · exact ⟨y, (descendants_inter_eq_of_isAncestor ht hxy).symm⟩
  · refine ⟨x, ?_⟩
    rw [inter_comm]
    exact (descendants_inter_eq_of_isAncestor ht hyx).symm

theorem isPiSystem_descendants (ht : RealTree.IsRealTree X) (r : X) :
    IsPiSystem ({∅} ∪ Set.range (fun x : X => descendants r x)) := by
  intro s hs t htmem hne
  simp only [mem_union, mem_singleton_iff, mem_range] at hs htmem ⊢
  rcases hs with rfl | ⟨x, rfl⟩
  · simp at hne
  · rcases htmem with rfl | ⟨y, rfl⟩
    · simp at hne
    · by_cases hxy : IsAncestor r x y
      · exact Or.inr ⟨y, (descendants_inter_eq_of_isAncestor ht hxy).symm⟩
      · by_cases hyx : IsAncestor r y x
        · right
          exact ⟨x, by
            rw [inter_comm]
            exact (descendants_inter_eq_of_isAncestor ht hyx).symm⟩
        · exact Or.inl (descendants_inter_eq_empty ht hxy hyx)

theorem univ_mem_descendants_range (r : X) :
    (Set.univ : Set X) ∈ Set.range (fun x : X => descendants r x) :=
  ⟨r, descendants_root r⟩

theorem descendants_separates (ht : RealTree.IsRealTree X) (r : X) {x y : X} (hxy : x ≠ y) :
    ∃ A ∈ Set.range (fun z : X => descendants r z),
      (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
  by_cases hxy' : IsAncestor r x y
  · refine ⟨descendants r y, ⟨y, rfl⟩, Or.inr ⟨isAncestor_refl r y, ?_⟩⟩
    intro hxmem
    exact hxy (isAncestor_antisymm ht hxmem hxy').symm
  · refine ⟨descendants r x, ⟨x, rfl⟩, Or.inl ⟨isAncestor_refl r x, ?_⟩⟩
    exact hxy'
