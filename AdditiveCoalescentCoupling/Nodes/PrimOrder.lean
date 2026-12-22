module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Pairwise
public import Mathlib.Basic.Real.Basic

/-!
# Prim exploration of a finite rooted tree with distinct edge clocks

Deterministic prototype for Proposition 3.18 (route B): the largest-clock-first exploration of a
finite rooted tree, compared with the lexicographic order on root-path edge sets.

The tree is given by a parent function on a finite vertex type, with a root `r`, and edge clocks
on nonroot vertices (the edge joining `v` to `parent v` carries the clock `clock v`). The clocks
are positive and pairwise distinct.

For a vertex `x`, `pathEdges x` is the root-path edge set `C_x`, represented by the lower
endpoints of its edges. The main result `primLt_iff_firstCut` says that for `x ≠ y`, the vertex `y`
is explored before `x` by Prim's algorithm if and only if the edge of minimal clock in
`C_x ∆ C_y` lies in `C_x`.
-/

@[expose] public section

open scoped symmDiff

namespace AdditiveCoalescentCoupling.Prim

/-- A finite rooted tree on `V` with positive, pairwise distinct edge clocks. The edge joining a
nonroot vertex `v` to `parent v` carries the clock `clock v`. -/
structure RootedTreeClock (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The root of the tree. -/
  root : V
  /-- The parent map; the root is its own parent. -/
  parent : V → V
  /-- The root is fixed by `parent`. -/
  parent_root : parent root = root
  /-- A nonroot vertex is not its own parent. -/
  parent_ne_self : ∀ v : V, v ≠ root → parent v ≠ v
  /-- Every vertex eventually reaches the root by iterating `parent`. -/
  parent_iterate_root : ∀ v : V, ∃ k : ℕ, parent^[k] v = root
  /-- The clock of the edge joining `v` to `parent v` (unused at the root). -/
  clock : V → ℝ
  /-- Clocks of nonroot vertices are positive. -/
  clock_pos : ∀ v : V, v ≠ root → 0 < clock v
  /-- All clocks are pairwise distinct. -/
  clock_injective : Function.Injective clock

namespace RootedTreeClock

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTreeClock V)

/-! ### Iterating the parent map and depths -/

theorem parent_iterate_root_apply (n : ℕ) : T.parent^[n] T.root = T.root := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T.parent_root]

/-- The depth of a vertex: the least number of parent steps needed to reach the root. -/
noncomputable def depth (v : V) : ℕ := by
  classical
  exact Nat.find (T.parent_iterate_root v)

theorem parent_iterate_depth (v : V) : T.parent^[T.depth v] v = T.root := by
  classical
  exact Nat.find_spec (T.parent_iterate_root v)

theorem depth_le_of_parent_iterate_eq_root {v : V} {k : ℕ} (h : T.parent^[k] v = T.root) :
    T.depth v ≤ k := by
  classical
  exact Nat.find_min' (T.parent_iterate_root v) h

theorem parent_iterate_eq_root_of_depth_le {v : V} {k : ℕ} (h : T.depth v ≤ k) :
    T.parent^[k] v = T.root := by
  have hroot : T.parent^[T.depth v] v = T.root := T.parent_iterate_depth v
  have hk : k = (k - T.depth v) + T.depth v := (Nat.sub_add_cancel h).symm
  rw [hk, Function.iterate_add_apply, hroot, T.parent_iterate_root_apply]

theorem parent_iterate_eq_root_iff {v : V} {k : ℕ} :
    T.parent^[k] v = T.root ↔ T.depth v ≤ k :=
  ⟨T.depth_le_of_parent_iterate_eq_root, T.parent_iterate_eq_root_of_depth_le⟩

theorem depth_root : T.depth T.root = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact T.depth_le_of_parent_iterate_eq_root rfl

theorem depth_eq_zero_iff {v : V} : T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    have := T.parent_iterate_depth v
    rw [h] at this
    simpa using this
  · rintro rfl
    exact T.depth_root

theorem depth_parent_add_one {v : V} (hv : v ≠ T.root) :
    T.depth (T.parent v) + 1 = T.depth v := by
  have hv0 : T.depth v ≠ 0 := fun h => hv (T.depth_eq_zero_iff.mp h)
  obtain ⟨m, hm⟩ : ∃ m, T.depth v = m + 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hv0
    exact ⟨m, hm⟩
  have hstep : T.parent^[m] (T.parent v) = T.parent^[m + 1] v :=
    (Function.iterate_succ_apply T.parent m v).symm
  have hroot : T.parent^[m + 1] v = T.root := by
    rw [← hm]
    exact T.parent_iterate_depth v
  have hle : T.depth (T.parent v) ≤ m :=
    T.depth_le_of_parent_iterate_eq_root (by rw [hstep, hroot])
  have hge : m ≤ T.depth (T.parent v) := by
    have hp := T.parent_iterate_depth (T.parent v)
    have hroot' : T.parent^[T.depth (T.parent v) + 1] v = T.root := by
      rw [Function.iterate_succ_apply, hp]
    have hle' : T.depth v ≤ T.depth (T.parent v) + 1 :=
      T.depth_le_of_parent_iterate_eq_root hroot'
    omega
  omega

theorem depth_iterate (v : V) (k : ℕ) :
    T.depth (T.parent^[k] v) = T.depth v - k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T.parent^[k] v = T.root
    · rw [h, T.parent_root, T.depth_root]
      have hle : T.depth v ≤ k := T.parent_iterate_eq_root_iff.mp h
      omega
    · have hadd := T.depth_parent_add_one h
      have hiv := ih v
      have hpos : 0 < T.depth (T.parent^[k] v) := by
        rw [Nat.pos_iff_ne_zero]
        intro hz
        exact h (T.depth_eq_zero_iff.mp hz)
      omega

theorem depth_le_of_isAncestor {u v : V}
    (h : ∃ k : ℕ, T.parent^[k] v = u) : T.depth u ≤ T.depth v := by
  obtain ⟨k, rfl⟩ := h
  have hroot : T.parent^[T.depth v] (T.parent^[k] v) = T.root := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
      T.parent_iterate_depth v, T.parent_iterate_root_apply]
  exact T.depth_le_of_parent_iterate_eq_root hroot

/-! ### Ancestors and root-path edge sets -/

/-- `u` is an ancestor of `v` (possibly `u = v`) when iterating `parent` from `v` reaches `u`. -/
def IsAncestor (u v : V) : Prop := ∃ k : ℕ, T.parent^[k] v = u

theorem isAncestor_refl (v : V) : T.IsAncestor v v := ⟨0, rfl⟩

theorem isAncestor_root (v : V) : T.IsAncestor T.root v :=
  ⟨T.depth v, T.parent_iterate_depth v⟩

theorem isAncestor_parent (v : V) : T.IsAncestor (T.parent v) v := by
  refine ⟨1, ?_⟩
  simp

theorem isAncestor_trans {u v w : V} (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) :
    T.IsAncestor u w := by
  obtain ⟨k, rfl⟩ := huv
  obtain ⟨m, rfl⟩ := hvw
  refine ⟨k + m, ?_⟩
  rw [Function.iterate_add_apply]

theorem isAncestor_antisymm {u v : V} (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) :
    u = v := by
  have hdu : T.depth u ≤ T.depth v := T.depth_le_of_isAncestor huv
  have hdv : T.depth v ≤ T.depth u := T.depth_le_of_isAncestor hvu
  have hdeq : T.depth u = T.depth v := le_antisymm hdu hdv
  obtain ⟨k, rfl⟩ := huv
  rw [T.depth_iterate] at hdeq
  rcases eq_or_ne k 0 with rfl | hk0
  · rfl
  · have hd0 : T.depth v = 0 := by omega
    rw [T.depth_eq_zero_iff] at hd0
    subst hd0
    exact T.parent_iterate_root_apply k

theorem not_isAncestor_of_depth_lt {u v : V} (h : T.depth u < T.depth v) :
    ¬ T.IsAncestor v u := by
  intro hvu
  exact (not_le_of_gt h) (T.depth_le_of_isAncestor hvu)

/-- The set of edges on the root-to-`v` path, indexed by their lower endpoint. -/
noncomputable def pathEdges (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => u ≠ T.root ∧ T.IsAncestor u v)

theorem mem_pathEdges_iff {u v : V} :
    u ∈ T.pathEdges v ↔ u ≠ T.root ∧ T.IsAncestor u v := by
  simp [pathEdges]

theorem root_notMem_pathEdges (v : V) : T.root ∉ T.pathEdges v := by
  simp [mem_pathEdges_iff]

theorem pathEdges_root : T.pathEdges T.root = ∅ := by
  ext u
  simp only [mem_pathEdges_iff, Finset.notMem_empty, iff_false, not_and]
  intro hu hanc
  exact hu (T.isAncestor_antisymm hanc (T.isAncestor_root u))

theorem mem_pathEdges_self {v : V} (hv : v ≠ T.root) : v ∈ T.pathEdges v := by
  simpa [mem_pathEdges_iff, hv] using T.isAncestor_refl v

theorem pathEdges_nonempty_of_ne_root {v : V} (hv : v ≠ T.root) :
    (T.pathEdges v).Nonempty :=
  ⟨v, T.mem_pathEdges_self hv⟩

theorem pathEdges_subset_of_isAncestor {u v : V} (h : T.IsAncestor u v) :
    T.pathEdges u ⊆ T.pathEdges v := by
  intro e he
  rw [mem_pathEdges_iff] at he ⊢
  exact ⟨he.1, T.isAncestor_trans he.2 h⟩

theorem pathEdges_parent_subset {v : V} : T.pathEdges (T.parent v) ⊆ T.pathEdges v :=
  T.pathEdges_subset_of_isAncestor (T.isAncestor_parent v)

theorem pathEdges_parent {v : V} (hv : v ≠ T.root) :
    T.pathEdges v = insert v (T.pathEdges (T.parent v)) := by
  ext u
  rw [mem_pathEdges_iff, Finset.mem_insert, mem_pathEdges_iff]
  constructor
  · rintro ⟨hu_root, k, hk⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      refine ⟨hu_root, ?_⟩
      cases k with
      | zero => exact absurd hk.symm huv
      | succ k =>
        exact ⟨k, by simpa [Function.iterate_succ_apply] using hk⟩
  · rintro (huv | ⟨hu_root, k, hk⟩)
    · rw [huv]
      exact ⟨hv, T.isAncestor_refl v⟩
    · refine ⟨hu_root, k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hk

theorem self_notMem_pathEdges_parent {v : V} (hv : v ≠ T.root) :
    v ∉ T.pathEdges (T.parent v) := by
  rw [mem_pathEdges_iff]
  rintro ⟨_, hanc⟩
  have hpar : T.parent v ≠ v := T.parent_ne_self v hv
  exact hpar (T.isAncestor_antisymm hanc (T.isAncestor_parent v)).symm

theorem pathEdges_ne_of_ne {x y : V} (hxy : x ≠ y) :
    T.pathEdges x ≠ T.pathEdges y := by
  intro hEq
  by_cases hx : x = T.root
  · have hCx : T.pathEdges x = ∅ := by rw [hx, T.pathEdges_root]
    have hCy : T.pathEdges y = ∅ := hEq ▸ hCx
    have hy_root : y = T.root := by
      by_contra hy
      have hy_mem : y ∈ T.pathEdges y := T.mem_pathEdges_self hy
      rw [hCy] at hy_mem
      exact Finset.notMem_empty y hy_mem
    exact hxy (hx.trans hy_root.symm)
  · have hx_mem : x ∈ T.pathEdges x := T.mem_pathEdges_self hx
    have hx_mem_y : x ∈ T.pathEdges y := hEq ▸ hx_mem
    have hxy_anc : T.IsAncestor x y := (T.mem_pathEdges_iff.mp hx_mem_y).2
    by_cases hy : y = T.root
    · rw [hy, T.pathEdges_root] at hx_mem_y
      exact Finset.notMem_empty x hx_mem_y
    · have hy_mem : y ∈ T.pathEdges y := T.mem_pathEdges_self hy
      have hy_mem_x : y ∈ T.pathEdges x := hEq.symm ▸ hy_mem
      have hyx_anc : T.IsAncestor y x := (T.mem_pathEdges_iff.mp hy_mem_x).2
      exact hxy (T.isAncestor_antisymm hyx_anc hxy_anc).symm

theorem symmDiff_nonempty_of_ne {x y : V} (hxy : x ≠ y) :
    (T.pathEdges x ∆ T.pathEdges y).Nonempty := by
  rw [Finset.symmDiff_nonempty]
  exact T.pathEdges_ne_of_ne hxy

theorem pathEdges_child_diff_parent {c : V} (hc : c ≠ T.root) :
    T.pathEdges c ∆ T.pathEdges (T.parent c) = {c} := by
  ext e
  rw [T.pathEdges_parent hc, Finset.mem_symmDiff, Finset.mem_singleton]
  have hnot : c ∉ T.pathEdges (T.parent c) := T.self_notMem_pathEdges_parent hc
  constructor
  · rintro (⟨he, hne⟩ | ⟨he, hne⟩)
    · rcases Finset.mem_insert.mp he with hec | hmem
      · exact hec
      · exact absurd hmem hne
    · exact absurd (Finset.mem_insert.mpr (Or.inr he)) hne
  · intro hec
    rw [hec]
    exact Or.inl ⟨Finset.mem_insert_self c _, hnot⟩

/-! ### The first cut and the lexicographic order -/

/-- The edge of minimal clock in `C_x ∆ C_y`; falls back to the root when `x = y`. -/
noncomputable def firstCut (x y : V) : V :=
  if h : (T.pathEdges x ∆ T.pathEdges y).Nonempty then
    Classical.choose (Finset.exists_min_image (T.pathEdges x ∆ T.pathEdges y) T.clock h)
  else T.root

theorem firstCut_mem {x y : V} (hxy : x ≠ y) :
    T.firstCut x y ∈ T.pathEdges x ∆ T.pathEdges y := by
  have h : (T.pathEdges x ∆ T.pathEdges y).Nonempty := T.symmDiff_nonempty_of_ne hxy
  simp only [firstCut, dite_eq_left h]
  exact (Classical.choose_spec (Finset.exists_min_image _ _ h)).1

theorem clock_firstCut_le {x y : V} (hxy : x ≠ y) {e : V}
    (he : e ∈ T.pathEdges x ∆ T.pathEdges y) :
    T.clock (T.firstCut x y) ≤ T.clock e := by
  have h : (T.pathEdges x ∆ T.pathEdges y).Nonempty := T.symmDiff_nonempty_of_ne hxy
  simp only [firstCut, dite_eq_left h]
  exact (Classical.choose_spec (Finset.exists_min_image _ _ h)).2 e he

theorem eq_firstCut_of_mem_of_clock_le {x y e : V} (hxy : x ≠ y)
    (he : e ∈ T.pathEdges x ∆ T.pathEdges y)
    (hmin : T.clock e ≤ T.clock (T.firstCut x y)) :
    e = T.firstCut x y :=
  T.clock_injective (le_antisymm hmin (T.clock_firstCut_le hxy he))

theorem firstCut_symm (x y : V) : T.firstCut x y = T.firstCut y x := by
  have hS : T.pathEdges x ∆ T.pathEdges y = T.pathEdges y ∆ T.pathEdges x :=
    symmDiff_comm _ _
  simp only [firstCut, hS]

/-- `x` precedes `y` in the lexicographic order on root-path indicator vectors (sorted by
increasing clock, absence before presence). -/
def lexLt (x y : V) : Prop := T.firstCut x y ∈ T.pathEdges y

theorem lexLt_irrefl (x : V) : ¬ T.lexLt x x := by
  simp [lexLt, firstCut, T.root_notMem_pathEdges]

theorem firstCut_mem_right_of_lexLt {x y : V} (h : T.lexLt x y) :
    T.firstCut x y ∈ T.pathEdges y ∧ T.firstCut x y ∉ T.pathEdges x := by
  have hxy : x ≠ y := by
    rintro rfl
    exact T.lexLt_irrefl x h
  have he := T.firstCut_mem hxy
  rw [Finset.mem_symmDiff] at he
  rcases he with ⟨hx, hny⟩ | ⟨hy, hnx⟩
  · exact absurd h hny
  · exact ⟨hy, hnx⟩

theorem lexLt_asymm {x y : V} (h : T.lexLt x y) : ¬ T.lexLt y x := by
  have hxy : x ≠ y := by
    rintro rfl
    exact T.lexLt_irrefl x h
  have he := T.firstCut_mem hxy
  rw [Finset.mem_symmDiff] at he
  intro h'
  rw [lexLt, firstCut_symm] at h'
  rcases he with ⟨hx, hny⟩ | ⟨hy, hnx⟩
  · exact hny h
  · exact hnx h'

theorem lexLt_or_lexLt_of_ne {x y : V} (hxy : x ≠ y) : T.lexLt x y ∨ T.lexLt y x := by
  have he := T.firstCut_mem hxy
  rw [Finset.mem_symmDiff] at he
  rcases he with ⟨hx, hny⟩ | ⟨hy, hnx⟩
  · right
    rw [lexLt, firstCut_symm]
    exact hx
  · left
    exact hy

/-- `x` and `y` agree on the membership of every edge of clock strictly less than `r`. -/
def AgreeBelow (r : ℝ) (x y : V) : Prop :=
  ∀ e : V, T.clock e < r → (e ∈ T.pathEdges x ↔ e ∈ T.pathEdges y)

theorem agreeBelow_firstCut {x y : V} (hxy : x ≠ y) :
    T.AgreeBelow (T.clock (T.firstCut x y)) x y := by
  intro e he
  by_contra h
  have hmem : e ∈ T.pathEdges x ∆ T.pathEdges y := by
    rw [Finset.mem_symmDiff]
    by_cases hx : e ∈ T.pathEdges x <;> by_cases hy : e ∈ T.pathEdges y <;> simp_all
  have hle := T.clock_firstCut_le hxy hmem
  exact not_lt_of_ge hle he

theorem lexLt_trans {x y z : V} (hxy : T.lexLt x y) (hyz : T.lexLt y z) : T.lexLt x z := by
  have hxy_ne : x ≠ y := by
    rintro rfl
    exact T.lexLt_irrefl x hxy
  have hyz_ne : y ≠ z := by
    rintro rfl
    exact T.lexLt_irrefl y hyz
  have hxz_ne : x ≠ z := by
    rintro rfl
    exact T.lexLt_asymm hxy hyz
  let a := T.firstCut x y
  let b := T.firstCut y z
  have ha : a ∈ T.pathEdges y ∧ a ∉ T.pathEdges x := T.firstCut_mem_right_of_lexLt hxy
  have hb : b ∈ T.pathEdges z ∧ b ∉ T.pathEdges y := T.firstCut_mem_right_of_lexLt hyz
  have hxy_agree := T.agreeBelow_firstCut hxy_ne
  have hyz_agree := T.agreeBelow_firstCut hyz_ne
  rcases lt_trichotomy (T.clock a) (T.clock b) with hlt | heq | hgt
  · -- `a` is the first cut of `x` and `z`
    have ha_z : a ∈ T.pathEdges z := (hyz_agree a hlt).mp ha.1
    have hmem : a ∈ T.pathEdges x ∆ T.pathEdges z := by
      rw [Finset.mem_symmDiff]
      exact Or.inr ⟨ha_z, ha.2⟩
    have hmin : T.clock a ≤ T.clock (T.firstCut x z) := by
      by_contra hlt'
      have hle : T.clock (T.firstCut x z) < T.clock a := not_le.mp hlt'
      have hcast : (T.firstCut x z) ∈ T.pathEdges x ∆ T.pathEdges z := T.firstCut_mem hxz_ne
      have hxy_ag := hxy_agree (T.firstCut x z) hle
      have hyz_ag := hyz_agree (T.firstCut x z) (lt_trans hle hlt)
      rw [Finset.mem_symmDiff] at hcast
      rcases hcast with ⟨hx, hz⟩ | ⟨hz, hx⟩
      · exact hz (hyz_ag.mp (hxy_ag.mp hx))
      · exact hx (hxy_ag.mpr (hyz_ag.mpr hz))
    have ha_eq : a = T.firstCut x z := T.eq_firstCut_of_mem_of_clock_le hxz_ne hmem hmin
    rw [lexLt, ← ha_eq]
    exact ha_z
  · have hab : a = b := T.clock_injective heq
    rw [← hab] at hb
    exact absurd ha.1 hb.2
  · -- `b` is the first cut of `x` and `z`
    have hb_x : b ∉ T.pathEdges x := fun hbx => hb.2 ((hxy_agree b hgt).mp hbx)
    have hmem : b ∈ T.pathEdges x ∆ T.pathEdges z := by
      rw [Finset.mem_symmDiff]
      exact Or.inr ⟨hb.1, hb_x⟩
    have hmin : T.clock b ≤ T.clock (T.firstCut x z) := by
      by_contra hlt'
      have hle : T.clock (T.firstCut x z) < T.clock b := not_le.mp hlt'
      have hcast : (T.firstCut x z) ∈ T.pathEdges x ∆ T.pathEdges z := T.firstCut_mem hxz_ne
      have hxy_ag := hxy_agree (T.firstCut x z) (lt_trans hle hgt)
      have hyz_ag := hyz_agree (T.firstCut x z) hle
      rw [Finset.mem_symmDiff] at hcast
      rcases hcast with ⟨hx, hz⟩ | ⟨hz, hx⟩
      · exact hz (hyz_ag.mp (hxy_ag.mp hx))
      · exact hx (hxy_ag.mpr (hyz_ag.mpr hz))
    have hb_eq : b = T.firstCut x z := T.eq_firstCut_of_mem_of_clock_le hxz_ne hmem hmin
    rw [lexLt, ← hb_eq]
    exact hb.1

theorem lexLt_root_of_ne {v : V} (hv : v ≠ T.root) : T.lexLt T.root v := by
  have h := T.firstCut_mem (show T.root ≠ v from fun h => hv h.symm)
  rw [T.pathEdges_root, Finset.mem_symmDiff] at h
  rcases h with ⟨hemp, _⟩ | ⟨hvC, _⟩
  · exact absurd hemp (Finset.notMem_empty _)
  · exact hvC

theorem lexLt_parent {v : V} (hv : v ≠ T.root) : T.lexLt (T.parent v) v := by
  have hmem : T.firstCut (T.parent v) v = v := by
    have h := T.firstCut_mem (T.parent_ne_self v hv)
    rw [symmDiff_comm, T.pathEdges_child_diff_parent hv, Finset.mem_singleton] at h
    exact h
  rw [lexLt, hmem]
  exact T.mem_pathEdges_self hv

theorem lexLt_of_isAncestor_of_ne {u v : V} (hanc : T.IsAncestor u v) (hne : u ≠ v) :
    T.lexLt u v := by
  have hmem := T.firstCut_mem hne
  have hsub : T.pathEdges u ⊆ T.pathEdges v := T.pathEdges_subset_of_isAncestor hanc
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨hu, hnv⟩ | ⟨hv, hnu⟩
  · exact absurd (hsub hu) hnv
  · exact hv

/-! ### Initial segments of the lexicographic order -/

/-- `S` is a downward-closed (initial) segment of the lexicographic order on root-path edge sets. -/
def LexInitial (S : Finset V) : Prop :=
  ∀ {x y : V}, T.lexLt x y → y ∈ S → x ∈ S

theorem lexInitial_singleton_root : T.LexInitial {T.root} := by
  intro x y hxy hy
  rw [Finset.mem_singleton] at hy
  rw [hy] at hxy
  simp [lexLt, T.pathEdges_root] at hxy

theorem lexLt_of_mem_of_notMem {S : Finset V} (hinit : T.LexInitial S) {x m : V}
    (hx : x ∈ S) (hm : m ∉ S) : T.lexLt x m := by
  by_cases hxm : x = m
  · exact absurd (hxm ▸ hx) hm
  · rcases T.lexLt_or_lexLt_of_ne hxm with h | h
    · exact h
    · exact absurd (hinit h hx) hm

theorem exists_min_lexLt (S : Finset V) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ w ∈ S, w = m ∨ T.lexLt m w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_s, hm_min⟩ := ih hs
      by_cases ham : a = m
      · rw [ham]
        refine ⟨m, Finset.mem_insert_of_mem hm_s, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with hwa | hws
        · exact Or.inl hwa
        · exact hm_min w hws
      · rcases T.lexLt_or_lexLt_of_ne ham with hlt | hlt
        · refine ⟨a, Finset.mem_insert_self a s, fun w hw => ?_⟩
          rcases Finset.mem_insert.mp hw with hwa | hws
          · exact Or.inl hwa
          · right
            rcases hm_min w hws with hwm | hlt'
            · exact hwm ▸ hlt
            · exact T.lexLt_trans hlt hlt'
        · refine ⟨m, Finset.mem_insert_of_mem hm_s, fun w hw => ?_⟩
          rcases Finset.mem_insert.mp hw with hwa | hws
          · exact Or.inr (hwa ▸ hlt)
          · exact hm_min w hws
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      rw [hse]
      refine ⟨a, by simp, fun w hw => ?_⟩
      rw [Finset.mem_insert] at hw
      rcases hw with hwa | hwempty
      · exact Or.inl hwa
      · simp at hwempty

theorem firstCut_notMem_left_of_lexLt {x y : V} (h : T.lexLt x y) :
    T.firstCut x y ∉ T.pathEdges x :=
  (T.firstCut_mem_right_of_lexLt h).2

/-! ### Greedy Prim exploration -/

/-- The frontier of an explored set `S`: vertices outside `S` whose parent is in `S`. -/
noncomputable def frontier (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ S ∧ T.parent v ∈ S)

theorem mem_frontier_iff {S : Finset V} {v : V} :
    v ∈ T.frontier S ↔ v ∉ S ∧ T.parent v ∈ S := by
  classical
  simp [frontier]

/-- A vertex of a nonempty finite set with the largest clock. -/
noncomputable def maxClockVertex (S : Finset V) (hS : S.Nonempty) : V :=
  Classical.choose (Finset.exists_max_image S T.clock hS)

theorem maxClockVertex_mem {S : Finset V} (hS : S.Nonempty) :
    T.maxClockVertex S hS ∈ S :=
  (Classical.choose_spec (Finset.exists_max_image S T.clock hS)).1

theorem clock_le_maxClockVertex {S : Finset V} (hS : S.Nonempty) {v : V} (hv : v ∈ S) :
    T.clock v ≤ T.clock (T.maxClockVertex S hS) :=
  (Classical.choose_spec (Finset.exists_max_image S T.clock hS)).2 v hv

theorem maxClockVertex_eq_of_mem_of_max {S : Finset V} (hS : S.Nonempty) {v : V}
    (hv : v ∈ S) (hmax : ∀ w ∈ S, T.clock w ≤ T.clock v) :
    v = T.maxClockVertex S hS :=
  T.clock_injective
    (le_antisymm (T.clock_le_maxClockVertex hS hv) (hmax _ (T.maxClockVertex_mem hS)))

/-- One greedy Prim step: append the frontier vertex of largest clock, if any. -/
noncomputable def primStep (l : List V) : List V :=
  let S := l.toFinset
  if h : (T.frontier S).Nonempty then
    l ++ [T.maxClockVertex (T.frontier S) h]
  else l

theorem primStep_eq_append_of_nonempty {l : List V} (h : (T.frontier l.toFinset).Nonempty) :
    T.primStep l = l ++ [T.maxClockVertex (T.frontier l.toFinset) h] := by
  unfold primStep
  simp only [dite_eq_left h]

theorem primStep_eq_self_of_empty {l : List V} (h : ¬ (T.frontier l.toFinset).Nonempty) :
    T.primStep l = l := by
  unfold primStep
  simp only [dite_eq_right h]

/-- The list obtained after `n` greedy Prim steps, starting from the root. -/
noncomputable def primAux (n : ℕ) : List V :=
  (T.primStep)^[n] [T.root]

/-- The full greedy Prim exploration order. -/
noncomputable def primList : List V :=
  T.primAux (Fintype.card V)

/-- The set of vertices explored after `n` greedy Prim steps. -/
noncomputable def explored (n : ℕ) : Finset V :=
  (T.primAux n).toFinset

theorem primAux_zero : T.primAux 0 = [T.root] := rfl

theorem primAux_succ (n : ℕ) : T.primAux (n + 1) = T.primStep (T.primAux n) := by
  rw [primAux, Function.iterate_succ_apply']
  rfl

theorem explored_zero : T.explored 0 = {T.root} := by
  simp [explored, primAux]

theorem explored_succ_of_nonempty (n : ℕ) (h : (T.frontier (T.explored n)).Nonempty) :
    T.explored (n + 1) =
      insert (T.maxClockVertex (T.frontier (T.explored n)) h) (T.explored n) := by
  rw [explored, primAux_succ, T.primStep_eq_append_of_nonempty h]
  ext x
  simp [explored, List.toFinset_append, or_comm]

theorem explored_succ_of_empty (n : ℕ) (h : ¬ (T.frontier (T.explored n)).Nonempty) :
    T.explored (n + 1) = T.explored n := by
  rw [explored, primAux_succ, T.primStep_eq_self_of_empty h]
  rfl

theorem root_mem_explored (n : ℕ) : T.root ∈ T.explored n := by
  induction n with
  | zero => simp [explored_zero]
  | succ n ih =>
    by_cases h : (T.frontier (T.explored n)).Nonempty
    · rw [T.explored_succ_of_nonempty n h]
      exact Finset.mem_insert_of_mem ih
    · rw [T.explored_succ_of_empty n h]
      exact ih

theorem frontier_nonempty_iff (S : Finset V) (hroot : T.root ∈ S) :
    (T.frontier S).Nonempty ↔ S ≠ Finset.univ := by
  constructor
  · rintro ⟨v, hv⟩ hEq
    have hvS : v ∉ S := (T.mem_frontier_iff.mp hv).1
    rw [hEq] at hvS
    exact hvS (Finset.mem_univ v)
  · intro hne
    have hex : ∃ v, v ∉ S := by
      by_contra h
      apply hne
      apply Finset.eq_univ_of_forall
      intro v
      by_contra hv
      exact h ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hex
    classical
    have hEx : ∃ k : ℕ, T.parent^[k] v ∈ S :=
      ⟨T.depth v, by rw [T.parent_iterate_depth v]; exact hroot⟩
    let k := Nat.find hEx
    have hk_mem : T.parent^[k] v ∈ S := Nat.find_spec hEx
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0] at hk_mem
      simp at hk_mem
      exact hv hk_mem
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    refine ⟨T.parent^[m] v, T.mem_frontier_iff.mpr ⟨?_, ?_⟩⟩
    · intro hmem
      have hlt : m < k := by omega
      exact Nat.find_min hEx hlt hmem
    · rw [← Function.iterate_succ_apply' T.parent m v, ← hm]
      exact hk_mem

theorem explored_card (n : ℕ) :
    (T.explored n).card = min (n + 1) (Fintype.card V) := by
  induction n with
  | zero =>
    rw [explored_zero]
    simp
    exact Fintype.card_pos_iff.mpr ⟨T.root⟩
  | succ n ih =>
    by_cases h : (T.frontier (T.explored n)).Nonempty
    · rw [T.explored_succ_of_nonempty n h]
      have hv_not : T.maxClockVertex (T.frontier (T.explored n)) h ∉ T.explored n :=
        (T.mem_frontier_iff.mp (T.maxClockVertex_mem h)).1
      rw [Finset.card_insert_of_notMem hv_not, ih]
      have hne : T.explored n ≠ Finset.univ :=
        (T.frontier_nonempty_iff (T.explored n) (T.root_mem_explored n)).mp h
      have hltN : (T.explored n).card < Fintype.card V :=
        (Finset.card_lt_iff_ne_univ (T.explored n)).mpr hne
      have hmin : min (n + 1) (Fintype.card V) = n + 1 := by
        by_contra hmin
        have hleN : Fintype.card V ≤ n + 1 := by
          by_contra hle
          exact hmin (Nat.min_eq_left (le_of_lt (not_le.mp hle)))
        rw [Nat.min_eq_right hleN] at ih
        omega
      have hltN' : n + 1 < Fintype.card V := by omega
      rw [hmin]
      exact (Nat.min_eq_left (by omega)).symm
    · have hne : T.explored n = Finset.univ := by
        by_contra hne'
        exact h ((T.frontier_nonempty_iff (T.explored n) (T.root_mem_explored n)).mpr hne')
      have hcard : (T.explored n).card = Fintype.card V := by
        rw [hne, Finset.card_univ]
      rw [T.explored_succ_of_empty n h, hcard]
      have hNle : Fintype.card V ≤ n + 1 := by
        by_contra hlt
        have hmin : min (n + 1) (Fintype.card V) = n + 1 :=
          Nat.min_eq_left (le_of_lt (not_le.mp hlt))
        rw [hmin] at ih
        omega
      exact (Nat.min_eq_right (by omega)).symm

theorem explored_full : T.explored (Fintype.card V) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [T.explored_card]
  exact Nat.min_eq_right (Nat.le_succ _)

theorem primAux_nodup (n : ℕ) : (T.primAux n).Nodup := by
  induction n with
  | zero => simp [primAux]
  | succ n ih =>
    rw [primAux_succ]
    by_cases h : (T.frontier (T.explored n)).Nonempty
    · rw [show T.explored n = (T.primAux n).toFinset from rfl] at h
      rw [T.primStep_eq_append_of_nonempty h]
      rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      rw [hy]
      have hv_not : T.maxClockVertex (T.frontier (T.primAux n).toFinset) h ∉
          T.primAux n := by
        intro hmem
        exact (T.mem_frontier_iff.mp (T.maxClockVertex_mem h)).1 (List.mem_toFinset.mpr hmem)
      intro hxv
      exact hv_not (hxv ▸ hx)
    · have h' : ¬ (T.frontier (T.primAux n).toFinset).Nonempty := h
      rw [T.primStep_eq_self_of_empty h']
      exact ih

theorem lexMinCompl_frontier_max {S : Finset V} (hroot : T.root ∈ S) (hinit : T.LexInitial S)
    {m : V} (hmS : m ∉ S) (hm_min : ∀ w, w ∉ S → w = m ∨ T.lexLt m w) :
    m ∈ T.frontier S ∧ ∀ w ∈ T.frontier S, T.clock w ≤ T.clock m := by
  have hm_root : m ≠ T.root := fun h => hmS (h ▸ hroot)
  constructor
  · refine T.mem_frontier_iff.mpr ⟨hmS, ?_⟩
    by_contra hpar
    rcases hm_min (T.parent m) hpar with hEq | hlt
    · exact T.parent_ne_self m hm_root hEq
    · exact T.lexLt_asymm (T.lexLt_parent hm_root) hlt
  · intro w hw
    have hwS : w ∉ S := (T.mem_frontier_iff.mp hw).1
    have hw_parent : T.parent w ∈ S := (T.mem_frontier_iff.mp hw).2
    have hw_root : w ≠ T.root := fun h => hwS (h ▸ hroot)
    rcases hm_min w hwS with hwm | hlt
    · rw [hwm]
    · by_contra hle
      have hwclock : T.clock m < T.clock w := not_le.mp hle
      have hlt_ne : m ≠ w := fun h => T.lexLt_irrefl m (h ▸ hlt)
      have hm_notCw : m ∉ T.pathEdges w := by
        intro hmCw
        rw [T.pathEdges_parent hw_root] at hmCw
        rcases Finset.mem_insert.mp hmCw with hmw | hmp
        · have hww : T.lexLt w w := by rwa [hmw] at hlt
          exact T.lexLt_irrefl w hww
        · have hm_ne_parent : m ≠ T.parent w := fun h => hmS (h ▸ hw_parent)
          have hlex : T.lexLt m (T.parent w) :=
            T.lexLt_of_isAncestor_of_ne (T.mem_pathEdges_iff.mp hmp).2 hm_ne_parent
          exact hmS (hinit hlex hw_parent)
      have hw_notCm : w ∉ T.pathEdges m := by
        intro hwCm
        have hanc : T.IsAncestor w m := (T.mem_pathEdges_iff.mp hwCm).2
        exact T.lexLt_asymm hlt (T.lexLt_of_isAncestor_of_ne hanc hlt_ne.symm)
      let e := T.firstCut m w
      have hfirst := T.firstCut_mem_right_of_lexLt hlt
      have he_le_m : T.clock e ≤ T.clock m := by
        have hmem : m ∈ T.pathEdges m ∆ T.pathEdges w := by
          rw [Finset.mem_symmDiff]
          exact Or.inl ⟨T.mem_pathEdges_self hm_root, hm_notCw⟩
        exact T.clock_firstCut_le hlt_ne hmem
      have he_lt_w : T.clock e < T.clock w := lt_of_le_of_lt he_le_m hwclock
      have he_ne_w : e ≠ w := fun h => by
        rw [h] at he_lt_w
        exact lt_irrefl _ he_lt_w
      have he_in_parent : e ∈ T.pathEdges (T.parent w) := by
        have he_in_w : e ∈ T.pathEdges w := hfirst.1
        rw [T.pathEdges_parent hw_root] at he_in_w
        rcases Finset.mem_insert.mp he_in_w with hew | hep
        · exact absurd hew he_ne_w
        · exact hep
      have he_parent_diff : e ∈ T.pathEdges (T.parent w) ∆ T.pathEdges m := by
        rw [Finset.mem_symmDiff]
        exact Or.inl ⟨he_in_parent, hfirst.2⟩
      have he_min : ∀ f ∈ T.pathEdges (T.parent w) ∆ T.pathEdges m,
          T.clock e ≤ T.clock f := by
        intro f hf
        rw [Finset.mem_symmDiff] at hf
        rcases hf with ⟨hfp, hfm⟩ | ⟨hfm, hfp⟩
        · have hfw : f ∈ T.pathEdges w := T.pathEdges_parent_subset hfp
          have hmem : f ∈ T.pathEdges m ∆ T.pathEdges w := by
            rw [Finset.mem_symmDiff]
            exact Or.inr ⟨hfw, hfm⟩
          exact T.clock_firstCut_le hlt_ne hmem
        · have hfw : f ∉ T.pathEdges w := by
            intro hfw
            rw [T.pathEdges_parent hw_root] at hfw
            rcases Finset.mem_insert.mp hfw with hfew | hfp'
            · exact hw_notCm (hfew ▸ hfm)
            · exact hfp hfp'
          have hmem : f ∈ T.pathEdges w ∆ T.pathEdges m := by
            rw [Finset.mem_symmDiff]
            exact Or.inr ⟨hfm, hfw⟩
          have hcl := T.clock_firstCut_le hlt_ne.symm hmem
          simpa [e, T.firstCut_symm] using hcl
      have hp_ne_m : T.parent w ≠ m := fun h => hmS (h ▸ hw_parent)
      have he_eq : e = T.firstCut (T.parent w) m :=
        T.eq_firstCut_of_mem_of_clock_le hp_ne_m he_parent_diff
          (he_min _ (T.firstCut_mem hp_ne_m))
      have hlex_m_p : T.lexLt m (T.parent w) := by
        rw [lexLt, T.firstCut_symm m (T.parent w), ← he_eq]
        exact he_in_parent
      exact hmS (hinit hlex_m_p hw_parent)

theorem maxClockVertex_frontier_eq_lexMin {S : Finset V} (hroot : T.root ∈ S)
    (hinit : T.LexInitial S) (hne : S ≠ Finset.univ) :
    T.maxClockVertex (T.frontier S) ((T.frontier_nonempty_iff S hroot).mpr hne) ∉ S ∧
      ∀ w, w ∉ S →
        w = T.maxClockVertex (T.frontier S) ((T.frontier_nonempty_iff S hroot).mpr hne) ∨
          T.lexLt (T.maxClockVertex (T.frontier S)
            ((T.frontier_nonempty_iff S hroot).mpr hne)) w := by
  have hfront : (T.frontier S).Nonempty := (T.frontier_nonempty_iff S hroot).mpr hne
  have hcomp : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hne
    apply Finset.eq_univ_of_forall
    intro v
    by_contra hv
    have hmem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    rw [h] at hmem
    exact Finset.notMem_empty v hmem
  obtain ⟨m, hm_mem, hm_min⟩ := T.exists_min_lexLt (Finset.univ \ S) hcomp
  have hmS : m ∉ S := (Finset.mem_sdiff.mp hm_mem).2
  have hm_min' : ∀ w, w ∉ S → w = m ∨ T.lexLt m w := by
    intro w hw
    exact hm_min w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
  obtain ⟨hm_front, hm_max⟩ := T.lexMinCompl_frontier_max hroot hinit hmS hm_min'
  have hm_eq : m = T.maxClockVertex (T.frontier S) hfront :=
    T.maxClockVertex_eq_of_mem_of_max hfront hm_front hm_max
  constructor
  · rw [← hm_eq]
    exact hmS
  · intro w hw
    rcases hm_min' w hw with hwm | hlt
    · exact Or.inl (hwm.trans hm_eq)
    · exact Or.inr (by rwa [hm_eq] at hlt)

theorem lexInitial_insert_maxClockVertex {S : Finset V} (hroot : T.root ∈ S)
    (hinit : T.LexInitial S) (hne : S ≠ Finset.univ) :
    T.LexInitial (insert (T.maxClockVertex (T.frontier S)
      ((T.frontier_nonempty_iff S hroot).mpr hne)) S) := by
  have hfront : (T.frontier S).Nonempty := (T.frontier_nonempty_iff S hroot).mpr hne
  obtain ⟨hm_notS, hm_min⟩ := T.maxClockVertex_frontier_eq_lexMin hroot hinit hne
  intro x y hxy hy
  rw [Finset.mem_insert] at hy ⊢
  rcases hy with hym | hyS
  · by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · rcases hm_min x hxS with hxm | hlt
      · exact Or.inl hxm
      · exact absurd (by rwa [hym] at hxy) (T.lexLt_asymm hlt)
  · exact Or.inr (hinit hxy hyS)

theorem explored_lexInitial (n : ℕ) : T.LexInitial (T.explored n) := by
  induction n with
  | zero =>
    rw [explored_zero]
    exact T.lexInitial_singleton_root
  | succ n ih =>
    by_cases h : (T.frontier (T.explored n)).Nonempty
    · rw [T.explored_succ_of_nonempty n h]
      have hne : T.explored n ≠ Finset.univ :=
        (T.frontier_nonempty_iff (T.explored n) (T.root_mem_explored n)).mp h
      exact T.lexInitial_insert_maxClockVertex (T.root_mem_explored n) ih hne
    · rw [T.explored_succ_of_empty n h]
      exact ih

/-! ### Properties of the full Prim list -/

theorem primList_toFinset : T.primList.toFinset = Finset.univ :=
  T.explored_full

theorem primList_nodup : T.primList.Nodup :=
  T.primAux_nodup (Fintype.card V)

theorem primList_length : T.primList.length = Fintype.card V := by
  have h := List.toFinset_card_of_nodup T.primList_nodup
  rw [T.primList_toFinset, Finset.card_univ] at h
  exact h.symm

theorem mem_primList (v : V) : v ∈ T.primList := by
  rw [← List.mem_toFinset, T.primList_toFinset]
  exact Finset.mem_univ v

theorem primAux_ne_nil (n : ℕ) : T.primAux n ≠ [] := by
  intro h
  have hroot := T.root_mem_explored n
  rw [explored, h] at hroot
  simp at hroot

theorem primAux_head? (n : ℕ) : (T.primAux n).head? = some T.root := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [primAux_succ]
    by_cases h : (T.frontier (T.explored n)).Nonempty
    · have h' : (T.frontier (T.primAux n).toFinset).Nonempty := h
      rw [T.primStep_eq_append_of_nonempty h', List.head?_append, ih]
      rfl
    · have h' : ¬ (T.frontier (T.primAux n).toFinset).Nonempty := h
      rw [T.primStep_eq_self_of_empty h']
      exact ih

theorem primList_head? : T.primList.head? = some T.root :=
  T.primAux_head? (Fintype.card V)

theorem primAux_pairwise (n : ℕ) : (T.primAux n).Pairwise T.lexLt := by
  induction n with
  | zero => simp [primAux]
  | succ n ih =>
    rw [primAux_succ]
    by_cases h : (T.frontier (T.explored n)).Nonempty
    · have h' : (T.frontier (T.primAux n).toFinset).Nonempty := h
      rw [T.primStep_eq_append_of_nonempty h']
      rw [List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      rw [hy]
      have hxS : x ∈ T.explored n := List.mem_toFinset.mpr hx
      have hv_not : T.maxClockVertex (T.frontier (T.primAux n).toFinset) h' ∉ T.explored n :=
        (T.mem_frontier_iff.mp (T.maxClockVertex_mem h')).1
      exact T.lexLt_of_mem_of_notMem (T.explored_lexInitial n) hxS hv_not
    · have h' : ¬ (T.frontier (T.primAux n).toFinset).Nonempty := h
      rw [T.primStep_eq_self_of_empty h']
      exact ih

theorem primList_pairwise : T.primList.Pairwise T.lexLt :=
  T.primAux_pairwise (Fintype.card V)

/-! ### The Prim position and the main comparison -/

/-- The position of a vertex in the greedy Prim exploration list. -/
noncomputable def primPos (v : V) : ℕ := T.primList.idxOf v

/-- `x` is explored before `y` by the greedy Prim exploration. -/
def PrimLt (x y : V) : Prop := T.primPos x < T.primPos y

theorem primPos_lt_length (v : V) : T.primPos v < T.primList.length :=
  List.idxOf_lt_length_of_mem (T.mem_primList v)

theorem primList_get_primPos (v : V) :
    T.primList[T.primPos v]'(T.primPos_lt_length v) = v :=
  List.getElem_idxOf (T.primPos_lt_length v)

theorem primPos_injective : Function.Injective T.primPos := by
  intro x y h
  exact (List.idxOf_inj (T.mem_primList x)).mp h

theorem primLt_irrefl (x : V) : ¬ T.PrimLt x x :=
  lt_irrefl (T.primPos x)

theorem primLt_asymm {x y : V} (h : T.PrimLt x y) : ¬ T.PrimLt y x :=
  not_lt.mpr (le_of_lt h)

theorem primLt_trans {x y z : V} (hxy : T.PrimLt x y) (hyz : T.PrimLt y z) : T.PrimLt x z :=
  lt_trans hxy hyz

theorem primLt_iff_lexLt (x y : V) : T.PrimLt x y ↔ T.lexLt x y := by
  constructor
  · intro hlt
    have hrel := T.primList_pairwise.rel_get_of_lt
      (a := ⟨T.primPos x, T.primPos_lt_length x⟩)
      (b := ⟨T.primPos y, T.primPos_lt_length y⟩) hlt
    simpa [List.get_eq_getElem, T.primList_get_primPos x, T.primList_get_primPos y] using hrel
  · intro hlex
    by_contra hnot
    have hle : T.primPos y ≤ T.primPos x := not_lt.mp hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hrel := T.primList_pairwise.rel_get_of_lt
        (a := ⟨T.primPos y, T.primPos_lt_length y⟩)
        (b := ⟨T.primPos x, T.primPos_lt_length x⟩) hlt
      have hyx : T.lexLt y x := by
        simpa [List.get_eq_getElem, T.primList_get_primPos x, T.primList_get_primPos y] using hrel
      exact T.lexLt_asymm hlex hyx
    · have hxy : x = y := (T.primPos_injective heq).symm
      have : T.lexLt y y := by rwa [hxy] at hlex
      exact T.lexLt_irrefl y this

/-- **Proposition 3.18 (finite prototype, J1).** For `x ≠ y`, the vertex `y` is explored before
`x` by the greedy Prim exploration if and only if the edge of minimal clock in `C_x ∆ C_y` lies
in `C_x`. -/
theorem primLt_iff_firstCut (x y : V) (_hxy : x ≠ y) :
    T.PrimLt y x ↔ T.firstCut x y ∈ T.pathEdges x := by
  rw [T.primLt_iff_lexLt, lexLt, T.firstCut_symm y x]

theorem primPos_root : T.primPos T.root = 0 := by
  have hhead := T.primList_head?
  cases h : T.primList with
  | nil => simp [h] at hhead
  | cons a l =>
    have ha : a = T.root := by simpa [h] using hhead
    subst ha
    simp [primPos, h]

theorem primPos_eq_zero_iff {v : V} : T.primPos v = 0 ↔ v = T.root := by
  constructor
  · intro h
    exact T.primPos_injective (h.trans T.primPos_root.symm)
  · rintro rfl
    exact T.primPos_root

theorem primLt_root {v : V} (hv : v ≠ T.root) : T.PrimLt T.root v := by
  rw [T.primLt_iff_lexLt]
  exact T.lexLt_root_of_ne hv

/-! ### Corollary 1: parents precede children -/

theorem primLt_parent {v : V} (hv : v ≠ T.root) : T.PrimLt (T.parent v) v := by
  rw [T.primLt_iff_lexLt]
  exact T.lexLt_parent hv

theorem primLt_of_isAncestor_of_ne {u v : V} (hanc : T.IsAncestor u v) (hne : u ≠ v) :
    T.PrimLt u v := by
  rw [T.primLt_iff_lexLt]
  exact T.lexLt_of_isAncestor_of_ne hanc hne

/-! ### Corollary 2: threshold components are contiguous Prim intervals -/

/-- The threshold-`s` reachability relation: every edge on the path between `u` and `v` has
clock strictly greater than `s`. -/
def ThresholdReach (s : ℝ) (u v : V) : Prop :=
  ∀ e ∈ T.pathEdges u ∆ T.pathEdges v, s < T.clock e

theorem thresholdReach_iff_agree (s : ℝ) (u v : V) :
    T.ThresholdReach s u v ↔
      ∀ e : V, T.clock e ≤ s → (e ∈ T.pathEdges u ↔ e ∈ T.pathEdges v) := by
  constructor
  · intro h e he
    constructor
    · intro hu
      by_contra hv
      have hmem : e ∈ T.pathEdges u ∆ T.pathEdges v := by
        rw [Finset.mem_symmDiff]
        exact Or.inl ⟨hu, hv⟩
      exact not_lt_of_ge he (h e hmem)
    · intro hv
      by_contra hu
      have hmem : e ∈ T.pathEdges u ∆ T.pathEdges v := by
        rw [Finset.mem_symmDiff]
        exact Or.inr ⟨hv, hu⟩
      exact not_lt_of_ge he (h e hmem)
  · intro h e he
    by_contra hle
    have hle' : T.clock e ≤ s := le_of_not_gt hle
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hv ((h e hle').mp hu)
    · exact hu ((h e hle').mpr hv)

theorem thresholdReach_refl (s : ℝ) (x : V) : T.ThresholdReach s x x := by
  intro e he
  rw [Finset.symmDiff_eq_empty.mpr rfl] at he
  exact absurd he (Finset.notMem_empty e)

theorem thresholdReach_symm {s : ℝ} {x y : V} (h : T.ThresholdReach s x y) :
    T.ThresholdReach s y x := by
  intro e he
  exact h e (by rwa [symmDiff_comm] at he)

theorem thresholdReach_trans {s : ℝ} {x y z : V}
    (hxy : T.ThresholdReach s x y) (hyz : T.ThresholdReach s y z) :
    T.ThresholdReach s x z := by
  rw [T.thresholdReach_iff_agree] at hxy hyz ⊢
  intro e he
  exact (hxy e he).trans (hyz e he)

theorem thresholdReach_convex (s : ℝ) {x u v w : V}
    (huv : T.PrimLt u v) (hvw : T.PrimLt v w)
    (hu : T.ThresholdReach s x u) (hw : T.ThresholdReach s x w) :
    T.ThresholdReach s x v := by
  rw [T.thresholdReach_iff_agree] at hu hw ⊢
  intro e he
  by_contra hne
  have huv_lex : T.lexLt u v := (T.primLt_iff_lexLt u v).mp huv
  have hvw_lex : T.lexLt v w := (T.primLt_iff_lexLt v w).mp hvw
  have hmem_xv : e ∈ T.pathEdges x ∆ T.pathEdges v := by
    rw [Finset.mem_symmDiff]
    by_cases hx : e ∈ T.pathEdges x <;> by_cases hv : e ∈ T.pathEdges v <;> simp_all
  have hxv_ne : x ≠ v := by
    intro h
    rw [h, Finset.symmDiff_eq_empty.mpr rfl] at hmem_xv
    exact Finset.notMem_empty e hmem_xv
  let f := T.firstCut x v
  have hf_mem : f ∈ T.pathEdges x ∆ T.pathEdges v := T.firstCut_mem hxv_ne
  have hf_le_e : T.clock f ≤ T.clock e := T.clock_firstCut_le hxv_ne hmem_xv
  have hf_le_s : T.clock f ≤ s := le_trans hf_le_e he
  have hf_ux : f ∈ T.pathEdges x ↔ f ∈ T.pathEdges u := hu f hf_le_s
  have hf_wx : f ∈ T.pathEdges x ↔ f ∈ T.pathEdges w := hw f hf_le_s
  have hxv_agree := T.agreeBelow_firstCut hxv_ne
  rw [Finset.mem_symmDiff] at hf_mem
  rcases hf_mem with ⟨hf_x, hf_v⟩ | ⟨hf_v, hf_x⟩
  · have hf_u : f ∈ T.pathEdges u := hf_ux.mp hf_x
    have hvu_ne : v ≠ u := fun h => T.lexLt_irrefl v (h ▸ huv_lex)
    have hdiff : f ∈ T.pathEdges v ∆ T.pathEdges u := by
      rw [Finset.mem_symmDiff]
      exact Or.inr ⟨hf_u, hf_v⟩
    have hf_min : ∀ g ∈ T.pathEdges v ∆ T.pathEdges u, T.clock f ≤ T.clock g := by
      intro g hg
      by_contra hle
      have hglt : T.clock g < T.clock f := not_le.mp hle
      have hg_xv : g ∈ T.pathEdges x ↔ g ∈ T.pathEdges v := hxv_agree g hglt
      have hg_ux : g ∈ T.pathEdges x ↔ g ∈ T.pathEdges u :=
        hu g (le_trans (le_of_lt hglt) hf_le_s)
      rw [Finset.mem_symmDiff] at hg
      rcases hg with ⟨hgv, hgu⟩ | ⟨hgu, hgv⟩
      · exact hgu (hg_ux.mp (hg_xv.mpr hgv))
      · exact hgv (hg_xv.mp (hg_ux.mpr hgu))
    have heq : f = T.firstCut v u :=
      T.eq_firstCut_of_mem_of_clock_le hvu_ne hdiff (hf_min _ (T.firstCut_mem hvu_ne))
    have hlex_vu : T.lexLt v u := by
      rw [lexLt, ← heq]
      exact hf_u
    exact T.lexLt_asymm huv_lex hlex_vu
  · have hf_w : f ∉ T.pathEdges w := fun hfw => hf_x (hf_wx.mpr hfw)
    have hwv_ne : w ≠ v := fun h => T.lexLt_irrefl v (h ▸ hvw_lex)
    have hdiff : f ∈ T.pathEdges w ∆ T.pathEdges v := by
      rw [Finset.mem_symmDiff]
      exact Or.inr ⟨hf_v, hf_w⟩
    have hf_min : ∀ g ∈ T.pathEdges w ∆ T.pathEdges v, T.clock f ≤ T.clock g := by
      intro g hg
      by_contra hle
      have hglt : T.clock g < T.clock f := not_le.mp hle
      have hg_xv : g ∈ T.pathEdges x ↔ g ∈ T.pathEdges v := hxv_agree g hglt
      have hg_wx : g ∈ T.pathEdges x ↔ g ∈ T.pathEdges w :=
        hw g (le_trans (le_of_lt hglt) hf_le_s)
      rw [Finset.mem_symmDiff] at hg
      rcases hg with ⟨hgw, hgv⟩ | ⟨hgv, hgw⟩
      · exact hgv (hg_xv.mp (hg_wx.mpr hgw))
      · exact hgw (hg_wx.mp (hg_xv.mpr hgv))
    have heq : f = T.firstCut w v :=
      T.eq_firstCut_of_mem_of_clock_le hwv_ne hdiff (hf_min _ (T.firstCut_mem hwv_ne))
    have hlex_wv : T.lexLt w v := by
      rw [lexLt, ← heq]
      exact hf_v
    exact T.lexLt_asymm hvw_lex hlex_wv

theorem thresholdReach_of_primPos_between (s : ℝ) {x u v w : V}
    (huv : T.primPos u ≤ T.primPos v) (hvw : T.primPos v ≤ T.primPos w)
    (hu : T.ThresholdReach s x u) (hw : T.ThresholdReach s x w) :
    T.ThresholdReach s x v := by
  by_cases huv_eq : u = v
  · rw [← huv_eq]
    exact hu
  · by_cases hvw_eq : v = w
    · rw [hvw_eq]
      exact hw
    · have huv_lt : T.PrimLt u v :=
        lt_of_le_of_ne huv (fun h => huv_eq (T.primPos_injective h))
      have hvw_lt : T.PrimLt v w :=
        lt_of_le_of_ne hvw (fun h => hvw_eq (T.primPos_injective h))
      exact T.thresholdReach_convex s huv_lt hvw_lt hu hw

theorem thresholdReach_root_prefix (s : ℝ) {v w : V} (hwv : T.PrimLt w v)
    (hv : T.ThresholdReach s T.root v) : T.ThresholdReach s T.root w := by
  by_cases hw : w = T.root
  · rw [hw]
    exact T.thresholdReach_refl s T.root
  · have hrootw : T.PrimLt T.root w := by
      rw [T.primLt_iff_lexLt]
      exact T.lexLt_root_of_ne hw
    exact T.thresholdReach_convex s hrootw hwv (T.thresholdReach_refl s T.root) hv

/-! ### Corollary 3: monotonicity of the separation clock -/

/-- The minimal clock on the path between `y` and `x`, i.e. the first cut clock. -/
noncomputable def pathMin (y x : V) : ℝ := T.clock (T.firstCut y x)

theorem pathMin_mono_of_primLt {x y z : V}
    (hyz : T.PrimLt y z) (hzx : T.PrimLt z x) :
    T.pathMin y x ≤ T.pathMin z x := by
  by_contra hle
  have hlt : T.pathMin z x < T.pathMin y x := not_le.mp hle
  have hyx : T.PrimLt y x := T.primLt_trans hyz hzx
  have hyx_ne : y ≠ x := fun h => T.primLt_irrefl x (h ▸ hyx)
  have hzx_ne : z ≠ x := fun h => T.primLt_irrefl x (h ▸ hzx)
  let s := T.pathMin z x
  have hyx_reach : T.ThresholdReach s y x := by
    intro e he
    have hle' := T.clock_firstCut_le hyx_ne he
    exact lt_of_lt_of_le hlt hle'
  have hzx_not : ¬ T.ThresholdReach s z x := by
    intro h
    have hmem := T.firstCut_mem hzx_ne
    exact lt_irrefl s (h _ hmem)
  have hx_reach : T.ThresholdReach s x y := T.thresholdReach_symm hyx_reach
  have hconvex : T.ThresholdReach s x z :=
    T.thresholdReach_convex s hyz hzx hx_reach (T.thresholdReach_refl s x)
  exact hzx_not (T.thresholdReach_symm hconvex)

theorem thresholdReach_iff_pathMin (s : ℝ) {u v : V} (huv : u ≠ v) :
    T.ThresholdReach s u v ↔ s < T.pathMin u v := by
  constructor
  · intro h
    exact h _ (T.firstCut_mem huv)
  · intro h e he
    exact lt_of_lt_of_le h (T.clock_firstCut_le huv he)

end RootedTreeClock

/-- Alias for `RootedTreeClock.primLt_iff_firstCut`, under the node name J1. -/
theorem prim_lt_iff_first_cut {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTreeClock V) (x y : V) (hxy : x ≠ y) :
    T.PrimLt y x ↔ T.firstCut x y ∈ T.pathEdges x :=
  T.primLt_iff_firstCut x y hxy

end AdditiveCoalescentCoupling.Prim
