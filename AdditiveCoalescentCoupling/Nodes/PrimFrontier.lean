module

public import AdditiveCoalescentCoupling.Nodes.PrimOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Frontier inequalities for the finite Prim exploration

Deterministic prototype for Proposition 3.18 (route B): the Prim walk built from child counts
along the greedy Prim list, its frontier-size identity, the interval structure of threshold
components and preceding sets, and the lower/upper frontier estimates leading to the boxed
inequality of the plan.
-/

@[expose] public section

open scoped BigOperators symmDiff

namespace AdditiveCoalescentCoupling.Prim

namespace RootedTreeClock

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTreeClock V)

include T

/-! ### Positions indexed by `Fin (card V)` -/

/-- The vertex at position `i` in the Prim exploration list, indexed by `Fin (card V)`. -/
noncomputable def primVertex (i : Fin (Fintype.card V)) : V :=
  T.primList[i.1]'(by rw [T.primList_length]; exact i.2)

theorem primPos_primVertex (i : Fin (Fintype.card V)) :
    T.primPos (T.primVertex i) = i.1 :=
  T.primList_nodup.idxOf_getElem i.1 (by rw [T.primList_length]; exact i.2)

/-- The Prim list as an equivalence `Fin (card V) ≃ V`. -/
noncomputable def primEquiv : Fin (Fintype.card V) ≃ V where
  toFun := T.primVertex
  invFun v := ⟨T.primPos v, by rw [← T.primList_length]; exact T.primPos_lt_length v⟩
  left_inv i := Fin.ext (T.primPos_primVertex i)
  right_inv v := by
    simpa [primVertex] using T.primList_get_primPos v

theorem primVertex_primPos (v : V) :
    T.primVertex ⟨T.primPos v, by rw [← T.primList_length]; exact T.primPos_lt_length v⟩ = v :=
  T.primEquiv.apply_symm_apply v

theorem primVertex_injective : Function.Injective T.primVertex :=
  T.primEquiv.injective

theorem card_pos : 0 < Fintype.card V :=
  Fintype.card_pos_iff.mpr ⟨T.root⟩

theorem primPos_lt_card (v : V) : T.primPos v < Fintype.card V := by
  rw [← T.primList_length]
  exact T.primPos_lt_length v

theorem primLt_or_primLt_of_ne {x y : V} (hxy : x ≠ y) : T.PrimLt x y ∨ T.PrimLt y x := by
  rcases T.lexLt_or_lexLt_of_ne hxy with h | h
  · exact Or.inl ((T.primLt_iff_lexLt x y).mpr h)
  · exact Or.inr ((T.primLt_iff_lexLt y x).mpr h)

theorem primLt_iff_not_primLt_of_ne {x y : V} (hxy : x ≠ y) :
    T.PrimLt x y ↔ ¬ T.PrimLt y x := by
  constructor
  · intro h h'
    exact T.primLt_asymm h h'
  · intro h
    rcases T.primLt_or_primLt_of_ne hxy with h' | h'
    · exact h'
    · exact absurd h' h

/-- Positions of a set of vertices. -/
theorem card_primPos_lt (m : ℕ) (hm : m ≤ Fintype.card V) :
    (Finset.univ.filter (fun v : V => T.primPos v < m)).card = m := by
  classical
  have himage : (Finset.univ.filter (fun v : V => T.primPos v < m)).image T.primPos =
      Finset.range m := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hj
      refine ⟨T.primVertex ⟨j, lt_of_lt_of_le hj hm⟩, ?_, T.primPos_primVertex _⟩
      rw [T.primPos_primVertex]
      exact hj
  calc (Finset.univ.filter (fun v : V => T.primPos v < m)).card
      = ((Finset.univ.filter (fun v : V => T.primPos v < m)).image T.primPos).card :=
        (Finset.card_image_of_injective _ T.primPos_injective).symm
    _ = (Finset.range m).card := by rw [himage]
    _ = m := Finset.card_range m

/-- A lexicographic initial segment of size `m ≤ card V` is exactly the first `m` positions. -/
theorem lexInitial_eq_primPos_lt {S : Finset V} {m : ℕ} (hinit : T.LexInitial S)
    (hcard : S.card = m) (hm : m ≤ Fintype.card V) :
    S = Finset.univ.filter (fun v : V => T.primPos v < m) := by
  classical
  let f : ℕ → V := fun j =>
    if hj : j < Fintype.card V then T.primVertex ⟨j, hj⟩ else T.root
  have hf_pos : ∀ j < Fintype.card V, T.primPos (f j) = j := by
    intro j hj
    simp [f, hj, T.primPos_primVertex]
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    by_contra hnot
    have hmv : m ≤ T.primPos v := by omega
    let J := Finset.range m
    have hJ_sub : J.image f ⊆ S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      have hjm : j < m := Finset.mem_range.mp hj
      have hfpos : T.primPos (f j) = j := hf_pos j (lt_of_lt_of_le hjm hm)
      have hwv : T.PrimLt (f j) v := by
        rw [PrimLt, hfpos]
        omega
      exact hinit ((T.primLt_iff_lexLt (f j) v).mp hwv) hv
    have hJ_inj : Set.InjOn f (J : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < m := Finset.mem_range.mp ha
      have hb' : b < m := Finset.mem_range.mp hb
      have hpa := hf_pos a (lt_of_lt_of_le ha' hm)
      have hpb := hf_pos b (lt_of_lt_of_le hb' hm)
      rw [hab] at hpa
      omega
    have hJ_card : (J.image f).card = m := by
      rw [Finset.card_image_of_injOn hJ_inj, Finset.card_range]
    have hv_not : v ∉ J.image f := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
      have hjm : j < m := Finset.mem_range.mp hj
      have hfpos : T.primPos (f j) = j := hf_pos j (lt_of_lt_of_le hjm hm)
      rw [← hEq] at hmv
      omega
    have h_insert_sub : insert v (J.image f) ⊆ S := by
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hv
      · exact hJ_sub hw
    have hle := Finset.card_le_card h_insert_sub
    rw [Finset.card_insert_of_notMem hv_not, hJ_card, hcard] at hle
    omega
  · intro hv
    by_contra hnotS
    have hlt : ∀ w ∈ S, T.primPos w < T.primPos v := by
      intro w hw
      have hwv : T.lexLt w v := T.lexLt_of_mem_of_notMem hinit hw hnotS
      exact (T.primLt_iff_lexLt w v).mpr hwv
    have hsub : S ⊆ Finset.univ.filter (fun w : V => T.primPos w < T.primPos v) := by
      intro w hw
      simp [hlt w hw]
    have hle := Finset.card_le_card hsub
    rw [hcard, T.card_primPos_lt _ (Nat.le_of_lt (T.primPos_lt_card v))] at hle
    omega

/-! ### Explored sets by position -/

theorem explored_eq_primPos_lt (n : ℕ) (hn : n + 1 ≤ Fintype.card V) :
    T.explored n = Finset.univ.filter (fun v : V => T.primPos v < n + 1) := by
  apply T.lexInitial_eq_primPos_lt (T.explored_lexInitial n)
  · rw [T.explored_card]
    exact Nat.min_eq_left hn
  · exact hn

/-! ### Child counts and the Prim walk -/

/-- The children of `v`: nonroot vertices whose parent is `v`. -/
noncomputable def childFinset (v : V) : Finset V :=
  Finset.univ.filter (fun c : V => c ≠ T.root ∧ T.parent c = v)

/-- The number of children of `v`. -/
noncomputable def childCount (v : V) : ℕ := (T.childFinset v).card

theorem mem_childFinset_iff {v c : V} :
    c ∈ T.childFinset v ↔ c ≠ T.root ∧ T.parent c = v := by
  simp [childFinset]

/-- The sum of all child counts is `card V - 1`. -/
theorem sum_childCount :
    ∑ v : V, T.childCount v = Fintype.card V - 1 := by
  classical
  have hsum : ∑ j : V, (Finset.univ.filter (fun c : V => c ≠ T.root ∧ T.parent c = j)).card
      = (Finset.univ.filter (fun c : V => c ≠ T.root)).card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter (fun c : V => c ≠ T.root)) (Finset.univ : Finset V) T.parent
    have hR : ∀ j : V,
        ((Finset.univ.filter (fun c : V => c ≠ T.root)).filter
          (fun i => T.parent i = j)).card
          = (Finset.univ.filter (fun c : V => c ≠ T.root ∧ T.parent c = j)).card := by
      intro j
      congr 1
      ext c
      simp
    rw [Finset.sum_congr rfl (fun j _ => hR j)] at h
    have hR2 : ((Finset.univ.filter (fun c : V => c ≠ T.root)).filter
          (fun i => T.parent i ∈ (Finset.univ : Finset V))).card
        = (Finset.univ.filter (fun c : V => c ≠ T.root)).card := by
      congr 1
      ext c
      simp
    rwa [hR2] at h
  calc ∑ v : V, T.childCount v
      = ∑ j : V, (Finset.univ.filter (fun c : V => c ≠ T.root ∧ T.parent c = j)).card := rfl
    _ = (Finset.univ.filter (fun c : V => c ≠ T.root)).card := hsum
    _ = Fintype.card V - 1 := by
      have herase : Finset.univ.filter (fun c : V => c ≠ T.root) =
          (Finset.univ : Finset V).erase T.root := by
        ext c
        simp
      rw [herase, Finset.card_erase_of_mem (Finset.mem_univ T.root), Finset.card_univ]

/-- The pre-visit Prim walk `W(k) = ∑_{j<k} (K_j - 1)`. -/
noncomputable def primWalk (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k,
    if h : j < Fintype.card V then ((T.childCount (T.primVertex ⟨j, h⟩) : ℤ) - 1) else 0

theorem primWalk_zero : T.primWalk 0 = 0 := by
  simp [primWalk]

theorem primWalk_succ {k : ℕ} (hk : k < Fintype.card V) :
    T.primWalk (k + 1) =
      T.primWalk k + ((T.childCount (T.primVertex ⟨k, hk⟩) : ℤ) - 1) := by
  simp [primWalk, Finset.sum_range_succ, hk]

theorem primWalk_card : T.primWalk (Fintype.card V) = -1 := by
  have hsumFin : T.primWalk (Fintype.card V) =
      ∑ i : Fin (Fintype.card V), ((T.childCount (T.primVertex i) : ℤ) - 1) := by
    unfold primWalk
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      if h : j < Fintype.card V then ((T.childCount (T.primVertex ⟨j, h⟩) : ℤ) - 1) else 0)]
    apply Finset.sum_congr rfl
    intro i _
    exact dite_eq_left i.2
  rw [hsumFin]
  have hsum_equiv : ∑ i : Fin (Fintype.card V), (T.childCount (T.primVertex i) : ℤ) =
      ∑ v : V, (T.childCount v : ℤ) :=
    T.primEquiv.sum_comp (fun v : V => (T.childCount v : ℤ))
  rw [Finset.sum_sub_distrib, hsum_equiv]
  have hones : ∑ _i : Fin (Fintype.card V), (1 : ℤ) = (Fintype.card V : ℤ) := by
    simp
  rw [hones]
  have hsum_nat : (∑ v : V, (T.childCount v : ℤ)) = ((Fintype.card V - 1 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, T.sum_childCount]
  rw [hsum_nat]
  have hNpos : 0 < Fintype.card V := T.card_pos
  omega

/-! ### The frontier before position `k` -/

/-- The frontier immediately before visiting position `k`: the root at `k = 0`, and the greedy
frontier after `k` vertices have been explored for `k ≥ 1`. -/
noncomputable def frontierBefore (k : ℕ) : Finset V :=
  if k = 0 then {T.root} else T.frontier (T.explored (k - 1))

theorem frontierBefore_zero : T.frontierBefore 0 = {T.root} := by
  simp [frontierBefore]

theorem mem_frontierBefore_iff {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card V) {v : V} :
    v ∈ T.frontierBefore k ↔
      T.primPos (T.parent v) < k ∧ k ≤ T.primPos v := by
  have hk0 : k ≠ 0 := by omega
  rw [frontierBefore, ite_eq_right hk0]
  have hexp : T.explored (k - 1) =
      Finset.univ.filter (fun w : V => T.primPos w < (k - 1) + 1) :=
    T.explored_eq_primPos_lt (k - 1) (by omega)
  rw [T.mem_frontier_iff, hexp]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub : (k - 1) + 1 = k := by omega
  rw [hsub]
  constructor
  · rintro ⟨hnot, hpar⟩
    exact ⟨hpar, by omega⟩
  · rintro ⟨hpar, hge⟩
    exact ⟨by omega, hpar⟩

/-- **Frontier-size formula.** Before visiting position `k`, the frontier has `W(k) + 1` elements. -/
theorem frontierBefore_card (k : ℕ) (hk : k ≤ Fintype.card V) :
    ((T.frontierBefore k).card : ℤ) = T.primWalk k + 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [frontierBefore_zero, primWalk_zero]
  · have hk1 : 1 ≤ k := by omega
    let S := T.explored (k - 1)
    have hS : S = Finset.univ.filter (fun v : V => T.primPos v < k) := by
      have h := T.explored_eq_primPos_lt (k - 1) (by omega)
      simpa [S, Nat.sub_add_cancel hk1] using h
    have hScard : S.card = k := by
      rw [hS, T.card_primPos_lt k hk]
    have hrootS : T.root ∈ S := T.root_mem_explored (k - 1)
    have hfb : T.frontierBefore k = T.frontier S := by
      simp [frontierBefore, hk0, S]
    let U := Finset.univ.filter (fun c : V => c ≠ T.root ∧ T.parent c ∈ S)
    have hU_split : U = S.erase T.root ∪ T.frontier S := by
      ext c
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase]
      constructor
      · rintro ⟨hcne, hparS⟩
        by_cases hcS : c ∈ S
        · exact Or.inl ⟨hcne, hcS⟩
        · exact Or.inr (T.mem_frontier_iff.mpr ⟨hcS, hparS⟩)
      · rintro (⟨hcne, hcS⟩ | hfront)
        · have hlt : T.primPos (T.parent c) < T.primPos c := T.primLt_parent hcne
          have hcSk : T.primPos c < k := by
            rw [hS] at hcS
            simpa using hcS
          refine ⟨hcne, ?_⟩
          rw [hS]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_trans hlt hcSk
        · have hfront' := T.mem_frontier_iff.mp hfront
          refine ⟨?_, hfront'.2⟩
          intro hcroot
          exact hfront'.1 (hcroot ▸ hrootS)
    have hdisj : Disjoint (S.erase T.root) (T.frontier S) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (T.mem_frontier_iff.mp hc2).1 (Finset.mem_of_mem_erase hc1)
    have hUcard : U.card = (S.erase T.root).card + (T.frontier S).card := by
      rw [hU_split, Finset.card_union_of_disjoint hdisj]
    have herase_card : (S.erase T.root).card = k - 1 := by
      rw [Finset.card_erase_of_mem hrootS, hScard]
    have hU_sum : (U.card : ℤ) = ∑ y ∈ S, (T.childCount y : ℤ) := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ.filter (fun c : V => c ≠ T.root)) S T.parent
      have hR : ∀ j ∈ S,
          ((Finset.univ.filter (fun c : V => c ≠ T.root)).filter
            (fun i => T.parent i = j)).card = T.childCount j := by
        intro j _
        congr 1
        ext c
        simp [childFinset]
      rw [Finset.sum_congr rfl hR] at h
      have hR2 : ((Finset.univ.filter (fun c : V => c ≠ T.root)).filter
          (fun i => T.parent i ∈ S)).card = U.card := by
        congr 1
        ext c
        simp [U]
      rw [hR2] at h
      rw [← h, Nat.cast_sum]
    let g : ℕ → ℤ := fun j =>
      if hj : j < Fintype.card V then (T.childCount (T.primVertex ⟨j, hj⟩) : ℤ) else 0
    have hsum_prim : ∑ y ∈ S, (T.childCount y : ℤ) = ∑ j ∈ Finset.range k, g j := by
      refine Finset.sum_bij (fun y _ => T.primPos y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [hS] at hy
        simpa using hy
      · intro y1 _ y2 _ h
        exact T.primPos_injective h
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        refine ⟨T.primVertex ⟨j, lt_of_lt_of_le hjk hk⟩, ?_, T.primPos_primVertex _⟩
        rw [hS]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [T.primPos_primVertex] using hjk
      · intro y _
        simp only [g]
        have hlt : T.primPos y < Fintype.card V := T.primPos_lt_card y
        rw [dite_eq_left hlt]
        rw [T.primVertex_primPos y]
    have hW_split : T.primWalk k = ∑ j ∈ Finset.range k, (g j - 1) := by
      unfold primWalk
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hlt : j < Fintype.card V := lt_of_lt_of_le hjk hk
      simp [g, hlt]
    have hW : T.primWalk k = (∑ j ∈ Finset.range k, g j) - (k : ℤ) := by
      rw [hW_split, Finset.sum_sub_distrib]
      simp
    have hUcardZ : (U.card : ℤ) = ((k - 1 : ℕ) : ℤ) + ((T.frontier S).card : ℤ) := by
      rw [hUcard, herase_card, Nat.cast_add]
    have hk_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub hk1]
      simp
    have hfront : ((T.frontier S).card : ℤ) = (U.card : ℤ) - ((k - 1 : ℕ) : ℤ) := by
      rw [hUcardZ]
      ring
    rw [hfb, hfront, hU_sum, hsum_prim, hW, hk_sub]
    ring

/-! ### Prim intervals -/

/-- The vertices whose Prim positions lie in `[l, r)`. -/
noncomputable def primInterval (l r : ℕ) : Finset V :=
  Finset.univ.filter (fun v : V => l ≤ T.primPos v ∧ T.primPos v < r)

theorem mem_primInterval_iff {l r : ℕ} {v : V} :
    v ∈ T.primInterval l r ↔ l ≤ T.primPos v ∧ T.primPos v < r := by
  simp [primInterval]

theorem primInterval_eq_filter {l r : ℕ} :
    T.primInterval l r = Finset.univ.filter (fun v : V => l ≤ T.primPos v ∧ T.primPos v < r) :=
  rfl

/-! ### Threshold components are contiguous Prim intervals -/

/-- The threshold-`s` component of `x`: vertices reachable from `x` through edges of clock `> s`. -/
noncomputable def thresholdComponent (s : ℝ) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w : V => T.ThresholdReach s x w)

theorem mem_thresholdComponent_iff {s : ℝ} {x w : V} :
    w ∈ T.thresholdComponent s x ↔ T.ThresholdReach s x w := by
  simp [thresholdComponent]

theorem self_mem_thresholdComponent (s : ℝ) (x : V) :
    x ∈ T.thresholdComponent s x := by
  simp [thresholdComponent, T.thresholdReach_refl s x]

theorem thresholdComponent_nonempty (s : ℝ) (x : V) :
    (T.thresholdComponent s x).Nonempty :=
  ⟨x, T.self_mem_thresholdComponent s x⟩

/-- The first Prim position of the threshold-`s` component of `x`. -/
noncomputable def thresholdStart (s : ℝ) (x : V) : ℕ :=
  ((T.thresholdComponent s x).image T.primPos).min'
    ⟨T.primPos x, Finset.mem_image.mpr ⟨x, T.self_mem_thresholdComponent s x, rfl⟩⟩

theorem thresholdStart_mem_image (s : ℝ) (x : V) :
    T.thresholdStart s x ∈ (T.thresholdComponent s x).image T.primPos :=
  Finset.min'_mem _ _

theorem thresholdStart_le_primPos {s : ℝ} {x w : V}
    (hw : w ∈ T.thresholdComponent s x) :
    T.thresholdStart s x ≤ T.primPos w :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)

theorem thresholdStart_le_primPos_self (s : ℝ) (x : V) :
    T.thresholdStart s x ≤ T.primPos x :=
  T.thresholdStart_le_primPos (T.self_mem_thresholdComponent s x)

/-- **Item (a).** The threshold-`s` component of `x` occupies exactly the Prim positions
`[l, l + |C_s(x)|)`. -/
theorem thresholdComponent_eq_primInterval (s : ℝ) (x : V) :
    T.thresholdComponent s x =
      T.primInterval (T.thresholdStart s x)
        (T.thresholdStart s x + (T.thresholdComponent s x).card) := by
  classical
  let C := T.thresholdComponent s x
  let l := T.thresholdStart s x
  let P := C.image T.primPos
  have hPne : P.Nonempty := (T.thresholdComponent_nonempty s x).image _
  have hxP : T.primPos x ∈ P :=
    Finset.mem_image.mpr ⟨x, T.self_mem_thresholdComponent s x, rfl⟩
  have hlP : l ∈ P := Finset.min'_mem _ _
  have hmin : ∀ q ∈ P, l ≤ q := fun q hq => Finset.min'_le _ _ hq
  have hmin_le_x : l ≤ T.primPos x := hmin _ hxP
  let r := P.max' hPne
  have hrP : r ∈ P := Finset.max'_mem _ _
  have hx_le_max : T.primPos x ≤ r := Finset.le_max' _ _ hxP
  have hl_le_r : l ≤ r := le_trans hmin_le_x hx_le_max
  have hP_eq_Icc : P = Finset.Icc l r := by
    ext q
    rw [Finset.mem_Icc]
    constructor
    · intro hq
      exact ⟨hmin q hq, Finset.le_max' _ _ hq⟩
    · intro hq
      obtain ⟨wl, hwlC, hwlpos⟩ := Finset.mem_image.mp hlP
      obtain ⟨wr, hwrC, hwrpos⟩ := Finset.mem_image.mp hrP
      have hqN : q < Fintype.card V := by
        calc q ≤ r := hq.2
          _ = T.primPos wr := hwrpos.symm
          _ < Fintype.card V := T.primPos_lt_card wr
      let v := T.primVertex ⟨q, hqN⟩
      have hvpos : T.primPos v = q := T.primPos_primVertex _
      have hwlThr : T.ThresholdReach s x wl := T.mem_thresholdComponent_iff.mp hwlC
      have hwrThr : T.ThresholdReach s x wr := T.mem_thresholdComponent_iff.mp hwrC
      have hreach : T.ThresholdReach s x v := by
        by_cases hqle : q ≤ T.primPos x
        · refine T.thresholdReach_of_primPos_between s ?_ ?_ hwlThr (T.thresholdReach_refl s x)
          · rw [hwlpos, hvpos]
            exact hq.1
          · rw [hvpos]
            exact hqle
        · have hqge : T.primPos x ≤ q := le_of_not_ge hqle
          refine T.thresholdReach_of_primPos_between s ?_ ?_ (T.thresholdReach_refl s x) hwrThr
          · rw [hvpos]
            exact hqge
          · rw [hvpos, hwrpos]
            exact hq.2
      have hvC : v ∈ C := T.mem_thresholdComponent_iff.mpr hreach
      exact Finset.mem_image.mpr ⟨v, hvC, hvpos⟩
  have hPcard : P.card = C.card := Finset.card_image_of_injective _ T.primPos_injective
  have hIcc_card : (Finset.Icc l r).card = r + 1 - l := by
    rw [Nat.card_Icc]
  have hcard_eq : r + 1 = l + C.card := by
    have h := hPcard
    rw [hP_eq_Icc, hIcc_card] at h
    omega
  have hmem_iff : ∀ q : ℕ, q ∈ P ↔ l ≤ q ∧ q < l + C.card := by
    intro q
    rw [hP_eq_Icc]
    simp only [Finset.mem_Icc]
    omega
  ext w
  rw [mem_thresholdComponent_iff, mem_primInterval_iff]
  constructor
  · intro hw
    have hwC : w ∈ C := by
      rw [mem_thresholdComponent_iff]
      exact hw
    have hmem : T.primPos w ∈ P := Finset.mem_image.mpr ⟨w, hwC, rfl⟩
    exact (hmem_iff (T.primPos w)).mp hmem
  · intro hq
    have hmem : T.primPos w ∈ P := (hmem_iff (T.primPos w)).mpr hq
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hupos⟩
    have huw : u = w := T.primPos_injective hupos
    rw [← huw]
    exact T.mem_thresholdComponent_iff.mp hu

theorem thresholdStart_mem_primInterval (s : ℝ) (x : V) :
    T.thresholdStart s x ≤ T.primPos x ∧
      T.primPos x < T.thresholdStart s x + (T.thresholdComponent s x).card := by
  have hmem : x ∈ T.primInterval (T.thresholdStart s x)
      (T.thresholdStart s x + (T.thresholdComponent s x).card) := by
    rw [← T.thresholdComponent_eq_primInterval]
    exact T.self_mem_thresholdComponent s x
  exact T.mem_primInterval_iff.mp hmem

/-! ### Preceding sets are suffixes of the predecessors -/

/-- The set `I_s(x) = {y <_P x : s < t_{yx}}` of predecessors of `x` separated after time `s`. -/
noncomputable def precedingSet (x : V) (s : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun y : V => T.PrimLt y x ∧ s < T.pathMin y x)

theorem mem_precedingSet_iff {x : V} {s : ℝ} {y : V} :
    y ∈ T.precedingSet x s ↔ T.PrimLt y x ∧ s < T.pathMin y x := by
  simp [precedingSet]

/-- The strict Prim predecessors of `x`. -/
noncomputable def predecessorSet (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y : V => T.PrimLt y x)

theorem mem_predecessorSet_iff {x y : V} :
    y ∈ T.predecessorSet x ↔ T.PrimLt y x := by
  simp [predecessorSet]

theorem precedingSet_subset_predecessors (x : V) (s : ℝ) :
    T.precedingSet x s ⊆ T.predecessorSet x := by
  intro y hy
  rw [mem_predecessorSet_iff]
  exact (T.mem_precedingSet_iff.mp hy).1

theorem precedingSet_mono {x : V} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    T.precedingSet x s₂ ⊆ T.precedingSet x s₁ := by
  intro y hy
  rw [mem_precedingSet_iff] at hy ⊢
  exact ⟨hy.1, lt_of_le_of_lt h hy.2⟩

theorem firstCut_parent_self {x : V} (hx : x ≠ T.root) :
    T.firstCut (T.parent x) x = x := by
  have hne : T.parent x ≠ x := T.parent_ne_self x hx
  have hmem := T.firstCut_mem hne
  have hdiff : T.pathEdges (T.parent x) ∆ T.pathEdges x = {x} := by
    rw [symmDiff_comm, T.pathEdges_child_diff_parent hx]
  rw [hdiff] at hmem
  simpa using hmem

theorem pathMin_parent_self {x : V} (hx : x ≠ T.root) :
    T.pathMin (T.parent x) x = T.clock x := by
  simp [pathMin, T.firstCut_parent_self hx]

theorem pathMin_pos {x y : V} (hyx : T.PrimLt y x) : 0 < T.pathMin y x := by
  have hyxne : y ≠ x := fun h => T.primLt_irrefl x (h ▸ hyx)
  have hmem : T.firstCut y x ∈ T.pathEdges y ∆ T.pathEdges x := T.firstCut_mem hyxne
  have hne_root : T.firstCut y x ≠ T.root := by
    intro h
    rw [h] at hmem
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact T.root_notMem_pathEdges y h1
    · exact T.root_notMem_pathEdges x h2
  exact T.clock_pos _ hne_root

theorem precedingSet_upward {x y z : V} {s : ℝ}
    (hy : y ∈ T.precedingSet x s) (hyz : T.PrimLt y z) (hzx : T.PrimLt z x) :
    z ∈ T.precedingSet x s := by
  rw [mem_precedingSet_iff] at hy ⊢
  exact ⟨hzx, lt_of_lt_of_le hy.2 (T.pathMin_mono_of_primLt hyz hzx)⟩

/-- **Item (b).** `I_s(x)` is a suffix of the predecessors of `x`: a contiguous Prim interval
ending just before `x`. -/
theorem precedingSet_eq_primInterval (x : V) (s : ℝ) :
    T.precedingSet x s =
      T.primInterval (T.primPos x - (T.precedingSet x s).card) (T.primPos x) := by
  classical
  let S := T.precedingSet x s
  let k := T.primPos x
  let m := S.card
  let P := S.image T.primPos
  have hPcard : P.card = m := Finset.card_image_of_injective _ T.primPos_injective
  have hPsub : P ⊆ Finset.range k := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
    rw [Finset.mem_range]
    exact (T.mem_precedingSet_iff.mp hy).1
  by_cases hm0 : m = 0
  · have hPempty : P = ∅ := Finset.card_eq_zero.mp (hPcard.trans hm0)
    have hSempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hmem : T.primPos y ∈ P := Finset.mem_image.mpr ⟨y, hy, rfl⟩
      rw [hPempty] at hmem
      exact Finset.notMem_empty _ hmem
    ext y
    have hSe : T.precedingSet x s = ∅ := hSempty
    rw [hSe]
    simp only [Finset.notMem_empty, false_iff, Finset.card_empty, Nat.sub_zero]
    rw [T.mem_primInterval_iff]
    omega
  · have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    let p := P.min' hPne
    have hpP : p ∈ P := Finset.min'_mem _ _
    have hp_le : ∀ q ∈ P, p ≤ q := fun q hq => Finset.min'_le _ _ hq
    have hp_le_k : p ≤ k := by
      rcases Finset.mem_image.mp hpP with ⟨y, hy, hyp⟩
      rw [← hyp]
      exact le_of_lt (T.mem_precedingSet_iff.mp hy).1
    have hup : ∀ q, p < q → q < k → q ∈ P := by
      intro q hpq hqk
      rcases Finset.mem_image.mp hpP with ⟨y, hy, hpy⟩
      have hqN : q < Fintype.card V :=
        lt_of_lt_of_le hqk (Nat.le_of_lt (T.primPos_lt_card x))
      let z := T.primVertex ⟨q, hqN⟩
      have hzpos : T.primPos z = q := T.primPos_primVertex _
      have hyz : T.PrimLt y z := by
        rw [PrimLt, hzpos]
        omega
      have hzx : T.PrimLt z x := by
        rw [PrimLt, hzpos]
        exact hqk
      have hyS : y ∈ T.precedingSet x s := hy
      have hzS : z ∈ S := T.precedingSet_upward hyS hyz hzx
      exact Finset.mem_image.mpr ⟨z, hzS, hzpos⟩
    have hP_eq_Ico_p : P = Finset.Ico p k := by
      apply Finset.Subset.antisymm
      · intro q hq
        rw [Finset.mem_Ico]
        exact ⟨hp_le q hq, Finset.mem_range.mp (hPsub hq)⟩
      · intro q hq
        rw [Finset.mem_Ico] at hq
        rcases eq_or_lt_of_le hq.1 with rfl | hlt
        · exact hpP
        · exact hup q hlt hq.2
    have hp_eq : p = k - m := by
      have hcard := hPcard
      rw [hP_eq_Ico_p, Nat.card_Ico] at hcard
      omega
    have hP_eq : P = Finset.Ico (k - m) k := by
      rw [← hp_eq]
      exact hP_eq_Ico_p
    ext y
    rw [mem_precedingSet_iff]
    simp only [primInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hyS : y ∈ S := T.mem_precedingSet_iff.mpr hy
      have hmem : T.primPos y ∈ P := Finset.mem_image.mpr ⟨y, hyS, rfl⟩
      rw [hP_eq, Finset.mem_Ico] at hmem
      exact hmem
    · rintro ⟨hlo, hhi⟩
      have hmem : T.primPos y ∈ P := by
        rw [hP_eq, Finset.mem_Ico]
        exact ⟨hlo, hhi⟩
      rcases Finset.mem_image.mp hmem with ⟨u, hu, hupos⟩
      have huy : u = y := T.primPos_injective hupos
      rw [← huy]
      exact T.mem_precedingSet_iff.mp hu

/-! ### Pending children and the first cut -/

theorem firstCut_mem_pathEdges_of_primLt {x y : V} (hyx : T.PrimLt y x) :
    T.firstCut x y ∈ T.pathEdges x := by
  rw [T.firstCut_symm]
  exact (T.primLt_iff_lexLt y x).mp hyx

theorem pathEdges_child_symmDiff {c y x : V} (hc : c ≠ T.root) (hpc : T.parent c = y)
    (hcx : c ∉ T.pathEdges x) :
    T.pathEdges c ∆ T.pathEdges x = (T.pathEdges y ∆ T.pathEdges x) ∪ {c} := by
  rw [← hpc, T.pathEdges_parent hc]
  ext e
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  by_cases hec : e = c
  · subst hec
    simp [hcx]
  · simp [hec]

/-- **Item (d).** A pending child of `y <_P x` whose edge clock is strictly smaller than
`t_{yx}` is explored after `x`. -/
theorem primLt_of_child_clock_lt_pathMin {x y c : V}
    (hyx : T.PrimLt y x) (hc : c ≠ T.root) (hpc : T.parent c = y)
    (hlt : T.clock c < T.pathMin y x) : T.PrimLt x c := by
  have hyxne : y ≠ x := fun h => T.primLt_irrefl x (h ▸ hyx)
  have hcnotCy : c ∉ T.pathEdges y := by
    rw [← hpc]
    exact T.self_notMem_pathEdges_parent hc
  have hcnotCx : c ∉ T.pathEdges x := by
    intro hcCx
    have hmem : c ∈ T.pathEdges y ∆ T.pathEdges x := by
      rw [Finset.mem_symmDiff]
      exact Or.inr ⟨hcCx, hcnotCy⟩
    have hle := T.clock_firstCut_le hyxne hmem
    simp only [pathMin] at hlt
    exact (not_lt_of_ge hle) hlt
  have hcx : c ≠ x := by
    intro h
    rw [← h] at hcnotCx
    exact hcnotCx (T.mem_pathEdges_self hc)
  have hdiff : T.pathEdges c ∆ T.pathEdges x =
      (T.pathEdges y ∆ T.pathEdges x) ∪ {c} :=
    T.pathEdges_child_symmDiff hc hpc hcnotCx
  have hc_diff : c ∈ T.pathEdges c ∆ T.pathEdges x := by
    rw [hdiff]
    simp
  have hmin : ∀ f ∈ T.pathEdges c ∆ T.pathEdges x, T.clock c ≤ T.clock f := by
    intro f hf
    rw [hdiff] at hf
    rcases Finset.mem_union.mp hf with hf' | hf'
    · have he : T.firstCut y x ∈ T.pathEdges y ∆ T.pathEdges x := T.firstCut_mem hyxne
      have hle := T.clock_firstCut_le hyxne hf'
      exact le_of_lt (lt_of_lt_of_le hlt hle)
    · simp [Finset.mem_singleton.mp hf']
  have hfc : T.firstCut c x = c :=
    (T.eq_firstCut_of_mem_of_clock_le hcx hc_diff (hmin _ (T.firstCut_mem hcx))).symm
  have hfc' : T.firstCut x c = c := by
    rw [T.firstCut_symm]
    exact hfc
  have hnot : ¬ T.PrimLt c x := by
    intro hprim
    have hmem := (prim_lt_iff_first_cut T x c hcx.symm).mp hprim
    rw [hfc'] at hmem
    exact hcnotCx hmem
  exact (T.primLt_iff_not_primLt_of_ne hcx.symm).mpr hnot

/-- The converse comparison: a child of `y <_P x` with edge clock strictly larger than `t_{yx}`
is explored before `x`. -/
theorem primLt_of_pathMin_lt_clock_of_child {x y c : V}
    (hyx : T.PrimLt y x) (hc : c ≠ T.root) (hpc : T.parent c = y) (hcx : c ≠ x)
    (hlt : T.pathMin y x < T.clock c) : T.PrimLt c x := by
  by_cases hcCx : c ∈ T.pathEdges x
  · have hanc : T.IsAncestor c x := (T.mem_pathEdges_iff.mp hcCx).2
    exact T.primLt_of_isAncestor_of_ne hanc hcx
  · have hyxne : y ≠ x := fun h => T.primLt_irrefl x (h ▸ hyx)
    have hcnotCy : c ∉ T.pathEdges y := by
      rw [← hpc]
      exact T.self_notMem_pathEdges_parent hc
    have hdiff : T.pathEdges c ∆ T.pathEdges x =
        (T.pathEdges y ∆ T.pathEdges x) ∪ {c} :=
      T.pathEdges_child_symmDiff hc hpc hcCx
    let e := T.firstCut y x
    have he_diff : e ∈ T.pathEdges y ∆ T.pathEdges x := T.firstCut_mem hyxne
    have he_c_diff : e ∈ T.pathEdges c ∆ T.pathEdges x := by
      rw [hdiff]
      exact Finset.mem_union.mpr (Or.inl he_diff)
    have hmin : ∀ f ∈ T.pathEdges c ∆ T.pathEdges x, T.clock e ≤ T.clock f := by
      intro f hf
      rw [hdiff] at hf
      rcases Finset.mem_union.mp hf with hf' | hf'
      · exact T.clock_firstCut_le hyxne hf'
      · have hfc : f = c := Finset.mem_singleton.mp hf'
        subst hfc
        exact le_of_lt hlt
    have he_eq : e = T.firstCut c x :=
      T.eq_firstCut_of_mem_of_clock_le hcx he_c_diff (hmin _ (T.firstCut_mem hcx))
    have hfc : T.firstCut c x = e := he_eq.symm
    have hfc' : T.firstCut x c = e := by
      rw [T.firstCut_symm]
      exact hfc
    have he_Cx : e ∈ T.pathEdges x := by
      simpa [e, T.firstCut_symm] using T.firstCut_mem_pathEdges_of_primLt hyx
    rw [← hfc'] at he_Cx
    exact (prim_lt_iff_first_cut T x c hcx.symm).mpr he_Cx

/-! ### Child-edge counts and the J4 discrepancy -/

/-- The number `L_N(I, t)` of child edges with parent in `I` and clock at most `t`. -/
noncomputable def childEdgeCount (I : Finset V) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun c : V =>
    c ≠ T.root ∧ T.parent c ∈ I ∧ T.clock c ≤ t)).card

/-- Nonroot vertices with parent in `I` whose edge clock lies in `(t₁, t₂]`. -/
noncomputable def binChildren (I : Finset V) (t₁ t₂ : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun c : V =>
    c ≠ T.root ∧ T.parent c ∈ I ∧ t₁ < T.clock c ∧ T.clock c ≤ t₂)

theorem mem_binChildren_iff {I : Finset V} {t₁ t₂ : ℝ} {c : V} :
    c ∈ T.binChildren I t₁ t₂ ↔
      c ≠ T.root ∧ T.parent c ∈ I ∧ t₁ < T.clock c ∧ T.clock c ≤ t₂ := by
  simp [binChildren]

theorem childEdgeCount_mono (I : Finset V) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    T.childEdgeCount I t₁ ≤ T.childEdgeCount I t₂ := by
  classical
  unfold childEdgeCount
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨hc.1, hc.2.1, le_trans hc.2.2 h⟩

theorem childEdgeCount_sub_eq_card_binChildren (I : Finset V) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    T.childEdgeCount I t₂ - T.childEdgeCount I t₁ = (T.binChildren I t₁ t₂).card := by
  classical
  unfold childEdgeCount binChildren
  set A := Finset.univ.filter (fun c : V =>
    c ≠ T.root ∧ T.parent c ∈ I ∧ T.clock c ≤ t₂)
  set B := Finset.univ.filter (fun c : V =>
    c ≠ T.root ∧ T.parent c ∈ I ∧ T.clock c ≤ t₁)
  have hBA : B ⊆ A := by
    intro c hc
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hc.1, hc.2.1, le_trans hc.2.2 h⟩
  rw [← Finset.card_sdiff_of_subset hBA]
  congr 1
  ext c
  simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hcne, hpar, hle2⟩, hnot⟩
    refine ⟨hcne, hpar, ?_, hle2⟩
    by_contra hle
    exact hnot ⟨hcne, hpar, le_of_not_gt hle⟩
  · rintro ⟨hcne, hpar, hgt, hle2⟩
    exact ⟨⟨hcne, hpar, hle2⟩, fun hB => (not_le_of_gt hgt) hB.2.2⟩

/-- The normalized deviation of a single grid/interval entry in `D_N(G)`. -/
noncomputable def gridVal (t : ℕ → ℝ) {q : ℕ}
    (idx : Fin (q + 1) × Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1)) : ℝ :=
  |(T.childEdgeCount (T.primInterval idx.2.1.1 idx.2.2.1) (t idx.1.1) : ℝ) /
      Real.sqrt (Fintype.card V)
    - t idx.1.1 * ((T.primInterval idx.2.1.1 idx.2.2.1).card : ℝ) /
      (Fintype.card V : ℝ)|

/-- The deterministic discrepancy term `D_N(G)` (the quantity J4 bounds). -/
noncomputable def gridD (t : ℕ → ℝ) (q : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (T.gridVal t (q := q))

theorem abs_childEdgeCount_sub_le_gridD {t : ℕ → ℝ} {q j l r : ℕ}
    (hj : j ≤ q) (hl : l ≤ Fintype.card V) (hr : r ≤ Fintype.card V) :
    |(T.childEdgeCount (T.primInterval l r) (t j) : ℝ) / Real.sqrt (Fintype.card V)
      - t j * ((T.primInterval l r).card : ℝ) / (Fintype.card V : ℝ)| ≤ T.gridD t q := by
  let idx : Fin (q + 1) × Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1) :=
    (⟨j, Nat.lt_succ_of_le hj⟩, ⟨l, Nat.lt_succ_of_le hl⟩, ⟨r, Nat.lt_succ_of_le hr⟩)
  have hle : T.gridVal t (q := q) idx ≤ T.gridD t q :=
    Finset.le_sup' (s := Finset.univ) (f := T.gridVal t (q := q)) (Finset.mem_univ idx)
  simpa [gridVal, idx] using hle

/-! ### Walk oscillation `ω_N` -/

/-- The oscillation `ω_N(a)` of the normalized Prim walk over index increments at most `N a`. -/
noncomputable def walkOsc (a : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1) =>
      if |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card V : ℝ) * a then
        |(T.primWalk p.1.1 : ℝ) - (T.primWalk p.2.1 : ℝ)| / Real.sqrt (Fintype.card V)
      else 0)

theorem abs_primWalk_sub_le_walkOsc {a : ℝ} {k l : ℕ} (hk : k ≤ Fintype.card V)
    (hl : l ≤ Fintype.card V)
    (hkl : |(k : ℝ) - (l : ℝ)| ≤ (Fintype.card V : ℝ) * a) :
    |(T.primWalk k : ℝ) - (T.primWalk l : ℝ)| / Real.sqrt (Fintype.card V) ≤ T.walkOsc a := by
  let idx : Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1) :=
    (⟨k, Nat.lt_succ_of_le hk⟩, ⟨l, Nat.lt_succ_of_le hl⟩)
  have hle : (if |(idx.1.1 : ℝ) - (idx.2.1 : ℝ)| ≤ (Fintype.card V : ℝ) * a then
        |(T.primWalk idx.1.1 : ℝ) - (T.primWalk idx.2.1 : ℝ)| /
          Real.sqrt (Fintype.card V)
      else 0) ≤ T.walkOsc a :=
    Finset.le_sup' (s := Finset.univ)
      (f := fun p : Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1) =>
        if |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card V : ℝ) * a then
          |(T.primWalk p.1.1 : ℝ) - (T.primWalk p.2.1 : ℝ)| / Real.sqrt (Fintype.card V)
        else 0) (Finset.mem_univ idx)
  have hcond : |(idx.1.1 : ℝ) - (idx.2.1 : ℝ)| ≤ (Fintype.card V : ℝ) * a := by
    simpa [idx] using hkl
  rw [ite_eq_left hcond] at hle
  simpa [idx] using hle

/-! ### Discrete Riemann sums for the decreasing step function -/

/-- Right-endpoint (lower) Riemann sum of `u ↦ 1_{s < u}` on the grid `t 0, ..., t q`. -/
noncomputable def riemannRight (t : ℕ → ℝ) (q : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 q, (t j - t (j - 1)) * (if t j < s then (1 : ℝ) else 0)

/-- Left-endpoint (upper) Riemann sum of `u ↦ 1_{s < u}` on the grid `t 0, ..., t q`. -/
noncomputable def riemannLeft (t : ℕ → ℝ) (q : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 q, (t j - t (j - 1)) * (if t (j - 1) < s then (1 : ℝ) else 0)

omit [Fintype V] [DecidableEq V] T in
theorem nondecreasing_of_step {t : ℕ → ℝ} {q : ℕ}
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ q → t a ≤ t b := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_rfl
  | succ b ih =>
    by_cases hab' : a ≤ b
    · have hb' : b ≤ q := by omega
      have hstep : t b ≤ t (b + 1) := by
        have h := hmono (b + 1) (by omega) hb
        simpa using h
      exact le_trans (ih hab' hb') hstep
    · have : a = b + 1 := by omega
      subst this
      exact le_rfl

omit [Fintype V] [DecidableEq V] T in
theorem sum_Icc_sub_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (f j - f (j - 1)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [Nat.add_sub_cancel]
    ring

omit [Fintype V] [DecidableEq V] T in
private theorem riemann_index_data {t : ℕ → ℝ} {q : ℕ} {s : ℝ}
    (ht0 : t 0 = 0) (hs : 0 < s) :
    ∃ m : ℕ, m ≤ q ∧ t m < s ∧
      (∀ j, j ≤ q → t j < s → j ≤ m) ∧
      (m < q → s ≤ t (m + 1)) := by
  classical
  let J := (Finset.range (q + 1)).filter (fun j => t j < s)
  have h0J : 0 ∈ J := by
    simp [J, ht0, hs]
  let m := J.max' ⟨0, h0J⟩
  have hmJ : m ∈ J := Finset.max'_mem _ _
  have hm_le_q : m ≤ q := by
    have h := (Finset.mem_filter.mp hmJ).1
    simpa using h
  have hm_lt : t m < s := (Finset.mem_filter.mp hmJ).2
  have hm_max : ∀ j, j ≤ q → t j < s → j ≤ m := by
    intro j hjq hjs
    have hjJ : j ∈ J := by
      simp [J, hjq, hjs]
    exact Finset.le_max' J j hjJ
  have hm_next : m < q → s ≤ t (m + 1) := by
    intro hmq
    by_contra hle
    have hlt : t (m + 1) < s := not_le.mp hle
    have hle' : m + 1 ≤ m := hm_max (m + 1) (by omega) hlt
    omega
  exact ⟨m, hm_le_q, hm_lt, hm_max, hm_next⟩

omit [Fintype V] [DecidableEq V] T in
private theorem sum_mul_indicator (s : Finset ℕ) (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ j ∈ s, f j * (if P j then (1 : ℝ) else 0) = ∑ j ∈ s.filter P, f j := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : P j <;> simp [h]

omit [Fintype V] [DecidableEq V] T in
private theorem riemannRight_eq_index {t : ℕ → ℝ} {q m : ℕ} {s : ℝ}
    (ht0 : t 0 = 0) (hmq : m ≤ q) (hms : t m < s)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hmax : ∀ j, j ≤ q → t j < s → j ≤ m) :
    riemannRight t q s = t m := by
  unfold riemannRight
  have hfilter : (Finset.Icc 1 q).filter (fun j => t j < s) = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hjq⟩, hjs⟩
      exact ⟨hj1, hmax j hjq hjs⟩
    · rintro ⟨hj1, hjm⟩
      have hle : t j ≤ t m := nondecreasing_of_step hmono hjm hmq
      exact ⟨⟨hj1, le_trans hjm hmq⟩, lt_of_le_of_lt hle hms⟩
  rw [sum_mul_indicator, hfilter, sum_Icc_sub_shift, ht0, sub_zero]

omit [Fintype V] [DecidableEq V] T in
private theorem riemannLeft_eq_index {t : ℕ → ℝ} {q m : ℕ} {s : ℝ}
    (ht0 : t 0 = 0) (hmq : m ≤ q) (hms : t m < s)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hmax : ∀ j, j ≤ q → t j < s → j ≤ m) :
    riemannLeft t q s = if m = q then t q else t (m + 1) := by
  unfold riemannLeft
  by_cases hm_eq : m = q
  · subst hm_eq
    have hfilter : (Finset.Icc 1 m).filter (fun j => t (j - 1) < s) = Finset.Icc 1 m := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h
        exact h.1
      · intro ⟨hj1, hjm⟩
        refine ⟨⟨hj1, hjm⟩, ?_⟩
        have hle : t (j - 1) ≤ t m :=
          nondecreasing_of_step hmono (by omega) (by omega)
        exact lt_of_le_of_lt hle hms
    rw [sum_mul_indicator, hfilter, sum_Icc_sub_shift, ht0, sub_zero, ite_eq_left rfl]
  · have hm_lt_q : m < q := lt_of_le_of_ne hmq hm_eq
    have hfilter : (Finset.Icc 1 q).filter (fun j => t (j - 1) < s) =
        Finset.Icc 1 (m + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj1, hjq⟩, hjs⟩
        refine ⟨hj1, ?_⟩
        have hj1q : j - 1 ≤ q := by omega
        have := hmax (j - 1) hj1q hjs
        omega
      · rintro ⟨hj1, hjm⟩
        refine ⟨⟨hj1, by omega⟩, ?_⟩
        have hle : t (j - 1) ≤ t m :=
          nondecreasing_of_step hmono (by omega) hmq
        exact lt_of_le_of_lt hle hms
    rw [sum_mul_indicator, hfilter, sum_Icc_sub_shift, ht0, sub_zero, ite_eq_right hm_eq]

omit [Fintype V] [DecidableEq V] T in
theorem riemannRight_le_min {t : ℕ → ℝ} {q : ℕ} {s H : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H) (hs : 0 < s)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j) :
    riemannRight t q s ≤ min s H := by
  obtain ⟨m, hmq, hms, hmax, _⟩ := riemann_index_data ht0 hs
  have hright := riemannRight_eq_index ht0 hmq hms hmono hmax
  rw [hright]
  have hle_H : t m ≤ H := by
    rw [← htq]
    exact nondecreasing_of_step hmono hmq le_rfl
  exact le_min (le_of_lt hms) hle_H

omit [Fintype V] [DecidableEq V] T in
theorem min_le_riemannRight_add {t : ℕ → ℝ} {q : ℕ} {s H δ : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H) (hs : 0 < s)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hδ0 : 0 ≤ δ) (hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ) :
    min s H ≤ riemannRight t q s + δ := by
  obtain ⟨m, hmq, hms, hmax, hnext⟩ := riemann_index_data ht0 hs
  have hright := riemannRight_eq_index ht0 hmq hms hmono hmax
  rw [hright]
  by_cases hm_eq : m = q
  · subst hm_eq
    have hHlt : H < s := by simpa [htq] using hms
    have hmin : min s H = H := min_eq_right (le_of_lt hHlt)
    rw [hmin, htq]
    linarith
  · have hm_lt_q : m < q := lt_of_le_of_ne hmq hm_eq
    have hs_le : s ≤ t (m + 1) := hnext hm_lt_q
    have hle_H : t (m + 1) ≤ H := by
      rw [← htq]
      exact nondecreasing_of_step hmono (by omega) le_rfl
    have hmin : min s H = s := min_eq_left (le_trans hs_le hle_H)
    rw [hmin]
    have hstep : t (m + 1) - t m ≤ δ := by
      have h := hmesh (m + 1) (by omega) (by omega)
      simpa using h
    linarith

omit [Fintype V] [DecidableEq V] T in
theorem min_le_riemannLeft {t : ℕ → ℝ} {q : ℕ} {s H : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H) (hs : 0 < s)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j) :
    min s H ≤ riemannLeft t q s := by
  obtain ⟨m, hmq, hms, hmax, hnext⟩ := riemann_index_data ht0 hs
  have hleft := riemannLeft_eq_index ht0 hmq hms hmono hmax
  rw [hleft]
  by_cases hm_eq : m = q
  · subst hm_eq
    rw [ite_eq_left rfl, htq, min_eq_right (le_of_lt (by simpa [htq] using hms))]
  · have hm_lt_q : m < q := lt_of_le_of_ne hmq hm_eq
    rw [ite_eq_right hm_eq]
    have hs_le : s ≤ t (m + 1) := hnext hm_lt_q
    exact le_trans (min_le_left s H) hs_le

omit [Fintype V] [DecidableEq V] T in
theorem riemannLeft_le_min_add {t : ℕ → ℝ} {q : ℕ} {s H δ : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H) (hs : 0 < s)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hδ0 : 0 ≤ δ) (hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ) :
    riemannLeft t q s ≤ min s H + δ := by
  obtain ⟨m, hmq, hms, hmax, hnext⟩ := riemann_index_data ht0 hs
  have hleft := riemannLeft_eq_index ht0 hmq hms hmono hmax
  rw [hleft]
  by_cases hm_eq : m = q
  · subst hm_eq
    have hHlt : H < s := by simpa [htq] using hms
    rw [ite_eq_left rfl, htq, min_eq_right (le_of_lt hHlt)]
    linarith
  · have hm_lt_q : m < q := lt_of_le_of_ne hmq hm_eq
    rw [ite_eq_right hm_eq]
    have hs_le : s ≤ t (m + 1) := hnext hm_lt_q
    have hle_H : t (m + 1) ≤ H := by
      rw [← htq]
      exact nondecreasing_of_step hmono (by omega) le_rfl
    have hmin : min s H = s := min_eq_left (le_trans hs_le hle_H)
    rw [hmin]
    have hstep : t (m + 1) - t m ≤ δ := by
      have h := hmesh (m + 1) (by omega) (by omega)
      simpa using h
    linarith

/-! ### Pending edges before a threshold block -/

omit [Fintype V] [DecidableEq V] T in
private theorem mem_symmDiff_of_mem_symmDiff_of_ne {α : Type*} [DecidableEq α]
    {s t u : Finset α} {c e : α} (hst : s ∆ t = {c}) (he : e ∈ t ∆ u) (hec : e ≠ c) :
    e ∈ s ∆ u := by
  have hnot : e ∉ s ∆ t := by
    rw [hst]
    simp [hec]
  simp only [Finset.mem_symmDiff] at hnot he ⊢
  tauto

/-- Let `l` be the start of the threshold-`H` block of `x`. A pending edge just before `l` has
clock at most `H`. -/
theorem clock_le_of_mem_frontierBefore_threshold {H : ℝ} {x c : V}
    (hl : 1 ≤ T.thresholdStart H x)
    (hc : c ∈ T.frontierBefore (T.thresholdStart H x)) :
    T.clock c ≤ H := by
  let l := T.thresholdStart H x
  let y := T.parent c
  have hl_le_x : l ≤ T.primPos x := T.thresholdStart_le_primPos_self H x
  have hx_lt_N : T.primPos x < Fintype.card V := T.primPos_lt_card x
  have hl_le_N : l ≤ Fintype.card V := le_trans hl_le_x (Nat.le_of_lt hx_lt_N)
  have hmem := (T.mem_frontierBefore_iff hl hl_le_N).mp hc
  have hypos : T.primPos y < l := hmem.1
  have hcpos : l ≤ T.primPos c := hmem.2
  have hxroot : x ≠ T.root := by
    intro hx
    have hxn : T.primPos x = 0 := by rw [hx, T.primPos_root]
    omega
  have hyx : T.PrimLt y x := by
    rw [PrimLt]
    omega
  have hy_notC : y ∉ T.thresholdComponent H x := by
    rw [T.thresholdComponent_eq_primInterval]
    rw [T.mem_primInterval_iff]
    omega
  have hpath_le : T.pathMin y x ≤ H := by
    have hyxne : y ≠ x := fun h => T.primLt_irrefl x (h ▸ hyx)
    by_contra hnot
    have hHlt : H < T.pathMin y x := not_le.mp hnot
    have hreach : T.ThresholdReach H x y :=
      T.thresholdReach_symm ((T.thresholdReach_iff_pathMin H hyxne).mpr hHlt)
    exact hy_notC (T.mem_thresholdComponent_iff.mpr hreach)
  by_contra hle
  have hHlt_c : H < T.clock c := not_le.mp hle
  have hcne : c ≠ T.root := by
    intro hcroot
    have hpos0 : T.primPos c = 0 := by rw [hcroot, T.primPos_root]
    omega
  have hc_ne_x : c ≠ x := by
    intro hcx
    have hyparent : y = T.parent x := by simp [y, hcx]
    have hmin := T.pathMin_parent_self hxroot
    rw [← hyparent] at hmin
    have hmin' : T.pathMin y x = T.clock c := hmin.trans (congrArg T.clock hcx).symm
    linarith
  have hc_prec : T.PrimLt c x :=
    T.primLt_of_pathMin_lt_clock_of_child hyx hcne rfl hc_ne_x (lt_of_le_of_lt hpath_le hHlt_c)
  have hc_notC : c ∉ T.thresholdComponent H x := by
    intro hcC
    have hreach_cx : T.ThresholdReach H x c := T.mem_thresholdComponent_iff.mp hcC
    have hreach_cy : T.ThresholdReach H c y := by
      intro e he
      have hdiff : T.pathEdges c ∆ T.pathEdges y = {c} := by
        rw [show y = T.parent c from rfl]
        exact T.pathEdges_child_diff_parent hcne
      rw [hdiff] at he
      have hec : e = c := by simpa using he
      subst hec
      exact hHlt_c
    have hreach_xy : T.ThresholdReach H x y :=
      T.thresholdReach_trans hreach_cx hreach_cy
    exact hy_notC (T.mem_thresholdComponent_iff.mpr hreach_xy)
  have hc_lt_l : T.primPos c < l := by
    have hmemC := T.thresholdStart_mem_primInterval H x
    by_contra hnot
    have hge : l ≤ T.primPos c := by omega
    have hlt_card : T.primPos c < l + (T.thresholdComponent H x).card := by
      have hx_card := (T.thresholdStart_mem_primInterval H x).2
      have hpcx : T.primPos c < T.primPos x := hc_prec
      omega
    exact hc_notC (by
      rw [T.thresholdComponent_eq_primInterval]
      rw [T.mem_primInterval_iff]
      exact ⟨hge, hlt_card⟩)
  omega

/-- Let `l` be the start of the threshold-`H` block of `x`. A pending edge `c` just before `l`
has clock at most `t_{parent c, x}`. -/
theorem clock_le_pathMin_of_mem_frontierBefore_threshold {H : ℝ} {x c : V}
    (hl : 1 ≤ T.thresholdStart H x)
    (hc : c ∈ T.frontierBefore (T.thresholdStart H x)) :
    T.clock c ≤ T.pathMin (T.parent c) x := by
  let l := T.thresholdStart H x
  let y := T.parent c
  have hl_le_x : l ≤ T.primPos x := T.thresholdStart_le_primPos_self H x
  have hx_lt_N : T.primPos x < Fintype.card V := T.primPos_lt_card x
  have hl_le_N : l ≤ Fintype.card V := le_trans hl_le_x (Nat.le_of_lt hx_lt_N)
  have hmem := (T.mem_frontierBefore_iff hl hl_le_N).mp hc
  have hypos : T.primPos y < l := hmem.1
  have hcpos : l ≤ T.primPos c := hmem.2
  have hxroot : x ≠ T.root := by
    intro hx
    have hxn : T.primPos x = 0 := by rw [hx, T.primPos_root]
    omega
  have hyx : T.PrimLt y x := by
    rw [PrimLt]
    omega
  have hy_notC : y ∉ T.thresholdComponent H x := by
    rw [T.thresholdComponent_eq_primInterval]
    rw [T.mem_primInterval_iff]
    omega
  have hpath_le : T.pathMin y x ≤ H := by
    have hyxne : y ≠ x := fun h => T.primLt_irrefl x (h ▸ hyx)
    by_contra hnot
    have hHlt : H < T.pathMin y x := not_le.mp hnot
    have hreach : T.ThresholdReach H x y :=
      T.thresholdReach_symm ((T.thresholdReach_iff_pathMin H hyxne).mpr hHlt)
    exact hy_notC (T.mem_thresholdComponent_iff.mpr hreach)
  have hclockH : T.clock c ≤ H := T.clock_le_of_mem_frontierBefore_threshold hl hc
  by_contra hle
  have hlt : T.pathMin y x < T.clock c := not_le.mp hle
  have hcne : c ≠ T.root := by
    intro hcroot
    have hpos0 : T.primPos c = 0 := by rw [hcroot, T.primPos_root]
    omega
  have hc_ne_x : c ≠ x := by
    intro hcx
    have hyparent : y = T.parent x := by simp [y, hcx]
    have hmin := T.pathMin_parent_self hxroot
    rw [← hyparent] at hmin
    have hmin' : T.pathMin y x = T.clock c := hmin.trans (congrArg T.clock hcx).symm
    linarith
  have hc_prec : T.PrimLt c x :=
    T.primLt_of_pathMin_lt_clock_of_child hyx hcne rfl hc_ne_x hlt
  have hc_notC : c ∉ T.thresholdComponent H x := by
    intro hcC
    have hreach_cx : T.ThresholdReach H x c := T.mem_thresholdComponent_iff.mp hcC
    let e := T.firstCut y x
    have hyxne : y ≠ x := fun h => T.primLt_irrefl x (h ▸ hyx)
    have he_diff : e ∈ T.pathEdges y ∆ T.pathEdges x := T.firstCut_mem hyxne
    have he_ne_c : e ≠ c := by
      intro hec
      have hmin : T.pathMin y x = T.clock c := by simp [e, pathMin, hec]
      linarith
    have hccy : T.pathEdges c ∆ T.pathEdges y = {c} := by
      rw [show y = T.parent c from rfl]
      exact T.pathEdges_child_diff_parent hcne
    have he_cx : e ∈ T.pathEdges c ∆ T.pathEdges x :=
      mem_symmDiff_of_mem_symmDiff_of_ne hccy he_diff he_ne_c
    have hHlt_e : H < T.clock e := hreach_cx e (by rwa [symmDiff_comm])
    have : H < T.pathMin y x := by
      simpa [e, pathMin] using hHlt_e
    linarith
  have hc_lt_l : T.primPos c < l := by
    by_contra hnot
    have hge : l ≤ T.primPos c := by omega
    have hlt_card : T.primPos c < l + (T.thresholdComponent H x).card := by
      have hx_card := (T.thresholdStart_mem_primInterval H x).2
      have hpcx : T.primPos c < T.primPos x := hc_prec
      omega
    exact hc_notC (by
      rw [T.thresholdComponent_eq_primInterval]
      rw [T.mem_primInterval_iff]
      exact ⟨hge, hlt_card⟩)
  omega

/-! ### Combinatorial lower and upper frontier inequalities -/

/-- **Lower combinatorial inequality.** The normalized cumulative child-edge counts in all bins
are bounded by the size of the frontier before `x`. -/
theorem frontier_card_ge_binSum (x : V) (q : ℕ) (t : ℕ → ℝ)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j) :
    (∑ j ∈ Finset.Icc 1 q,
      ((T.childEdgeCount (T.precedingSet x (t j)) (t j)
        - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ) : ℤ))
      ≤ ((T.frontierBefore (T.primPos x)).card : ℤ) := by
  classical
  let B : ℕ → Finset V := fun j =>
    T.binChildren (T.precedingSet x (t j)) (t (j - 1)) (t j)
  have hterm : ∀ j ∈ Finset.Icc 1 q,
      ((T.childEdgeCount (T.precedingSet x (t j)) (t j)
        - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ) : ℤ)
      = ((B j).card : ℤ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
    exact congrArg Nat.cast (T.childEdgeCount_sub_eq_card_binChildren _ (hmono j hj1 hjq))
  rw [Finset.sum_congr rfl hterm]
  have hsub : ∀ j ∈ Finset.Icc 1 q, B j ⊆ T.frontierBefore (T.primPos x) := by
    intro j hj c hc
    rw [mem_binChildren_iff] at hc
    obtain ⟨hcne, hpar, _, ht2⟩ := hc
    have hparS := T.mem_precedingSet_iff.mp hpar
    have hyx : T.PrimLt (T.parent c) x := hparS.1
    have hlt : T.clock c < T.pathMin (T.parent c) x := lt_of_le_of_lt ht2 hparS.2
    have hxprec : T.PrimLt x c :=
      T.primLt_of_child_clock_lt_pathMin hyx hcne rfl hlt
    have hk : T.primPos x < Fintype.card V := T.primPos_lt_card x
    by_cases hk0 : T.primPos x = 0
    · have hroot : x = T.root := T.primPos_eq_zero_iff.mp hk0
      rw [hroot, PrimLt, T.primPos_root] at hyx
      omega
    · have hk1 : 1 ≤ T.primPos x := by omega
      have hkN : T.primPos x ≤ Fintype.card V := le_of_lt hk
      rw [T.mem_frontierBefore_iff hk1 hkN]
      exact ⟨hyx, le_of_lt hxprec⟩
  have hdisj : (Finset.Icc 1 q : Set ℕ).PairwiseDisjoint B := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (B j₁) (B j₂)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [mem_binChildren_iff] at hc1 hc2
    have hj₁q : j₁ ≤ q := (Finset.mem_Icc.mp hj₁).2
    have hj₂1 : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
    have hj₂q : j₂ ≤ q := (Finset.mem_Icc.mp hj₂).2
    have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t j₁ ≤ t (j₂ - 1) :=
        nondecreasing_of_step hmono (by omega) (by omega)
      exact (not_lt_of_ge (le_trans hc1.2.2.2 hle)) hc2.2.2.1
    · have hle : t j₂ ≤ t (j₁ - 1) :=
        nondecreasing_of_step hmono (by omega) (by omega)
      exact (not_lt_of_ge (le_trans hc2.2.2.2 hle)) hc1.2.2.1
  have hsum_eq : ∑ j ∈ Finset.Icc 1 q, ((B j).card : ℤ) =
      (((Finset.Icc 1 q).biUnion B).card : ℤ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  rw [hsum_eq]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro c hc
  rw [Finset.mem_biUnion] at hc
  rcases hc with ⟨j, hj, hcj⟩
  exact hsub j hj hcj

/-- **Upper combinatorial inequality.** The walk at the start of the threshold-`H` block is
bounded by the left-endpoint bin counts of the preceding sets. -/
theorem primWalk_le_binSum (x : V) (q : ℕ) (t : ℕ → ℝ) (H : ℝ)
    (ht0 : t 0 = 0) (htq : t q = H)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j) :
    T.primWalk (T.thresholdStart H x)
      ≤ (∑ j ∈ Finset.Icc 1 q,
        ((T.childEdgeCount (T.precedingSet x (t (j - 1))) (t j)
          - T.childEdgeCount (T.precedingSet x (t (j - 1))) (t (j - 1)) : ℕ) : ℤ)) := by
  classical
  let l := T.thresholdStart H x
  let U : ℕ → Finset V := fun j =>
    T.binChildren (T.precedingSet x (t (j - 1))) (t (j - 1)) (t j)
  have hterm : ∀ j ∈ Finset.Icc 1 q,
      ((T.childEdgeCount (T.precedingSet x (t (j - 1))) (t j)
        - T.childEdgeCount (T.precedingSet x (t (j - 1))) (t (j - 1)) : ℕ) : ℤ)
      = ((U j).card : ℤ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
    exact congrArg Nat.cast
      (T.childEdgeCount_sub_eq_card_binChildren _ (hmono j hj1 hjq))
  rw [Finset.sum_congr rfl hterm]
  change T.primWalk l ≤ ∑ j ∈ Finset.Icc 1 q, ((U j).card : ℤ)
  by_cases hl0 : l = 0
  · rw [hl0, T.primWalk_zero]
    apply Finset.sum_nonneg
    intro j _
    exact Nat.cast_nonneg _
  · have hl1 : 1 ≤ l := by omega
    have hl_le_x : l ≤ T.primPos x := T.thresholdStart_le_primPos_self H x
    have hl_N : l ≤ Fintype.card V := le_trans hl_le_x (Nat.le_of_lt (T.primPos_lt_card x))
    have hsub : T.frontierBefore l ⊆ (Finset.Icc 1 q).biUnion U := by
      intro c hc
      have hmem := (T.mem_frontierBefore_iff hl1 hl_N).mp hc
      have hypos : T.primPos (T.parent c) < l := hmem.1
      have hcpos : l ≤ T.primPos c := hmem.2
      have hcne : c ≠ T.root := by
        intro hcroot
        have hpos0 : T.primPos c = 0 := by rw [hcroot, T.primPos_root]
        omega
      have hyx : T.PrimLt (T.parent c) x := by
        rw [PrimLt]
        omega
      have hclockH : T.clock c ≤ H := T.clock_le_of_mem_frontierBefore_threshold hl1 hc
      have hclockPath : T.clock c ≤ T.pathMin (T.parent c) x :=
        T.clock_le_pathMin_of_mem_frontierBefore_threshold hl1 hc
      have hpos : 0 < T.clock c := T.clock_pos c hcne
      obtain ⟨m, hmq, hms, hmax, hnext⟩ := riemann_index_data ht0 hpos
      have hm_lt_q : m < q := by
        rcases lt_or_eq_of_le hmq with h | h
        · exact h
        · exfalso
          have hHlt : H < T.clock c := by
            rw [← htq, ← h]
            exact hms
          linarith
      refine Finset.mem_biUnion.mpr ⟨m + 1, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · rw [mem_binChildren_iff]
        exact ⟨hcne, T.mem_precedingSet_iff.mpr ⟨hyx, by
          simpa using lt_of_lt_of_le hms hclockPath⟩, hms, hnext hm_lt_q⟩
    have hcard_le : (T.frontierBefore l).card ≤
        ∑ j ∈ Finset.Icc 1 q, (U j).card := by
      calc (T.frontierBefore l).card
          ≤ ((Finset.Icc 1 q).biUnion U).card := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.Icc 1 q, (U j).card := Finset.card_biUnion_le
    have hcardZ : ((T.frontierBefore l).card : ℤ) = T.primWalk l + 1 :=
      T.frontierBefore_card l hl_N
    have hcard_leZ : ((T.frontierBefore l).card : ℤ) ≤
        ∑ j ∈ Finset.Icc 1 q, ((U j).card : ℤ) := by
      have h : ((T.frontierBefore l).card : ℤ) ≤
          ((∑ j ∈ Finset.Icc 1 q, (U j).card : ℕ) : ℤ) := by
        exact_mod_cast hcard_le
      simpa [Nat.cast_sum] using h
    omega

/-! ### Raw and normalized preceding weights -/

/-- The raw truncated preceding weight `∑_{y <_P x} (t_{yx} ∧ H)`. -/
noncomputable def precedingMass (H : ℝ) (x : V) : ℝ :=
  ∑ y ∈ T.predecessorSet x, min (T.pathMin y x) H

/-- The normalized preceding weight `V_N^H(x)`. -/
noncomputable def precedingWeight (H : ℝ) (x : V) : ℝ :=
  T.precedingMass H x / (Fintype.card V : ℝ)

/-- The normalized right-endpoint Riemann sum for `V_N^H(x)`. -/
noncomputable def riemannWeightRight (x : V) (q : ℕ) (t : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 q, (t j - t (j - 1)) * ((T.precedingSet x (t j)).card : ℝ)) /
    (Fintype.card V : ℝ)

/-- The normalized left-endpoint Riemann sum for `V_N^H(x)`. -/
noncomputable def riemannWeightLeft (x : V) (q : ℕ) (t : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 q, (t j - t (j - 1)) * ((T.precedingSet x (t (j - 1))).card : ℝ)) /
    (Fintype.card V : ℝ)

theorem card_predecessorSet (x : V) :
    (T.predecessorSet x).card = T.primPos x := by
  classical
  rw [← Finset.card_range (T.primPos x)]
  refine Finset.card_bij (fun y _ => T.primPos y) ?_ ?_ ?_
  · intro y hy
    rw [mem_predecessorSet_iff] at hy
    exact Finset.mem_range.mpr hy
  · intro y₁ _ y₂ _ h
    exact T.primPos_injective h
  · intro j hj
    have hjk : j < T.primPos x := Finset.mem_range.mp hj
    have hjN : j < Fintype.card V := lt_of_lt_of_le hjk (Nat.le_of_lt (T.primPos_lt_card x))
    refine ⟨T.primVertex ⟨j, hjN⟩, ?_, T.primPos_primVertex _⟩
    rw [mem_predecessorSet_iff]
    change T.primPos (T.primVertex ⟨j, hjN⟩) < T.primPos x
    rw [T.primPos_primVertex]
    exact hjk

theorem sum_riemannRight_eq (x : V) (q : ℕ) (t : ℕ → ℝ) :
    (∑ y ∈ T.predecessorSet x, riemannRight t q (T.pathMin y x)) =
      ∑ j ∈ Finset.Icc 1 q,
        (t j - t (j - 1)) * ((T.precedingSet x (t j)).card : ℝ) := by
  classical
  unfold riemannRight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  have hfilter : (T.predecessorSet x).filter (fun y => t j < T.pathMin y x) =
      T.precedingSet x (t j) := by
    ext y
    simp [predecessorSet, precedingSet]
  rw [← Finset.sum_filter, hfilter]
  simp

theorem sum_riemannLeft_eq (x : V) (q : ℕ) (t : ℕ → ℝ) :
    (∑ y ∈ T.predecessorSet x, riemannLeft t q (T.pathMin y x)) =
      ∑ j ∈ Finset.Icc 1 q,
        (t j - t (j - 1)) * ((T.precedingSet x (t (j - 1))).card : ℝ) := by
  classical
  unfold riemannLeft
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  have hfilter : (T.predecessorSet x).filter (fun y => t (j - 1) < T.pathMin y x) =
      T.precedingSet x (t (j - 1)) := by
    ext y
    simp [predecessorSet, precedingSet]
  rw [← Finset.sum_filter, hfilter]
  simp

/-- The normalized right Riemann sum approximates `V_N^H(x)` from below, up to `δ`. -/
theorem precedingWeight_le_riemannWeightRight_add {x : V} {q : ℕ} {t : ℕ → ℝ} {H δ : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hδ0 : 0 ≤ δ) (hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ) :
    T.precedingWeight H x ≤ T.riemannWeightRight x q t + δ := by
  have hsum : T.precedingMass H x ≤
      (∑ y ∈ T.predecessorSet x, riemannRight t q (T.pathMin y x)) +
        (T.predecessorSet x).card * δ := by
    calc T.precedingMass H x
        = ∑ y ∈ T.predecessorSet x, min (T.pathMin y x) H := rfl
      _ ≤ ∑ y ∈ T.predecessorSet x, (riemannRight t q (T.pathMin y x) + δ) := by
        apply Finset.sum_le_sum
        intro y hy
        exact min_le_riemannRight_add ht0 htq
          (T.pathMin_pos (T.mem_predecessorSet_iff.mp hy)) hmono hδ0 hmesh
      _ = (∑ y ∈ T.predecessorSet x, riemannRight t q (T.pathMin y x)) +
          (T.predecessorSet x).card * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum_id := T.sum_riemannRight_eq x q t
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast T.card_pos
  have hk_le_N : (T.primPos x : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.le_of_lt (T.primPos_lt_card x)
  unfold precedingWeight riemannWeightRight
  rw [← hsum_id]
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hNpos)
  have hbound : (T.predecessorSet x).card * δ / (Fintype.card V : ℝ) ≤ δ := by
    rw [T.card_predecessorSet x, div_le_iff₀ hNpos]
    have := mul_le_mul_of_nonneg_right hk_le_N hδ0
    simpa [mul_comm] using this
  have hsplit : ((∑ y ∈ T.predecessorSet x, riemannRight t q (T.pathMin y x)) +
        (T.predecessorSet x).card * δ) / (Fintype.card V : ℝ)
      = (∑ y ∈ T.predecessorSet x, riemannRight t q (T.pathMin y x)) /
          (Fintype.card V : ℝ) + (T.predecessorSet x).card * δ / (Fintype.card V : ℝ) := by
    rw [add_div]
  linarith

/-- The normalized left Riemann sum approximates `V_N^H(x)` from above, up to `δ`. -/
theorem riemannWeightLeft_le_precedingWeight_add {x : V} {q : ℕ} {t : ℕ → ℝ} {H δ : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hδ0 : 0 ≤ δ) (hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ) :
    T.riemannWeightLeft x q t ≤ T.precedingWeight H x + δ := by
  have hsum : (∑ y ∈ T.predecessorSet x, riemannLeft t q (T.pathMin y x)) ≤
      T.precedingMass H x + (T.predecessorSet x).card * δ := by
    calc (∑ y ∈ T.predecessorSet x, riemannLeft t q (T.pathMin y x))
        ≤ ∑ y ∈ T.predecessorSet x, (min (T.pathMin y x) H + δ) := by
          apply Finset.sum_le_sum
          intro y hy
          exact riemannLeft_le_min_add ht0 htq
            (T.pathMin_pos (T.mem_predecessorSet_iff.mp hy)) hmono hδ0 hmesh
      _ = T.precedingMass H x + (T.predecessorSet x).card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          unfold precedingMass
          ring
  have hsum_id := T.sum_riemannLeft_eq x q t
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast T.card_pos
  have hk_le_N : (T.primPos x : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.le_of_lt (T.primPos_lt_card x)
  unfold riemannWeightLeft precedingWeight
  rw [← hsum_id]
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hNpos)
  have hbound : (T.predecessorSet x).card * δ / (Fintype.card V : ℝ) ≤ δ := by
    rw [T.card_predecessorSet x, div_le_iff₀ hNpos]
    have := mul_le_mul_of_nonneg_right hk_le_N hδ0
    simpa [mul_comm] using this
  have hsplit : (T.precedingMass H x + (T.predecessorSet x).card * δ) /
        (Fintype.card V : ℝ)
      = T.precedingMass H x / (Fintype.card V : ℝ) +
          (T.predecessorSet x).card * δ / (Fintype.card V : ℝ) := by
    rw [add_div]
  linarith

/-! ### Per-bin discrepancy bounds -/

private theorem binCount_lower_bound {x : V} {q j : ℕ} {t : ℕ → ℝ}
    (hj : j ∈ Finset.Icc 1 q)
    (hmono : ∀ i, 1 ≤ i → i ≤ q → t (i - 1) ≤ t i) :
    (t j - t (j - 1)) * ((T.precedingSet x (t j)).card : ℝ) /
        (Fintype.card V : ℝ) - 2 * T.gridD t q
      ≤ ((T.childEdgeCount (T.precedingSet x (t j)) (t j)
          - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ) : ℝ) /
        Real.sqrt (Fintype.card V) := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
  let M := T.precedingSet x (t j)
  let k := T.primPos x
  let l := k - M.card
  have hk_le_N : k ≤ Fintype.card V := Nat.le_of_lt (T.primPos_lt_card x)
  have hl_le_N : l ≤ Fintype.card V := le_trans (Nat.sub_le _ _) hk_le_N
  have hM : M = T.primInterval l k := T.precedingSet_eq_primInterval x (t j)
  have h1 := T.abs_childEdgeCount_sub_le_gridD (t := t) (q := q) (j := j)
    (l := l) (r := k) hjq hl_le_N hk_le_N
  have h2 := T.abs_childEdgeCount_sub_le_gridD (t := t) (q := q) (j := j - 1)
    (l := l) (r := k) (by omega) hl_le_N hk_le_N
  rw [← hM] at h1 h2
  have h1' : t j * (M.card : ℝ) / (Fintype.card V : ℝ) - T.gridD t q ≤
      (T.childEdgeCount M (t j) : ℝ) / Real.sqrt (Fintype.card V) := by
    linarith [(abs_le.mp h1).1]
  have h2' : (T.childEdgeCount M (t (j - 1)) : ℝ) / Real.sqrt (Fintype.card V) ≤
      t (j - 1) * (M.card : ℝ) / (Fintype.card V : ℝ) + T.gridD t q := by
    linarith [(abs_le.mp h2).2]
  have hsub : ((T.childEdgeCount M (t j) - T.childEdgeCount M (t (j - 1)) : ℕ) : ℝ) =
      (T.childEdgeCount M (t j) : ℝ) - (T.childEdgeCount M (t (j - 1)) : ℝ) := by
    rw [Nat.cast_sub (T.childEdgeCount_mono M (hmono j hj1 hjq))]
  have hsqrtpos : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos_of_pos (by exact_mod_cast T.card_pos)
  rw [hsub, sub_div]
  have hcomp : (t j - t (j - 1)) * (M.card : ℝ) / (Fintype.card V : ℝ) =
      t j * (M.card : ℝ) / (Fintype.card V : ℝ) -
        t (j - 1) * (M.card : ℝ) / (Fintype.card V : ℝ) := by
    ring
  rw [hcomp]
  linarith

private theorem binCount_upper_bound {x : V} {q j : ℕ} {t : ℕ → ℝ}
    (hj : j ∈ Finset.Icc 1 q)
    (hmono : ∀ i, 1 ≤ i → i ≤ q → t (i - 1) ≤ t i) :
    ((T.childEdgeCount (T.precedingSet x (t (j - 1))) (t j)
        - T.childEdgeCount (T.precedingSet x (t (j - 1))) (t (j - 1)) : ℕ) : ℝ) /
        Real.sqrt (Fintype.card V)
      ≤ (t j - t (j - 1)) * ((T.precedingSet x (t (j - 1))).card : ℝ) /
          (Fintype.card V : ℝ) + 2 * T.gridD t q := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
  let M := T.precedingSet x (t (j - 1))
  let k := T.primPos x
  let l := k - M.card
  have hk_le_N : k ≤ Fintype.card V := Nat.le_of_lt (T.primPos_lt_card x)
  have hl_le_N : l ≤ Fintype.card V := le_trans (Nat.sub_le _ _) hk_le_N
  have hM : M = T.primInterval l k := T.precedingSet_eq_primInterval x (t (j - 1))
  have h1 := T.abs_childEdgeCount_sub_le_gridD (t := t) (q := q) (j := j)
    (l := l) (r := k) hjq hl_le_N hk_le_N
  have h2 := T.abs_childEdgeCount_sub_le_gridD (t := t) (q := q) (j := j - 1)
    (l := l) (r := k) (by omega) hl_le_N hk_le_N
  rw [← hM] at h1 h2
  have h1' : (T.childEdgeCount M (t j) : ℝ) / Real.sqrt (Fintype.card V) ≤
      t j * (M.card : ℝ) / (Fintype.card V : ℝ) + T.gridD t q := by
    linarith [(abs_le.mp h1).2]
  have h2' : t (j - 1) * (M.card : ℝ) / (Fintype.card V : ℝ) - T.gridD t q ≤
      (T.childEdgeCount M (t (j - 1)) : ℝ) / Real.sqrt (Fintype.card V) := by
    linarith [(abs_le.mp h2).1]
  have hsub : ((T.childEdgeCount M (t j) - T.childEdgeCount M (t (j - 1)) : ℕ) : ℝ) =
      (T.childEdgeCount M (t j) : ℝ) - (T.childEdgeCount M (t (j - 1)) : ℝ) := by
    rw [Nat.cast_sub (T.childEdgeCount_mono M (hmono j hj1 hjq))]
  have hcomp : (t j - t (j - 1)) * (M.card : ℝ) / (Fintype.card V : ℝ) =
      t j * (M.card : ℝ) / (Fintype.card V : ℝ) -
        t (j - 1) * (M.card : ℝ) / (Fintype.card V : ℝ) := by
    ring
  rw [hsub, sub_div, hcomp]
  linarith

/-! ### Analytic lower and upper frontier inequalities -/

/-- **Lower inequality.** `W(k(x))/√N` is at least `V_N^H(x)` up to `δ + 2q D_N(G) + N^{-1/2}`. -/
theorem primWalk_lower_bound {x : V} {q : ℕ} {t : ℕ → ℝ} {H δ : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hδ0 : 0 ≤ δ) (hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ) :
    T.precedingWeight H x - δ - 2 * (q : ℝ) * T.gridD t q -
        (Real.sqrt (Fintype.card V))⁻¹
      ≤ (T.primWalk (T.primPos x) : ℝ) / Real.sqrt (Fintype.card V) := by
  classical
  let k := T.primPos x
  let N : ℝ := (Fintype.card V : ℝ)
  let D := T.gridD t q
  let sqN : ℝ := Real.sqrt (Fintype.card V)
  have hNpos : (0 : ℝ) < N := by
    dsimp [N]
    exact_mod_cast T.card_pos
  have hSpos : 0 < sqN := by
    dsimp [sqN]
    exact Real.sqrt_pos_of_pos hNpos
  let binSum : ℝ := ∑ j ∈ Finset.Icc 1 q,
    ((T.childEdgeCount (T.precedingSet x (t j)) (t j)
      - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ) : ℝ)
  have hsum_ge : T.riemannWeightRight x q t - 2 * (q : ℝ) * D ≤ binSum / sqN := by
    have hterm : ∀ j ∈ Finset.Icc 1 q,
        (t j - t (j - 1)) * ((T.precedingSet x (t j)).card : ℝ) / N - 2 * D ≤
          ((T.childEdgeCount (T.precedingSet x (t j)) (t j)
            - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ) : ℝ) / sqN := by
      intro j hj
      simpa [N, D, sqN] using T.binCount_lower_bound hj hmono
    have hsum := Finset.sum_le_sum hterm
    have hLHS : (∑ j ∈ Finset.Icc 1 q,
        ((t j - t (j - 1)) * ((T.precedingSet x (t j)).card : ℝ) / N - 2 * D)) =
        T.riemannWeightRight x q t - 2 * (q : ℝ) * D := by
      rw [Finset.sum_sub_distrib]
      have hsum_div : (∑ j ∈ Finset.Icc 1 q,
          (t j - t (j - 1)) * ((T.precedingSet x (t j)).card : ℝ) / N) =
          T.riemannWeightRight x q t := by
        unfold riemannWeightRight
        rw [Finset.sum_div]
      rw [hsum_div, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 1 q).card : ℝ) = (q : ℝ) := by
        simp [Nat.card_Icc]
      rw [hcard]
      ring
    have hRHS : (∑ j ∈ Finset.Icc 1 q,
        ((T.childEdgeCount (T.precedingSet x (t j)) (t j)
          - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ) : ℝ) / sqN) =
        binSum / sqN := by
      unfold binSum
      rw [Finset.sum_div]
    rw [hLHS, hRHS] at hsum
    exact hsum
  have hcard_le : binSum / sqN ≤ ((T.primWalk k : ℤ) + 1 : ℝ) / sqN := by
    have hbinZ := T.frontier_card_ge_binSum x q t hmono
    have hk_N : k ≤ Fintype.card V := Nat.le_of_lt (T.primPos_lt_card x)
    have hcardZ := T.frontierBefore_card k hk_N
    have hbinR : binSum ≤ ((T.frontierBefore k).card : ℝ) := by
      have h1 : binSum = (((∑ j ∈ Finset.Icc 1 q,
          (T.childEdgeCount (T.precedingSet x (t j)) (t j)
            - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ)) : ℕ) : ℝ) := by
        dsimp [binSum]
        rw [Nat.cast_sum]
      have h2 : (((∑ j ∈ Finset.Icc 1 q,
          (T.childEdgeCount (T.precedingSet x (t j)) (t j)
            - T.childEdgeCount (T.precedingSet x (t j)) (t (j - 1)) : ℕ)) : ℕ) : ℝ) ≤
          ((T.frontierBefore k).card : ℝ) := by
        exact_mod_cast hbinZ
      exact le_trans (le_of_eq h1) h2
    have hcardR : ((T.frontierBefore k).card : ℝ) = ((T.primWalk k : ℤ) + 1 : ℝ) := by
      exact_mod_cast hcardZ
    rw [hcardR] at hbinR
    exact div_le_div_of_nonneg_right hbinR (le_of_lt hSpos)
  have hweight := T.precedingWeight_le_riemannWeightRight_add (x := x) (q := q) (t := t)
    (H := H) (δ := δ) ht0 htq hmono hδ0 hmesh
  have hW : (T.primWalk k : ℝ) / sqN = ((T.primWalk k : ℤ) + 1 : ℝ) / sqN - 1 / sqN := by
    dsimp [sqN]
    ring
  have h_inv : (Real.sqrt (Fintype.card V))⁻¹ = 1 / Real.sqrt (Fintype.card V) := by
    rw [one_div]
  rw [h_inv, hW]
  dsimp [sqN, D, N] at hNpos hSpos hsum_ge hcard_le hweight
  linarith

/-- **Upper inequality.** `W(k(x))/√N` is at most `V_N^H(x)` up to
`δ + 2q D_N(G) + ω_N(|C_H(x)|/N)`. -/
theorem primWalk_upper_bound {x : V} {q : ℕ} {t : ℕ → ℝ} {H δ : ℝ}
    (ht0 : t 0 = 0) (htq : t q = H)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hδ0 : 0 ≤ δ) (hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ) :
    (T.primWalk (T.primPos x) : ℝ) / Real.sqrt (Fintype.card V)
      ≤ T.precedingWeight H x + δ + 2 * (q : ℝ) * T.gridD t q +
        T.walkOsc ((T.thresholdComponent H x).card / (Fintype.card V : ℝ)) := by
  classical
  let k := T.primPos x
  let l := T.thresholdStart H x
  let N : ℝ := (Fintype.card V : ℝ)
  let D := T.gridD t q
  let sqN : ℝ := Real.sqrt (Fintype.card V)
  have hNpos : (0 : ℝ) < N := by
    dsimp [N]
    exact_mod_cast T.card_pos
  have hSpos : 0 < sqN := by
    dsimp [sqN]
    exact Real.sqrt_pos_of_pos hNpos
  let binSum : ℝ := ∑ j ∈ Finset.Icc 1 q,
    ((T.childEdgeCount (T.precedingSet x (t (j - 1))) (t j)
      - T.childEdgeCount (T.precedingSet x (t (j - 1))) (t (j - 1)) : ℕ) : ℝ)
  have hsum_le : binSum / sqN ≤ T.riemannWeightLeft x q t + 2 * (q : ℝ) * D := by
    have hterm : ∀ j ∈ Finset.Icc 1 q,
        ((T.childEdgeCount (T.precedingSet x (t (j - 1))) (t j)
          - T.childEdgeCount (T.precedingSet x (t (j - 1))) (t (j - 1)) : ℕ) : ℝ) / sqN ≤
          (t j - t (j - 1)) * ((T.precedingSet x (t (j - 1))).card : ℝ) / N + 2 * D := by
      intro j hj
      simpa [N, D, sqN] using T.binCount_upper_bound hj hmono
    have hsum := Finset.sum_le_sum hterm
    have hLHS : (∑ j ∈ Finset.Icc 1 q,
        ((T.childEdgeCount (T.precedingSet x (t (j - 1))) (t j)
          - T.childEdgeCount (T.precedingSet x (t (j - 1))) (t (j - 1)) : ℕ) : ℝ) / sqN) =
        binSum / sqN := by
      unfold binSum
      rw [Finset.sum_div]
    have hRHS : (∑ j ∈ Finset.Icc 1 q,
        ((t j - t (j - 1)) * ((T.precedingSet x (t (j - 1))).card : ℝ) / N + 2 * D)) =
        T.riemannWeightLeft x q t + 2 * (q : ℝ) * D := by
      rw [Finset.sum_add_distrib]
      have hsum_div : (∑ j ∈ Finset.Icc 1 q,
          (t j - t (j - 1)) * ((T.precedingSet x (t (j - 1))).card : ℝ) / N) =
          T.riemannWeightLeft x q t := by
        unfold riemannWeightLeft
        rw [Finset.sum_div]
      rw [hsum_div, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 1 q).card : ℝ) = (q : ℝ) := by
        simp [Nat.card_Icc]
      rw [hcard]
      ring
    rw [hLHS, hRHS] at hsum
    exact hsum
  have hW_bound : ((T.primWalk l : ℤ) : ℝ) / sqN ≤ binSum / sqN := by
    have hbinZ := T.primWalk_le_binSum x q t H ht0 htq hmono
    have hbinR : ((T.primWalk l : ℤ) : ℝ) ≤ binSum := by
      have h : ((T.primWalk l : ℤ) : ℝ) ≤
          ((∑ j ∈ Finset.Icc 1 q,
            (T.childEdgeCount (T.precedingSet x (t (j - 1))) (t j)
              - T.childEdgeCount (T.precedingSet x (t (j - 1))) (t (j - 1)) : ℕ)) : ℕ) := by
        exact_mod_cast hbinZ
      simpa [binSum, Nat.cast_sum] using h
    gcongr
  have hweight := T.riemannWeightLeft_le_precedingWeight_add (x := x) (q := q) (t := t)
    (H := H) (δ := δ) ht0 htq hmono hδ0 hmesh
  -- oscillation between l and k
  have hx_mem := T.thresholdStart_mem_primInterval H x
  have hk_le_N : k ≤ Fintype.card V := le_of_lt (T.primPos_lt_card x)
  have hl_le_N : l ≤ Fintype.card V := le_trans hx_mem.1 hk_le_N
  have hdiff_abs : |(k : ℝ) - (l : ℝ)| ≤ N * ((T.thresholdComponent H x).card / N) := by
    have hck : (T.thresholdComponent H x).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]
      apply Finset.card_le_card
      intro w _
      exact Finset.mem_univ w
    -- actually any card ≤ N since subset univ
    have hge : l ≤ k := hx_mem.1
    have hlt : k < l + (T.thresholdComponent H x).card := hx_mem.2
    have hle : (k : ℝ) - l ≤ ((T.thresholdComponent H x).card : ℝ) := by
      have : k ≤ l + (T.thresholdComponent H x).card := le_of_lt hlt
      have : (k : ℝ) ≤ (l : ℝ) + ((T.thresholdComponent H x).card : ℝ) := by exact_mod_cast this
      linarith
    have habs : |(k : ℝ) - (l : ℝ)| = (k : ℝ) - (l : ℝ) := abs_of_nonneg (by
      have : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      linarith)
    rw [habs]
    dsimp [N]
    have hNne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast T.card_pos.ne'
    calc (k : ℝ) - (l : ℝ) ≤ ((T.thresholdComponent H x).card : ℝ) := hle
      _ = (Fintype.card V : ℝ) * (((T.thresholdComponent H x).card : ℝ) /
            (Fintype.card V : ℝ)) := by
          field_simp [hNne]
  have hosc := T.abs_primWalk_sub_le_walkOsc (a := (T.thresholdComponent H x).card / N)
    hk_le_N hl_le_N (by simpa [N] using hdiff_abs)
  have hWk : (T.primWalk k : ℝ) / Real.sqrt (Fintype.card V) ≤
      (T.primWalk l : ℝ) / Real.sqrt (Fintype.card V) +
        T.walkOsc ((T.thresholdComponent H x).card / (Fintype.card V : ℝ)) := by
    have h2 : |(T.primWalk k : ℝ) - (T.primWalk l : ℝ)| / Real.sqrt (Fintype.card V) ≤
        T.walkOsc ((T.thresholdComponent H x).card / (Fintype.card V : ℝ)) := by
      simpa [k, l, N] using hosc
    have h1 : (T.primWalk k : ℝ) - (T.primWalk l : ℝ) ≤
        |(T.primWalk k : ℝ) - (T.primWalk l : ℝ)| := le_abs_self _
    have h3 : ((T.primWalk k : ℝ) - (T.primWalk l : ℝ)) / Real.sqrt (Fintype.card V) ≤
        T.walkOsc ((T.thresholdComponent H x).card / (Fintype.card V : ℝ)) :=
      le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hSpos)) h2
    rw [sub_div] at h3
    linarith
  dsimp [k, l, sqN, D, N] at *
  linarith

theorem walkOsc_nonneg (a : ℝ) : 0 ≤ T.walkOsc a := by
  let idx : Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1) :=
    (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
  have hle : (if |(idx.1.1 : ℝ) - (idx.2.1 : ℝ)| ≤ (Fintype.card V : ℝ) * a then
        |(T.primWalk idx.1.1 : ℝ) - (T.primWalk idx.2.1 : ℝ)| / Real.sqrt (Fintype.card V)
      else 0) ≤ T.walkOsc a :=
    Finset.le_sup' (s := Finset.univ)
      (f := fun p : Fin (Fintype.card V + 1) × Fin (Fintype.card V + 1) =>
        if |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card V : ℝ) * a then
          |(T.primWalk p.1.1 : ℝ) - (T.primWalk p.2.1 : ℝ)| / Real.sqrt (Fintype.card V)
        else 0) (Finset.mem_univ idx)
  have h0 : 0 ≤ (if |(idx.1.1 : ℝ) - (idx.2.1 : ℝ)| ≤ (Fintype.card V : ℝ) * a then
        |(T.primWalk idx.1.1 : ℝ) - (T.primWalk idx.2.1 : ℝ)| / Real.sqrt (Fintype.card V)
      else 0) := by
    split_ifs with h
    · have hzero : |(T.primWalk idx.1.1 : ℝ) - (T.primWalk idx.2.1 : ℝ)| = 0 := by
        simp [idx]
      rw [hzero, zero_div]
    · exact le_rfl
  exact le_trans h0 hle

end RootedTreeClock

/-- **Proposition 3.18 (deterministic frontier inequality, J5).** For any grid
`0 = t 0 ≤ t 1 ≤ ⋯ ≤ t q = H` of mesh at most `δ`, the normalized Prim walk at the position of
`x` approximates `V_N^H(x)` within `δ + 2q D_N(G) + N^{-1/2} + ω_N(|C_H(x)|/N)`. -/
theorem primWalk_preceding_weight_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTreeClock V) (x : V) (q : ℕ) (t : ℕ → ℝ) (H δ : ℝ)
    (ht0 : t 0 = 0) (htq : t q = H)
    (hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j)
    (hδ0 : 0 ≤ δ) (hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ) :
    |(T.primWalk (T.primPos x) : ℝ) / Real.sqrt (Fintype.card V) -
        T.precedingWeight H x|
      ≤ δ + 2 * (q : ℝ) * T.gridD t q + (Real.sqrt (Fintype.card V))⁻¹ +
        T.walkOsc ((T.thresholdComponent H x).card / (Fintype.card V : ℝ)) := by
  have hlow := T.primWalk_lower_bound (x := x) (q := q) (t := t) (H := H) (δ := δ)
    ht0 htq hmono hδ0 hmesh
  have hup := T.primWalk_upper_bound (x := x) (q := q) (t := t) (H := H) (δ := δ)
    ht0 htq hmono hδ0 hmesh
  have hosc_nonneg : 0 ≤ T.walkOsc ((T.thresholdComponent H x).card / (Fintype.card V : ℝ)) :=
    T.walkOsc_nonneg _
  have hinv_nonneg : 0 ≤ (Real.sqrt (Fintype.card V))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [abs_le]
  constructor <;> linarith


end AdditiveCoalescentCoupling.Prim
