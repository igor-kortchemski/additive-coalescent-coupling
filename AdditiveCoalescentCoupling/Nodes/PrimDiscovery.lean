/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.PrimFrontier
public import BGW.Fragmentation.CayleyCutComparisonAuxGraph
public import BGW.Combinatorics.PoissonCayley
public import BGW.Combinatorics.PoissonCayleyAuxBorel
public import BGW.LocallyFinite.ExcursionLaw
public import BGW.Fragmentation.CayleyCutCompensatorAuxClock
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Prim child counts and discovery clocks of a Cayley tree

For a uniform labelled Cayley tree on `Fin (n + 1)`, rooted at `0`, with independent
inverse-factorial child orders and independent exponential clocks of rate `1 / √(n + 1)`, we
study the child-count vector `K` in Prim order and the vector `D` of edge clocks in discovery
order.  The main theorem `prim_counts_discoveryClocks_law` states that `K` has the Poisson(1)
excursion law on `n + 1` coordinates and `D` is an independent i.i.d. exponential vector.

The proof first establishes the finite encoding of a child-ordered rooted tree by its Prim child
counts and its discovery permutation, and then integrates the clock field over the permutation of
i.i.d. exponentials.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace AdditiveCoalescentCoupling
namespace PrimDiscovery

open AdditiveCoalescentCoupling.Prim
open BGW
open BGW.Combinatorics
open BGW.Fragmentation.CayleyCutComparisonAux

noncomputable section

variable {n : ℕ}

/-- The vertex type with `n + 1` labelled vertices. -/
abbrev V (n : ℕ) := Fin (n + 1)

/-- The root label. -/
abbrev root (n : ℕ) : V n := 0

/-- The nonroot vertex labels, indexing the edge clocks. -/
abbrev E (n : ℕ) := {v : V n // v ≠ root n}

/-- The parent of `v` in a labelled tree rooted at `0`: the penultimate vertex of the unique
path from `0` to `v`, with the root fixed at itself. -/
noncomputable def treeParent (T : LabelledTree (n + 1)) (v : V n) : V n :=
  if v = root n then root n else (treePath T.2 (root n) v).val.penultimate

theorem treeParent_root (T : LabelledTree (n + 1)) : treeParent T (root n) = root n := by
  simp [treeParent]

theorem treeParent_ne_self (T : LabelledTree (n + 1)) {v : V n} (hv : v ≠ root n) :
    treeParent T v ≠ v := by
  simp only [treeParent, hv]
  have hnil : ¬ (treePath T.2 (root n) v).val.Nil :=
    SimpleGraph.Walk.not_nil_of_ne hv.symm
  exact (SimpleGraph.Walk.adj_penultimate hnil).ne

theorem adj_treeParent (T : LabelledTree (n + 1)) {v : V n} (hv : v ≠ root n) :
    T.1.Adj v (treeParent T v) := by
  simp only [treeParent, hv]
  have hnil : ¬ (treePath T.2 (root n) v).val.Nil :=
    SimpleGraph.Walk.not_nil_of_ne hv.symm
  exact (SimpleGraph.Walk.adj_penultimate hnil).symm

private theorem treePath_parent_dist (T : LabelledTree (n + 1)) {v : V n} (hv : v ≠ root n) :
    T.1.dist (root n) (treeParent T v) + 1 = T.1.dist (root n) v := by
  simp only [treeParent, hv]
  let p := (treePath T.2 (root n) v).val
  have hn : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
  have hmem := (mem_pathEdges_iff T.2 p (treePath T.2 (root n) v).property).mp
    (SimpleGraph.Walk.mk_penultimate_end_mem_edges hn)
  have h1 : T.1.dist (root n) p.penultimate + T.1.dist p.penultimate v =
      T.1.dist (root n) v := hmem.2.1
  have h2 : T.1.dist p.penultimate v = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.Walk.adj_penultimate hn)
  rw [h2] at h1
  exact h1

theorem treeParent_iterate_root (T : LabelledTree (n + 1)) (v : V n) :
    ∃ k : ℕ, (treeParent T)^[k] v = root n := by
  induction h : T.1.dist (root n) v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    by_cases hv : v = root n
    · exact ⟨0, by simp [hv]⟩
    · have hd : T.1.dist (root n) (treeParent T v) < d := by
        have := treePath_parent_dist T hv
        rw [h] at this
        omega
      obtain ⟨k, hk⟩ := ih (T.1.dist (root n) (treeParent T v)) hd (treeParent T v) rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

/-- The rooted parent tree extracted from a labelled Cayley tree. -/
noncomputable def treeRootedClock (T : LabelledTree (n + 1)) (clk : V n → ℝ)
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v)
    (hinj : Function.Injective clk) : RootedTreeClock (V n) where
  root := root n
  parent := treeParent T
  parent_root := treeParent_root T
  parent_ne_self := fun v hv => treeParent_ne_self T (v := v) hv
  parent_iterate_root := treeParent_iterate_root T
  clock := clk
  clock_pos := hpos
  clock_injective := hinj

/-- The children of `v` in the tree rooted at `0`. -/
noncomputable def childrenFinset (T : LabelledTree (n + 1)) (v : V n) : Finset (V n) :=
  Finset.univ.filter (fun c : V n => c ≠ root n ∧ treeParent T c = v)

theorem mem_childrenFinset_iff (T : LabelledTree (n + 1)) {v c : V n} :
    c ∈ childrenFinset T v ↔ c ≠ root n ∧ treeParent T c = v := by
  simp [childrenFinset]

/-- The number of children of `v` in the tree rooted at `0`. -/
noncomputable def childrenCount (T : LabelledTree (n + 1)) (v : V n) : ℕ :=
  (childrenFinset T v).card

theorem sum_childrenCount (T : LabelledTree (n + 1)) :
    ∑ v : V n, childrenCount T v = n := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun c : V n => c ≠ root n)) (Finset.univ : Finset (V n))
    (treeParent T)
  have hfilt : ∀ v : V n,
      ((Finset.univ.filter (fun c : V n => c ≠ root n)).filter
        (fun c => treeParent T c = v)).card = childrenCount T v := by
    intro v
    congr 1
    ext c
    simp [mem_childrenFinset_iff]
  simp only [hfilt] at h
  rw [h]
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)]
  have herase : (Finset.univ.filter (fun i : V n => i ≠ root n)) =
      Finset.univ.erase (root n) := by
    ext c
    simp
  rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

/-- An auxiliary child order: for each vertex, a ranking of its children by `Fin (count)`. -/
abbrev ChildOrders (T : LabelledTree (n + 1)) :=
  (v : V n) → (childrenFinset T v ≃ Fin (childrenCount T v))

/-- The children of `v` listed in the order prescribed by `ord`. -/
noncomputable def childList (T : LabelledTree (n + 1)) (ord : ChildOrders T) (v : V n) :
    List (V n) :=
  (List.finRange (childrenCount T v)).map (fun i => ((ord v).symm i).val)

theorem childList_length (T : LabelledTree (n + 1)) (ord : ChildOrders T) (v : V n) :
    (childList T ord v).length = childrenCount T v := by
  simp [childList]

theorem childList_nodup (T : LabelledTree (n + 1)) (ord : ChildOrders T) (v : V n) :
    (childList T ord v).Nodup := by
  classical
  unfold childList
  exact (List.nodup_finRange _).map (fun i j hij =>
    (ord v).symm.injective (Subtype.ext hij))

theorem mem_childList_iff (T : LabelledTree (n + 1)) (ord : ChildOrders T) (v : V n)
    (c : V n) :
    c ∈ childList T ord v ↔ c ∈ childrenFinset T v := by
  classical
  constructor
  · intro hc
    rw [childList, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact ((ord v).symm i).property
  · intro hc
    rw [childList, List.mem_map]
    refine ⟨ord v ⟨c, hc⟩, List.mem_finRange _, ?_⟩
    simp

theorem childList_toFinset (T : LabelledTree (n + 1)) (ord : ChildOrders T) (v : V n) :
    (childList T ord v).toFinset = childrenFinset T v := by
  classical
  ext c
  simp [mem_childList_iff]

theorem childList_of_child (T : LabelledTree (n + 1)) (ord : ChildOrders T) {v c : V n}
    (hc : c ∈ childrenFinset T v) : c ∈ childList T ord v :=
  (mem_childList_iff T ord v c).mpr hc

theorem childList_getElem (T : LabelledTree (n + 1)) (ord : ChildOrders T) (v : V n)
    (i : Fin (childrenCount T v)) :
    (childList T ord v)[i.1]'(by rw [childList_length]; exact i.2) = ((ord v).symm i).val := by
  simp [childList]

/-- The discovery list of a child-ordered rooted tree under a rooted clock `R`: concatenate the
ordered child lists in Prim order. -/
noncomputable def discoveryList (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (R : RootedTreeClock (V n)) : List (V n) :=
  R.primList.flatMap (fun v => childList T ord v)

/-- The `i`-th vertex in Prim order, indexed by `Fin (n + 1)`. -/
noncomputable def primVertexFin (R : RootedTreeClock (V n)) (i : Fin (n + 1)) : V n :=
  R.primVertex ⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩

/-- The child counts in Prim order, indexed by `Fin (n + 1)`. -/
noncomputable def primCounts (R : RootedTreeClock (V n)) (i : Fin (n + 1)) : ℕ :=
  R.childCount (primVertexFin R i)

theorem primList_length_card (R : RootedTreeClock (V n)) : R.primList.length = n + 1 := by
  rw [R.primList_length, Fintype.card_fin]

theorem primList_getElem_primVertexFin (R : RootedTreeClock (V n)) (i : Fin (n + 1)) :
    R.primList[i.1]'(by rw [primList_length_card]; exact i.2) = primVertexFin R i := by
  simp [primVertexFin, RootedTreeClock.primVertex]

theorem primCounts_sum (R : RootedTreeClock (V n)) :
    ∑ i : Fin (n + 1), primCounts R i = n := by
  classical
  have hsum : ∑ i : Fin (n + 1), primCounts R i = ∑ v : V n, R.childCount v := by
    rw [← R.primEquiv.sum_comp (fun v : V n => R.childCount v)]
    let e : Fin (n + 1) ≃ Fin (Fintype.card (V n)) :=
      (finCongr (Fintype.card_fin (n + 1))).symm
    refine Fintype.sum_equiv e (primCounts R)
      (fun j => R.childCount (R.primEquiv j)) ?_
    intro i
    have he : e i = (⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩ :
        Fin (Fintype.card (V n))) := by
      apply Fin.ext
      simp [e]
    change R.childCount (R.primVertex ⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩) =
      R.childCount (R.primVertex (e i))
    rw [he]
  rw [hsum, R.sum_childCount, Fintype.card_fin]
  simp

theorem primWalk_eq_sum_range (R : RootedTreeClock (V n)) (k : ℕ) (_hk : k ≤ n + 1) :
    R.primWalk k =
      ∑ j ∈ Finset.range k, if h : j < n + 1 then ((primCounts R ⟨j, h⟩ : ℤ) - 1) else 0 := by
  unfold RootedTreeClock.primWalk
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j < n + 1
  · have hc : j < Fintype.card (V n) := by rw [Fintype.card_fin]; exact h
    rw [dite_eq_left hc, dite_eq_left h]
    simp [primCounts, primVertexFin]
  · have hc : ¬ j < Fintype.card (V n) := by rw [Fintype.card_fin]; exact h
    rw [dite_eq_right hc, dite_eq_right h]

private theorem sum_take_stepWord (k : Fin (n + 1) → ℕ) (i : ℕ) (hi : i ≤ n + 1) :
    ((stepWord k).take i).sum =
      ∑ j ∈ Finset.range i, if h : j < n + 1 then ((k ⟨j, h⟩ : ℤ) - 1) else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.take_add_one, List.sum_append, ih (by omega), Finset.sum_range_succ]
    have hi' : i < (stepWord k).length := by
      rw [stepWord, List.length_ofFn]; omega
    rw [List.getElem?_eq_getElem hi']
    simp only [Option.toList_some, List.sum_singleton]
    have hlt : i < n + 1 := by omega
    have hget : (stepWord k)[i]'hi' = (k ⟨i, hlt⟩ : ℤ) - 1 := by
      have h := List.getElem_ofFn (f := fun j : Fin (n + 1) => (k j : ℤ) - 1)
        (i := i) (by rw [List.length_ofFn]; exact hlt)
      simpa [stepWord] using h
    rw [hget]
    simp [hlt]

theorem primCounts_mem_countExcursions (R : RootedTreeClock (V n)) :
    primCounts R ∈ countExcursions (n + 1) := by
  classical
  rw [countExcursions, Set.mem_ofPred_eq]
  unfold IsTreeExcursion
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [stepWord, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    omega
  · rw [stepWord, List.sum_ofFn]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h' : (∑ i : Fin (n + 1), (primCounts R i : ℤ)) = (n : ℤ) := by
      rw [← Nat.cast_sum, primCounts_sum R]
    rw [h']
    norm_num
  · intro i hi
    rw [stepWord, List.length_ofFn] at hi
    rw [sum_take_stepWord (primCounts R) i (le_of_lt hi)]
    rw [← primWalk_eq_sum_range R i (le_of_lt hi)]
    by_cases hi0 : i = 0
    · subst hi0
      simp [RootedTreeClock.primWalk_zero]
    · have hi1 : 1 ≤ i := by omega
      have hN : i ≤ n + 1 := le_of_lt hi
      let v := R.primVertex ⟨i, by rw [Fintype.card_fin]; exact hi⟩
      have hNcard : i ≤ Fintype.card (V n) := by rw [Fintype.card_fin]; exact hN
      have hpos_v : R.primPos v = i := by
        simpa [v] using R.primPos_primVertex ⟨i, by rw [Fintype.card_fin]; exact hi⟩
      have hvne : v ≠ R.root := by
        intro hroot
        rw [hroot, RootedTreeClock.primPos_root] at hpos_v
        omega
      have hmem : v ∈ R.frontierBefore i := by
        rw [R.mem_frontierBefore_iff hi1 hNcard]
        constructor
        · have h := R.primLt_parent hvne
          change R.primPos (R.parent v) < R.primPos v at h
          rw [hpos_v] at h
          exact h
        · simp [hpos_v]
      have hnonempty : (R.frontierBefore i).Nonempty := ⟨v, hmem⟩
      have hcard : 0 < (R.frontierBefore i).card := Finset.card_pos.mpr hnonempty
      have hfc := R.frontierBefore_card i hNcard
      omega

/-! ### The discovery list is a permutation of the nonroot vertices -/

theorem mem_discoveryList_iff (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (R : RootedTreeClock (V n)) (x : V n) :
    x ∈ discoveryList T ord R ↔ x ≠ root n := by
  classical
  unfold discoveryList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, _, hv⟩
    exact ((mem_childrenFinset_iff T).mp ((mem_childList_iff T ord v x).mp hv)).1
  · intro hx
    refine ⟨treeParent T x, R.mem_primList _, ?_⟩
    rw [mem_childList_iff, mem_childrenFinset_iff]
    exact ⟨hx, rfl⟩

theorem discoveryList_nodup (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (R : RootedTreeClock (V n)) (_hR : R.parent = treeParent T) :
    (discoveryList T ord R).Nodup := by
  classical
  unfold discoveryList
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => childList_nodup T ord v, ?_⟩
  have hne := List.nodup_iff_pairwise_ne.mp R.primList_nodup
  refine hne.imp ?_
  intro v w hvw
  change List.Disjoint (childList T ord v) (childList T ord w)
  rw [List.disjoint_left]
  intro x hxv hxw
  rw [mem_childList_iff, mem_childrenFinset_iff] at hxv hxw
  have h1 : treeParent T x = v := hxv.2
  have h2 : treeParent T x = w := hxw.2
  exact hvw (h1.symm.trans h2)

theorem discoveryList_length (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (R : RootedTreeClock (V n)) (hR : R.parent = treeParent T) (hroot : R.root = root n) :
    (discoveryList T ord R).length = n := by
  classical
  unfold discoveryList
  rw [List.length_flatMap]
  have hlen : ∀ v ∈ R.primList, (childList T ord v).length = R.childCount v := by
    intro v _
    rw [childList_length, RootedTreeClock.childCount]
    apply congrArg Finset.card
    ext c
    simp [RootedTreeClock.mem_childFinset_iff, mem_childrenFinset_iff, hR, hroot]
  rw [List.map_congr_left hlen]
  rw [← List.sum_toFinset R.childCount R.primList_nodup, R.primList_toFinset]
  simp [R.sum_childCount, Fintype.card_fin]

/-- The discovery order as an equivalence `Fin n ≃ E n`. -/
noncomputable def discoveryEquiv (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (R : RootedTreeClock (V n)) (hR : R.parent = treeParent T) (hroot : R.root = root n) :
    Fin n ≃ E n where
  toFun i :=
    ⟨(discoveryList T ord R)[i.1]'(by rw [discoveryList_length T ord R hR hroot]; exact i.2), by
      have hmem := List.getElem_mem (l := discoveryList T ord R) (n := i.1)
        (by rw [discoveryList_length T ord R hR hroot]; exact i.2)
      exact (mem_discoveryList_iff T ord R _).mp hmem⟩
  invFun e :=
    ⟨(discoveryList T ord R).idxOf e.1, by
      have hmem : e.1 ∈ discoveryList T ord R :=
        (mem_discoveryList_iff T ord R e.1).mpr e.2
      exact (List.idxOf_lt_length_of_mem hmem).trans_eq
        (discoveryList_length T ord R hR hroot)⟩
  left_inv i := by
    apply Fin.ext
    have hnodup := discoveryList_nodup T ord R hR
    have hlen := discoveryList_length T ord R hR hroot
    exact hnodup.idxOf_getElem i.1 (by rw [hlen]; exact i.2)
  right_inv e := by
    apply Subtype.ext
    have hmem : e.1 ∈ discoveryList T ord R :=
      (mem_discoveryList_iff T ord R e.1).mpr e.2
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)


/-! ### Adjacency and the parent map -/

theorem adj_iff_treeParent (T : LabelledTree (n + 1)) {u v : V n} :
    T.1.Adj u v ↔
      (u ≠ root n ∧ treeParent T u = v) ∨ (v ≠ root n ∧ treeParent T v = u) := by
  classical
  constructor
  · intro hadj
    let e : T.1.edgeSet := ⟨s(u, v), hadj⟩
    let z : E n := (rootedEdgeEquiv T.2 (root n)).symm e
    have hz : rootedEdgeEquiv T.2 (root n) z = e :=
      (rootedEdgeEquiv T.2 (root n)).apply_symm_apply e
    have hval : s(treeParent T z.1, z.1) = s(u, v) := by
      have hv := rootedEdgeEquiv_val T.2 (root n) z
      have hz' : (rootedEdgeEquiv T.2 (root n) z).val = (e).val := congrArg Subtype.val hz
      have htp : treeParent T z.1 = (treePath T.2 (root n) z.1).val.penultimate := by
        simp [treeParent, z.2]
      rw [htp]
      exact hv.symm.trans hz'
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← h2]; exact z.2
      · rw [← h2]; exact h1
    · refine Or.inl ⟨?_, ?_⟩
      · rw [← h2]; exact z.2
      · rw [← h2]; exact h1
  · rintro (⟨hu, hpu⟩ | ⟨hv, hpv⟩)
    · have h := adj_treeParent T hu
      rwa [hpu] at h
    · have h := adj_treeParent T hv
      rw [hpv] at h
      exact h.symm

theorem graph_eq_of_treeParent {T T' : LabelledTree (n + 1)}
    (hpar : treeParent T = treeParent T') : T = T' := by
  apply Subtype.ext
  ext u v
  rw [adj_iff_treeParent T, adj_iff_treeParent T', hpar]

/-! ### Splitting the discovery list into its blocks -/

/-- The starting index in the discovery list of the children of Prim position `i`. -/
noncomputable def blockStart (R : RootedTreeClock (V n)) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if h : j < n + 1 then primCounts R ⟨j, h⟩ else 0

theorem flatMap_take_length (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (R : RootedTreeClock (V n)) (hR : R.parent = treeParent T) (hroot : R.root = root n)
    (i : ℕ) (hi : i ≤ n + 1) :
    ((R.primList.take i).flatMap (fun v => childList T ord v)).length = blockStart R i := by
  classical
  induction i with
  | zero => simp [blockStart]
  | succ i ih =>
    have hi_lt : i < n + 1 := by omega
    have hlen : i < R.primList.length := by rw [primList_length_card]; exact hi_lt
    rw [List.take_add_one, List.getElem?_eq_getElem hlen]
    simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    rw [ih (by omega)]
    conv_rhs => rw [blockStart, Finset.sum_range_succ, dite_eq_left hi_lt]
    congr 1
    dsimp [primCounts]
    rw [primList_getElem_primVertexFin R ⟨i, hi_lt⟩]
    rw [childList_length, RootedTreeClock.childCount]
    apply congrArg Finset.card
    ext c
    simp [RootedTreeClock.mem_childFinset_iff, mem_childrenFinset_iff, hR, hroot]

theorem primList_eq_take_append_primVertexFin (R : RootedTreeClock (V n)) (i : Fin (n + 1)) :
    R.primList = R.primList.take i.1 ++ [primVertexFin R i] ++ R.primList.drop (i.1 + 1) := by
  have hlen : i.1 < R.primList.length := by rw [primList_length_card]; exact i.2
  calc
    R.primList = R.primList.take i.1 ++ R.primList.drop i.1 :=
      (List.take_append_drop i.1 R.primList).symm
    _ = R.primList.take i.1 ++ (R.primList[i.1] :: R.primList.drop (i.1 + 1)) := by
      rw [List.drop_eq_getElem_cons hlen]
    _ = R.primList.take i.1 ++ [primVertexFin R i] ++ R.primList.drop (i.1 + 1) := by
      rw [primList_getElem_primVertexFin R i]
      simp [List.append_assoc]

theorem discoveryList_drop_take (T : LabelledTree (n + 1)) (ord : ChildOrders T)
    (R : RootedTreeClock (V n)) (hR : R.parent = treeParent T) (hroot : R.root = root n)
    (i : Fin (n + 1)) :
    ((discoveryList T ord R).drop (blockStart R i.1)).take (primCounts R i) =
      childList T ord (primVertexFin R i) := by
  classical
  unfold discoveryList
  rw [primList_eq_take_append_primVertexFin R i, List.flatMap_append, List.flatMap_append,
    List.append_assoc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hplen : ((R.primList.take i.1).flatMap (fun v => childList T ord v)).length =
      blockStart R i.1 :=
    flatMap_take_length T ord R hR hroot i.1 (le_of_lt i.2)
  rw [← hplen, List.drop_left]
  have hclen : (childList T ord (primVertexFin R i)).length = primCounts R i := by
    dsimp [primCounts]
    rw [childList_length, RootedTreeClock.childCount]
    apply congrArg Finset.card
    ext c
    simp [RootedTreeClock.mem_childFinset_iff, mem_childrenFinset_iff, hR, hroot]
  rw [← hclen]
  exact List.take_left


/-! ### Prefixes of the Prim exploration -/

theorem primVertexFin_zero (R : RootedTreeClock (V n)) : primVertexFin R ⟨0, by omega⟩ = R.root := by
  have h : R.primList[0]? = some R.root := by
    rw [← List.head?_eq_getElem?, RootedTreeClock.primList_head?]
  have hlen : 0 < R.primList.length := by rw [primList_length_card]; omega
  rw [List.getElem?_eq_getElem hlen] at h
  simpa [primVertexFin, RootedTreeClock.primVertex] using Option.some.inj h

private theorem primAux_prefix_succ (R : RootedTreeClock (V n)) (k : ℕ) :
    (R.primAux k) <+: (R.primAux (k + 1)) := by
  rw [RootedTreeClock.primAux_succ]
  by_cases h : (R.frontier (R.explored k)).Nonempty
  · rw [R.primStep_eq_append_of_nonempty h]
    exact List.prefix_append _ _
  · rw [R.primStep_eq_self_of_empty h]

theorem primAux_prefix_primAux (R : RootedTreeClock (V n)) {a b : ℕ} (hab : a ≤ b) :
    (R.primAux a) <+: (R.primAux b) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact List.prefix_refl _
  | succ b ih =>
    by_cases hab' : a ≤ b
    · exact (ih hab').trans (primAux_prefix_succ R b)
    · have : a = b + 1 := by omega
      subst this
      exact List.prefix_refl _

theorem primAux_length (R : RootedTreeClock (V n)) (k : ℕ) :
    (R.primAux k).length = min (k + 1) (n + 1) := by
  have hcard := R.explored_card k
  rw [← List.toFinset_card_of_nodup (R.primAux_nodup k)]
  change (R.explored k).card = _
  rw [hcard, Fintype.card_fin]

theorem primAux_eq_take_primList (R : RootedTreeClock (V n)) (k : ℕ) (hk : k ≤ n + 1) :
    R.primAux k = R.primList.take (min (k + 1) (n + 1)) := by
  have hp : (R.primAux k) <+: R.primList := by
    rw [RootedTreeClock.primList]
    exact primAux_prefix_primAux R (by rw [Fintype.card_fin]; exact hk)
  rw [List.prefix_iff_eq_take] at hp
  rw [hp, primAux_length]

theorem primVertexFin_eq_maxClockVertex (R : RootedTreeClock (V n)) (j : Fin (n + 1))
    (hj0 : 0 < j.1) :
    primVertexFin R j =
      R.maxClockVertex (R.frontier (R.explored (j.1 - 1))) (by
        have hcard : (R.explored (j.1 - 1)).card = j.1 := by
          rw [R.explored_card, Fintype.card_fin]
          omega
        have hne : R.explored (j.1 - 1) ≠ Finset.univ := by
          intro h
          rw [h, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        exact (R.frontier_nonempty_iff _ (R.root_mem_explored _)).mpr hne) := by
  have hjlt : j.1 < n + 1 := j.2
  have hk : j.1 - 1 + 1 = j.1 := by omega
  have hcard : (R.explored (j.1 - 1)).card = j.1 := by
    rw [R.explored_card, Fintype.card_fin]
    omega
  have hne : R.explored (j.1 - 1) ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hnon : (R.frontier (R.explored (j.1 - 1))).Nonempty :=
    (R.frontier_nonempty_iff _ (R.root_mem_explored _)).mpr hne
  have hstr : R.primAux j.1 = R.primAux (j.1 - 1) ++
      [R.maxClockVertex (R.frontier (R.explored (j.1 - 1))) hnon] := by
    nth_rewrite 1 [show j.1 = (j.1 - 1) + 1 by omega]
    rw [RootedTreeClock.primAux_succ, R.primStep_eq_append_of_nonempty hnon]
    simp [RootedTreeClock.explored]
  have htake : R.primAux j.1 = R.primList.take (j.1 + 1) := by
    have := primAux_eq_take_primList R j.1 (by omega)
    simpa [min_eq_left (by omega : j.1 + 1 ≤ n + 1)] using this
  have hlen : (R.primAux (j.1 - 1)).length = j.1 := by
    rw [primAux_length]
    omega
  have hjlen : j.1 < (R.primAux j.1).length := by
    rw [primAux_length, min_eq_left (by omega)]
    omega
  have hget? : (R.primAux j.1)[j.1]? =
      some (R.maxClockVertex (R.frontier (R.explored (j.1 - 1))) hnon) := by
    rw [hstr, List.getElem?_append_right (by rw [hlen])]
    simp [hlen]
  have hget : (R.primAux j.1)[j.1]'hjlen =
      R.maxClockVertex (R.frontier (R.explored (j.1 - 1))) hnon := by
    have h := hget?
    rw [List.getElem?_eq_getElem hjlen] at h
    exact Option.some.inj h
  have hjplen : j.1 < R.primList.length := by rw [primList_length_card]; exact j.2
  have htake_get? : (R.primList.take (j.1 + 1))[j.1]? = R.primList[j.1]? := by
    rw [List.getElem?_take, ite_eq_left (by omega)]
  have hlist_get : (R.primList.take (j.1 + 1))[j.1]? =
      some (R.maxClockVertex (R.frontier (R.explored (j.1 - 1))) hnon) := by
    rw [← htake]
    exact hget?
  have hfinal : R.primList[j.1]? =
      some (R.maxClockVertex (R.frontier (R.explored (j.1 - 1))) hnon) := by
    rw [← htake_get?]
    exact hlist_get
  have hfinal' : R.primList[j.1]'hjplen =
      R.maxClockVertex (R.frontier (R.explored (j.1 - 1))) hnon := by
    have h := hfinal
    rw [List.getElem?_eq_getElem hjplen] at h
    exact Option.some.inj h
  simpa [primVertexFin, RootedTreeClock.primVertex] using hfinal'

theorem mem_explored_iff_exists_primVertexFin (R : RootedTreeClock (V n)) (k : ℕ)
    (hk : k + 1 ≤ n + 1) (w : V n) :
    w ∈ R.explored k ↔ ∃ i : Fin (k + 1), primVertexFin R ⟨i.1, by omega⟩ = w := by
  rw [R.explored_eq_primPos_lt k (by rw [Fintype.card_fin]; exact hk)]
  constructor
  · intro hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨⟨R.primPos w, hw⟩, ?_⟩
    have h := R.primVertex_primPos w
    simpa [primVertexFin] using h
  · rintro ⟨i, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos : R.primPos (primVertexFin R ⟨i.1, by omega⟩) = i.1 := by
      simpa [primVertexFin] using R.primPos_primVertex ⟨i.1, by rw [Fintype.card_fin]; exact by omega⟩
    rw [hpos]
    exact i.2


/-! ### Frontier comparison and injectivity of the encoding -/

private theorem frontier_eq_of_explored_eq (T T' : LabelledTree (n + 1))
    (ord : ChildOrders T) (ord' : ChildOrders T')
    (R R' : RootedTreeClock (V n))
    (hR : R.parent = treeParent T) (hR' : R'.parent = treeParent T')
    (hroot : R.root = root n) (hroot' : R'.root = root n)
    (k : ℕ) (hexp : R.explored k = R'.explored k)
    (hchild : ∀ w ∈ R.explored k, childList T ord w = childList T' ord' w) :
    R.frontier (R.explored k) = R'.frontier (R'.explored k) := by
  classical
  ext c
  rw [R.mem_frontier_iff, R'.mem_frontier_iff]
  constructor
  · rintro ⟨hcS, hparS⟩
    have hcS' : c ∉ R'.explored k := by rwa [← hexp]
    refine ⟨hcS', ?_⟩
    have hrootS : R.root ∈ R.explored k := R.root_mem_explored k
    have hcne : c ≠ root n := by
      intro hcroot
      apply hcS
      rw [hcroot, ← hroot]
      exact hrootS
    have hmemT : c ∈ childList T ord (R.parent c) := by
      rw [mem_childList_iff, mem_childrenFinset_iff]
      refine ⟨hcne, ?_⟩
      rw [← hR]
    have hmemT' : c ∈ childList T' ord' (R.parent c) := by
      rw [← hchild _ hparS]
      exact hmemT
    rw [mem_childList_iff, mem_childrenFinset_iff] at hmemT'
    have hpar : R'.parent c = R.parent c := by
      rw [hR']
      exact hmemT'.2
    rw [hpar, ← hexp]
    exact hparS
  · rintro ⟨hcS', hparS'⟩
    have hcS : c ∉ R.explored k := by rwa [hexp]
    refine ⟨hcS, ?_⟩
    have hrootS : R'.root ∈ R'.explored k := R'.root_mem_explored k
    have hcne : c ≠ root n := by
      intro hcroot
      apply hcS'
      rw [hcroot, ← hroot']
      exact hrootS
    have hmemT' : c ∈ childList T' ord' (R'.parent c) := by
      rw [mem_childList_iff, mem_childrenFinset_iff]
      refine ⟨hcne, ?_⟩
      rw [← hR']
    have hparS_exp : R'.parent c ∈ R.explored k := by
      rw [hexp]
      exact hparS'
    have hmemT : c ∈ childList T ord (R'.parent c) := by
      rw [hchild _ hparS_exp]
      exact hmemT'
    rw [mem_childList_iff, mem_childrenFinset_iff] at hmemT
    have hpar : R.parent c = R'.parent c := by
      rw [hR, hmemT.2]
    rw [hpar]
    exact hparS_exp

private theorem blockStart_congr (R R' : RootedTreeClock (V n))
    (hk : primCounts R = primCounts R') (j : ℕ) :
    blockStart R j = blockStart R' j := by
  unfold blockStart
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h : t < n + 1
  · rw [dite_eq_left h, dite_eq_left h]
    exact congrFun hk ⟨t, h⟩
  · rw [dite_eq_right h, dite_eq_right h]

private theorem prefix_primVertex_eq (clk : V n → ℝ) (hpos : ∀ v, 0 < clk v)
    (hinj : Function.Injective clk)
    {T T' : LabelledTree (n + 1)} {ord : ChildOrders T} {ord' : ChildOrders T'}
    (hk : primCounts (treeRootedClock T clk (fun v _ => hpos v) hinj) =
          primCounts (treeRootedClock T' clk (fun v _ => hpos v) hinj))
    (hP : discoveryList T ord (treeRootedClock T clk (fun v _ => hpos v) hinj) =
          discoveryList T' ord' (treeRootedClock T' clk (fun v _ => hpos v) hinj)) :
    ∀ (j : ℕ) (hj : j ≤ n + 1),
      (∀ i : Fin j,
        primVertexFin (treeRootedClock T clk (fun v _ => hpos v) hinj) ⟨i.1, by omega⟩ =
        primVertexFin (treeRootedClock T' clk (fun v _ => hpos v) hinj) ⟨i.1, by omega⟩) ∧
      (∀ i : Fin j,
        childList T ord (primVertexFin (treeRootedClock T clk (fun v _ => hpos v) hinj)
          ⟨i.1, by omega⟩) =
        childList T' ord' (primVertexFin (treeRootedClock T' clk (fun v _ => hpos v) hinj)
          ⟨i.1, by omega⟩)) := by
  classical
  let R := treeRootedClock T clk (fun v _ => hpos v) hinj
  let R' := treeRootedClock T' clk (fun v _ => hpos v) hinj
  change primCounts R = primCounts R' at hk
  change discoveryList T ord R = discoveryList T' ord' R' at hP
  intro j hj
  induction j with
  | zero =>
    constructor
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ j ih =>
    have hjs : j + 1 ≤ n + 1 := hj
    have hj_le : j ≤ n + 1 := by omega
    obtain ⟨hv, hc⟩ := ih hj_le
    have hjlt : j < n + 1 := by omega
    have hvnew : primVertexFin R ⟨j, hjlt⟩ = primVertexFin R' ⟨j, hjlt⟩ := by
      by_cases hj0 : j = 0
      · subst hj0
        rw [primVertexFin_zero R, primVertexFin_zero R']
        rfl
      · have hposj : 0 < j := by omega
        have hexp : R.explored (j - 1) = R'.explored (j - 1) := by
          ext w
          rw [mem_explored_iff_exists_primVertexFin R (j - 1) (by omega),
              mem_explored_iff_exists_primVertexFin R' (j - 1) (by omega)]
          constructor
          · rintro ⟨i, hi⟩
            refine ⟨⟨i.1, by omega⟩, ?_⟩
            rw [← hi]
            exact (hv ⟨i.1, by omega⟩).symm
          · rintro ⟨i, hi⟩
            refine ⟨⟨i.1, by omega⟩, ?_⟩
            rw [← hi]
            exact hv ⟨i.1, by omega⟩
        have hchild_expl : ∀ w ∈ R.explored (j - 1),
            childList T ord w = childList T' ord' w := by
          intro w hw
          rw [mem_explored_iff_exists_primVertexFin R (j - 1) (by omega)] at hw
          obtain ⟨i, hi⟩ := hw
          let i' : Fin j := ⟨i.1, by omega⟩
          have hvi := hv i'
          have hci := hc i'
          rw [hvi] at hci
          rw [← hi, hvi]
          exact hci
        have hfront : R.frontier (R.explored (j - 1)) =
            R'.frontier (R'.explored (j - 1)) :=
          frontier_eq_of_explored_eq T T' ord ord' R R' rfl rfl rfl rfl (j - 1) hexp hchild_expl
        have hnon : (R.frontier (R.explored (j - 1))).Nonempty := by
          have hcard : (R.explored (j - 1)).card = j := by
            rw [R.explored_card, Fintype.card_fin]
            omega
          have hne : R.explored (j - 1) ≠ Finset.univ := by
            intro h
            rw [h, Finset.card_univ, Fintype.card_fin] at hcard
            omega
          exact (R.frontier_nonempty_iff _ (R.root_mem_explored _)).mpr hne
        have hnon' : (R'.frontier (R'.explored (j - 1))).Nonempty := by
          rw [← hfront]
          exact hnon
        rw [primVertexFin_eq_maxClockVertex R ⟨j, hjlt⟩ hposj,
            primVertexFin_eq_maxClockVertex R' ⟨j, hjlt⟩ hposj]
        have hmem_front : R.maxClockVertex (R.frontier (R.explored (j - 1))) hnon ∈
            R'.frontier (R'.explored (j - 1)) := by
          rw [← hfront]
          exact R.maxClockVertex_mem hnon
        have hmax : ∀ w ∈ R'.frontier (R'.explored (j - 1)),
            R'.clock w ≤ R'.clock (R.maxClockVertex (R.frontier (R.explored (j - 1))) hnon) := by
          intro w hw
          rw [← hfront] at hw
          exact R.clock_le_maxClockVertex hnon hw
        exact R'.maxClockVertex_eq_of_mem_of_max hnon' hmem_front hmax
    have hcnew : childList T ord (primVertexFin R ⟨j, hjlt⟩) =
        childList T' ord' (primVertexFin R' ⟨j, hjlt⟩) := by
      have h1 := discoveryList_drop_take T ord R rfl rfl ⟨j, hjlt⟩
      have h2 := discoveryList_drop_take T' ord' R' rfl rfl ⟨j, hjlt⟩
      rw [← h1, ← h2]
      rw [hP, blockStart_congr R R' hk j, congrFun hk ⟨j, hjlt⟩]
    constructor
    · intro i
      by_cases hlt : i.1 < j
      · exact hv ⟨i.1, hlt⟩
      · have hieq : i = ⟨j, by omega⟩ := by
          apply Fin.ext
          exact le_antisymm (Nat.lt_succ_iff.mp i.2) (not_lt.mp hlt)
        rw [hieq]
        exact hvnew
    · intro i
      by_cases hlt : i.1 < j
      · exact hc ⟨i.1, hlt⟩
      · have hieq : i = ⟨j, by omega⟩ := by
          apply Fin.ext
          exact le_antisymm (Nat.lt_succ_iff.mp i.2) (not_lt.mp hlt)
        rw [hieq]
        exact hcnew


theorem primData_eq_of_prefix (clk : V n → ℝ) (hpos : ∀ v, 0 < clk v)
    (hinj : Function.Injective clk)
    {T T' : LabelledTree (n + 1)} {ord : ChildOrders T} {ord' : ChildOrders T'}
    (hk : primCounts (treeRootedClock T clk (fun v _ => hpos v) hinj) =
          primCounts (treeRootedClock T' clk (fun v _ => hpos v) hinj))
    (hP : discoveryList T ord (treeRootedClock T clk (fun v _ => hpos v) hinj) =
          discoveryList T' ord' (treeRootedClock T' clk (fun v _ => hpos v) hinj)) :
    (∀ i : Fin (n + 1),
      primVertexFin (treeRootedClock T clk (fun v _ => hpos v) hinj) i =
      primVertexFin (treeRootedClock T' clk (fun v _ => hpos v) hinj) i) ∧
    (∀ i : Fin (n + 1),
      childList T ord (primVertexFin (treeRootedClock T clk (fun v _ => hpos v) hinj) i) =
      childList T' ord' (primVertexFin (treeRootedClock T' clk (fun v _ => hpos v) hinj) i)) := by
  obtain ⟨hv, hc⟩ := prefix_primVertex_eq clk hpos hinj hk hP (n + 1) le_rfl
  constructor
  · intro i
    simpa using hv i
  · intro i
    simpa using hc i

/-- The encoding of a child-ordered rooted tree by its Prim child counts and its discovery
permutation is injective. -/
theorem encoding_injective (clk : V n → ℝ) (hpos : ∀ v, 0 < clk v)
    (hinj : Function.Injective clk) :
    Function.Injective (fun x : (Σ T : LabelledTree (n + 1), ChildOrders T) =>
      let R := treeRootedClock x.1 clk (fun v _ => hpos v) hinj
      (primCounts R, discoveryEquiv x.1 x.2 R rfl rfl)) := by
  classical
  rintro ⟨T, ord⟩ ⟨T', ord'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hk, hPeq⟩ := h
  let R := treeRootedClock T clk (fun v _ => hpos v) hinj
  let R' := treeRootedClock T' clk (fun v _ => hpos v) hinj
  have hPeq' : discoveryEquiv T ord R rfl rfl = discoveryEquiv T' ord' R' rfl rfl := by
    simpa [R, R'] using hPeq
  have hlist : discoveryList T ord R = discoveryList T' ord' R' := by
    apply List.ext_getElem
    · rw [discoveryList_length T ord R rfl rfl, discoveryList_length T' ord' R' rfl rfl]
    · intro i hi hi'
      have hlen : i < n := by rwa [discoveryList_length T ord R rfl rfl] at hi
      have h1 : (discoveryList T ord R)[i]'hi = (discoveryEquiv T ord R rfl rfl ⟨i, hlen⟩).1 := rfl
      have h2 : (discoveryList T' ord' R')[i]'hi' =
          (discoveryEquiv T' ord' R' rfl rfl ⟨i, hlen⟩).1 := rfl
      rw [h1, h2]
      have := congrArg (fun e : Fin n ≃ E n => (e (⟨i, hlen⟩ : Fin n)).1) hPeq'
      simpa using this
  have hdata := primData_eq_of_prefix clk hpos hinj (by simpa [R, R'] using hk)
    (by simpa [R, R'] using hlist)
  obtain ⟨hv, hc⟩ := hdata
  have hchild_all : ∀ w : V n, childList T ord w = childList T' ord' w := by
    intro w
    have hposw : R.primPos w < n + 1 :=
      (R.primPos_lt_length w).trans_eq (primList_length_card R)
    have h := hc ⟨R.primPos w, hposw⟩
    have hw : primVertexFin R ⟨R.primPos w, hposw⟩ = w := by
      simpa [primVertexFin, R] using R.primVertex_primPos w
    have hw' : primVertexFin R' ⟨R.primPos w, hposw⟩ = w := by
      rw [← hv ⟨R.primPos w, hposw⟩, hw]
    rw [hw, hw'] at h
    exact h
  have hpar : treeParent T = treeParent T' := by
    funext c
    by_cases hc0 : c = root n
    · rw [hc0, treeParent_root, treeParent_root]
    · have hmemT : c ∈ childList T ord (treeParent T c) := by
        rw [mem_childList_iff, mem_childrenFinset_iff]
        exact ⟨hc0, rfl⟩
      have hmemT' : c ∈ childList T' ord' (treeParent T c) := by
        rw [← hchild_all (treeParent T c)]
        exact hmemT
      rw [mem_childList_iff, mem_childrenFinset_iff] at hmemT'
      exact hmemT'.2.symm
  have hT : T = T' := graph_eq_of_treeParent hpar
  subst hT
  have hord : ord = ord' := by
    funext v
    apply Equiv.ext
    intro c
    apply Fin.ext
    have hlist_v := hchild_all v
    have h1? : (childList T ord v)[(ord v c).1]? = some c.1 := by
      rw [List.getElem?_eq_getElem (by rw [childList_length]; exact (ord v c).2)]
      simp [childList_getElem]
    have h2? : (childList T ord' v)[(ord' v c).1]? = some c.1 := by
      rw [List.getElem?_eq_getElem (by rw [childList_length]; exact (ord' v c).2)]
      simp [childList_getElem]
    have h2?' : (childList T ord v)[(ord' v c).1]? = some c.1 := by
      rw [hlist_v]
      exact h2?
    have h1eq : (childList T ord v)[(ord v c).1]'
        (by rw [childList_length]; exact (ord v c).2) = c.1 := by
      have h := h1?
      rw [List.getElem?_eq_getElem (by rw [childList_length]; exact (ord v c).2)] at h
      exact Option.some.inj h
    have h2eq : (childList T ord v)[(ord' v c).1]'
        (by rw [childList_length]; exact (ord' v c).2) = c.1 := by
      have h := h2?'
      rw [List.getElem?_eq_getElem (by rw [childList_length]; exact (ord' v c).2)] at h
      exact Option.some.inj h
    exact (childList_nodup T ord v).getElem_inj_iff.mp (h1eq.trans h2eq.symm)
  subst hord
  rfl


/-! ### The finite counting weight -/

theorem prod_primCounts_factorial (R : RootedTreeClock (V n)) :
    (∏ j : Fin (n + 1), (primCounts R j).factorial) =
      ∏ v : V n, (R.childCount v).factorial := by
  classical
  rw [← R.primEquiv.prod_comp (fun v : V n => (R.childCount v).factorial)]
  let e : Fin (n + 1) ≃ Fin (Fintype.card (V n)) :=
    (finCongr (Fintype.card_fin (n + 1))).symm
  refine Fintype.prod_equiv e (fun j => (primCounts R j).factorial)
    (fun i => (R.childCount (R.primEquiv i)).factorial) ?_
  intro j
  have he : e j = (⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩ :
      Fin (Fintype.card (V n))) := by
    apply Fin.ext
    simp [e]
  change (R.childCount (R.primVertex ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩)).factorial =
    (R.childCount (R.primEquiv (e j))).factorial
  rw [he]
  rfl

theorem card_childOrders (T : LabelledTree (n + 1)) :
    Fintype.card (ChildOrders T) = ∏ v : V n, (childrenCount T v).factorial := by
  classical
  unfold ChildOrders
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [childrenCount, Fintype.card_coe]))]
  simp [childrenCount, Fintype.card_coe]

theorem card_labelledTree_mul_childOrders (T : LabelledTree (n + 1)) :
    Fintype.card (LabelledTree (n + 1)) * Fintype.card (ChildOrders T) =
      (n + 1) ^ (n - 1) * ∏ v : V n, (childrenCount T v).factorial := by
  rw [card_labelledTree (by omega), card_childOrders]
  congr 2

theorem childrenCount_eq_childCount_treeRootedClock (T : LabelledTree (n + 1))
    (clk : V n → ℝ) (hpos : ∀ v, 0 < clk v) (hinj : Function.Injective clk) (v : V n) :
    childrenCount T v = (treeRootedClock T clk (fun v _ => hpos v) hinj).childCount v := by
  classical
  rfl

/-- The probability weight of a child-ordered labelled tree under the uniform Cayley law and
independent uniform child orders is `1 / ((n + 1)^(n - 1) * ∏_j k_j!)`. -/
theorem encoding_weight (clk : V n → ℝ) (hpos : ∀ v, 0 < clk v)
    (hinj : Function.Injective clk)
    (x : Σ T : LabelledTree (n + 1), ChildOrders T) :
    (((Fintype.card (LabelledTree (n + 1)) * Fintype.card (ChildOrders x.1) : ℕ) : ℝ)⁻¹) =
      (((n + 1) ^ (n - 1) : ℕ) : ℝ)⁻¹ *
        ∏ j : Fin (n + 1),
          (((primCounts (treeRootedClock x.1 clk (fun v _ => hpos v) hinj) j).factorial :
            ℕ) : ℝ)⁻¹ := by
  classical
  rw [card_labelledTree_mul_childOrders x.1]
  have hcount : (∏ v : V n, (childrenCount x.1 v).factorial) =
      ∏ v : V n, ((treeRootedClock x.1 clk (fun v _ => hpos v) hinj).childCount v).factorial := by
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [childrenCount_eq_childCount_treeRootedClock x.1 clk hpos hinj v]
  rw [hcount]
  rw [← prod_primCounts_factorial (treeRootedClock x.1 clk (fun v _ => hpos v) hinj)]
  push_cast
  rw [mul_inv, ← Finset.prod_inv_distrib]

end
end PrimDiscovery
end AdditiveCoalescentCoupling
