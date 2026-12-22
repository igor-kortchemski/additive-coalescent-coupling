/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.OrientedSeparationsLimit
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The finite-tree race law under the Cayley input

This module closes Note A of the K2 seal audit. For a uniform labelled Cayley tree on `Fin n`,
`m` iid uniform marks and independent rate-`1/√n` edge clocks, the law of the finite-tree race
`finiteTreeRace` equals the pattern-race law `cayleyPatternRaceLaw m n hn T` of K2c.

The proof writes the joint law of the tree, the marks and the clocks as a mixture (a
`Measure.bind`) over the tree and marks of the fixed-(tree, marks) clock law, applies
`map_finiteTreeRace_eq_patternRace` pointwise at each tree and sample, and identifies the
resulting mixture with `cayleyPatternRaceLaw`.

The clock space depends on the tree. We provide:
* the direct mixture model on edge clocks `G.edgeSet → ℝ` (`cayleyFiniteTreeRaceLaw`);
* the fixed clock model indexed by nonroot vertices via `rootedEdgeEquiv`
  (`cayleyVertexClockRaceLaw`), with the transport lemma
  `cayleyVertexClockRaceLaw_eq_cayleyFiniteTreeRaceLaw`;
* the convergence in law of the Cayley finite-tree race to `limitPatternRaceLaw m T`
  (`tendsto_cayleyFiniteTreeRaceLaw` and `tendsto_cayleyVertexClockRaceLaw`).
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

namespace AdditiveCoalescentCoupling.Pattern

noncomputable section

open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.Fragmentation

/-- A named `Fintype` instance on the edge set of a finite graph, used to index edge clocks. -/
noncomputable local instance nodeFintypeEdgeSet {α : Type*} [Fintype α] (G : SimpleGraph α) :
    Fintype G.edgeSet :=
  Fintype.ofFinite G.edgeSet

/-! ## The tree-marks law and the pattern lengths -/

/-- The joint law of the uniform labelled Cayley tree on `Fin n` and `m` iid uniform marks. -/
noncomputable def cayleyTreeMarksLaw (n m : ℕ) : Measure (LabelledTree n × (Fin m → Fin n)) :=
  (uniformCayleyLaw n).prod
    (Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))))

/-- The pattern-length family `A ↦ |E_A| / √n` read from the tree and marks alone. -/
noncomputable def cayleyPatternLengthTreeMarks (m : ℕ) {n : ℕ} (hn : 0 < n)
    (p : LabelledTree n × (Fin m → Fin n)) : NonemptyPattern m → ℝ :=
  fun A => (finiteEdgePatternCount p.1.2 (r := (⟨0, hn⟩ : Fin n)) (x := p.2) A.1 : ℝ) /
    Real.sqrt n

/-- The Cayley pattern lengths depend only on the tree and the marks, not on the clocks. -/
theorem cayleyPatternLength_eq_treeMarks (m : ℕ) {n : ℕ} (hn : 0 < n)
    (z : CayleyMarkedInput n m) :
    cayleyPatternLength m hn z = cayleyPatternLengthTreeMarks m hn (z.1, z.2.1) := rfl

/-- Marginalizing the unused clock coordinates of the Cayley marked input law leaves the law of
the tree and the marks. -/
theorem map_cayleyMarkedInputMeasure_dropClocks {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (cayleyMarkedInputMeasure n m).map (fun z : CayleyMarkedInput n m => (z.1, z.2.1)) =
      cayleyTreeMarksLaw n m := by
  let μMarks : Measure (Fin m → Fin n) :=
    Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))
  let μClocks : Measure (CayleyClockLabel n → ℝ) := cayleyClockSourceLaw n (1 / Real.sqrt n)
  have hprob : IsProbabilityMeasure μClocks := by
    dsimp [μClocks]
    exact isProbabilityMeasure_cayleyClockSourceLaw n (by positivity)
  have hmap := Measure.map_prod_map (μa := uniformCayleyLaw n) (μc := μMarks.prod μClocks)
    (f := (id : LabelledTree n → LabelledTree n)) (g := Prod.fst)
    measurable_id measurable_fst
  have hfst : (μMarks.prod μClocks).map Prod.fst = μMarks := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [Measure.map_id, hfst] at hmap
  have hfun : (fun z : CayleyMarkedInput n m => (z.1, z.2.1)) =
      Prod.map (id : LabelledTree n → LabelledTree n) Prod.fst := rfl
  rw [show cayleyMarkedInputMeasure n m = (uniformCayleyLaw n).prod (μMarks.prod μClocks)
      from rfl,
    hfun, ← hmap]
  rfl

/-! ## Measurability and the tree-marks form of the pattern-race law -/

/-- The pattern-length family is measurable on the discrete tree-marks space. -/
theorem measurable_cayleyPatternLengthTreeMarks (m n : ℕ) (hn : 0 < n) :
    Measurable (cayleyPatternLengthTreeMarks m hn) :=
  measurable_of_countable _

/-- The pattern-race map read from the tree and marks is measurable. -/
theorem measurable_cayleyRaceTreeMarks (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    Measurable (fun q : (LabelledTree n × (Fin m → Fin n)) × (NonemptyPattern m → ℝ) =>
      patternRace T (cayleyPatternLengthTreeMarks m hn q.1) q.2) := by
  have hlam : Measurable (fun q : (LabelledTree n × (Fin m → Fin n)) × (NonemptyPattern m → ℝ) =>
      cayleyPatternLengthTreeMarks m hn q.1) :=
    (measurable_cayleyPatternLengthTreeMarks m n hn).comp measurable_fst
  have hpair : Measurable (fun q : (LabelledTree n × (Fin m → Fin n)) × (NonemptyPattern m → ℝ) =>
      (cayleyPatternLengthTreeMarks m hn q.1, q.2)) := hlam.prodMk measurable_snd
  exact (measurable_patternRace (m := m) T).comp hpair

/-- The Cayley pattern-race law only depends on the tree and marks, so it is the image of the
product of the tree-marks law with the exponential pattern clocks. -/
theorem cayleyPatternRaceLaw_eq_treeMarks (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    (cayleyPatternRaceLaw m n hn T : Measure (PairIndex m → ℝ × ℝ)) =
      ((cayleyTreeMarksLaw n m).prod (expLaw m : Measure (NonemptyPattern m → ℝ))).map
        (fun q : (LabelledTree n × (Fin m → Fin n)) × (NonemptyPattern m → ℝ) =>
          patternRace T (cayleyPatternLengthTreeMarks m hn q.1) q.2) := by
  set μ : Measure (CayleyMarkedInput n m) :=
    (cayleyMarkedInputLaw hn m : Measure (CayleyMarkedInput n m))
  set E : Measure (NonemptyPattern m → ℝ) := (expLaw m : Measure (NonemptyPattern m → ℝ))
  set φ : CayleyMarkedInput n m → LabelledTree n × (Fin m → Fin n) := fun z => (z.1, z.2.1)
  set F : (LabelledTree n × (Fin m → Fin n)) × (NonemptyPattern m → ℝ) →
      (PairIndex m → ℝ × ℝ) :=
    fun q => patternRace T (cayleyPatternLengthTreeMarks m hn q.1) q.2
  have hφ : Measurable φ := measurable_fst.prodMk measurable_snd.fst
  have hF : Measurable F := measurable_cayleyRaceTreeMarks m n hn T
  have h1 : (cayleyPatternRaceLaw m n hn T : Measure (PairIndex m → ℝ × ℝ)) =
      (μ.prod E).map (F ∘ Prod.map φ id) := by
    simp only [cayleyPatternRaceLaw, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod, μ, E, F, φ]
    rfl
  have h2 : (μ.prod E).map (F ∘ Prod.map φ id) = ((μ.map φ).prod E).map F := by
    rw [← Measure.map_map hF (hφ.prodMap measurable_id),
      ← Measure.map_prod_map μ E hφ measurable_id, Measure.map_id]
  have h3 : μ.map φ = cayleyTreeMarksLaw n m := by
    simp only [μ, φ]
    rw [show (cayleyMarkedInputLaw hn m : Measure (CayleyMarkedInput n m)) =
      cayleyMarkedInputMeasure n m from rfl]
    exact map_cayleyMarkedInputMeasure_dropClocks hn m
  rw [h1, h2, h3]

/-- At a fixed tree and sample, the pattern-race law with unit exponential pattern clocks
equals the finite-tree race law with iid rate-`1/√n` edge clocks. -/
theorem expLaw_map_patternRace_cayley (m : ℕ) {n : ℕ} (hn : 0 < n) (T : ℝ)
    (p : LabelledTree n × (Fin m → Fin n)) :
    ((expLaw m : Measure (NonemptyPattern m → ℝ)).map
        (fun E => patternRace T (cayleyPatternLengthTreeMarks m hn p) E)) =
      (Measure.pi (fun _ : p.1.1.edgeSet => expMeasure (1 / Real.sqrt n))).map
        (fun c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c) := by
  classical
  have h := map_finiteTreeRace_eq_patternRace (G := p.1.1) p.1.2 (r := (⟨0, hn⟩ : Fin n))
    (x := p.2) T hn
  rw [expLaw_toMeasure]
  exact h.symm

/-! ## The mixture over the tree and marks -/

private theorem measure_map_prod_eq_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    (f : α → β → γ) (hf : Measurable (fun p : α × β => f p.1 p.2)) :
    (μ.prod ν).map (fun p : α × β => f p.1 p.2) =
      μ.bind (fun a => ν.map (f a)) := by
  rw [Measure.prod_eq_of_sfinite]
  rw [Measure.map_bind (Measurable.map_prodMk_left (ν := ν)).aemeasurable hf.aemeasurable]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall (fun a => ?_))
  change Measure.map (fun p : α × β => f p.1 p.2) (Measure.map (Prod.mk a) ν) =
    Measure.map (f a) ν
  rw [Measure.map_map hf (measurable_prodMk_left (x := a))]
  rfl

/-- The law of the finite-tree race under the Cayley input, written as the mixture over the
tree and the marks of the fixed-(tree, marks) edge-clock law. -/
noncomputable def cayleyFiniteTreeRaceMeasure (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    Measure (PairIndex m → ℝ × ℝ) :=
  (cayleyTreeMarksLaw n m).bind (fun p =>
    (Measure.pi (fun _ : p.1.1.edgeSet => expMeasure (1 / Real.sqrt n))).map
      (fun c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c))

/-- The Cayley pattern-race law equals the mixture of the edge-clock finite-tree race laws. -/
theorem cayleyPatternRaceLaw_eq_bind_clockKernel (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    (cayleyPatternRaceLaw m n hn T : Measure (PairIndex m → ℝ × ℝ)) =
      cayleyFiniteTreeRaceMeasure m n hn T := by
  rw [cayleyFiniteTreeRaceMeasure, cayleyPatternRaceLaw_eq_treeMarks]
  rw [measure_map_prod_eq_bind (cayleyTreeMarksLaw n m)
    (expLaw m : Measure (NonemptyPattern m → ℝ))
    (fun p E => patternRace T (cayleyPatternLengthTreeMarks m hn p) E)
    (measurable_cayleyRaceTreeMarks m n hn T)]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall (fun p => ?_))
  change Measure.map (fun E => patternRace T (cayleyPatternLengthTreeMarks m hn p) E)
      (expLaw m : Measure (NonemptyPattern m → ℝ)) =
    Measure.map (fun c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c)
      (Measure.pi (fun _ : p.1.1.edgeSet => expMeasure (1 / Real.sqrt n)))
  exact expLaw_map_patternRace_cayley m hn T p

private theorem isProbabilityMeasure_cayleyTreeMarksLaw (n m : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (cayleyTreeMarksLaw n m) := by
  dsimp [cayleyTreeMarksLaw]
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : IsProbabilityMeasure (uniformCayleyLaw n) :=
    isProbabilityMeasure_uniformCayleyLaw (by omega)
  have h2 : IsProbabilityMeasure
      (Measure.pi (fun _ : Fin m =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))) := by
    let : ∀ _ : Fin m, IsProbabilityMeasure
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := fun _ => ⟨by
      rw [Measure.uniformOfFinset_apply]
      simp only [Set.mem_univ, Finset.filter_true]
      exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr Finset.univ_nonempty))
        (ENNReal.natCast_ne_top _)⟩
    infer_instance
  infer_instance

theorem isProbabilityMeasure_cayleyFiniteTreeRaceMeasure (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    IsProbabilityMeasure (cayleyFiniteTreeRaceMeasure m n hn T) := by
  have hbase : IsProbabilityMeasure (cayleyTreeMarksLaw n m) :=
    isProbabilityMeasure_cayleyTreeMarksLaw n m hn
  have hmeas : AEMeasurable (fun p : LabelledTree n × (Fin m → Fin n) =>
      (Measure.pi (fun _ : p.1.1.edgeSet => expMeasure (1 / Real.sqrt n))).map
        (fun c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c))
      (cayleyTreeMarksLaw n m) :=
    (measurable_of_countable _).aemeasurable
  refine isProbabilityMeasure_bind hmeas (Filter.Eventually.of_forall (fun p => ?_))
  have hrate : 0 < (1 / Real.sqrt (n : ℝ)) := by positivity
  have hprob : IsProbabilityMeasure (expMeasure (1 / Real.sqrt (n : ℝ))) :=
    isProbabilityMeasure_expMeasure hrate
  infer_instance

/-- The law of the finite-tree race under the Cayley input with iid rate-`1/√n` edge clocks. -/
noncomputable def cayleyFiniteTreeRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    ProbabilityMeasure (PairIndex m → ℝ × ℝ) :=
  ⟨cayleyFiniteTreeRaceMeasure m n hn T, isProbabilityMeasure_cayleyFiniteTreeRaceMeasure m n hn T⟩

/-- **The Cayley finite-tree race law equals the pattern-race law.** This is Note A of the K2
seal audit. -/
theorem cayleyFiniteTreeRaceLaw_eq_cayleyPatternRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyFiniteTreeRaceLaw m n hn T = cayleyPatternRaceLaw m n hn T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [cayleyFiniteTreeRaceLaw, cayleyFiniteTreeRaceMeasure]
  exact (cayleyPatternRaceLaw_eq_bind_clockKernel m n hn T).symm

/-! ## The fixed clock model on nonroot vertices -/

/-- Nonroot vertices of `Fin n`, indexing the edge clocks by their child endpoint via
`rootedEdgeEquiv`. -/
abbrev NonrootVertex (n : ℕ) (hn : 0 < n) := {v : Fin n // v ≠ (⟨0, hn⟩ : Fin n)}

private theorem map_pi_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [MeasurableSpace α] (e : ι ≃ κ) (ν : ι → Measure α)
    [∀ i, SigmaFinite (ν i)] :
    (Measure.pi ν).map (fun f : ι → α => fun k : κ => f (e.symm k)) =
      Measure.pi (fun k : κ => ν (e.symm k)) := by
  have h := Measure.pi_map_piCongrLeft (e := e) (β := fun _ : κ => α)
    (μ := fun k : κ => ν (e.symm k))
  simp only [Equiv.symm_apply_apply] at h
  convert h using 2
  funext f k
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

/-- Transporting iid edge clocks from nonroot vertices to the tree edges via `rootedEdgeEquiv`
preserves the iid exponential law. -/
theorem map_pi_rootedEdgeEquiv {n : ℕ} (hn : 0 < n) (G : LabelledTree n) :
    (Measure.pi (fun _ : NonrootVertex n hn => expMeasure (1 / Real.sqrt n))).map
      (fun κ : NonrootVertex n hn → ℝ => fun e : G.1.edgeSet =>
        κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv G.2 (⟨0, hn⟩ : Fin n)).symm e)) =
      Measure.pi (fun _ : G.1.edgeSet => expMeasure (1 / Real.sqrt n)) := by
  have hprob : IsProbabilityMeasure (expMeasure (1 / Real.sqrt (n : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  exact map_pi_equiv
    (BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv G.2 (⟨0, hn⟩ : Fin n))
    (fun _ => expMeasure (1 / Real.sqrt n))

private theorem measurable_fold_min_WithTop {m : ℕ} (s : Finset (NonemptyPattern m)) :
    Measurable (fun M : NonemptyPattern m → WithTop ℝ => s.fold min ⊤ (fun A => M A)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfun : (fun M : NonemptyPattern m → WithTop ℝ =>
          (insert a s).fold min ⊤ (fun A => M A)) =
          fun M => min (M a) (s.fold min ⊤ (fun A => M A)) := by
        funext M
        rw [Finset.fold_insert ha]
      rw [hfun]
      exact (measurable_pi_apply a).min ih

private theorem measurable_raceOfMin_cayley {m : ℕ} (T : ℝ) :
    Measurable (raceOfMin (m := m) T) := by
  apply measurable_pi_iff.mpr
  intro p
  have hside1 := measurable_fold_min_WithTop (sidePatterns p.1.1 p.1.2)
  have hside2 := measurable_fold_min_WithTop (sidePatterns p.1.2 p.1.1)
  have helig := measurable_fold_min_WithTop (eligiblePatterns p.1.1 p.1.2)
  have horient : Measurable (fun M : NonemptyPattern m → WithTop ℝ =>
      if (sidePatterns p.1.1 p.1.2).fold min ⊤ (fun A => M A) <
        (sidePatterns p.1.2 p.1.1).fold min ⊤ (fun A => M A) then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_lt hside1 hside2) measurable_const
  have hsep : Measurable (fun M : NonemptyPattern m → WithTop ℝ =>
      truncTop T ((eligiblePatterns p.1.1 p.1.2).fold min ⊤ (fun A => M A))) := by
    unfold truncTop
    exact (helig.untopD T).min measurable_const
  exact horient.prodMk hsep

private theorem measurable_minPatternClock_cayley {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α) :
    Measurable (minPatternClock hG r x) := by
  apply measurable_pi_iff.mpr
  intro A
  by_cases hA : (edgePatternBlock hG r x A).Nonempty
  · have hfun : (fun c : G.edgeSet → ℝ => minPatternClock hG r x c A) =
        fun c => (((edgePatternBlock hG r x A).inf' hA c : ℝ) : WithTop ℝ) := by
      funext c
      simp only [minPatternClock, minClockOfBlock]
      exact dite_eq_left hA
    rw [hfun]
    have hcont : Continuous (fun c : G.edgeSet → ℝ => (edgePatternBlock hG r x A).inf' hA c) :=
      Continuous.finset_inf'_apply hA (fun i _ => continuous_apply i)
    exact WithTop.measurable_coe.comp hcont.measurable
  · have hfun : (fun c : G.edgeSet → ℝ => minPatternClock hG r x c A) = fun _ => ⊤ := by
      funext c
      simp only [minPatternClock, minClockOfBlock]
      exact dite_eq_right hA
    rw [hfun]
    exact measurable_const

private theorem measurable_finiteTreeRace_cayley {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [Fintype G.edgeSet] (hG : G.IsTree) {m : ℕ} (r : α) (x : Fin m → α)
    (T : ℝ) :
    Measurable (finiteTreeRace hG r x T) :=
  (measurable_raceOfMin_cayley (m := m) T).comp (measurable_minPatternClock_cayley hG r x)

/-- The law of the finite-tree race under the Cayley input when clocks are indexed by nonroot
vertices. -/
noncomputable def cayleyVertexClockRaceMeasure (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    Measure (PairIndex m → ℝ × ℝ) :=
  ((cayleyTreeMarksLaw n m).prod
      (Measure.pi (fun _ : NonrootVertex n hn => expMeasure (1 / Real.sqrt n)))).map
    (fun q => finiteTreeRace q.1.1.2 (⟨0, hn⟩ : Fin n) q.1.2 T
      (fun e => q.2 ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv q.1.1.2 (⟨0, hn⟩ : Fin n)).symm e)))

private theorem measurable_vertexClockRace (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    Measurable (fun q : (LabelledTree n × (Fin m → Fin n)) × (NonrootVertex n hn → ℝ) =>
      finiteTreeRace q.1.1.2 (⟨0, hn⟩ : Fin n) q.1.2 T
        (fun e => q.2 ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv q.1.1.2 (⟨0, hn⟩ : Fin n)).symm e))) := by
  refine measurable_from_prod_countable_right (fun a => ?_)
  have hclock : Measurable (fun κ : NonrootVertex n hn → ℝ => fun e : a.1.1.edgeSet =>
      κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv a.1.2 (⟨0, hn⟩ : Fin n)).symm e)) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply _)
  exact (measurable_finiteTreeRace_cayley (G := a.1.1) a.1.2 (⟨0, hn⟩ : Fin n) a.2 T).comp hclock

/-- The vertex-indexed clock law equals the edge-set mixture law. -/
theorem cayleyVertexClockRaceMeasure_eq_cayleyFiniteTreeRaceMeasure
    (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyVertexClockRaceMeasure m n hn T = cayleyFiniteTreeRaceMeasure m n hn T := by
  have hprob : IsProbabilityMeasure (expMeasure (1 / Real.sqrt (n : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  rw [cayleyVertexClockRaceMeasure, cayleyFiniteTreeRaceMeasure]
  let f : (LabelledTree n × (Fin m → Fin n)) → (NonrootVertex n hn → ℝ) →
      (PairIndex m → ℝ × ℝ) :=
    fun p κ => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T
      (fun e => κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv p.1.2 (⟨0, hn⟩ : Fin n)).symm e))
  change ((cayleyTreeMarksLaw n m).prod
      (Measure.pi (fun _ : NonrootVertex n hn => expMeasure (1 / Real.sqrt n)))).map
        (fun q => f q.1 q.2) = _
  rw [measure_map_prod_eq_bind _ _ f (measurable_vertexClockRace m n hn T)]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall (fun p => ?_))
  change (Measure.pi (fun _ : NonrootVertex n hn => expMeasure (1 / Real.sqrt n))).map
      (fun κ : NonrootVertex n hn → ℝ => f p κ) =
    (Measure.pi (fun _ : p.1.1.edgeSet => expMeasure (1 / Real.sqrt n))).map
      (fun c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c)
  have hcomp : (fun κ : NonrootVertex n hn → ℝ => f p κ) =
      (fun c : p.1.1.edgeSet → ℝ => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c) ∘
        (fun κ : NonrootVertex n hn → ℝ => fun e : p.1.1.edgeSet =>
          κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv p.1.2 (⟨0, hn⟩ : Fin n)).symm e)) := rfl
  rw [hcomp]
  have hclock : Measurable (fun κ : NonrootVertex n hn → ℝ => fun e : p.1.1.edgeSet =>
      κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv p.1.2 (⟨0, hn⟩ : Fin n)).symm e)) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply _)
  rw [← Measure.map_map (measurable_finiteTreeRace_cayley (G := p.1.1) p.1.2
      (⟨0, hn⟩ : Fin n) p.2 T) hclock]
  rw [map_pi_rootedEdgeEquiv hn p.1]

theorem isProbabilityMeasure_cayleyVertexClockRaceMeasure (m n : ℕ) (hn : 0 < n)
    (T : ℝ) :
    IsProbabilityMeasure (cayleyVertexClockRaceMeasure m n hn T) := by
  rw [cayleyVertexClockRaceMeasure_eq_cayleyFiniteTreeRaceMeasure]
  exact isProbabilityMeasure_cayleyFiniteTreeRaceMeasure m n hn T

/-- The law of the finite-tree race under the Cayley input with iid rate-`1/√n` clocks indexed by
nonroot vertices. -/
noncomputable def cayleyVertexClockRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    ProbabilityMeasure (PairIndex m → ℝ × ℝ) :=
  ⟨cayleyVertexClockRaceMeasure m n hn T,
    isProbabilityMeasure_cayleyVertexClockRaceMeasure m n hn T⟩

/-- The nonroot-vertex clock model equals the Cayley pattern-race law. -/
theorem cayleyVertexClockRaceLaw_eq_cayleyPatternRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyVertexClockRaceLaw m n hn T = cayleyPatternRaceLaw m n hn T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [cayleyVertexClockRaceLaw, cayleyVertexClockRaceMeasure]
  exact cayleyVertexClockRaceMeasure_eq_cayleyFiniteTreeRaceMeasure m n hn T |>.trans
    (cayleyPatternRaceLaw_eq_bind_clockKernel m n hn T).symm

/-- The nonroot-vertex clock model equals the edge-set mixture model. -/
theorem cayleyVertexClockRaceLaw_eq_cayleyFiniteTreeRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyVertexClockRaceLaw m n hn T = cayleyFiniteTreeRaceLaw m n hn T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [cayleyVertexClockRaceLaw, cayleyFiniteTreeRaceLaw, cayleyVertexClockRaceMeasure,
    cayleyFiniteTreeRaceMeasure]
  exact cayleyVertexClockRaceMeasure_eq_cayleyFiniteTreeRaceMeasure m n hn T


/-! ## The all-vertex clock model -/

private theorem map_pi_subtype_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (p : ι → Prop) [DecidablePred p] :
    (Measure.pi (fun _ : ι => ν)).map (fun f : ι → α => fun k : {i // p i} => f k.1) =
      Measure.pi (fun _ : {i // p i} => ν) := by
  have h := measurePreserving_piEquivPiSubtypeProd (α := fun _ : ι => α)
    (μ := fun _ : ι => ν) p
  have hmap := h.map_eq
  have hcomp : (fun f : ι → α => fun k : {i // p i} => f k.1) =
      Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p) := by
    funext f k
    rfl
  rw [hcomp, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), hmap]
  rw [Measure.map_fst_prod]
  have hprob : IsProbabilityMeasure (Measure.pi (fun _ : {i // ¬ p i} => ν)) := inferInstance
  rw [measure_univ, one_smul]

/-- The law of the finite-tree race under the Cayley input with iid rate-`1/√n` clocks
indexed by all vertices (the root clock is unused). -/
noncomputable def cayleyAllVertexClockRaceMeasure (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    Measure (PairIndex m → ℝ × ℝ) :=
  ((cayleyTreeMarksLaw n m).prod
      (Measure.pi (fun _ : Fin n => expMeasure (1 / Real.sqrt n)))).map
    (fun q => finiteTreeRace q.1.1.2 (⟨0, hn⟩ : Fin n) q.1.2 T
      (fun e => q.2 (((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv q.1.1.2 (⟨0, hn⟩ : Fin n)).symm e).1)))

private theorem measurable_vertexClockSlice (m n : ℕ) (hn : 0 < n) (T : ℝ)
    (p : LabelledTree n × (Fin m → Fin n)) :
    Measurable (fun κ : NonrootVertex n hn → ℝ =>
      finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T
        (fun e => κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv p.1.2 (⟨0, hn⟩ : Fin n)).symm e))) := by
  have hclock : Measurable (fun κ : NonrootVertex n hn → ℝ => fun e : p.1.1.edgeSet =>
      κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv p.1.2 (⟨0, hn⟩ : Fin n)).symm e)) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply _)
  exact (measurable_finiteTreeRace_cayley (G := p.1.1) p.1.2 (⟨0, hn⟩ : Fin n) p.2 T).comp hclock

private theorem measurable_allVertexClockRace (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    Measurable (fun q : (LabelledTree n × (Fin m → Fin n)) × (Fin n → ℝ) =>
      finiteTreeRace q.1.1.2 (⟨0, hn⟩ : Fin n) q.1.2 T
        (fun e => q.2 (((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv q.1.1.2 (⟨0, hn⟩ : Fin n)).symm e).1))) := by
  refine measurable_from_prod_countable_right (fun a => ?_)
  have hclock : Measurable (fun κ : Fin n → ℝ => fun e : a.1.1.edgeSet =>
      κ (((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv a.1.2 (⟨0, hn⟩ : Fin n)).symm e).1)) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply _)
  exact (measurable_finiteTreeRace_cayley (G := a.1.1) a.1.2 (⟨0, hn⟩ : Fin n) a.2 T).comp hclock

/-- The all-vertex clock model equals the nonroot-vertex clock model. -/
theorem cayleyAllVertexClockRaceMeasure_eq_cayleyVertexClockRaceMeasure
    (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyAllVertexClockRaceMeasure m n hn T = cayleyVertexClockRaceMeasure m n hn T := by
  have hprob : IsProbabilityMeasure (expMeasure (1 / Real.sqrt (n : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  simp only [cayleyAllVertexClockRaceMeasure, cayleyVertexClockRaceMeasure]
  -- compare the two product maps through the restriction to nonroot vertices
  let f : (LabelledTree n × (Fin m → Fin n)) → (Fin n → ℝ) → (PairIndex m → ℝ × ℝ) :=
    fun p κ => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T
      (fun e => κ (((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv p.1.2 (⟨0, hn⟩ : Fin n)).symm e).1))
  let g : (LabelledTree n × (Fin m → Fin n)) → (NonrootVertex n hn → ℝ) → (PairIndex m → ℝ × ℝ) :=
    fun p κ => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T
      (fun e => κ ((BGW.Fragmentation.CayleyCutComparisonAux.rootedEdgeEquiv p.1.2 (⟨0, hn⟩ : Fin n)).symm e))
  change ((cayleyTreeMarksLaw n m).prod
      (Measure.pi (fun _ : Fin n => expMeasure (1 / Real.sqrt n)))).map
        (fun q => f q.1 q.2) =
    ((cayleyTreeMarksLaw n m).prod
      (Measure.pi (fun _ : NonrootVertex n hn => expMeasure (1 / Real.sqrt n)))).map
        (fun q => g q.1 q.2)
  rw [measure_map_prod_eq_bind _ _ f (measurable_allVertexClockRace m n hn T)]
  rw [measure_map_prod_eq_bind _ _ g (measurable_vertexClockRace m n hn T)]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall (fun p => ?_))
  change (Measure.pi (fun _ : Fin n => expMeasure (1 / Real.sqrt n))).map (fun κ => f p κ) =
    (Measure.pi (fun _ : NonrootVertex n hn => expMeasure (1 / Real.sqrt n))).map (fun κ => g p κ)
  have hrestrict : (fun κ : Fin n → ℝ => fun v : NonrootVertex n hn => κ v.1) =
      fun κ (v : NonrootVertex n hn) => κ v.1 := rfl
  have hcomp : (fun κ : Fin n → ℝ => f p κ) =
      (fun κ : NonrootVertex n hn → ℝ => g p κ) ∘
        (fun κ : Fin n → ℝ => fun v : NonrootVertex n hn => κ v.1) := rfl
  rw [hcomp]
  have hmeas_restrict : Measurable (fun κ : Fin n → ℝ => fun v : NonrootVertex n hn => κ v.1) :=
    measurable_pi_iff.mpr (fun v => measurable_pi_apply v.1)
  rw [← Measure.map_map (measurable_vertexClockSlice m n hn T p) hmeas_restrict]
  have hrestrict_meas : (Measure.pi (fun _ : Fin n => expMeasure (1 / Real.sqrt n))).map
      (fun κ : Fin n → ℝ => fun v : NonrootVertex n hn => κ v.1) =
      Measure.pi (fun _ : NonrootVertex n hn => expMeasure (1 / Real.sqrt n)) :=
    map_pi_subtype_const (expMeasure (1 / Real.sqrt n)) (fun v : Fin n => v ≠ (⟨0, hn⟩ : Fin n))
  rw [hrestrict_meas]

theorem isProbabilityMeasure_cayleyAllVertexClockRaceMeasure (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    IsProbabilityMeasure (cayleyAllVertexClockRaceMeasure m n hn T) := by
  rw [cayleyAllVertexClockRaceMeasure_eq_cayleyVertexClockRaceMeasure]
  exact isProbabilityMeasure_cayleyVertexClockRaceMeasure m n hn T

/-- The law of the finite-tree race under the Cayley input with iid rate-`1/√n` clocks
indexed by all vertices (the root clock is unused). -/
noncomputable def cayleyAllVertexClockRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    ProbabilityMeasure (PairIndex m → ℝ × ℝ) :=
  ⟨cayleyAllVertexClockRaceMeasure m n hn T,
    isProbabilityMeasure_cayleyAllVertexClockRaceMeasure m n hn T⟩

theorem cayleyAllVertexClockRaceLaw_eq_cayleyVertexClockRaceLaw
    (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyAllVertexClockRaceLaw m n hn T = cayleyVertexClockRaceLaw m n hn T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [cayleyAllVertexClockRaceLaw, cayleyVertexClockRaceLaw,
    cayleyAllVertexClockRaceMeasure, cayleyVertexClockRaceMeasure]
  exact cayleyAllVertexClockRaceMeasure_eq_cayleyVertexClockRaceMeasure m n hn T

theorem cayleyAllVertexClockRaceLaw_eq_cayleyFiniteTreeRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyAllVertexClockRaceLaw m n hn T = cayleyFiniteTreeRaceLaw m n hn T :=
  (cayleyAllVertexClockRaceLaw_eq_cayleyVertexClockRaceLaw m n hn T).trans
    (cayleyVertexClockRaceLaw_eq_cayleyFiniteTreeRaceLaw m n hn T)

theorem cayleyAllVertexClockRaceLaw_eq_cayleyPatternRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyAllVertexClockRaceLaw m n hn T = cayleyPatternRaceLaw m n hn T :=
  (cayleyAllVertexClockRaceLaw_eq_cayleyVertexClockRaceLaw m n hn T).trans
    (cayleyVertexClockRaceLaw_eq_cayleyPatternRaceLaw m n hn T)

/-! ## The BGW `CayleyClockLabel` source model -/

private theorem map_pi_sumInl {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : ι ⊕ κ => ν)).map (fun c : ι ⊕ κ → α => fun i : ι => c (.inl i)) =
      Measure.pi (fun _ : ι => ν) := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ κ => α)
    (μ := fun _ : ι ⊕ κ => ν)
  have hmap := h.map_eq
  have hcomp : (fun c : ι ⊕ κ → α => fun i : ι => c (.inl i)) =
      Prod.fst ∘ (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => α)) := by
    funext c i
    rfl
  rw [hcomp, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), hmap]
  rw [Measure.map_fst_prod]
  have hprob : IsProbabilityMeasure (Measure.pi (fun _ : κ => ν)) := inferInstance
  rw [measure_univ, one_smul]

/-- Restricting iid clocks on `CayleyClockLabel n` to the edges of a tree via `Sum.inl` gives
iid edge clocks. -/
theorem map_pi_clockLabel_edges {n : ℕ} (hn : 0 < n) (G : LabelledTree n) :
    (Measure.pi (fun _ : CayleyClockLabel n => expMeasure (1 / Real.sqrt n))).map
      (fun c : CayleyClockLabel n → ℝ => fun e : G.1.edgeSet => c (Sum.inl e.val)) =
      Measure.pi (fun _ : G.1.edgeSet => expMeasure (1 / Real.sqrt n)) := by
  classical
  have hprob : IsProbabilityMeasure (expMeasure (1 / Real.sqrt (n : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have h1 := map_pi_sumInl (ι := Sym2 (Fin n)) (κ := Fin n)
    (α := ℝ) (ν := expMeasure (1 / Real.sqrt (n : ℝ)))
  have h2 := map_pi_subtype_const (ι := Sym2 (Fin n)) (α := ℝ)
    (ν := expMeasure (1 / Real.sqrt (n : ℝ))) (p := fun e : Sym2 (Fin n) => e ∈ G.1.edgeSet)
  have hg : Measurable (fun c : Sym2 (Fin n) → ℝ => fun e : G.1.edgeSet => c e.val) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply e.val)
  have hf : Measurable (fun c : CayleyClockLabel n → ℝ => fun e : Sym2 (Fin n) => c (Sum.inl e)) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply (Sum.inl e))
  have hcomp : (fun c : CayleyClockLabel n → ℝ => fun e : G.1.edgeSet => c (Sum.inl e.val)) =
      (fun c : Sym2 (Fin n) → ℝ => fun e : G.1.edgeSet => c e.val) ∘
        (fun c : CayleyClockLabel n → ℝ => fun e : Sym2 (Fin n) => c (Sum.inl e)) := rfl
  rw [hcomp, ← Measure.map_map hg hf, h1, h2]
  congr 1
  exact Subsingleton.elim _ _

/-- The law of the finite-tree race read directly from BGW's marked Cayley source law. -/
noncomputable def cayleyClockLabelRaceMeasure (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    Measure (PairIndex m → ℝ × ℝ) :=
  (cayleyMarkedInputMeasure n m).map
    (fun z : CayleyMarkedInput n m =>
      finiteTreeRace z.1.2 (⟨0, hn⟩ : Fin n) z.2.1 T (fun e => z.2.2 (Sum.inl e.val)))

/-- The `CayleyClockLabel` source model equals the edge-set mixture law. -/
theorem cayleyClockLabelRaceMeasure_eq_cayleyFiniteTreeRaceMeasure
    (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyClockLabelRaceMeasure m n hn T = cayleyFiniteTreeRaceMeasure m n hn T := by
  have hprob : IsProbabilityMeasure (expMeasure (1 / Real.sqrt (n : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let μMarks : Measure (Fin m → Fin n) :=
    Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))
  let μClocks : Measure (CayleyClockLabel n → ℝ) :=
    Measure.pi (fun _ : CayleyClockLabel n => expMeasure (1 / Real.sqrt n))
  let M : Measure ((LabelledTree n × (Fin m → Fin n)) × (CayleyClockLabel n → ℝ)) :=
    ((uniformCayleyLaw n).prod μMarks).prod μClocks
  have hM : M.map MeasurableEquiv.prodAssoc = cayleyMarkedInputMeasure n m := by
    have hclocks : IsProbabilityMeasure (cayleyClockSourceLaw n (1 / Real.sqrt n)) :=
      isProbabilityMeasure_cayleyClockSourceLaw n (by positivity)
    have hsrc : M = ((uniformCayleyLaw n).prod μMarks).prod
        (cayleyClockSourceLaw n (1 / Real.sqrt n)) := by
      dsimp [M, μMarks, μClocks]
      rfl
    rw [hsrc]
    exact Measure.prodAssoc_prod
  let f : (LabelledTree n × (Fin m → Fin n)) → (CayleyClockLabel n → ℝ) →
      (PairIndex m → ℝ × ℝ) :=
    fun p c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T (fun e => c (Sum.inl e.val))
  have hmeas_f : Measurable (fun q : (LabelledTree n × (Fin m → Fin n)) × (CayleyClockLabel n → ℝ) =>
      f q.1 q.2) := by
    refine measurable_from_prod_countable_right (fun a => ?_)
    have hclock : Measurable (fun c : CayleyClockLabel n → ℝ => fun e : a.1.1.edgeSet =>
        c (Sum.inl e.val)) :=
      measurable_pi_iff.mpr (fun e => measurable_pi_apply (Sum.inl e.val))
    exact (measurable_finiteTreeRace_cayley (G := a.1.1) a.1.2 (⟨0, hn⟩ : Fin n) a.2 T).comp hclock
  have hmeas_F : Measurable (fun z : CayleyMarkedInput n m =>
      finiteTreeRace z.1.2 (⟨0, hn⟩ : Fin n) z.2.1 T (fun e => z.2.2 (Sum.inl e.val))) := by
    refine measurable_from_prod_countable_right (fun G : LabelledTree n => ?_)
    refine measurable_from_prod_countable_right (fun x : Fin m → Fin n => ?_)
    have hclock : Measurable (fun c : CayleyClockLabel n → ℝ => fun e : G.1.edgeSet =>
        c (Sum.inl e.val)) :=
      measurable_pi_iff.mpr (fun e => measurable_pi_apply (Sum.inl e.val))
    exact (measurable_finiteTreeRace_cayley (G := G.1) G.2 (⟨0, hn⟩ : Fin n) x T).comp hclock
  have hstep1 : (cayleyMarkedInputMeasure n m).map
      (fun z : CayleyMarkedInput n m =>
        finiteTreeRace z.1.2 (⟨0, hn⟩ : Fin n) z.2.1 T (fun e => z.2.2 (Sum.inl e.val))) =
      M.map (fun q => f q.1 q.2) := by
    rw [← hM, Measure.map_map hmeas_F (MeasurableEquiv.measurable _)]
    rfl
  have hstep2 : M.map (fun q => f q.1 q.2) =
      (cayleyTreeMarksLaw n m).bind (fun p => μClocks.map (fun c => f p c)) := by
    have hsrc : M = ((uniformCayleyLaw n).prod μMarks).prod μClocks := rfl
    rw [hsrc, measure_map_prod_eq_bind _ _ f hmeas_f]
    rfl
  rw [cayleyClockLabelRaceMeasure, hstep1, hstep2]
  have htarget : cayleyFiniteTreeRaceMeasure m n hn T =
      (cayleyTreeMarksLaw n m).bind (fun p =>
        (Measure.pi (fun _ : p.1.1.edgeSet => expMeasure (1 / Real.sqrt n))).map
          (fun c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c)) := rfl
  rw [htarget]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall (fun p => ?_))
  change (Measure.pi (fun _ : CayleyClockLabel n => expMeasure (1 / Real.sqrt n))).map
      (fun c : CayleyClockLabel n → ℝ => f p c) =
    (Measure.pi (fun _ : p.1.1.edgeSet => expMeasure (1 / Real.sqrt n))).map
      (fun c => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c)
  have hcomp : (fun c : CayleyClockLabel n → ℝ => f p c) =
      (fun c : p.1.1.edgeSet → ℝ => finiteTreeRace p.1.2 (⟨0, hn⟩ : Fin n) p.2 T c) ∘
        (fun c : CayleyClockLabel n → ℝ => fun e : p.1.1.edgeSet => c (Sum.inl e.val)) := rfl
  rw [hcomp]
  have hclock_meas : Measurable (fun c : CayleyClockLabel n → ℝ => fun e : p.1.1.edgeSet =>
      c (Sum.inl e.val)) :=
    measurable_pi_iff.mpr (fun e => measurable_pi_apply (Sum.inl e.val))
  rw [← Measure.map_map (measurable_finiteTreeRace_cayley (G := p.1.1) p.1.2
      (⟨0, hn⟩ : Fin n) p.2 T) hclock_meas]
  rw [map_pi_clockLabel_edges hn p.1]

theorem isProbabilityMeasure_cayleyClockLabelRaceMeasure (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    IsProbabilityMeasure (cayleyClockLabelRaceMeasure m n hn T) := by
  rw [cayleyClockLabelRaceMeasure_eq_cayleyFiniteTreeRaceMeasure]
  exact isProbabilityMeasure_cayleyFiniteTreeRaceMeasure m n hn T

/-- The law of the finite-tree race under BGW's marked Cayley source law. -/
noncomputable def cayleyClockLabelRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    ProbabilityMeasure (PairIndex m → ℝ × ℝ) :=
  (cayleyMarkedInputLaw hn m).map
    (fun z : CayleyMarkedInput n m =>
      finiteTreeRace z.1.2 (⟨0, hn⟩ : Fin n) z.2.1 T (fun e => z.2.2 (Sum.inl e.val)))

theorem cayleyClockLabelRaceLaw_eq_cayleyFiniteTreeRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyClockLabelRaceLaw m n hn T = cayleyFiniteTreeRaceLaw m n hn T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [cayleyClockLabelRaceLaw, cayleyFiniteTreeRaceLaw, cayleyFiniteTreeRaceMeasure]
  exact cayleyClockLabelRaceMeasure_eq_cayleyFiniteTreeRaceMeasure m n hn T

theorem cayleyClockLabelRaceLaw_eq_cayleyPatternRaceLaw (m n : ℕ) (hn : 0 < n) (T : ℝ) :
    cayleyClockLabelRaceLaw m n hn T = cayleyPatternRaceLaw m n hn T :=
  (cayleyClockLabelRaceLaw_eq_cayleyFiniteTreeRaceLaw m n hn T).trans
    (cayleyFiniteTreeRaceLaw_eq_cayleyPatternRaceLaw m n hn T)

/-! ## Convergence to the Brownian CRT pattern race -/

/-- **Convergence of the Cayley finite-tree race law.** Combining the identification with
`cayleyPatternRaceLaw` and K2c, the finite-tree race under the Cayley input converges in law to
the Brownian CRT pattern race `limitPatternRaceLaw m T`. -/
theorem tendsto_cayleyFiniteTreeRaceLaw (m : ℕ) (T : ℝ) :
    Tendsto (fun n : ℕ => cayleyFiniteTreeRaceLaw m (n + 1) (Nat.zero_lt_succ n) T) atTop
      (𝓝 (limitPatternRaceLaw m T)) := by
  simpa only [cayleyFiniteTreeRaceLaw_eq_cayleyPatternRaceLaw] using
    tendsto_cayley_patternRace_law m T

/-- Convergence of the `CayleyClockLabel` source model of the finite-tree race. -/
theorem tendsto_cayleyClockLabelRaceLaw (m : ℕ) (T : ℝ) :
    Tendsto (fun n : ℕ => cayleyClockLabelRaceLaw m (n + 1) (Nat.zero_lt_succ n) T) atTop
      (𝓝 (limitPatternRaceLaw m T)) := by
  simpa only [cayleyClockLabelRaceLaw_eq_cayleyPatternRaceLaw] using
    tendsto_cayley_patternRace_law m T

/-- Convergence of the all-vertex clock model of the finite-tree race. -/
theorem tendsto_cayleyAllVertexClockRaceLaw (m : ℕ) (T : ℝ) :
    Tendsto (fun n : ℕ => cayleyAllVertexClockRaceLaw m (n + 1) (Nat.zero_lt_succ n) T) atTop
      (𝓝 (limitPatternRaceLaw m T)) := by
  simpa only [cayleyAllVertexClockRaceLaw_eq_cayleyPatternRaceLaw] using
    tendsto_cayley_patternRace_law m T

/-- Convergence of the nonroot-vertex clock model of the finite-tree race. -/
theorem tendsto_cayleyVertexClockRaceLaw (m : ℕ) (T : ℝ) :
    Tendsto (fun n : ℕ => cayleyVertexClockRaceLaw m (n + 1) (Nat.zero_lt_succ n) T) atTop
      (𝓝 (limitPatternRaceLaw m T)) := by
  simpa only [cayleyVertexClockRaceLaw_eq_cayleyPatternRaceLaw] using
    tendsto_cayley_patternRace_law m T

end

end AdditiveCoalescentCoupling.Pattern
