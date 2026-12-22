/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.SampledRankWeight
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure

/-!
# Carrier bridge for the sampled Pac-Man graph law (Proposition 3.18, K5a)

K3 (`Nodes/SampledRankWeight.lean`) uses edge clocks indexed by `CayleyClockLabel` and
independent uniform marks, while K4 (`Nodes/PrimTruncation.lean`) uses vertex clocks indexed by
`E n`, child orders, and a single uniform vertex.  This module proves the law transport between
the two carriers and transfers K4's single-vertex truncation bound to the `k` marks of K3, by a
union bound over the marks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators Topology unitInterval symmDiff

namespace AdditiveCoalescentCoupling.SampledPacGraph

open AdditiveCoalescentCoupling.Pattern
open AdditiveCoalescentCoupling.Prim
open AdditiveCoalescentCoupling.PrimDiscovery
open AdditiveCoalescentCoupling.PrimDiscoveryLaw
open AdditiveCoalescentCoupling.PrimClockCount
open AdditiveCoalescentCoupling.PrimTruncation
open AdditiveCoalescentCoupling.PrimWalkLimit
open AdditiveCoalescentCoupling.SampledRankWeight
open AdditiveCoalescentCoupling.EmpiricalPreceding
open BGW.Fragmentation
open BGW.Fragmentation.BrownianCutDistanceLaw
open BGW.MetricMeasure
open scoped BGW.MetricMeasure.RootedArcCompletion BGW.MetricMeasure.RootedSampledReconstruction
open BGW.Fragmentation.CayleyCutComparisonAux
open BGW.Fragmentation.CayleyCutCompensatorAuxClock
open BGW.Combinatorics
open BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-! ## The carrier bridge -/

/-- The vertex-indexed clock field induced by the edge clocks of a labelled tree, via
`rootedEdgeEquiv`. -/
def vertexClockField {n : ℕ} (T : LabelledTree (n + 1))
    (c : CayleyClockLabel (n + 1) → ℝ) : E n → ℝ :=
  fun v => cayleyVertexClock T c v.1

theorem measurable_vertexClockField {n : ℕ} (T : LabelledTree (n + 1)) :
    Measurable (vertexClockField T) := by
  classical
  refine measurable_pi_iff.mpr fun v => ?_
  exact (measurable_pi_apply v.1).comp (measurable_cayleyVertexClock T)

/-- A fixed child order on a labelled Cayley tree, used to identify K4's carrier with its
order-free projection. -/
noncomputable def defaultChildOrder {n : ℕ} (T : LabelledTree (n + 1)) : ChildOrders T :=
  Classical.choice (nonempty_childOrders T)

/-- K4's carrier with the irrelevant child orders projected away. -/
abbrev coreCarrier (n : ℕ) : Type :=
  LabelledTree (n + 1) × ((E n → ℝ) × V n)

/-- K4's projection forgetting child orders. -/
def projectJoint {n : ℕ} :
    ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n → coreCarrier n :=
  fun p => (p.1.1.1, (p.1.2, p.2))

/-- The order-free finite Cayley law: tree, vertex clocks and one uniform vertex. -/
noncomputable def coreLaw (n : ℕ) : Measure (coreCarrier n) :=
  (uniformCayleyLaw (n + 1)).prod
    ((clockLaw (E := E n) (clockRate n)).prod (vertexLaw n))

instance sampledPacGraphCoreLawIsProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (coreLaw n) := by
  unfold coreLaw
  have hU : IsProbabilityMeasure (uniformCayleyLaw (n + 1)) :=
    isProbabilityMeasure_uniformCayleyLaw (Nat.succ_le_succ (Nat.zero_le n))
  have hC : IsProbabilityMeasure (clockLaw (E := E n) (clockRate n)) :=
    primDiscoveryLawClockLawIsProbabilityMeasure n
  have hV : IsProbabilityMeasure (vertexLaw n) := primTruncationVertexIsProbabilityMeasure n
  let _ : IsProbabilityMeasure (uniformCayleyLaw (n + 1)) := hU
  let _ : IsProbabilityMeasure (clockLaw (E := E n) (clockRate n)) := hC
  let _ : IsProbabilityMeasure (vertexLaw n) := hV
  infer_instance

/-- The map from K3's carrier to the order-free K4 carrier, taking the `i`-th mark and the
vertex clocks induced by the edge clocks. -/
def sampleToCore (n k : ℕ) (i : Fin k)
    (p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) : coreCarrier n :=
  (p.1.1, (vertexClockField p.1.1 p.1.2.2, p.1.2.1 i))

theorem measurable_sampleToCore (n k : ℕ) (i : Fin k) : Measurable (sampleToCore n k i) := by
  classical
  have hT : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) => p.1.1) :=
    measurable_fst.fst
  have hmarks : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      p.1.2.1 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd.fst
  have hclk : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      vertexClockField p.1.1 p.1.2.2) := by
    have hc : Measurable (fun z : CayleyMarkedInput (n + 1) k => z.2.2) :=
      measurable_snd.comp measurable_snd
    have hfv : Measurable (fun z : CayleyMarkedInput (n + 1) k => vertexClockField z.1 z.2.2) := by
      apply measurable_from_prod_countable_right
      intro T
      exact (measurable_vertexClockField T).comp measurable_snd
    exact hfv.comp measurable_fst
  exact hT.prodMk (hclk.prodMk hmarks)

/-! ### Product-measure marginal tools -/

private theorem map_pi_restrict_subtype {A β : Type*} [Fintype A] [MeasurableSpace β]
    (s : Set A) [DecidablePred (· ∈ s)]
    {μ : Measure β} [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : A => μ)).map (fun f : A → β => fun i : {a : A // a ∈ s} => f i.1) =
      Measure.pi (fun _ : {a : A // a ∈ s} => μ) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : A => β) (fun a => a ∈ s)
  have he : MeasurePreserving e (Measure.pi (fun _ : A => μ))
      ((Measure.pi (fun _ : {a : A // a ∈ s} => μ)).prod
        (Measure.pi (fun _ : {a : A // ¬a ∈ s} => μ))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : A => μ) (fun a => a ∈ s)
  have hfst : MeasurePreserving
      (Prod.fst : ({a : A // a ∈ s} → β) × ({a : A // ¬a ∈ s} → β) →
        ({a : A // a ∈ s} → β))
      ((Measure.pi (fun _ : {a : A // a ∈ s} => μ)).prod
        (Measure.pi (fun _ : {a : A // ¬a ∈ s} => μ)))
      (Measure.pi (fun _ : {a : A // a ∈ s} => μ)) :=
    measurePreserving_fst
  have h := hfst.comp he
  convert h.map_eq using 1
  ext f i
  rfl

private theorem map_pi_equiv {ι κ β : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace β]
    (e : ι ≃ κ) (ν : ι → Measure β) [∀ i, SigmaFinite (ν i)] :
    (Measure.pi ν).map (fun f : ι → β => fun k : κ => f (e.symm k)) =
      Measure.pi (fun k : κ => ν (e.symm k)) := by
  classical
  have h := Measure.pi_map_piCongrLeft (e := e) (β := fun _ : κ => β)
    (μ := fun k : κ => ν (e.symm k))
  have h_apply : (MeasurableEquiv.piCongrLeft (fun _ : κ => β) e :
      (ι → β) → (κ → β)) = fun f k => f (e.symm k) := by
    funext f k
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simpa [h_apply] using h

private theorem map_sum_inl_pi {A B β : Type*} [Fintype A] [Fintype B] [MeasurableSpace β]
    {μ : Measure β} [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : A ⊕ B => μ)).map (fun f : A ⊕ B → β => fun a : A => f (.inl a)) =
      Measure.pi (fun _ : A => μ) := by
  classical
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => β)
  have he : MeasurePreserving e (Measure.pi (fun _ : A ⊕ B => μ))
      ((Measure.pi (fun _ : A => μ)).prod (Measure.pi (fun _ : B => μ))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ B => μ)
  have hfst : MeasurePreserving
      (Prod.fst : (A → β) × (B → β) → (A → β))
      ((Measure.pi (fun _ : A => μ)).prod (Measure.pi (fun _ : B => μ)))
      (Measure.pi (fun _ : A => μ)) :=
    measurePreserving_fst
  have h := hfst.comp he
  convert h.map_eq using 1
  ext f a
  rfl

private theorem map_cayleyClock_to_vertexClock {n : ℕ} (T : LabelledTree (n + 1)) :
    (cayleyClockSourceLaw (n + 1) (clockRate n)).map
      (fun c : CayleyClockLabel (n + 1) → ℝ =>
        fun v : E n => c (.inl (rootedEdgeEquiv T.2 (root n) v).val)) =
      clockLaw (E := E n) (clockRate n) := by
  classical
  let rate : ℝ := clockRate n
  have hrate : 0 < rate := clockRate_pos n
  let μ : Measure ℝ := expMeasure rate
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hrate
  let _ : IsProbabilityMeasure μ := hμprob
  have hSum : (Measure.pi (fun _ : CayleyClockLabel (n + 1) => μ)).map
      (fun c : CayleyClockLabel (n + 1) → ℝ => fun a : Sym2 (Fin (n + 1)) => c (.inl a)) =
      Measure.pi (fun _ : Sym2 (Fin (n + 1)) => μ) := by
    simpa using map_sum_inl_pi (A := Sym2 (Fin (n + 1))) (B := Fin (n + 1)) (μ := μ)
  have hRestr : (Measure.pi (fun _ : Sym2 (Fin (n + 1)) => μ)).map
      (fun f : Sym2 (Fin (n + 1)) → ℝ => fun e : T.1.edgeSet => f e.val) =
      Measure.pi (fun _ : T.1.edgeSet => μ) :=
    map_pi_restrict_subtype (s := T.1.edgeSet) (μ := μ)
  have hEdgeToVertex : (Measure.pi (fun _ : T.1.edgeSet => μ)).map
      (fun f : T.1.edgeSet → ℝ => fun v : E n =>
        f (rootedEdgeEquiv T.2 (root n) v)) =
      Measure.pi (fun _ : E n => μ) := by
    let e : E n ≃ T.1.edgeSet := rootedEdgeEquiv T.2 (root n)
    have h := map_pi_equiv (e := e.symm) (ν := fun _ : T.1.edgeSet => μ)
    simpa [e] using h
  have hcomp : (fun c : CayleyClockLabel (n + 1) → ℝ =>
        fun v : E n => c (.inl (rootedEdgeEquiv T.2 (root n) v).val)) =
      ((fun f : T.1.edgeSet → ℝ => fun v : E n =>
          f (rootedEdgeEquiv T.2 (root n) v)) ∘
        ((fun f : Sym2 (Fin (n + 1)) → ℝ => fun e : T.1.edgeSet => f e.val) ∘
          (fun c : CayleyClockLabel (n + 1) → ℝ =>
            fun a : Sym2 (Fin (n + 1)) => c (.inl a)))) := by
    funext c v
    rfl
  have hmeas1 : Measurable (fun c : CayleyClockLabel (n + 1) → ℝ =>
      fun a : Sym2 (Fin (n + 1)) => c (.inl a)) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hmeas2 : Measurable (fun f : Sym2 (Fin (n + 1)) → ℝ =>
      fun e : T.1.edgeSet => f e.val) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply _
  have hmeas3 : Measurable (fun f : T.1.edgeSet → ℝ => fun v : E n =>
      f (rootedEdgeEquiv T.2 (root n) v)) :=
    measurable_pi_iff.mpr fun v => measurable_pi_apply _
  change (Measure.pi (fun _ : CayleyClockLabel (n + 1) => μ)).map
      (fun c : CayleyClockLabel (n + 1) → ℝ =>
        fun v : E n => c (.inl (rootedEdgeEquiv T.2 (root n) v).val)) =
    Measure.pi (fun _ : E n => μ)
  rw [hcomp]
  rw [← Measure.map_map hmeas3 (hmeas2.comp hmeas1)]
  rw [← Measure.map_map hmeas2 hmeas1]
  rw [hSum, hRestr, hEdgeToVertex]

private theorem map_marks_clocks_to_clock_vertex {n k : ℕ} (T : LabelledTree (n + 1))
    (i : Fin k) :
    ((Measure.pi (fun _ : Fin k =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1))))).prod
        (cayleyClockSourceLaw (n + 1) (clockRate n))).map
      (fun q : (Fin k → Fin (n + 1)) × (CayleyClockLabel (n + 1) → ℝ) =>
        (vertexClockField T q.2, q.1 i)) =
      (clockLaw (E := E n) (clockRate n)).prod (vertexLaw n) := by
  classical
  let U : Measure (Fin (n + 1)) :=
    Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  have hU : IsProbabilityMeasure U := by
    refine ⟨?_⟩
    unfold U
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)
  let _ : IsProbabilityMeasure U := hU
  let marks : Measure (Fin k → Fin (n + 1)) := Measure.pi (fun _ : Fin k => U)
  let clocks : Measure (CayleyClockLabel (n + 1) → ℝ) :=
    cayleyClockSourceLaw (n + 1) (clockRate n)
  have hClocksProb : IsProbabilityMeasure clocks := by
    dsimp [clocks]
    exact isProbabilityMeasure_cayleyClockSourceLaw (n + 1) (clockRate_pos n)
  let _ : IsProbabilityMeasure clocks := hClocksProb
  have hMarks : marks.map (fun x : Fin k → Fin (n + 1) => x i) = U :=
    (measurePreserving_eval (fun _ : Fin k => U) i).map_eq
  have hVF : vertexClockField T = fun (c : CayleyClockLabel (n + 1) → ℝ) (v : E n) =>
      c (.inl (rootedEdgeEquiv T.2 (root n) v).val) := by
    funext c v
    change cayleyVertexClock T c v.1 = c (.inl (rootedEdgeEquiv T.2 (root n) v).val)
    unfold cayleyVertexClock edgeClock
    rw [dite_eq_right v.2]
  have hClk : clocks.map (vertexClockField T) = clockLaw (E := E n) (clockRate n) := by
    rw [hVF]
    exact map_cayleyClock_to_vertexClock T
  have hmeasMarks : Measurable (fun x : Fin k → Fin (n + 1) => x i) := measurable_pi_apply i
  have hmeasClk : Measurable (vertexClockField T) := measurable_vertexClockField T
  have hprod : (marks.prod clocks).map
        (Prod.map (fun x : Fin k → Fin (n + 1) => x i) (vertexClockField T)) =
      U.prod (clockLaw (E := E n) (clockRate n)) := by
    rw [← Measure.map_prod_map marks clocks hmeasMarks hmeasClk, hMarks, hClk]
  have hfun : (fun q : (Fin k → Fin (n + 1)) × (CayleyClockLabel (n + 1) → ℝ) =>
        (vertexClockField T q.2, q.1 i)) =
      Prod.swap ∘ Prod.map (fun x : Fin k → Fin (n + 1) => x i) (vertexClockField T) := by
    funext q
    rfl
  rw [hfun, ← Measure.map_map measurable_swap (hmeasMarks.prodMap hmeasClk), hprod]
  exact (Measure.measurePreserving_swap (μ := U) (ν := clockLaw (E := E n) (clockRate n))).map_eq

private theorem map_prod_eq_bind {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure U) [SFinite ν]
    (F : X × U → Y) (hF : Measurable F) :
    (μ.prod ν).map F = μ.bind (fun x => ν.map (fun u => F (x, u))) := by
  have hM : Measurable (fun x => ν.map (fun u => F (x, u))) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have he (x : X) : (ν.map (fun u => F (x, u))) A = ν (Prod.mk x ⁻¹' (F ⁻¹' A)) :=
      Measure.map_apply (hF.comp measurable_prodMk_left) hA
    change Measurable (fun x => (ν.map (fun u => F (x, u))) A)
    simp only [he]
    exact measurable_measure_prodMk_left (ν := ν) (hF hA)
  ext1 A hA
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), Measure.bind_apply hA hM.aemeasurable]
  congr 1
  funext x
  exact (Measure.map_apply (hF.comp measurable_prodMk_left) hA).symm

private theorem map_cayleyMarkedInput_to_core (n k : ℕ) (i : Fin k) :
    (cayleyMarkedInputMeasure (n + 1) k).map
      (fun z : CayleyMarkedInput (n + 1) k =>
        (z.1, (vertexClockField z.1 z.2.2, z.2.1 i))) =
      coreLaw n := by
  classical
  let μT := uniformCayleyLaw (n + 1)
  let ν : Measure ((Fin k → Fin (n + 1)) × (CayleyClockLabel (n + 1) → ℝ)) :=
    (Measure.pi (fun _ : Fin k =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1))))).prod
      (cayleyClockSourceLaw (n + 1) (clockRate n))
  let G : CayleyMarkedInput (n + 1) k → coreCarrier n :=
    fun z => (z.1, (vertexClockField z.1 z.2.2, z.2.1 i))
  have hνprob : IsProbabilityMeasure ν := by
    dsimp [ν]
    let U : Measure (Fin (n + 1)) :=
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
    have hU : IsProbabilityMeasure U := ⟨by
      rw [Measure.uniformOfFinset_apply]
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)⟩
    let _ : IsProbabilityMeasure U := hU
    have hC : IsProbabilityMeasure (cayleyClockSourceLaw (n + 1) (clockRate n)) :=
      isProbabilityMeasure_cayleyClockSourceLaw (n + 1) (clockRate_pos n)
    let _ : IsProbabilityMeasure (cayleyClockSourceLaw (n + 1) (clockRate n)) := hC
    infer_instance
  let _ : IsProbabilityMeasure ν := hνprob
  have hG : Measurable G := by
    have hT : Measurable (fun z : CayleyMarkedInput (n + 1) k => z.1) := measurable_fst
    have hmarks : Measurable (fun z : CayleyMarkedInput (n + 1) k => z.2.1 i) :=
      (measurable_pi_apply i).comp measurable_snd.fst
    have hclk : Measurable (fun z : CayleyMarkedInput (n + 1) k =>
        vertexClockField z.1 z.2.2) := by
      apply measurable_from_prod_countable_right
      intro T
      exact (measurable_vertexClockField T).comp measurable_snd
    exact hT.prodMk (hclk.prodMk hmarks)
  have hbind := map_prod_eq_bind μT ν G hG
  have hconst : ∀ T : LabelledTree (n + 1),
      ν.map (fun q => G (T, q)) =
        Measure.map (Prod.mk T) ((clockLaw (E := E n) (clockRate n)).prod (vertexLaw n)) := by
    intro T
    let H : (Fin k → Fin (n + 1)) × (CayleyClockLabel (n + 1) → ℝ) → (E n → ℝ) × V n :=
      fun q => (vertexClockField T q.2, q.1 i)
    have hH : Measurable H :=
      (measurable_vertexClockField T).comp measurable_snd |>.prodMk
        ((measurable_pi_apply i).comp measurable_fst)
    have hfun : (fun q => G (T, q)) = Prod.mk T ∘ H := by
      funext q
      rfl
    rw [hfun, ← Measure.map_map measurable_prodMk_left hH,
      map_marks_clocks_to_clock_vertex T i]
  have hrate : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) = clockRate n := by
    unfold clockRate
    rw [Nat.cast_add, Nat.cast_one]
  have hsource : cayleyMarkedInputMeasure (n + 1) k = μT.prod ν := by
    unfold cayleyMarkedInputMeasure μT ν
    rw [hrate]
  rw [hsource, hbind]
  simp_rw [hconst]
  exact (Measure.prod_eq_of_sfinite μT
    ((clockLaw (E := E n) (clockRate n)).prod (vertexLaw n))).symm

private theorem isProbabilityMeasure_probeStreamLaw' (n : ℕ) :
    IsProbabilityMeasure (probeStreamLaw n) := by
  classical
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  have hU : IsProbabilityMeasure U := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Finset.card_univ, Fintype.card_fin, Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)⟩
  let _ : IsProbabilityMeasure U := hU
  dsimp only [probeStreamLaw, U]
  infer_instance

local instance sampledPacGraphProbeStreamLawIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (probeStreamLaw n) :=
  isProbabilityMeasure_probeStreamLaw' n

/-- The law of K3's carrier, mapped by forgetting probes and taking tree, induced vertex clocks
and the `i`-th mark, is the order-free K4 law. -/
theorem sample_to_core_map_eq (n k : ℕ) (i : Fin k) :
    (sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))).map
      (sampleToCore n k i) = coreLaw n := by
  classical
  let G : CayleyMarkedInput (n + 1) k → coreCarrier n :=
    fun z => (z.1, (vertexClockField z.1 z.2.2, z.2.1 i))
  have hG : Measurable G := by
    have hT : Measurable (fun z : CayleyMarkedInput (n + 1) k => z.1) := measurable_fst
    have hmarks : Measurable (fun z : CayleyMarkedInput (n + 1) k => z.2.1 i) :=
      (measurable_pi_apply i).comp measurable_snd.fst
    have hclk : Measurable (fun z : CayleyMarkedInput (n + 1) k =>
        vertexClockField z.1 z.2.2) := by
      apply measurable_from_prod_countable_right
      intro T
      exact (measurable_vertexClockField T).comp measurable_snd
    exact hT.prodMk (hclk.prodMk hmarks)
  have hfst : (sampleMeasure n k).map Prod.fst = cayleyMarkedInputMeasure (n + 1) k := by
    unfold sampleMeasure
    dsimp only [cayleyMarkedInputLaw]
    rw [Measure.map_fst_prod]
    have h1 : probeStreamLaw n Set.univ = 1 := by simp
    rw [h1, one_smul]
    rfl
  have hfun : sampleToCore n k i = G ∘ Prod.fst := by
    funext p
    rfl
  rw [show (sampleLaw n k : Measure _) = sampleMeasure n k from rfl, hfun,
    ← Measure.map_map hG measurable_fst, hfst]
  exact map_cayleyMarkedInput_to_core n k i


/-! ## The finite Prim-walk formula and its agreement with the rooted tree clock -/

/-- The rescaled Prim walk at a vertex, written directly from the lexicographic precedence
relation on root paths (so it is manifestly measurable in the vertex clock). -/
def walkFormula {n : ℕ} (T : LabelledTree (n + 1)) (clk : V n → ℝ) (x : V n) : ℝ := by
  classical
  exact (∑ y : V n,
      if lexBeforeFormula T clk y x then ((childrenCount T y : ℝ) - 1) else 0) /
    Real.sqrt ((n + 1 : ℕ) : ℝ)

theorem measurable_walkFormula {n : ℕ} (T : LabelledTree (n + 1)) (x : V n) :
    Measurable (fun clk : V n → ℝ => walkFormula T clk x) := by
  unfold walkFormula
  refine (Finset.measurable_sum _ fun y _ => ?_).div_const _
  exact Measurable.ite (measurableSet_lexBeforeFormula T y x) measurable_const measurable_const

private theorem root_notMem_treePathEdges {n : ℕ} (T : LabelledTree (n + 1)) (v : V n) :
    root n ∉ treePathEdges n T v := by
  have h := (treeRootedClock T (canonicalVertexClock n) (canonicalVertexClock_pos n)
    (canonicalVertexClock_injective n)).root_notMem_pathEdges v
  have hroot : (treeRootedClock T (canonicalVertexClock n) (canonicalVertexClock_pos n)
      (canonicalVertexClock_injective n)).root = root n :=
    treeRootedClock_root T (canonicalVertexClock n) (canonicalVertexClock_pos n)
      (canonicalVertexClock_injective n)
  simpa [treePathEdges, canonicalTreeClock, hroot] using h

private theorem ne_root_of_mem_symmDiff_treePathEdges {n : ℕ} (T : LabelledTree (n + 1))
    {y x e : V n} (he : e ∈ treePathEdges n T y ∆ treePathEdges n T x) :
    e ≠ root n := by
  rcases Finset.mem_symmDiff.mp he with ⟨hy, _⟩ | ⟨hx, _⟩
  · exact fun h => root_notMem_treePathEdges T y (h ▸ hy)
  · exact fun h => root_notMem_treePathEdges T x (h ▸ hx)

private theorem inf'_congr_of_agree_nonroot {n : ℕ} (_T : LabelledTree (n + 1))
    {clk₁ clk₂ : V n → ℝ} (h : ∀ v : V n, v ≠ root n → clk₁ v = clk₂ v)
    {S : Finset (V n)} (hS : S.Nonempty)
    (hS' : ∀ e ∈ S, e ≠ root n) :
    S.inf' hS clk₁ = S.inf' hS clk₂ := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro e he
    rw [← h e (hS' e he)]
    exact Finset.inf'_le (fun v => clk₁ v) he
  · rw [Finset.le_inf'_iff]
    intro e he
    rw [h e (hS' e he)]
    exact Finset.inf'_le (fun v => clk₂ v) he

private theorem lexBeforeFormula_congr_of_agree_nonroot {n : ℕ} (T : LabelledTree (n + 1))
    {clk₁ clk₂ : V n → ℝ} (h : ∀ v : V n, v ≠ root n → clk₁ v = clk₂ v) (y x : V n) :
    lexBeforeFormula T clk₁ y x ↔ lexBeforeFormula T clk₂ y x := by
  classical
  let S := treePathEdges n T y ∆ treePathEdges n T x
  have hS' : ∀ e ∈ S, e ≠ root n := fun _ he => ne_root_of_mem_symmDiff_treePathEdges T he
  have hinf : ∀ hS : S.Nonempty, S.inf' hS clk₁ = S.inf' hS clk₂ :=
    fun hS => inf'_congr_of_agree_nonroot T h hS hS'
  unfold lexBeforeFormula
  change (if h : S.Nonempty then ∃ e ∈ S, e ∈ treePathEdges n T x ∧ clk₁ e = S.inf' h clk₁
      else False) ↔
    (if h : S.Nonempty then ∃ e ∈ S, e ∈ treePathEdges n T x ∧ clk₂ e = S.inf' h clk₂
      else False)
  by_cases hS : S.Nonempty
  · simp only [hS, dite_true]
    constructor
    · rintro ⟨e, heS, heC, heq⟩
      refine ⟨e, heS, heC, ?_⟩
      calc
        clk₂ e = clk₁ e := (h e (hS' e heS)).symm
        _ = S.inf' hS clk₁ := heq
        _ = S.inf' hS clk₂ := hinf hS
    · rintro ⟨e, heS, heC, heq⟩
      refine ⟨e, heS, heC, ?_⟩
      calc
        clk₁ e = clk₂ e := h e (hS' e heS)
        _ = S.inf' hS clk₂ := heq
        _ = S.inf' hS clk₁ := (hinf hS).symm
  · simp [hS]

private theorem pathMinFormula_congr_of_agree_nonroot {n : ℕ} (T : LabelledTree (n + 1))
    {clk₁ clk₂ : V n → ℝ} (h : ∀ v : V n, v ≠ root n → clk₁ v = clk₂ v) (y x : V n) :
    pathMinFormula T clk₁ y x = pathMinFormula T clk₂ y x := by
  classical
  let S := treePathEdges n T y ∆ treePathEdges n T x
  have hS' : ∀ e ∈ S, e ≠ root n := fun _ he => ne_root_of_mem_symmDiff_treePathEdges T he
  unfold pathMinFormula
  by_cases hS : S.Nonempty
  · simp only [S, hS, dite_true]
    exact inf'_congr_of_agree_nonroot T h hS hS'
  · simp [S, hS]

private theorem rankFormula_congr_of_agree_nonroot {n : ℕ} (T : LabelledTree (n + 1))
    {clk₁ clk₂ : V n → ℝ} (h : ∀ v : V n, v ≠ root n → clk₁ v = clk₂ v) (x : V n) :
    rankFormula T clk₁ x = rankFormula T clk₂ x := by
  classical
  unfold rankFormula
  have hf : (Finset.univ.filter (fun y : V n => lexBeforeFormula T clk₁ y x)) =
      Finset.univ.filter (fun y : V n => lexBeforeFormula T clk₂ y x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lexBeforeFormula_congr_of_agree_nonroot T h y x
  rw [hf]

private theorem weightFormula_congr_of_agree_nonroot {n : ℕ} (T : LabelledTree (n + 1))
    {clk₁ clk₂ : V n → ℝ} (h : ∀ v : V n, v ≠ root n → clk₁ v = clk₂ v)
    (H : ℝ≥0) (x : V n) :
    weightFormula T clk₁ H x = weightFormula T clk₂ H x := by
  classical
  unfold weightFormula
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hlex : lexBeforeFormula T clk₁ y x
  · have hlex₂ : lexBeforeFormula T clk₂ y x :=
      (lexBeforeFormula_congr_of_agree_nonroot T h y x).mp hlex
    simp only [hlex, hlex₂, ite_true]
    rw [pathMinFormula_congr_of_agree_nonroot T h y x]
  · have hlex₂ : ¬ lexBeforeFormula T clk₂ y x := fun h₂ =>
      hlex ((lexBeforeFormula_congr_of_agree_nonroot T h y x).mpr h₂)
    simp [hlex, hlex₂]

private theorem walkFormula_congr_of_agree_nonroot {n : ℕ} (T : LabelledTree (n + 1))
    {clk₁ clk₂ : V n → ℝ} (h : ∀ v : V n, v ≠ root n → clk₁ v = clk₂ v) (x : V n) :
    walkFormula T clk₁ x = walkFormula T clk₂ x := by
  classical
  unfold walkFormula
  have hsum : (∑ y : V n,
        if lexBeforeFormula T clk₁ y x then ((childrenCount T y : ℝ) - 1) else 0) =
      ∑ y : V n,
        if lexBeforeFormula T clk₂ y x then ((childrenCount T y : ℝ) - 1) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hlex : lexBeforeFormula T clk₁ y x
    · have hlex₂ : lexBeforeFormula T clk₂ y x :=
        (lexBeforeFormula_congr_of_agree_nonroot T h y x).mp hlex
      simp [hlex, hlex₂]
    · have hlex₂ : ¬ lexBeforeFormula T clk₂ y x := fun h₂ =>
        hlex ((lexBeforeFormula_congr_of_agree_nonroot T h y x).mpr h₂)
      simp [hlex, hlex₂]
  rw [hsum]

private theorem treeRootedClock_childCount_eq {n : ℕ} (T : LabelledTree (n + 1))
    (clk : V n → ℝ) (hpos : ∀ v : V n, v ≠ root n → 0 < clk v)
    (hinj : Function.Injective clk) (v : V n) :
    (treeRootedClock T clk hpos hinj).childCount v = childrenCount T v := by
  unfold RootedTreeClock.childCount RootedTreeClock.childFinset childrenCount childrenFinset
  congr 1

private noncomputable def primWalkSummand {n : ℕ} (R : RootedTreeClock (V n)) (y x : V n) : ℤ := by
  classical
  exact if R.PrimLt y x then ((R.childCount y : ℤ) - 1) else 0

private theorem primWalk_primPos_eq_sum {n : ℕ} (R : RootedTreeClock (V n)) (x : V n) :
    R.primWalk (R.primPos x) = ∑ y : V n, primWalkSummand R y x := by
  classical
  let S := R.predecessorSet x
  let k := R.primPos x
  have hk : k ≤ n + 1 := by
    have hlt := R.primPos_lt_card x
    simpa using hlt.le
  have hfilter : (Finset.univ.filter (fun y : V n => R.PrimLt y x)) = S := by
    ext y
    simp [S, RootedTreeClock.predecessorSet]
  have hsum_S : (∑ y : V n, primWalkSummand R y x) = ∑ y ∈ S, ((R.childCount y : ℤ) - 1) := by
    simp only [primWalkSummand]
    rw [← Finset.sum_filter, hfilter]
  have hsum_range : (∑ j ∈ Finset.range k,
        if h : j < n + 1 then ((R.childCount (primVertexFin R ⟨j, h⟩) : ℤ) - 1) else 0) =
      ∑ y ∈ S, ((R.childCount y : ℤ) - 1) := by
    refine Finset.sum_bij (fun j hj => primVertexFin R ⟨j, by
      exact lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩) ?_ ?_ ?_ ?_
    · intro j hj
      rw [← hfilter]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj' : j < R.primPos x := by simpa [k] using Finset.mem_range.mp hj
      simpa [primVertexFin, RootedTreeClock.PrimLt, RootedTreeClock.primPos_primVertex] using hj'
    · intro j₁ _ j₂ _ heq
      have h := congrArg (fun v : V n => R.primPos v) heq
      simpa only [primVertexFin, RootedTreeClock.primPos_primVertex] using h
    · intro y hy
      rw [← hfilter] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy' : R.primPos y < k := by
        simpa [k, RootedTreeClock.PrimLt] using hy
      refine ⟨R.primPos y, Finset.mem_range.mpr hy', ?_⟩
      simpa [primVertexFin] using R.primVertex_primPos y
    · intro j hj
      have hlt : j < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      simp only [hlt, dite_true]
  rw [primWalk_eq_sum_range R k hk]
  calc
    (∑ j ∈ Finset.range k,
        if h : j < n + 1 then ((primCounts R ⟨j, h⟩ : ℤ) - 1) else 0)
        = ∑ j ∈ Finset.range k,
            if h : j < n + 1 then
              ((R.childCount (primVertexFin R ⟨j, h⟩) : ℤ) - 1) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : j < n + 1 <;> simp [h, primCounts, primVertexFin]
    _ = ∑ y ∈ S, ((R.childCount y : ℤ) - 1) := hsum_range
    _ = ∑ y : V n, primWalkSummand R y x := hsum_S.symm

private theorem walkFormula_eq {n : ℕ} (T : LabelledTree (n + 1)) {clk : V n → ℝ}
    (hpos : ∀ v : V n, v ≠ root n → 0 < clk v) (hinj : Function.Injective clk) (x : V n) :
    walkFormula T clk x =
      ((treeRootedClock T clk hpos hinj).primWalk
        ((treeRootedClock T clk hpos hinj).primPos x) : ℝ) /
        Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  classical
  let R := treeRootedClock T clk hpos hinj
  have hfilter : (Finset.univ.filter (fun y : V n => lexBeforeFormula T clk y x)) =
      R.predecessorSet x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RootedTreeClock.predecessorSet]
    exact lexBeforeFormula_iff_primLt T hpos hinj y x
  have hsum : (∑ y : V n,
        if lexBeforeFormula T clk y x then ((childrenCount T y : ℝ) - 1) else 0) =
      ((R.primWalk (R.primPos x) : ℤ) : ℝ) := by
    have h1 : (∑ y : V n,
          if lexBeforeFormula T clk y x then ((childrenCount T y : ℝ) - 1) else 0) =
        ∑ y : V n, if R.PrimLt y x then ((childrenCount T y : ℝ) - 1) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hlex : lexBeforeFormula T clk y x
      · have hp : R.PrimLt y x := (lexBeforeFormula_iff_primLt T hpos hinj y x).mp hlex
        simp [hlex, hp]
      · have hp : ¬ R.PrimLt y x := fun h =>
          hlex ((lexBeforeFormula_iff_primLt T hpos hinj y x).mpr h)
        simp [hlex, hp]
    rw [h1]
    have h2 : (∑ y : V n, if R.PrimLt y x then ((childrenCount T y : ℝ) - 1) else 0) =
        ∑ y : V n, (primWalkSummand R y x : ℝ) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [primWalkSummand]
      by_cases hp : R.PrimLt y x
      · simp only [ite_eq_left hp]
        rw [← treeRootedClock_childCount_eq T clk hpos hinj y]
        push_cast
        ring
      · simp only [ite_eq_right hp]
        simp
    rw [h2, ← Int.cast_sum, ← primWalk_primPos_eq_sum R x]
  unfold walkFormula
  rw [hsum]

private theorem primWalkPath_primCounts_sampledVertexTime' {n : ℕ} (R : RootedTreeClock (V n))
    (x : V n) :
    primWalkPath n (primCounts R) (sampledVertexTime R x) =
      (R.primWalk (R.primPos x) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  rw [primWalkPath_primCounts]
  congr 1
  simp only [sampledVertexTime]
  have hN : (((n + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hN, Nat.floor_natCast]


/-! ## The order-free truncation error and transfer of K4 -/

/-- The formula version of the truncation error on the order-free K4 carrier.  It uses the
vertex-clock extension `primClockExtension` and the measurable formulas `walkFormula` and
`weightFormula`. -/
def coreTruncError (n : ℕ) (H : ℝ≥0) (q : coreCarrier n) : ℝ :=
  let clk : V n → ℝ := primClockExtension q.2.1
  |walkFormula q.1 clk q.2.2 - weightFormula q.1 clk H q.2.2|

private theorem measurable_primClockExtension (n : ℕ) :
    Measurable (fun τ : E n → ℝ => primClockExtension τ) := by
  classical
  refine measurable_pi_iff.mpr fun v => ?_
  unfold primClockExtension
  by_cases hv : v = root n
  · simp only [hv, dite_true]
    exact (Finset.measurable_sum _ fun e _ => measurable_pi_apply e).add measurable_const
  · simp only [hv, dite_false]
    exact measurable_pi_apply _

theorem measurable_coreTruncError_fun (n : ℕ) (H : ℝ≥0) :
    Measurable (fun q : coreCarrier n =>
      |walkFormula q.1 (primClockExtension q.2.1) q.2.2 -
        weightFormula q.1 (primClockExtension q.2.1) H q.2.2|) := by
  classical
  change Measurable (fun q : LabelledTree (n + 1) × ((E n → ℝ) × V n) =>
    |walkFormula q.1 (primClockExtension q.2.1) q.2.2 -
      weightFormula q.1 (primClockExtension q.2.1) H q.2.2|)
  apply measurable_from_prod_countable_right
  intro T
  apply measurable_from_prod_countable_left
  intro x
  have hwalk : Measurable (fun τ : E n → ℝ => walkFormula T (primClockExtension τ) x) :=
    (measurable_walkFormula T x).comp (measurable_primClockExtension n)
  have hweight : Measurable (fun τ : E n → ℝ => weightFormula T (primClockExtension τ) H x) :=
    (measurable_weightFormula T H x).comp (measurable_primClockExtension n)
  exact continuous_abs.measurable.comp (hwalk.sub hweight)

theorem measurable_coreTruncError (n : ℕ) (H : ℝ≥0) :
    Measurable (coreTruncError n H) :=
  measurable_coreTruncError_fun n H

private theorem measurableSet_goodLabelClock' (N : ℕ) :
    MeasurableSet {c : CayleyClockLabel N → ℝ | GoodLabelClock c} := by
  classical
  have hpos : MeasurableSet {c : CayleyClockLabel N → ℝ | ∀ l, 0 < c l} := by
    have h : {c : CayleyClockLabel N → ℝ | ∀ l, 0 < c l} =
        ⋂ l : CayleyClockLabel N, {c | 0 < c l} := by
      ext c
      simp
    rw [h]
    exact MeasurableSet.iInter fun l =>
      measurableSet_lt measurable_const (measurable_pi_apply l)
  have hinj : MeasurableSet {c : CayleyClockLabel N → ℝ | Function.Injective c} := by
    have h : {c : CayleyClockLabel N → ℝ | Function.Injective c} =
        ⋂ a : CayleyClockLabel N, ⋂ b : CayleyClockLabel N,
          {c | c a = c b → a = b} := by
      ext c
      simp [Function.Injective]
    rw [h]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · have hset : {c : CayleyClockLabel N → ℝ | c a = c b → a = b} =
          {c | c a ≠ c b} := by
        ext c
        simp [hab]
      rw [hset]
      exact (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl
  exact hpos.inter hinj

private theorem ae_goodLabelClock_clockSource (N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ c ∂cayleyClockSourceLaw N lam, GoodLabelClock c := by
  have hpos : ∀ᵐ c ∂cayleyClockSourceLaw N lam, ∀ l : CayleyClockLabel N, 0 < c l := by
    have h := ae_clock_pos (E := CayleyClockLabel N) (rate := lam) hlam
    simpa [cayleyClockSourceLaw, clockLaw] using h
  have hinj : ∀ᵐ c ∂cayleyClockSourceLaw N lam, Function.Injective c := by
    have h := ae_clock_injective (E := CayleyClockLabel N) (rate := lam) hlam
    simpa [cayleyClockSourceLaw, clockLaw] using h
  filter_upwards [hpos, hinj] with c hc hi
  exact ⟨hc, hi⟩

private theorem ae_goodLabelClock_cayleyMarkedInput (n k : ℕ) :
    ∀ᵐ z ∂cayleyMarkedInputMeasure (n + 1) k, GoodLabelClock z.2.2 := by
  classical
  let U : Measure (Fin (n + 1)) :=
    Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  have hU : IsProbabilityMeasure U := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)⟩
  let _ : IsProbabilityMeasure U := hU
  let rate : ℝ := 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hrate : 0 < rate := by positivity
  have hC : IsProbabilityMeasure (cayleyClockSourceLaw (n + 1) rate) :=
    isProbabilityMeasure_cayleyClockSourceLaw (n + 1) hrate
  let _ : IsProbabilityMeasure (cayleyClockSourceLaw (n + 1) rate) := hC
  have hMarks : IsProbabilityMeasure (Measure.pi fun _ : Fin k => U) := inferInstance
  let _ : IsProbabilityMeasure (Measure.pi fun _ : Fin k => U) := hMarks
  have hInner : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin k => U).prod (cayleyClockSourceLaw (n + 1) rate)) :=
    inferInstance
  let _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin k => U).prod (cayleyClockSourceLaw (n + 1) rate)) := hInner
  have hmeas : MeasurableSet {z : CayleyMarkedInput (n + 1) k | GoodLabelClock z.2.2} :=
    (measurableSet_goodLabelClock' (n + 1)).preimage (measurable_snd.comp measurable_snd)
  rw [cayleyMarkedInputMeasure]
  change ∀ᵐ z ∂(uniformCayleyLaw (n + 1)).prod
      ((Measure.pi fun _ : Fin k => U).prod (cayleyClockSourceLaw (n + 1) rate)),
      GoodLabelClock z.2.2
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards with T
  have hmeas2 : MeasurableSet
      {b : (Fin k → Fin (n + 1)) × (CayleyClockLabel (n + 1) → ℝ) |
        GoodLabelClock b.2} :=
    (measurableSet_goodLabelClock' (n + 1)).preimage measurable_snd
  rw [Measure.ae_prod_iff_ae_ae hmeas2]
  filter_upwards with marks
  exact ae_goodLabelClock_clockSource (n + 1) hrate

private theorem ae_goodLabelClock_sampleLaw (n k : ℕ) :
    ∀ᵐ p ∂(sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))),
      GoodLabelClock p.1.2.2 := by
  classical
  have hsample : (sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))) =
      (cayleyMarkedInputMeasure (n + 1) k).prod (probeStreamLaw n) := by
    change sampleMeasure n k = _
    unfold sampleMeasure
    dsimp only [cayleyMarkedInputLaw]
    rfl
  have hmeas : MeasurableSet
      {p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) | GoodLabelClock p.1.2.2} :=
    (measurableSet_goodLabelClock' (n + 1)).preimage
      ((measurable_snd.comp measurable_snd).comp measurable_fst)
  rw [hsample, Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards [ae_goodLabelClock_cayleyMarkedInput n k] with z hz
  exact Eventually.of_forall fun _ => hz

private theorem cayleyVertexClock_apply' {n : ℕ} {T : LabelledTree (n + 1)}
    (c : CayleyClockLabel (n + 1) → ℝ) {v : V n} (hv : v ≠ root n) :
    cayleyVertexClock T c v = edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
  simp [cayleyVertexClock, hv]

theorem cayleyVertexClock_good' {n : ℕ} {T : LabelledTree (n + 1)}
    {c : CayleyClockLabel (n + 1) → ℝ}
    (hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e)
    (hinj : Function.Injective (edgeClock T c)) :
    (∀ v : V n, v ≠ root n → 0 < cayleyVertexClock T c v) ∧
      Function.Injective (cayleyVertexClock T c) := by
  classical
  constructor
  · intro v hv
    rw [cayleyVertexClock_apply' c hv]
    exact hpos _
  · intro u v huv
    by_cases hu : u = root n
    · subst u
      by_cases hv : v = root n
      · exact hv.symm
      · exfalso
        have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
        have h2 : 0 < cayleyVertexClock T c v := by
          rw [cayleyVertexClock_apply' c hv]; exact hpos _
        linarith
    · by_cases hv : v = root n
      · subst v
        exfalso
        have h1 : cayleyVertexClock T c (root n) = 0 := by simp [cayleyVertexClock]
        have h2 : 0 < cayleyVertexClock T c u := by
          rw [cayleyVertexClock_apply' c hu]; exact hpos _
        linarith
      · have h' : edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨u, hu⟩) =
            edgeClock T c (rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩) := by
          simpa only [cayleyVertexClock_apply' c hu, cayleyVertexClock_apply' c hv] using huv
        exact congrArg Subtype.val ((rootedEdgeEquiv T.2 (root n)).injective (hinj h'))

private theorem rootedTreeClockAt_of_good {n : ℕ} (T : LabelledTree (n + 1))
    (ord : ChildOrders T) {τ : E n → ℝ} (h : τ ∈ Good n) :
    rootedTreeClockAt ⟨T, ord⟩ τ = rootedTreeClockGood T τ h.1 h.2 := by
  unfold rootedTreeClockAt
  exact dite_eq_left h

private theorem truncationError_eq_coreTruncError_of_good {n : ℕ}
    (T : LabelledTree (n + 1)) (ord : ChildOrders T) {τ : E n → ℝ} (hτ : τ ∈ Good n)
    (H : ℝ≥0) (x : V n) :
    truncationError n (H : ℝ) ((⟨T, ord⟩, τ), x) = coreTruncError n H (T, (τ, x)) := by
  classical
  have hpos : ∀ v : V n, v ≠ root n → 0 < primClockExtension τ v :=
    fun v _ => primClockExtension_pos τ hτ.1 v
  have hinj : Function.Injective (primClockExtension τ) :=
    primClockExtension_injective τ hτ.1 hτ.2
  have hR : rootedTreeClockAt ⟨T, ord⟩ τ = rootedTreeClockGood T τ hτ.1 hτ.2 :=
    rootedTreeClockAt_of_good T ord hτ
  have hRdef : rootedTreeClockGood T τ hτ.1 hτ.2 =
      treeRootedClock T (primClockExtension τ) hpos hinj := rfl
  unfold truncationError coreTruncError
  dsimp only
  rw [hR, hRdef]
  have hpath := primWalkPath_primCounts_sampledVertexTime'
    (treeRootedClock T (primClockExtension τ) hpos hinj) x
  have hwalk := walkFormula_eq T hpos hinj x
  have hweight := weightFormula_eq T hpos hinj H x
  rw [hpath, hwalk, hweight]


/-! ### Comparing the order-free law with K4's carrier -/

private theorem map_fst_treeChildOrderLaw' (n : ℕ) :
    (treeChildOrderLaw n).map
        (fun x : Σ T : LabelledTree (n + 1), ChildOrders T => x.1) =
      uniformCayleyLaw (n + 1) := by
  classical
  apply Measure.ext_of_singleton
  intro T
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton T)]
  have hpre : (fun x : Σ T' : LabelledTree (n + 1), ChildOrders T' => x.1) ⁻¹' {T} =
      {x : Σ T' : LabelledTree (n + 1), ChildOrders T' | x.1 = T} := rfl
  rw [hpre]
  unfold treeChildOrderLaw
  rw [Measure.finsetSum_apply, Finset.sum_eq_single T]
  · rw [Measure.smul_apply, smul_eq_mul]
    have hmeas : MeasurableSet {x : Σ T' : LabelledTree (n + 1), ChildOrders T' | x.1 = T} :=
      MeasurableSet.of_discrete
    rw [Measure.map_apply Measurable.of_discrete hmeas]
    have huniv : (fun ord : ChildOrders T =>
        (⟨T, ord⟩ : Σ T' : LabelledTree (n + 1), ChildOrders T')) ⁻¹'
        {x : Σ T' : LabelledTree (n + 1), ChildOrders T' | x.1 = T} = Set.univ := by
      ext ord
      simp
    rw [huniv, measure_univ, mul_one]
    exact (uniformCayleyLaw_singleton T).symm
  · intro T' _ hT'
    rw [Measure.smul_apply, smul_eq_mul]
    have h0 : ((childOrderLaw T').map (fun ord : ChildOrders T' =>
        (⟨T', ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)))
        {x : Σ T : LabelledTree (n + 1), ChildOrders T | x.1 = T} = 0 := by
      have hmeas : MeasurableSet {x : Σ T : LabelledTree (n + 1), ChildOrders T | x.1 = T} :=
        MeasurableSet.of_discrete
      rw [Measure.map_apply Measurable.of_discrete hmeas]
      have hempty : (fun ord : ChildOrders T' =>
          (⟨T', ord⟩ : Σ T : LabelledTree (n + 1), ChildOrders T)) ⁻¹'
          {x : Σ T : LabelledTree (n + 1), ChildOrders T | x.1 = T} = ∅ := by
        ext ord
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hT' h
      rw [hempty, measure_empty]
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ T) h

private theorem measurable_projectJoint (n : ℕ) : Measurable (projectJoint (n := n)) := by
  have hσ : Measurable (fun x : Σ T : LabelledTree (n + 1), ChildOrders T => x.1) :=
    Measurable.of_discrete
  refine Measurable.prodMk ?_ ?_
  · exact hσ.comp (measurable_fst.comp measurable_fst)
  · exact (measurable_snd.comp measurable_fst).prodMk measurable_snd

private theorem map_jointLaw_projectJoint (n : ℕ) :
    (jointLaw n).map projectJoint = coreLaw n := by
  classical
  let f : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) →
      LabelledTree (n + 1) × (E n → ℝ) :=
    fun z => (z.1.1, z.2)
  have hσ : Measurable (fun x : Σ T : LabelledTree (n + 1), ChildOrders T => x.1) :=
    Measurable.of_discrete
  have hf : Measurable f := (hσ.comp measurable_fst).prodMk measurable_snd
  have hsource : (sourceLaw n).map f =
      (uniformCayleyLaw (n + 1)).prod (clockLaw (E := E n) (clockRate n)) := by
    unfold sourceLaw
    change ((treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))).map
      (Prod.map (fun x : Σ T : LabelledTree (n + 1), ChildOrders T => x.1) id) = _
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id,
      map_fst_treeChildOrderLaw', Measure.map_id]
  have hproj : projectJoint =
      (MeasurableEquiv.prodAssoc : ((LabelledTree (n + 1) × (E n → ℝ)) × V n) ≃ᵐ
        LabelledTree (n + 1) × ((E n → ℝ) × V n)) ∘ Prod.map f id := by
    funext p
    rfl
  rw [hproj, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hf.prodMap measurable_id)]
  change (((sourceLaw n).prod (vertexLaw n)).map (Prod.map f id)).map
      (MeasurableEquiv.prodAssoc : _ ≃ᵐ _) = coreLaw n
  rw [← Measure.map_prod_map _ _ hf measurable_id, hsource, Measure.map_id,
    Measure.prodAssoc_prod]
  rfl

private theorem clockLaw_good (n : ℕ) :
    clockLaw (E := E n) (clockRate n) (Good n) = 1 := by
  have hae : ∀ᵐ τ ∂clockLaw (E := E n) (clockRate n), τ ∈ Good n := by
    filter_upwards [ae_clock_pos (E := E n) (clockRate_pos n),
      ae_clock_injective (E := E n) (clockRate_pos n)] with τ hpos hinj
    exact ⟨hpos, hinj⟩
  exact ((ae_mem_iff_measure_eq (measurableSet_Good n).nullMeasurableSet).mp hae).trans
    measure_univ

private theorem coreLaw_good (n : ℕ) :
    coreLaw n {q : coreCarrier n | q.2.1 ∈ Good n} = 1 := by
  classical
  have hset : {q : coreCarrier n | q.2.1 ∈ Good n} =
      (Set.univ : Set (LabelledTree (n + 1))) ×ˢ
        (Good n ×ˢ (Set.univ : Set (V n))) := by
    ext q
    simp
  have hU : IsProbabilityMeasure (uniformCayleyLaw (n + 1)) :=
    isProbabilityMeasure_uniformCayleyLaw (Nat.succ_le_succ (Nat.zero_le n))
  have hV : IsProbabilityMeasure (vertexLaw n) := primTruncationVertexIsProbabilityMeasure n
  let _ : IsProbabilityMeasure (uniformCayleyLaw (n + 1)) := hU
  let _ : IsProbabilityMeasure (vertexLaw n) := hV
  simp [coreLaw, hset, clockLaw_good n]

private theorem jointLaw_good (n : ℕ) :
    jointLaw n {p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n |
      p.1.2 ∈ Good n} = 1 := by
  classical
  have hC : MeasurableSet {q : coreCarrier n | q.2.1 ∈ Good n} :=
    (measurableSet_Good n).preimage (measurable_fst.comp measurable_snd)
  have hpre : projectJoint ⁻¹' {q : coreCarrier n | q.2.1 ∈ Good n} =
      {p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n |
        p.1.2 ∈ Good n} := by
    ext p
    simp [projectJoint]
  rw [← hpre, ← Measure.map_apply (measurable_projectJoint n) hC, map_jointLaw_projectJoint n]
  exact coreLaw_good n

private theorem coreLaw_real_eq_jointLaw_real (n : ℕ) (H : ℝ≥0) (ε : ℝ) :
    (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n H q} =
      (jointLaw n).real
        {p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n |
          ε ≤ truncationError n (H : ℝ) p} := by
  classical
  let C : Set (coreCarrier n) := {q | ε ≤ coreTruncError n H q}
  have hCmeas : MeasurableSet C :=
    measurableSet_le measurable_const (measurable_coreTruncError n H)
  let A : Set (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) :=
    {p | ε ≤ truncationError n (H : ℝ) p}
  let B : Set (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) :=
    projectJoint ⁻¹' C
  let G : Set (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) :=
    {p | p.1.2 ∈ Good n}
  have hGmeas : MeasurableSet G :=
    (measurableSet_Good n).preimage (measurable_snd.comp measurable_fst)
  have hGc : (jointLaw n).real Gᶜ = 0 := by
    rw [measureReal_def, measure_compl hGmeas (measure_ne_top _ _), jointLaw_good n,
      measure_univ]
    simp
  have hAB : ∀ p, p ∈ G → (p ∈ A ↔ p ∈ B) := by
    intro p hp
    rcases p with ⟨⟨⟨T, ord⟩, τ⟩, x⟩
    have hp' : τ ∈ Good n := hp
    simp only [A, B, C, Set.mem_ofPred_eq, Set.mem_preimage, projectJoint]
    rw [truncationError_eq_coreTruncError_of_good T ord hp' H x]
  have hAsub : A ⊆ B ∪ Gᶜ := by
    intro p hp
    by_cases hgp : p ∈ G
    · exact Or.inl ((hAB p hgp).mp hp)
    · exact Or.inr hgp
  have hBsub : B ⊆ A ∪ Gᶜ := by
    intro p hp
    by_cases hgp : p ∈ G
    · exact Or.inl ((hAB p hgp).mpr hp)
    · exact Or.inr hgp
  have hrealAB : (jointLaw n).real A = (jointLaw n).real B := by
    apply le_antisymm
    · calc
        (jointLaw n).real A ≤ (jointLaw n).real (B ∪ Gᶜ) := measureReal_mono hAsub
        _ ≤ (jointLaw n).real B + (jointLaw n).real Gᶜ := measureReal_union_le _ _
        _ = (jointLaw n).real B := by rw [hGc, add_zero]
    · calc
        (jointLaw n).real B ≤ (jointLaw n).real (A ∪ Gᶜ) := measureReal_mono hBsub
        _ ≤ (jointLaw n).real A + (jointLaw n).real Gᶜ := measureReal_union_le _ _
        _ = (jointLaw n).real A := by rw [hGc, add_zero]
  have hCB : (coreLaw n).real C = (jointLaw n).real B := by
    rw [measureReal_def, measureReal_def, ← map_jointLaw_projectJoint n,
      Measure.map_apply (measurable_projectJoint n) hCmeas]
  exact hCB.trans hrealAB.symm

/-- **K4 transported to the order-free carrier.** -/
theorem core_primWalk_truncation_error (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun u : ℕ => limsup (fun n : ℕ =>
      (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q})
      (atTop : Filter ℕ)) atTop (𝓝 0) := by
  have hK4 := primWalk_truncation_error ε hε
  have hnat := hK4.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun u : ℕ => (u : ℝ)) atTop atTop)
  have hlimEq : ∀ u : ℕ,
      limsup (fun n : ℕ => (coreLaw n).real
        {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q}) (atTop : Filter ℕ) =
      limsup (fun n : ℕ => (jointLaw n).real
        {p | ε ≤ truncationError n (u : ℝ) p}) (atTop : Filter ℕ) := by
    intro u
    congr 1
    funext n
    exact coreLaw_real_eq_jointLaw_real n (u : ℝ≥0) ε
  simpa [Function.comp_def, hlimEq] using hnat

/-! ### The sampled `k`-mark walk vector and its truncation bound -/

/-- The finite sampled rank and Prim-walk vector on K3's carrier (formula version). -/
def sampleWalkVector (k : ℕ) {n : ℕ} (z : CayleyMarkedInput (n + 1) k) :
    Fin k → ℝ × ℝ :=
  fun i =>
    (rankFormula z.1 (cayleyVertexClock z.1 z.2.2) (z.2.1 i),
      walkFormula z.1 (cayleyVertexClock z.1 z.2.2) (z.2.1 i))

/-- The sampled rank and Prim-walk vector on K3's carrier with probes. -/
def sampleWalk (k : ℕ) {n : ℕ}
    (p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) : Fin k → ℝ × ℝ :=
  sampleWalkVector k p.1

theorem measurable_sampleWalkVector (k : ℕ) {n : ℕ} :
    Measurable (sampleWalkVector (n := n) k) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  unfold sampleWalkVector
  refine Measurable.prodMk ?_ ?_
  · apply measurable_from_prod_countable_right
    intro tree
    apply measurable_from_prod_countable_right
    intro marks
    exact (measurable_rankFormula tree (marks i)).comp (measurable_cayleyVertexClock tree)
  · apply measurable_from_prod_countable_right
    intro tree
    apply measurable_from_prod_countable_right
    intro marks
    exact (measurable_walkFormula tree (marks i)).comp (measurable_cayleyVertexClock tree)

theorem measurable_sampleWalk (k : ℕ) {n : ℕ} : Measurable (sampleWalk (n := n) k) := by
  exact (measurable_sampleWalkVector k).comp measurable_fst

theorem measurable_sampleTarget (k : ℕ) (H : ℝ≥0) {n : ℕ} :
    Measurable (sampleTarget (n := n) k H) := by
  classical
  have hfst : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      p.1) := measurable_fst
  have hftv : Measurable (finiteTargetVector (n := n) k H) := by
    apply measurable_pi_iff.mpr
    intro i
    unfold finiteTargetVector
    refine Measurable.prodMk ?_ ?_
    · apply measurable_from_prod_countable_right
      intro tree
      apply measurable_from_prod_countable_right
      intro marks
      exact (measurable_rankFormula tree (marks i)).comp (measurable_cayleyVertexClock tree)
    · apply measurable_from_prod_countable_right
      intro tree
      apply measurable_from_prod_countable_right
      intro marks
      exact (measurable_weightFormula tree H (marks i)).comp (measurable_cayleyVertexClock tree)
  exact hftv.comp hfst

/-- The scalar truncation error of the `i`-th sampled mark on K3's carrier. -/
def sampleError (n k : ℕ) (H : ℝ≥0) (i : Fin k)
    (p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) : ℝ :=
  |(sampleWalkVector k p.1 i).2 - (sampleTarget (n := n) k H p i).2|

private theorem measurable_sampleError (n k : ℕ) (H : ℝ≥0) (i : Fin k) :
    Measurable (sampleError n k H i) := by
  have hW : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      sampleWalk (n := n) k p i) :=
    (measurable_pi_apply i).comp (measurable_sampleWalk k)
  have hT : Measurable (fun p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) =>
      sampleTarget (n := n) k H p i) :=
    (measurable_pi_apply i).comp (measurable_sampleTarget k H)
  exact continuous_abs.measurable.comp ((measurable_snd.comp hW).sub (measurable_snd.comp hT))

private theorem sampleError_eq_coreTruncError_of_good {n k : ℕ} (H : ℝ≥0) (i : Fin k)
    (p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))
    (hgood : GoodLabelClock p.1.2.2) :
    sampleError n k H i p = coreTruncError n H (sampleToCore n k i p) := by
  classical
  let T := p.1.1
  let c := p.1.2.2
  let x := p.1.2.1 i
  have hposEdge : ∀ e : T.1.edgeSet, 0 < edgeClock T c e := fun e => hgood.1 (.inl e.val)
  have hinjEdge : Function.Injective (edgeClock T c) := by
    intro e f h
    have h' : (.inl e.val : CayleyClockLabel (n + 1)) = .inl f.val := hgood.2 h
    exact Subtype.ext (Sum.inl.inj h')
  have hclk := cayleyVertexClock_good' hposEdge hinjEdge
  have hτ : vertexClockField T c ∈ Good n := by
    refine ⟨?_, ?_⟩
    · intro v
      exact hclk.1 v.1 v.2
    · intro u v huv
      exact Subtype.ext (hclk.2 huv)
  have hagree : ∀ v : V n, v ≠ root n →
      cayleyVertexClock T c v = primClockExtension (vertexClockField T c) v := by
    intro v hv
    simp [cayleyVertexClock, edgeClock, primClockExtension, vertexClockField, hv]
  unfold sampleError coreTruncError sampleTarget finiteTargetVector sampleToCore sampleWalkVector
  dsimp only
  rw [walkFormula_congr_of_agree_nonroot T hagree x,
    weightFormula_congr_of_agree_nonroot T hagree H x]

private theorem sampleError_real_eq_core (n k : ℕ) (H : ℝ≥0) (i : Fin k) (ε : ℝ) :
    (sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))).real
        {p | ε ≤ sampleError n k H i p} =
      (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n H q} := by
  classical
  let C : Set (coreCarrier n) := {q | ε ≤ coreTruncError n H q}
  have hCmeas : MeasurableSet C :=
    measurableSet_le measurable_const (measurable_coreTruncError n H)
  let A : Set (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) :=
    {p | ε ≤ sampleError n k H i p}
  let B : Set (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) :=
    sampleToCore n k i ⁻¹' C
  let G : Set (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1))) :=
    {p | GoodLabelClock p.1.2.2}
  have hGc : (sampleLaw n k : Measure _).real Gᶜ = 0 := by
    have hae := ae_goodLabelClock_sampleLaw n k
    have hzero : (sampleLaw n k : Measure _) Gᶜ = 0 := by
      have h := (ae_iff.mp hae)
      simpa [G, Set.compl_ofPred] using h
    rw [measureReal_def, hzero]
    simp
  have hAB : ∀ p, p ∈ G → (p ∈ A ↔ p ∈ B) := by
    intro p hp
    simp only [A, B, C, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [sampleError_eq_coreTruncError_of_good H i p hp]
  have hAsub : A ⊆ B ∪ Gᶜ := by
    intro p hp
    by_cases hgp : p ∈ G
    · exact Or.inl ((hAB p hgp).mp hp)
    · exact Or.inr hgp
  have hBsub : B ⊆ A ∪ Gᶜ := by
    intro p hp
    by_cases hgp : p ∈ G
    · exact Or.inl ((hAB p hgp).mpr hp)
    · exact Or.inr hgp
  have hrealAB : (sampleLaw n k : Measure _).real A = (sampleLaw n k : Measure _).real B := by
    apply le_antisymm
    · calc
        (sampleLaw n k : Measure _).real A ≤
            (sampleLaw n k : Measure _).real (B ∪ Gᶜ) := measureReal_mono hAsub
        _ ≤ (sampleLaw n k : Measure _).real B + (sampleLaw n k : Measure _).real Gᶜ :=
              measureReal_union_le _ _
        _ = (sampleLaw n k : Measure _).real B := by rw [hGc, add_zero]
    · calc
        (sampleLaw n k : Measure _).real B ≤
            (sampleLaw n k : Measure _).real (A ∪ Gᶜ) := measureReal_mono hBsub
        _ ≤ (sampleLaw n k : Measure _).real A + (sampleLaw n k : Measure _).real Gᶜ :=
              measureReal_union_le _ _
        _ = (sampleLaw n k : Measure _).real A := by rw [hGc, add_zero]
  have hBC : (sampleLaw n k : Measure _).real B = (coreLaw n).real C := by
    rw [measureReal_def, measureReal_def, ← sample_to_core_map_eq n k i,
      Measure.map_apply (measurable_sampleToCore n k i) hCmeas]
  exact hrealAB.trans hBC

private theorem sampleLaw_union_error_le (n k : ℕ) (H : ℝ≥0) (ε : ℝ) :
    (sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))).real
        {p | ∃ i : Fin k, ε ≤ sampleError n k H i p} ≤
      (k : ℝ) * (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n H q} := by
  classical
  have hset : {p : CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)) |
      ∃ i : Fin k, ε ≤ sampleError n k H i p} =
      ⋃ i : Fin k, {p | ε ≤ sampleError n k H i p} := by
    ext p
    simp
  rw [hset]
  calc
    (sampleLaw n k : Measure _).real (⋃ i : Fin k, {p | ε ≤ sampleError n k H i p})
        ≤ ∑ i : Fin k, (sampleLaw n k : Measure _).real {p | ε ≤ sampleError n k H i p} :=
          measureReal_iUnion_fintype_le _
    _ = ∑ _i : Fin k, (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n H q} := by
          refine Finset.sum_congr rfl fun i _ => sampleError_real_eq_core n k H i ε
    _ = (k : ℝ) * (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n H q} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **K5a: K4's single-vertex truncation bound on K3's `k`-mark carrier.** For every fixed `k`
and `ε > 0`, the probability that some sampled mark has walk/weight discrepancy at least `ε`
vanishes in the double limit `N → ∞` then `H → ∞`. -/
theorem sample_primWalk_truncation_error (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun u : ℕ => limsup (fun n : ℕ =>
      (sampleLaw n k : Measure (CayleyMarkedInput (n + 1) k × (ℕ → Fin (n + 1)))).real
        {p | ∃ i : Fin k, ε ≤ sampleError n k (u : ℝ≥0) i p})
      (atTop : Filter ℕ)) atTop (𝓝 0) := by
  classical
  let P : ℕ → ℝ := fun n => (sampleLaw n k : Measure _).real
    {p | ∃ i : Fin k, ε ≤ sampleError n k ((0 : ℕ) : ℝ≥0) i p}
  have hcore := core_primWalk_truncation_error ε hε
  have hscaled : Tendsto (fun u : ℕ => (k : ℝ) * limsup (fun n : ℕ =>
      (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q})
      (atTop : Filter ℕ)) atTop (𝓝 0) := by
    simpa using hcore.const_mul (k : ℝ)
  have hsample_nonneg : ∀ u : ℕ, 0 ≤ limsup (fun n : ℕ =>
      (sampleLaw n k : Measure _).real
        {p | ∃ i : Fin k, ε ≤ sampleError n k (u : ℝ≥0) i p}) (atTop : Filter ℕ) := by
    intro u
    refine le_limsup_of_frequently_le
      (Filter.Eventually.frequently (Eventually.of_forall fun n => measureReal_nonneg))
      (isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n => ?_))
    exact measureReal_le_one
  have hsample_bound : ∀ u : ℕ, limsup (fun n : ℕ =>
      (sampleLaw n k : Measure _).real
        {p | ∃ i : Fin k, ε ≤ sampleError n k (u : ℝ≥0) i p}) (atTop : Filter ℕ) ≤
        (k : ℝ) * limsup (fun n : ℕ =>
          (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q})
          (atTop : Filter ℕ) := by
    intro u
    have hpoint : ∀ n : ℕ, (sampleLaw n k : Measure _).real
        {p | ∃ i : Fin k, ε ≤ sampleError n k (u : ℝ≥0) i p} ≤
        (k : ℝ) * (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q} :=
      fun n => sampleLaw_union_error_le n k (u : ℝ≥0) ε
    have hlim : limsup (fun n : ℕ => (sampleLaw n k : Measure _).real
        {p | ∃ i : Fin k, ε ≤ sampleError n k (u : ℝ≥0) i p}) atTop ≤
        limsup (fun n : ℕ => (k : ℝ) * (coreLaw n).real
          {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q}) atTop := by
      refine limsup_le_limsup (Eventually.of_forall hpoint) ?_ ?_
      · exact isCoboundedUnder_le_of_le (atTop : Filter ℕ) (fun n => measureReal_nonneg)
      · refine isBoundedUnder_of_eventually_le (a := (k : ℝ)) (Eventually.of_forall fun n => ?_)
        simpa using mul_le_mul_of_nonneg_left
          (measureReal_le_one (μ := coreLaw n)
            (s := {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q}))
          (Nat.cast_nonneg k)
    have hbdd : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) (fun n : ℕ =>
        (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q}) :=
      isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n => measureReal_le_one)
    have hmul : limsup (fun n : ℕ => (k : ℝ) * (coreLaw n).real
        {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q}) atTop ≤
        (k : ℝ) * limsup (fun n : ℕ =>
          (coreLaw n).real {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q}) atTop := by
      have hfreq : ∃ᶠ n : ℕ in (atTop : Filter ℕ), 0 ≤ (fun _ : ℕ => (k : ℝ)) n :=
        Filter.Eventually.frequently (Eventually.of_forall fun _ => Nat.cast_nonneg k)
      have hbddU : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) (fun _ : ℕ => (k : ℝ)) :=
        isBoundedUnder_of_eventually_le (a := (k : ℝ)) (Eventually.of_forall fun _ => le_rfl)
      have h := limsup_mul_le (f := (atTop : Filter ℕ)) (u := fun _ : ℕ => (k : ℝ))
        (v := fun n : ℕ => (coreLaw n).real
          {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q})
        hfreq hbddU (Eventually.of_forall fun _ => measureReal_nonneg) hbdd
      have hfun : ((fun _ : ℕ => (k : ℝ)) * fun n : ℕ => (coreLaw n).real
          {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q}) =
          fun n : ℕ => (k : ℝ) * (coreLaw n).real
            {q : coreCarrier n | ε ≤ coreTruncError n (u : ℝ≥0) q} := rfl
      rw [hfun] at h
      simpa only [limsup_const] using h
    exact hlim.trans hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
    (Eventually.of_forall hsample_nonneg) (Eventually.of_forall hsample_bound)


/-- On good edge clocks, the formula walk vector is the actual rescaled Prim walk vector at the
sampled vertex. -/
theorem sampleWalkVector_eq_prim_of_good {n k : ℕ} (z : CayleyMarkedInput (n + 1) k)
    (i : Fin k) (hpos : ∀ e : z.1.1.edgeSet, 0 < edgeClock z.1 z.2.2 e)
    (hinj : Function.Injective (edgeClock z.1 z.2.2)) :
    let hclk := cayleyVertexClock_good' hpos hinj
    let R := treeRootedClock z.1 (cayleyVertexClock z.1 z.2.2) hclk.1 hclk.2
    sampleWalkVector k z i =
      ((R.primPos (z.2.1 i) : ℝ) / ((n + 1 : ℕ) : ℝ),
        primWalkPath n (primCounts R) (sampledVertexTime R (z.2.1 i))) := by
  classical
  let hclk := cayleyVertexClock_good' hpos hinj
  let R := treeRootedClock z.1 (cayleyVertexClock z.1 z.2.2) hclk.1 hclk.2
  dsimp only
  unfold sampleWalkVector
  have hrank := rankFormula_eq z.1 (clk := cayleyVertexClock z.1 z.2.2) hclk.1 hclk.2 (z.2.1 i)
  have hwalk := walkFormula_eq z.1 hclk.1 hclk.2 (z.2.1 i)
  have hpath := primWalkPath_primCounts_sampledVertexTime' R (z.2.1 i)
  rw [hrank, hwalk, ← hpath]


/-! ## The finite independent count and position law -/

/-- The law of the independent discrete uniform sampling positions. -/
def positionLaw (n k : ℕ) : Measure (Fin k → Fin (n + 1)) :=
  Measure.pi fun _ => vertexLaw n

instance sampledPacGraphPositionLawIsProbabilityMeasure (n k : ℕ) :
    IsProbabilityMeasure (positionLaw n k) := by
  let _ := primTruncationVertexIsProbabilityMeasure n
  unfold positionLaw
  infer_instance

/-- The rescaled time of a discrete sampling position. -/
def gridTime {n : ℕ} (j : Fin (n + 1)) : I :=
  ⟨(j : ℝ) / ((n + 1 : ℕ) : ℝ), by
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    exact_mod_cast j.isLt.le⟩

/-- The finite sampled walk graph in count and position coordinates. -/
def gridGraph (n k : ℕ) (z : (Fin (n + 1) → ℕ) × (Fin k → Fin (n + 1))) :
    Fin k → ℝ × ℝ :=
  fun i => (gridTime (z.2 i), primWalkPath n z.1 (gridTime (z.2 i)))

private abbrev TreeClocks (n : ℕ) := LabelledTree (n + 1) × (E n → ℝ)

private def treeClocksLaw (n : ℕ) : Measure (TreeClocks n) :=
  (uniformCayleyLaw (n + 1)).prod (clockLaw (E := E n) (clockRate n))

private def graphCounts {n : ℕ} (q : TreeClocks n) : Fin (n + 1) → ℕ :=
  (encodingAt q.1 (defaultChildOrder q.1) q.2).1

private theorem measurable_graphCounts (n : ℕ) : Measurable (graphCounts (n := n)) := by
  apply measurable_from_prod_countable_right
  intro T
  exact measurable_fst.comp (measurable_encodingAt T (defaultChildOrder T))

private theorem map_treeClocks_counts (n : ℕ) :
    (treeClocksLaw n).map graphCounts = poissonExcursionLaw n := by
  classical
  let f : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) → TreeClocks n :=
    Prod.map (fun x => x.1) id
  have hf : Measurable f := Measurable.of_discrete.prodMap measurable_id
  have hmap : (sourceLaw n).map f = treeClocksLaw n := by
    unfold sourceLaw treeClocksLaw
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id,
      map_fst_treeChildOrderLaw', Measure.map_id]
  have hencode (z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) :
      graphCounts (f z) = (primDiscoveryAt z.1.1 z.1.2 z.2).1 := by
    by_cases h : z.2 ∈ Good n
    · rw [primDiscoveryAt_of_mem_Good _ _ _ h]
      change (encodingAt z.1.1 _ z.2).1 = _
      rw [encodingAt_of_mem_Good _ _ _ h]
      rfl
    · simp [graphCounts, f, primDiscoveryAt, encodingAt, h]
  have hm : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      primDiscoveryAt z.1.1 z.1.2 z.2) := by
    apply measurable_from_prod_countable_right
    intro x
    have he := measurable_encodingAt x.1 x.2
    refine (measurable_fst.comp he).prodMk (measurable_pi_iff.mpr fun i => ?_)
    have hm : Measurable (fun q : E n × (E n → ℝ) => q.2 q.1) :=
      measurable_from_prod_countable_right measurable_pi_apply
    exact hm.comp (((measurable_of_countable (fun π : (Fin (n + 1) → ℕ) ×
      (Fin n ≃ E n) => π.2 i)).comp he).prodMk measurable_id)
  rw [← hmap, Measure.map_map (measurable_graphCounts n) hf,
    ← primCounts_law, primDiscoveryLaw, Measure.map_map measurable_fst hm]
  congr 1
  funext z
  exact hencode z

private def positionPerm {n : ℕ} (q : TreeClocks n) : Fin (n + 1) ≃ Fin (n + 1) := by
  classical
  exact if h : q.2 ∈ Good n then
    (rootedTreeClockGood q.1 q.2 h.1 h.2).primEquiv.symm.trans
      (finCongr (Fintype.card_fin (n + 1)))
    else Equiv.refl _

private theorem measurable_positionPerm_apply {n : ℕ} (x : V n) :
    Measurable (fun q : TreeClocks n => positionPerm q x) := by
  classical
  apply measurable_from_prod_countable_right
  intro T
  let r : (E n → ℝ) → Fin (n + 1) := fun τ => Fin.ofNat _
    ⌊rankFormula T (primClockExtension τ) x * ((n + 1 : ℕ) : ℝ)⌋₊
  have hm : Measurable r := by
    have h := (measurable_rankFormula T x).comp (measurable_primClockExtension (n := n))
    exact (measurable_of_countable (Fin.ofNat (n + 1))).comp
      (Nat.measurable_floor.comp (h.mul_const _))
  have he : (fun τ : E n → ℝ => positionPerm (T, τ) x) =
      fun τ => if τ ∈ Good n then r τ else x := by
    funext τ
    by_cases h : τ ∈ Good n
    · simp only [positionPerm, h, dite_true, ite_true]
      have hR := rankFormula_eq T
        (fun v _ => primClockExtension_pos τ h.1 v)
        (primClockExtension_injective τ h.1 h.2) x
      dsimp only [r]
      rw [hR, div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
      apply Fin.ext
      change (rootedTreeClockGood T τ h.1 h.2).primPos x = _ % _
      symm
      apply Nat.mod_eq_of_lt
      simpa only [rootedTreeClockGood, V, Fintype.card_fin] using
        (rootedTreeClockGood T τ h.1 h.2).primPos_lt_card x
    · simp [positionPerm, h]
  rw [he]
  exact hm.ite (measurableSet_Good n) measurable_const

private theorem map_positionLaw_perm {n k : ℕ} (e : Fin (n + 1) ≃ Fin (n + 1)) :
    (positionLaw n k).map (fun x i => e (x i)) = positionLaw n k := by
  have he : Measurable e := measurable_of_countable _
  have h : (vertexLaw n).map e = vertexLaw n := by
    apply Measure.ext_of_singleton
    intro x
    rw [Measure.map_apply he (measurableSet_singleton x)]
    have hs : e ⁻¹' {x} = {e.symm x} := by ext y; simp [Equiv.eq_symm_apply]
    rw [hs]
    simp [vertexLaw]
  unfold positionLaw
  rw [Measure.pi_map_pi (fun _ => he.aemeasurable)]
  simp_rw [h]

private def positionsOnClocks (n k : ℕ)
    (q : TreeClocks n × (Fin k → Fin (n + 1))) :
    (Fin (n + 1) → ℕ) × (Fin k → Fin (n + 1)) :=
  (graphCounts q.1, fun i => positionPerm q.1 (q.2 i))

private theorem measurable_positionsOnClocks (n k : ℕ) :
    Measurable (positionsOnClocks n k) := by
  refine ((measurable_graphCounts n).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun i => ?_)
  have hm : Measurable (fun q : TreeClocks n × V n => positionPerm q.1 q.2) :=
    measurable_from_prod_countable_left measurable_positionPerm_apply
  exact hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

private theorem map_positionsOnClocks (n k : ℕ) :
    ((treeClocksLaw n).prod (positionLaw n k)).map (positionsOnClocks n k) =
      (poissonExcursionLaw n).prod (positionLaw n k) := by
  let M := positionLaw n k
  let C := treeClocksLaw n
  rw [map_prod_eq_bind C M _ (measurable_positionsOnClocks n k),
    ← map_treeClocks_counts n, Measure.prod_eq_of_sfinite _ M,
    Measure.bind_map (measurable_graphCounts n).aemeasurable
      Measurable.map_prodMk_left.aemeasurable]
  congr 1
  funext q
  change M.map (Prod.mk (graphCounts q) ∘ (fun x i => positionPerm q (x i))) =
    M.map (Prod.mk (graphCounts q))
  rw [← Measure.map_map measurable_prodMk_left
    (measurable_of_countable _), map_positionLaw_perm]


private def withVertexClocks (n k : ℕ) (z : CayleyMarkedInput (n + 1) k) :
    TreeClocks n × (Fin k → Fin (n + 1)) :=
  ((z.1, vertexClockField z.1 z.2.2), z.2.1)

private theorem measurable_withVertexClocks (n k : ℕ) :
    Measurable (withVertexClocks n k) := by
  apply measurable_from_prod_countable_right
  intro T
  exact (measurable_const.prodMk ((measurable_vertexClockField T).comp measurable_snd)).prodMk
    measurable_fst

private theorem map_withVertexClocks (n k : ℕ) :
    (cayleyMarkedInputMeasure (n + 1) k).map (withVertexClocks n k) =
      (treeClocksLaw n).prod (positionLaw n k) := by
  classical
  let M := positionLaw n k
  let B := cayleyClockSourceLaw (n + 1) (clockRate n)
  let C := clockLaw (E := E n) (clockRate n)
  let L := uniformCayleyLaw (n + 1)
  let _ : IsProbabilityMeasure B :=
    isProbabilityMeasure_cayleyClockSourceLaw (n + 1) (clockRate_pos n)
  let _ : IsProbabilityMeasure C := primDiscoveryLawClockLawIsProbabilityMeasure n
  let a : (TreeClocks n × (Fin k → Fin (n + 1))) ≃ᵐ
      (LabelledTree (n + 1) × ((E n → ℝ) × (Fin k → Fin (n + 1)))) :=
    MeasurableEquiv.prodAssoc
  have hsource : cayleyMarkedInputMeasure (n + 1) k = L.prod (M.prod B) := by
    simp only [cayleyMarkedInputMeasure, L, M, B, positionLaw, vertexLaw, clockRate,
      Nat.cast_add, Nat.cast_one]
  rw [← a.map_measurableEquiv_injective.eq_iff, Measure.map_map a.measurable
    (measurable_withVertexClocks n k), hsource]
  change ((L.prod (M.prod B)).map (a ∘ withVertexClocks n k)) =
    ((L.prod C).prod M).map a
  change _ = ((L.prod C).prod M).map MeasurableEquiv.prodAssoc
  rw [Measure.prodAssoc_prod, map_prod_eq_bind L (M.prod B) _
    (a.measurable.comp (measurable_withVertexClocks n k)), Measure.prod_eq_of_sfinite L]
  congr 1
  funext T
  have hclk : B.map (vertexClockField T) = C := by
    have hVF : vertexClockField T =
        fun c v => c (.inl (rootedEdgeEquiv T.2 (root n) v).val) := by
      funext c v
      change cayleyVertexClock T c v.1 = _
      rw [cayleyVertexClock_apply' c v.2]
      rfl
    rw [hVF]
    exact map_cayleyClock_to_vertexClock T
  let f : ((Fin k → Fin (n + 1)) × (CayleyClockLabel (n + 1) → ℝ)) →
      ((E n → ℝ) × (Fin k → Fin (n + 1))) :=
    (Prod.map (vertexClockField T) id) ∘ Prod.swap
  have hf : Measurable f :=
    ((measurable_vertexClockField T).prodMap measurable_id).comp measurable_swap
  change (M.prod B).map (Prod.mk T ∘ f) = _
  rw [← Measure.map_map measurable_prodMk_left hf]
  have hmap : (M.prod B).map f = C.prod M := by
    unfold f
    rw [← Measure.map_map ((measurable_vertexClockField T).prodMap measurable_id)
      measurable_swap, Measure.prod_swap, ← Measure.map_prod_map _ _
      (measurable_vertexClockField T) measurable_id, hclk, Measure.map_id]
  rw [hmap]

private theorem sampleWalk_eq_gridGraph {n k : ℕ} (z : CayleyMarkedInput (n + 1) k)
    (hgood : GoodLabelClock z.2.2) :
    sampleWalkVector k z = gridGraph n k (positionsOnClocks n k (withVertexClocks n k z)) := by
  classical
  let T := z.1
  let c := z.2.2
  let τ := vertexClockField T c
  have hpos : ∀ e : T.1.edgeSet, 0 < edgeClock T c e := fun e => hgood.1 (.inl e.val)
  have hinj : Function.Injective (edgeClock T c) := by
    intro e f h
    have h' : (.inl e.val : CayleyClockLabel (n + 1)) = .inl f.val := hgood.2 h
    exact Subtype.ext (Sum.inl.inj h')
  have hclk := cayleyVertexClock_good' hpos hinj
  have hτ : τ ∈ Good n :=
    ⟨fun v => hclk.1 v.1 v.2, fun _ _ h => Subtype.ext (hclk.2 h)⟩
  let R := rootedTreeClockGood T τ hτ.1 hτ.2
  have hagree : ∀ v : V n, v ≠ root n →
      cayleyVertexClock T c v = primClockExtension τ v := by
    intro v hv
    simp [primClockExtension, τ, vertexClockField, hv]
  funext i
  let x := z.2.1 i
  have hj : gridTime (positionPerm (T, τ) x) = sampledVertexTime R x := by
    unfold positionPerm
    rw [dite_eq_left hτ]
    rfl
  change (rankFormula T (cayleyVertexClock T c) x, walkFormula T (cayleyVertexClock T c) x) =
    (↑(gridTime (positionPerm (T, τ) x)),
      primWalkPath n (graphCounts (T, τ)) (gridTime (positionPerm (T, τ) x)))
  have hc : graphCounts (T, τ) = primCounts R := by
    unfold graphCounts
    rw [encodingAt_of_mem_Good T _ τ hτ]
    rfl
  rw [hj, hc, rankFormula_congr_of_agree_nonroot T hagree x,
    walkFormula_congr_of_agree_nonroot T hagree x,
    primWalkPath_primCounts_sampledVertexTime']
  rw [rankFormula_eq T (fun v _ => primClockExtension_pos τ hτ.1 v)
    (primClockExtension_injective τ hτ.1 hτ.2),
    walkFormula_eq T (fun v _ => primClockExtension_pos τ hτ.1 v)
    (primClockExtension_injective τ hτ.1 hτ.2)]
  rfl

/-- Under K3's finite law the sampled graph has the Poisson excursion walk law sampled at
independent uniform positions, with replacement. -/
theorem sampleWalk_law_eq (n k : ℕ) :
    ((sampleLaw n k).map (sampleWalk k) : Measure (Fin k → ℝ × ℝ)) =
      ((poissonExcursionLaw n).prod (positionLaw n k)).map (gridGraph n k) := by
  have hfst : (sampleMeasure n k).map Prod.fst = cayleyMarkedInputMeasure (n + 1) k := by
    unfold sampleMeasure
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  rw [ProbabilityMeasure.toMeasure_map]
  calc
    (sampleMeasure n k).map (sampleWalk k) =
        (sampleMeasure n k).map
          (gridGraph n k ∘ positionsOnClocks n k ∘ withVertexClocks n k ∘ Prod.fst) := by
      apply Measure.map_congr
      filter_upwards [ae_goodLabelClock_sampleLaw n k] with p hp
      exact sampleWalk_eq_gridGraph p.1 hp
    _ = _ := by
      rw [← Measure.map_map (measurable_of_countable (gridGraph n k))
        ((measurable_positionsOnClocks n k).comp
          ((measurable_withVertexClocks n k).comp measurable_fst)),
        ← Measure.map_map (measurable_positionsOnClocks n k)
          ((measurable_withVertexClocks n k).comp measurable_fst),
        ← Measure.map_map (measurable_withVertexClocks n k) measurable_fst,
        hfst, map_withVertexClocks, map_positionsOnClocks]

end
