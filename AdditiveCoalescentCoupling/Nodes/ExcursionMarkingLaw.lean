module

public import AdditiveCoalescentCoupling.Nodes.ExcursionMarking
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Finite-partition independence, fresh marks, exhaustion and conditional law

This module proves E2.3 (consequence for a finite partition), E2.4 and E2.5 of the plan
for Lemma 3.16 and Proposition 3.15: joint independence and product law of the cell payloads over
a deterministic partition, the fresh-mark comparison on an enlarged space, the exhaustion of the
marked configuration and the full conditional law (M).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal NNRat Topology unitInterval

namespace AdditiveCoalescentCoupling

open BGW.Skorokhod BGW.StableTrees BGW.Probability

/-! ## Preliminaries on the cell payload σ-algebra -/

private def inrPre (S : Set CellPayload) : Set (Set.Ioi (0 : ℝ) × C(I, ℝ)) :=
  {p | Sum.inr p ∈ S}

private def inrImage (A : Set (Set.Ioi (0 : ℝ))) (B : Set C(I, ℝ)) : Set CellPayload :=
  Sum.inr '' (A ×ˢ B)

/-- The generating π-system of `CellPayload`: the empty value and the rectangles
`Sum.inr '' (A ×ˢ B)`. -/
def cellPayloadPi : Set (Set CellPayload) :=
  { {Sum.inl ()} } ∪
    {S : Set CellPayload | ∃ A : Set (Set.Ioi (0 : ℝ)), ∃ B : Set C(I, ℝ),
      MeasurableSet A ∧ MeasurableSet B ∧ S = Sum.inr '' (A ×ˢ B)}

theorem isPiSystem_cellPayloadPi : IsPiSystem cellPayloadPi := by
  intro s hs t ht hne
  simp only [cellPayloadPi, mem_union, mem_singleton_iff, mem_ofPred_eq] at hs ht
  rcases hs with rfl | ⟨A, B, hA, hB, rfl⟩
  · rcases ht with rfl | ⟨A, B, hA, hB, rfl⟩
    · refine Or.inl ?_
      ext x
      simp
    · exfalso
      rcases hne with ⟨x, hx1, hx2⟩
      simp only [mem_singleton_iff] at hx1
      rcases hx2 with ⟨p, _, hp⟩
      exact Sum.inr_ne_inl (by rw [hp, hx1])
  · rcases ht with rfl | ⟨A', B', hA', hB', rfl⟩
    · exfalso
      rcases hne with ⟨x, hx1, hx2⟩
      simp only [mem_singleton_iff] at hx2
      rcases hx1 with ⟨p, _, hp⟩
      exact Sum.inr_ne_inl (by rw [hp, hx2])
    · refine Or.inr ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', ?_⟩
      ext x
      constructor
      · intro hx
        rcases hx with ⟨hp, hq⟩
        rcases hp with ⟨p, hpAB, hp⟩
        rcases hq with ⟨q, hqAB, hq⟩
        have hpq : Sum.inr p = Sum.inr q := hp.trans hq.symm
        rcases Sum.inr.inj hpq with rfl
        exact ⟨p, ⟨⟨hpAB.1, hqAB.1⟩, ⟨hpAB.2, hqAB.2⟩⟩, hp⟩
      · rintro ⟨p, ⟨⟨hpA, hpA'⟩, ⟨hpB, hpB'⟩⟩, rfl⟩
        exact ⟨⟨p, ⟨hpA, hpB⟩, rfl⟩, ⟨p, ⟨hpA', hpB'⟩, rfl⟩⟩

private lemma measurableSet_cellPayload_inl :
    MeasurableSet ({Sum.inl ()} : Set CellPayload) := by
  have hrange : ({Sum.inl ()} : Set CellPayload) =
      Set.range (Sum.inl : Unit → CellPayload) := by
    ext x
    constructor
    · rintro rfl
      exact ⟨(), rfl⟩
    · rintro ⟨u, rfl⟩
      cases u
      rfl
  rw [hrange]
  exact measurableSet_range_inl (α := Unit) (β := Set.Ioi (0 : ℝ) × C(I, ℝ))

private lemma measurableSet_generateFrom_cellPayloadPi_inl :
    MeasurableSet[MeasurableSpace.generateFrom cellPayloadPi] ({Sum.inl ()} : Set CellPayload) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)

private lemma measurableSet_generateFrom_cellPayloadPi_inr_image
    {S : Set (Set.Ioi (0 : ℝ) × C(I, ℝ))} (hS : MeasurableSet S) :
    MeasurableSet[MeasurableSpace.generateFrom cellPayloadPi] (Sum.inr '' S) := by
  classical
  rw [← generateFrom_prod] at hS
  let C : Set (Set (Set.Ioi (0 : ℝ) × C(I, ℝ))) :=
    image2 (· ×ˢ ·) {s : Set (Set.Ioi (0 : ℝ)) | MeasurableSet s}
      {t : Set C(I, ℝ) | MeasurableSet t}
  have hrange : MeasurableSet[MeasurableSpace.generateFrom cellPayloadPi]
      (Set.range (Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload)) := by
    have h : Set.range (Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload) =
        ({Sum.inl ()} : Set CellPayload)ᶜ := by
      ext x
      cases x with
      | inl u =>
        have hu : u = () := Subsingleton.elim _ _
        subst hu
        simp
      | inr p =>
        simp
    rw [h]
    exact measurableSet_generateFrom_cellPayloadPi_inl.compl
  refine MeasurableSpace.generateFrom_induction C
    (fun s _ => MeasurableSet[MeasurableSpace.generateFrom cellPayloadPi] (Sum.inr '' s))
    ?_ ?_ ?_ ?_ S hS
  · intro t ht _
    rcases ht with ⟨A, hA, B, hB, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨A, B, hA, hB, rfl⟩)
  · have h : Sum.inr '' (∅ : Set (Set.Ioi (0 : ℝ) × C(I, ℝ))) = (∅ : Set CellPayload) := by simp
    rw [h]
    exact @MeasurableSet.empty CellPayload (MeasurableSpace.generateFrom cellPayloadPi)
  · intro t _ ih
    have h : Sum.inr '' tᶜ =
        Set.range (Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload) \ Sum.inr '' t := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨⟨p, rfl⟩, ?_⟩
        rintro ⟨q, hq, hqeq⟩
        have hpq : q = p := Sum.inr.inj hqeq
        exact hp (hpq ▸ hq)
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        refine ⟨p, ?_, rfl⟩
        intro hp
        exact hnot ⟨p, hp, rfl⟩
    rw [h]
    exact hrange.diff ih
  · intro f _ ih
    have h : (Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload) '' (⋃ n, f n) =
        ⋃ n, (Sum.inr : (Set.Ioi (0 : ℝ) × C(I, ℝ)) → CellPayload) '' f n := by
      ext x
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨p, ⟨n, hp⟩, rfl⟩
        exact ⟨n, p, hp, rfl⟩
      · rintro ⟨n, p, hp, rfl⟩
        exact ⟨p, ⟨n, hp⟩, rfl⟩
    rw [h]
    exact MeasurableSet.iUnion ih

theorem generateFrom_cellPayloadPi :
    MeasurableSpace.generateFrom cellPayloadPi = (inferInstance : MeasurableSpace CellPayload) := by
  classical
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun s hs => by
      simp only [cellPayloadPi, mem_union, mem_singleton_iff, mem_ofPred_eq] at hs
      rcases hs with rfl | ⟨A, B, hA, hB, rfl⟩
      · exact measurableSet_cellPayload_inl
      · exact (hA.prod hB).inr_image
  · rw [← MeasurableSpace.generateFrom_measurableSet (α := CellPayload)]
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    have hpre : s = (if (Sum.inl () : CellPayload) ∈ s then {Sum.inl ()} else ∅) ∪
        Sum.inr '' (inrPre s) := by
      ext x
      cases x with
      | inl u =>
        have hu : u = () := Subsingleton.elim _ _
        subst hu
        simp only [mem_union, mem_ite, mem_singleton_iff, mem_image, inrPre, mem_ofPred_eq]
        by_cases h : (Sum.inl () : CellPayload) ∈ s <;> simp [h]
      | inr y =>
        simp only [mem_union, mem_ite, mem_singleton_iff, mem_image, inrPre, mem_ofPred_eq]
        constructor
        · intro hy
          exact Or.inr ⟨y, hy, rfl⟩
        · rintro (h | ⟨z, hz, hzx⟩)
          · exact absurd h (by simp)
          · cases hzx
            exact hz
    rw [hpre]
    have hS : MeasurableSet (inrPre s) := (measurableSet_sum_iff.mp hs).2
    have hm : MeasurableSet[MeasurableSpace.generateFrom cellPayloadPi] (Sum.inr '' (inrPre s)) :=
      measurableSet_generateFrom_cellPayloadPi_inr_image hS
    have h0 := measurableSet_generateFrom_cellPayloadPi_inl
    by_cases h : (Sum.inl () : CellPayload) ∈ s
    · simp only [h, ite_true]
      exact h0.union hm
    · simp only [h, ite_false]
      have hempty : MeasurableSet[MeasurableSpace.generateFrom cellPayloadPi]
          (∅ : Set CellPayload) :=
        @MeasurableSet.empty CellPayload (MeasurableSpace.generateFrom cellPayloadPi)
      exact hempty.union hm

/-! ## Local event description of the cell payload -/

private lemma measurable_natCount_measure {B : Set (ℝ≥0 × Excursion)} (hB : MeasurableSet B) :
    Measurable (fun μ : Measure (ℝ≥0 × Excursion) => natCount μ B) :=
  measurable_natCount measurable_id hB

private lemma natCount_windowRestrict_of_subset {a b : ℝ≥0} {B : Set (ℝ≥0 × Excursion)}
    (hB : MeasurableSet B) (hsub : B ⊆ Ioc a b ×ˢ (Set.univ : Set Excursion))
    (μ : Measure (ℝ≥0 × Excursion)) :
    natCount (windowRestrict a b μ) B = natCount μ B := by
  unfold natCount windowRestrict
  rw [Measure.restrict_apply hB, Set.inter_eq_self_of_subset_left hsub]

private lemma cellCandidate_of_firstCellIndexSum {a b δ : ℝ≥0} {f : DLoc} {n : ℕ}
    (h : firstCellIndexSum a b δ f = Sum.inr n) : cellCandidate a b δ n f := by
  classical
  unfold firstCellIndexSum at h
  by_cases hex : ∃ k, cellCandidate a b δ k f
  · rw [dite_eq_left hex] at h
    have hn : Nat.find hex = n := Sum.inr.inj h
    rw [← hn]
    exact Nat.find_spec hex
  · rw [dite_eq_right hex] at h
    simp at h

private lemma payload_lifetime_gt {a b δ : ℝ≥0} {f : DLoc}
    {p : Set.Ioi (0 : ℝ) × C(I, ℝ)} (hc : cellPayload a b δ f = Sum.inr p) :
    p.1 ∈ lifetimeAbove δ := by
  classical
  unfold cellPayload at hc
  by_cases hnat : natCount (measurableExcursionPointMeasure f)
      (Ioc a b ×ˢ retainedExcursion δ) = 1
  · rw [ite_eq_left hnat] at hc
    cases hfirst : firstCellIndexSum a b δ f with
    | inl u =>
      rw [hfirst] at hc
      simp at hc
    | inr n =>
      rw [hfirst] at hc
      have hp : payloadOfIndex n f = p := Sum.inr.inj hc
      have hcand := cellCandidate_of_firstCellIndexSum hfirst
      simp only [lifetimeAbove, mem_ofPred_eq]
      rw [← hp]
      exact_mod_cast hcand.2.2.2
  · rw [ite_eq_right hnat] at hc
    simp at hc

private lemma cellPayload_mem_sum_inr_inter_lifetimeAbove {a b δ : ℝ≥0} {f : DLoc}
    {A : Set (Set.Ioi (0 : ℝ))} {B : Set C(I, ℝ)} :
    cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ B) ↔
      cellPayload a b δ f ∈ Sum.inr '' ((A ∩ lifetimeAbove δ) ×ˢ B) := by
  constructor
  · rintro ⟨p, ⟨hpA, hpB⟩, hp⟩
    rw [← hp]
    exact ⟨p, ⟨⟨hpA, payload_lifetime_gt hp.symm⟩, hpB⟩, rfl⟩
  · rintro ⟨p, ⟨⟨hpA, _⟩, hpB⟩, hp⟩
    rw [← hp]
    exact ⟨p, ⟨hpA, hpB⟩, rfl⟩

/-- For a generator of `cellPayloadPi`, membership of a cell payload is a.e. a count condition on
the restricted point measure. -/
private lemma exists_measureSet_cellPayload {a b δ : ℝ≥0} (hδ : 0 < δ)
    {S : Set CellPayload} (hS : S ∈ cellPayloadPi) :
    ∃ T : Set (Measure (ℝ≥0 × Excursion)), MeasurableSet T ∧
      ∀ f : DLoc, GoodGroundPath f →
        measurableExcursionPointMeasure f = excursionPointMeasure f →
        (cellPayload a b δ f ∈ S ↔
          windowRestrict a b (measurableExcursionPointMeasure f) ∈ T) := by
  classical
  simp only [cellPayloadPi, mem_union, mem_singleton_iff, mem_ofPred_eq] at hS
  rcases hS with rfl | ⟨A, B, hA, hB, rfl⟩
  · refine ⟨{μ | natCount μ (Ioc a b ×ˢ retainedExcursion δ) ≠ 1}, ?_, ?_⟩
    · have hm := measurable_natCount_measure (B := Ioc a b ×ˢ retainedExcursion δ)
        (measurableSet_Ioc.prod (measurableSet_retainedExcursion δ))
      change MeasurableSet ((fun μ : Measure (ℝ≥0 × Excursion) =>
        natCount μ (Ioc a b ×ˢ retainedExcursion δ)) ⁻¹' {n : ℕ | n ≠ 1})
      exact hm (t := {n : ℕ | n ≠ 1}) (by
        change MeasurableSet ({1}ᶜ : Set ℕ)
        exact (measurableSet_singleton 1).compl)
    · intro f hf hξ
      have hBmeas : MeasurableSet (Ioc a b ×ˢ retainedExcursion δ) :=
        measurableSet_Ioc.prod (measurableSet_retainedExcursion δ)
      have hBsub : Ioc a b ×ˢ retainedExcursion δ ⊆
          Ioc a b ×ˢ (Set.univ : Set Excursion) :=
        Set.prod_mono_right (Set.subset_univ _)
      simp only [Set.mem_singleton_iff, mem_ofPred_eq]
      rw [natCount_windowRestrict_of_subset hBmeas hBsub]
      constructor
      · intro hcell
        by_contra hnat
        have hnat1 : natCount (measurableExcursionPointMeasure f)
            (Ioc a b ×ˢ retainedExcursion δ) = 1 := by
          omega
        obtain ⟨x, hxJ, hax, hxb, hδx, huniq⟩ :=
          (natCount_cell_eq_one_iff hf hξ hδ).mp hnat1
        obtain ⟨n, hneq, _⟩ :=
          cellPayload_eq_sum_inr hf hξ hδ hxJ hax hxb hδx huniq
        rw [hcell] at hneq
        exact Sum.inl_ne_inr hneq
      · intro hnat
        exact cellPayload_eq_inl_of_natCount_ne_one hnat
  · let A' : Set (Set.Ioi (0 : ℝ)) := A ∩ lifetimeAbove δ
    have hA' : MeasurableSet A' := hA.inter (measurableSet_lifetimeAbove δ)
    have hA'δ : ∀ u ∈ A', (δ : ℝ) < (u : ℝ) := fun u hu => hu.2
    refine ⟨{μ | natCount μ (Ioc a b ×ˢ cellMark A' B) = 1 ∧
        natCount μ (Ioc a b ×ˢ cellRest δ A' B) = 0}, ?_, ?_⟩
    · have h1 : MeasurableSet {μ : Measure (ℝ≥0 × Excursion) |
          natCount μ (Ioc a b ×ˢ cellMark A' B) = 1} :=
        (measurable_natCount_measure (B := Ioc a b ×ˢ cellMark A' B)
          (measurableSet_Ioc.prod (measurableSet_cellMark hA' hB)))
          (measurableSet_singleton 1)
      have h2 : MeasurableSet {μ : Measure (ℝ≥0 × Excursion) |
          natCount μ (Ioc a b ×ˢ cellRest δ A' B) = 0} :=
        (measurable_natCount_measure (B := Ioc a b ×ˢ cellRest δ A' B)
          (measurableSet_Ioc.prod (measurableSet_cellRest δ hA' hB)))
          (measurableSet_singleton 0)
      exact h1.inter h2
    · intro f hf hξ
      have hsub1 : Ioc a b ×ˢ cellMark A' B ⊆ Ioc a b ×ˢ (Set.univ : Set Excursion) :=
        Set.prod_mono_right (Set.subset_univ _)
      have hsub2 : Ioc a b ×ˢ cellRest δ A' B ⊆ Ioc a b ×ˢ (Set.univ : Set Excursion) :=
        Set.prod_mono_right (Set.subset_univ _)
      have hB1 : MeasurableSet (Ioc a b ×ˢ cellMark A' B) :=
        measurableSet_Ioc.prod (measurableSet_cellMark hA' hB)
      have hB2 : MeasurableSet (Ioc a b ×ˢ cellRest δ A' B) :=
        measurableSet_Ioc.prod (measurableSet_cellRest δ hA' hB)
      simp only [mem_ofPred_eq]
      rw [natCount_windowRestrict_of_subset hB1 hsub1,
        natCount_windowRestrict_of_subset hB2 hsub2]
      rw [cellPayload_mem_sum_inr_inter_lifetimeAbove]
      exact cellPayload_mem_sum_inr_iff hf hξ hδ hA' hA'δ hB

/-! ## E2.3 — Joint independence and product law over a finite partition -/

private lemma iIndepSets_cellPayloadPi {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : Monotone t)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    iIndepSets (fun i : Fin k =>
      {s : Set DLoc | ∃ u ∈ cellPayloadPi,
        (fun f : DLoc => cellPayload (t i.castSucc) (t i.succ) δ f) ⁻¹' u = s})
      (stableLocalLaw 2 : Measure DLoc) := by
  classical
  have hW : iIndepFun (fun (i : Fin k) (f : DLoc) =>
      windowRestrict (t i.castSucc) (t i.succ) (measurableExcursionPointMeasure f))
      (stableLocalLaw 2 : Measure DLoc) :=
    iIndepFun_windowRestrict_excursionPointMeasure theta_two
      measurable_measurableExcursionPointMeasure ae_measurableExcursionPointMeasure k t ht
  have hGood : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc),
      GoodGroundPath f ∧ measurableExcursionPointMeasure f = excursionPointMeasure f :=
    ae_goodGroundPath.and ae_measurableExcursionPointMeasure
  rw [iIndepSets_iff]
  intro J S hS
  let s : Fin k → Set CellPayload := fun i =>
    if hi : i ∈ J then Classical.choose (hS i hi) else ∅
  have hs_mem : ∀ i ∈ J, s i ∈ cellPayloadPi := by
    intro i hi
    unfold s
    rw [dite_eq_left hi]
    exact (Classical.choose_spec (hS i hi)).1
  have hs_eq : ∀ i ∈ J, (fun f : DLoc =>
      cellPayload (t i.castSucc) (t i.succ) δ f) ⁻¹' s i = S i := by
    intro i hi
    unfold s
    rw [dite_eq_left hi]
    exact (Classical.choose_spec (hS i hi)).2
  have hex : ∀ i : Fin k, ∃ T : Set (Measure (ℝ≥0 × Excursion)), MeasurableSet T ∧
      (i ∈ J → ∀ f : DLoc, GoodGroundPath f →
        measurableExcursionPointMeasure f = excursionPointMeasure f →
        (cellPayload (t i.castSucc) (t i.succ) δ f ∈ s i ↔
          windowRestrict (t i.castSucc) (t i.succ) (measurableExcursionPointMeasure f) ∈ T)) := by
    intro i
    by_cases hi : i ∈ J
    · exact exists_measureSet_cellPayload (a := t i.castSucc) (b := t i.succ) (δ := δ)
        hδ (hs_mem i hi) |>.imp fun T hT => ⟨hT.1, fun _ => hT.2⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => (hi h).elim⟩
  choose T hTmeas hTeq using hex
  have hAae : (⋂ i ∈ J, S i) =ᵐ[(stableLocalLaw 2 : Measure DLoc)]
      (⋂ i ∈ J, (fun f : DLoc => windowRestrict (t i.castSucc) (t i.succ)
        (measurableExcursionPointMeasure f)) ⁻¹' T i) := by
    filter_upwards [hGood] with f hf
    apply propext
    simp only [mem_iInter, mem_preimage]
    refine forall₂_congr fun i hi => ?_
    rw [← hs_eq i hi]
    exact hTeq i hi f hf.1 hf.2
  have hsingle : ∀ i ∈ J, (stableLocalLaw 2 : Measure DLoc) (S i) =
      (stableLocalLaw 2 : Measure DLoc) ((fun f : DLoc => windowRestrict (t i.castSucc)
        (t i.succ) (measurableExcursionPointMeasure f)) ⁻¹' T i) := by
    intro i hi
    have h : S i =ᵐ[(stableLocalLaw 2 : Measure DLoc)]
        (fun f : DLoc => windowRestrict (t i.castSucc) (t i.succ)
          (measurableExcursionPointMeasure f)) ⁻¹' T i := by
      filter_upwards [hGood] with f hf
      apply propext
      rw [← hs_eq i hi]
      simp only [mem_preimage]
      exact hTeq i hi f hf.1 hf.2
    exact measure_congr h
  rw [measure_congr hAae, hW.measure_inter_preimage_eq_mul J (sets := T) (fun i _ => hTmeas i)]
  exact Finset.prod_congr rfl fun i hi => (hsingle i hi).symm

private lemma iIndepFun_of_iIndepSets {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {ι : Type*} [Fintype ι] {P : Measure Ω} {f : ι → Ω → β}
    {C : Set (Set β)} (hC : IsPiSystem C)
    (hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace β))
    (hf : ∀ i, Measurable (f i))
    (h : iIndepSets (fun i => {s : Set Ω | ∃ u ∈ C, f i ⁻¹' u = s}) P) :
    iIndepFun f P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndepSets.iIndep (m := fun i => (inferInstance : MeasurableSpace β).comap (f i))
    (fun i => (hf i).comap_le) (fun i => {s : Set Ω | ∃ u ∈ C, f i ⁻¹' u = s})
    (fun i => hC.comap (f i)) (fun i => ?_) h
  rw [← hgen, MeasurableSpace.comap_generateFrom]
  rfl

/-- **E2.3 (a).** For consecutive deterministic cells `(t i, t (i+1)]` and a fixed lifetime
threshold `δ > 0`, the cell payloads are jointly independent under `stableLocalLaw 2`. -/
theorem cellPayload_iIndepFun {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : Monotone t)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    iIndepFun (fun (i : Fin k) (f : DLoc) =>
        cellPayload (t i.castSucc) (t i.succ) δ f)
      (stableLocalLaw 2 : Measure DLoc) :=
  iIndepFun_of_iIndepSets isPiSystem_cellPayloadPi generateFrom_cellPayloadPi
    (fun i => measurable_cellPayload (t i.castSucc) (t i.succ) δ)
    (iIndepSets_cellPayloadPi t ht hδ)

/-- **E2.3 (b).** The joint law of the cell payloads over a finite partition is the product of
their one-cell laws. -/
theorem cellPayload_joint_law {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : Monotone t)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    (stableLocalLaw 2 : Measure DLoc).map
        (fun f (i : Fin k) => cellPayload (t i.castSucc) (t i.succ) δ f) =
      Measure.pi (fun i : Fin k =>
        (stableLocalLaw 2 : Measure DLoc).map
          (fun f => cellPayload (t i.castSucc) (t i.succ) δ f)) :=
  iIndepFun.map_fun_eq_pi_map
    (fun i => (measurable_cellPayload (t i.castSucc) (t i.succ) δ).aemeasurable)
    (cellPayload_iIndepFun t ht hδ)

/-! ## E2.3 (c) — Global rank and fresh marks -/

private lemma measurable_ratLabel_e2b (n : ℕ) :
    Measurable (fun f : DLoc => ratLabel n f) :=
  (measurable_localTime_uncurry.comp (measurable_const.prodMk measurable_id)).real_toNNReal

private lemma measurable_ratMark_e2b (n : ℕ) :
    Measurable (fun f : DLoc => (ratLabel n f, jumpExcursion (ratLabel n f) f)) := by
  have hx : Measurable (fun f : DLoc => ratLabel n f) := measurable_ratLabel_e2b n
  have hpair : Measurable (fun f : DLoc => (ratLabel n f, f)) := hx.prodMk measurable_id
  have hT : Measurable (fun f : DLoc => passageTime (ratLabel n f) f) := by
    have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTime p.1 p.2)
      measurable_passageTime_uncurry hpair
    exact h
  have hS : Measurable (fun f : DLoc => passageTimeMinus (ratLabel n f) f) := by
    have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTimeMinus p.1 p.2)
      measurable_passageTimeMinus_uncurry hpair
    exact h
  exact hx.prodMk (measurable_excursionCut.comp (hS.prodMk (hT.prodMk measurable_id)))

private lemma measurableSet_cellCandidate_e2b (a b δ : ℝ≥0) (n : ℕ) :
    MeasurableSet {f : DLoc | cellCandidate a b δ n f} := by
  have hx : Measurable (fun f : DLoc => ratLabel n f) := measurable_ratLabel_e2b n
  have h0 : MeasurableSet {f : DLoc | (0 : ℝ≥0) < ratLabel n f} :=
    measurableSet_lt measurable_const hx
  have hpair : Measurable (fun f : DLoc => (ratLabel n f, f)) := hx.prodMk measurable_id
  have hT : Measurable (fun f : DLoc => passageTime (ratLabel n f) f) := by
    have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTime p.1 p.2)
      measurable_passageTime_uncurry hpair
    exact h
  have hS : Measurable (fun f : DLoc => passageTimeMinus (ratLabel n f) f) := by
    have h := Measurable.comp (g := fun p : ℝ≥0 × DLoc => passageTimeMinus p.1 p.2)
      measurable_passageTimeMinus_uncurry hpair
    exact h
  have hlt : MeasurableSet {f : DLoc |
      passageTimeMinus (ratLabel n f) f < passageTime (ratLabel n f) f} :=
    measurableSet_lt (α := ℝ≥0) hS hT
  have hmem : MeasurableSet {f : DLoc | ratLabel n f ∈ passageJumpSet f} := by
    have hmem_eq : {f : DLoc | ratLabel n f ∈ passageJumpSet f} =
        {f : DLoc | (0 : ℝ≥0) < ratLabel n f ∧
          passageTimeMinus (ratLabel n f) f < passageTime (ratLabel n f) f} := by
      ext f
      rfl
    rw [hmem_eq]
    exact h0.inter hlt
  have hlife : Measurable (fun f : DLoc =>
      (jumpExcursion (ratLabel n f) f).lifetime) :=
    measurable_excursion_lifetime.comp (measurable_snd.comp (measurable_ratMark_e2b n))
  have h1 : MeasurableSet {f : DLoc | a < ratLabel n f} :=
    measurableSet_lt measurable_const hx
  have h2 : MeasurableSet {f : DLoc | ratLabel n f ≤ b} :=
    measurableSet_le hx measurable_const
  have h3 : MeasurableSet {f : DLoc | δ < (jumpExcursion (ratLabel n f) f).lifetime} :=
    measurableSet_lt measurable_const hlife
  have h12 : MeasurableSet ({f : DLoc | a < ratLabel n f} ∩ {f : DLoc | ratLabel n f ≤ b} ∩
      ({f : DLoc | ratLabel n f ∈ passageJumpSet f} ∩
        {f : DLoc | δ < (jumpExcursion (ratLabel n f) f).lifetime})) :=
    (h1.inter h2).inter (hmem.inter h3)
  convert h12 using 1
  ext f
  simp only [mem_inter_iff, mem_ofPred_eq, cellCandidate]
  tauto

/-- The global rank of the unique retained passage jump in a cell, defined as the least index
of a rational local-time label that is a retained jump in the cell (junk `0` if none). -/
noncomputable def cellRank (a b δ : ℝ≥0) (f : DLoc) : ℕ := by
  classical
  exact if h : ∃ n, cellCandidate a b δ n f then Nat.find h else 0

private lemma measurableSet_cellRank_eq (a b δ : ℝ≥0) (n : ℕ) :
    MeasurableSet {f : DLoc | cellRank a b δ f = n} := by
  classical
  have hcand : ∀ k, MeasurableSet {f : DLoc | cellCandidate a b δ k f} :=
    fun k => measurableSet_cellCandidate_e2b a b δ k
  by_cases hn : n = 0
  · subst hn
    have hset : {f : DLoc | cellRank a b δ f = 0} =
        {f : DLoc | ¬ ∃ k, cellCandidate a b δ k f} ∪
          {f : DLoc | cellCandidate a b δ 0 f} := by
      ext f
      by_cases h : ∃ k, cellCandidate a b δ k f
      · have hval : cellRank a b δ f = Nat.find h := by
          unfold cellRank
          exact dite_eq_left h
        simp only [mem_union, mem_ofPred_eq]
        constructor
        · intro hf
          have hfind : Nat.find h = 0 := by rw [← hval]; exact hf
          exact Or.inr (by rw [← hfind]; exact Nat.find_spec h)
        · rintro (hno | hc)
          · exact (hno h).elim
          · have hfind : Nat.find h = 0 := by
              apply Nat.eq_zero_of_le_zero
              exact Nat.find_min' h hc
            rw [hval, hfind]
      · have hval : cellRank a b δ f = 0 := by
          unfold cellRank
          exact dite_eq_right h
        simp only [mem_union, mem_ofPred_eq]
        constructor
        · intro _; exact Or.inl h
        · intro _; exact hval
    rw [hset]
    have hset2 : {f : DLoc | ¬ ∃ k, cellCandidate a b δ k f} =
        ⋂ k : ℕ, {f : DLoc | ¬ cellCandidate a b δ k f} := by
      ext f
      simp only [mem_iInter, mem_ofPred_eq, not_exists]
    rw [hset2]
    exact (MeasurableSet.iInter fun k => (hcand k).compl).union (hcand 0)
  · have hset : {f : DLoc | cellRank a b δ f = n} =
        {f : DLoc | cellCandidate a b δ n f ∧
          ∀ m < n, ¬ cellCandidate a b δ m f} := by
      ext f
      by_cases h : ∃ k, cellCandidate a b δ k f
      · have hval : cellRank a b δ f = Nat.find h := by
          unfold cellRank
          exact dite_eq_left h
        simp only [mem_ofPred_eq, hval]
        constructor
        · intro hfind
          subst hfind
          exact ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩
        · rintro ⟨hn', hmin⟩
          apply le_antisymm
          · exact Nat.find_min' h hn'
          · by_contra hlt
            exact hmin (Nat.find h) (lt_of_not_ge hlt) (Nat.find_spec h)
      · have hval : cellRank a b δ f = 0 := by
          unfold cellRank
          exact dite_eq_right h
        have hnc : ¬ cellCandidate a b δ n f := fun hn' => h ⟨n, hn'⟩
        simp only [mem_ofPred_eq]
        constructor
        · intro h0
          exfalso
          apply hn
          rw [← h0]
          exact hval
        · rintro ⟨hn', _⟩
          exact (hnc hn').elim
    rw [hset]
    have hset2 : {f : DLoc | cellCandidate a b δ n f ∧ ∀ m < n, ¬ cellCandidate a b δ m f} =
        {f : DLoc | cellCandidate a b δ n f} ∩
          ⋂ m : ℕ, ⋂ (_ : m < n), {f : DLoc | ¬ cellCandidate a b δ m f} := by
      ext f
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [hset2]
    exact (hcand n).inter (MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => (hcand m).compl)

lemma measurable_cellRank (a b δ : ℝ≥0) : Measurable (cellRank a b δ) :=
  measurable_to_countable' (measurableSet_cellRank_eq a b δ)

private lemma cellRank_eq_find {a b δ : ℝ≥0} {f : DLoc}
    (h : ∃ n, cellCandidate a b δ n f) :
    cellRank a b δ f = (by classical exact Nat.find h) := by
  classical
  unfold cellRank
  exact dite_eq_left h

lemma cellCandidate_cellRank {a b δ : ℝ≥0} {f : DLoc}
    {p : Set.Ioi (0 : ℝ) × C(I, ℝ)} (hc : cellPayload a b δ f = Sum.inr p) :
    cellCandidate a b δ (cellRank a b δ f) f := by
  classical
  have hnat : natCount (measurableExcursionPointMeasure f)
      (Ioc a b ×ˢ retainedExcursion δ) = 1 := by
    by_contra hne
    rw [cellPayload_eq_inl_of_natCount_ne_one hne] at hc
    exact Sum.inl_ne_inr hc
  unfold cellPayload at hc
  rw [ite_eq_left hnat] at hc
  cases hfirst : firstCellIndexSum a b δ f with
  | inl u =>
    rw [hfirst] at hc
    simp at hc
  | inr n =>
    rw [hfirst] at hc
    have hcand := cellCandidate_of_firstCellIndexSum hfirst
    have hex : ∃ k, cellCandidate a b δ k f := by
      unfold firstCellIndexSum at hfirst
      by_cases h : ∃ k, cellCandidate a b δ k f
      · exact h
      · rw [dite_eq_right h] at hfirst
        simp at hfirst
    have hfind : Nat.find hex = n := by
      unfold firstCellIndexSum at hfirst
      rw [dite_eq_left hex] at hfirst
      exact Sum.inr.inj hfirst
    rw [cellRank_eq_find hex, hfind]
    exact hcand

lemma cellRank_ne_of_disjoint {a b a' b' δ : ℝ≥0} {f : DLoc}
    (hdisj : Disjoint (Ioc a b) (Ioc a' b'))
    {p q : Set.Ioi (0 : ℝ) × C(I, ℝ)}
    (hp : cellPayload a b δ f = Sum.inr p) (hq : cellPayload a' b' δ f = Sum.inr q) :
    cellRank a b δ f ≠ cellRank a' b' δ f := by
  intro heq
  have hc1 := cellCandidate_cellRank hp
  have hc2 := cellCandidate_cellRank hq
  have hmem1 : ratLabel (cellRank a b δ f) f ∈ Ioc a b := ⟨hc1.1, hc1.2.1⟩
  have hmem2 : ratLabel (cellRank a' b' δ f) f ∈ Ioc a' b' := ⟨hc2.1, hc2.2.1⟩
  rw [heq] at hmem1
  exact (Set.disjoint_left.mp hdisj) hmem1 hmem2

/-- The fresh payload of a cell: it keeps the lifetime of the unique retained point, replaces
its normalized mark by the fresh mark at its global rank, and is `Sum.inl ()` if the cell does not
contain exactly one retained point. -/
noncomputable def freshCellPayload (a b δ : ℝ≥0) (f : DLoc) (seq : ℕ → C(I, ℝ)) :
    CellPayload :=
  match cellPayload a b δ f with
  | Sum.inl () => Sum.inl ()
  | Sum.inr p => Sum.inr (p.1, seq (cellRank a b δ f))

private lemma measurable_eval_comp_cellRank (a b δ : ℝ≥0) :
    Measurable (fun x : DLoc × (ℕ → C(I, ℝ)) => x.2 (cellRank a b δ x.1)) := by
  have hpair : Measurable (fun x : DLoc × (ℕ → C(I, ℝ)) =>
      (x.2, cellRank a b δ x.1)) :=
    measurable_snd.prodMk ((measurable_cellRank a b δ).comp measurable_fst)
  have heval : Measurable (fun p : (ℕ → C(I, ℝ)) × ℕ => p.1 p.2) := by
    intro B hB
    have hset : (fun p : (ℕ → C(I, ℝ)) × ℕ => p.1 p.2) ⁻¹' B =
        ⋃ n : ℕ, ((fun f : ℕ → C(I, ℝ) => f n) ⁻¹' B) ×ˢ ({n} : Set ℕ) := by
      ext ⟨f, n⟩
      simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
      constructor
      · intro h
        exact ⟨n, h, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact hm
    rw [hset]
    exact MeasurableSet.iUnion fun n =>
      (measurable_pi_apply n hB).prod (measurableSet_singleton n)
  exact heval.comp hpair

private lemma measurable_of_preimage_cellPayloadPi {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → CellPayload}
    (h : ∀ S ∈ cellPayloadPi, MeasurableSet (F ⁻¹' S)) : Measurable F := by
  have hgen : (Sum.instMeasurableSpace : MeasurableSpace CellPayload) =
      MeasurableSpace.generateFrom cellPayloadPi := generateFrom_cellPayloadPi.symm
  rw [measurable_iff_comap_le, hgen, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨U, hU, rfl⟩
  exact h U hU

lemma measurable_freshCellPayload (a b δ : ℝ≥0) :
    Measurable (fun x : DLoc × (ℕ → C(I, ℝ)) => freshCellPayload a b δ x.1 x.2) := by
  apply measurable_of_preimage_cellPayloadPi
  intro S hS
  simp only [cellPayloadPi, mem_union, mem_singleton_iff, mem_ofPred_eq] at hS
  rcases hS with rfl | ⟨A, B, hA, hB, rfl⟩
  · have hpre : (fun x : DLoc × (ℕ → C(I, ℝ)) => freshCellPayload a b δ x.1 x.2) ⁻¹'
        ({Sum.inl ()} : Set CellPayload) =
        (fun x : DLoc × (ℕ → C(I, ℝ)) => cellPayload a b δ x.1) ⁻¹' {Sum.inl ()} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, freshCellPayload]
      cases h : cellPayload a b δ x.1 <;> simp
    rw [hpre]
    exact ((measurable_cellPayload a b δ).comp measurable_fst) measurableSet_cellPayload_inl
  · have hpre : (fun x : DLoc × (ℕ → C(I, ℝ)) => freshCellPayload a b δ x.1 x.2) ⁻¹'
        (Sum.inr '' (A ×ˢ B)) =
        ((fun x : DLoc × (ℕ → C(I, ℝ)) => cellPayload a b δ x.1) ⁻¹'
          (Sum.inr '' (A ×ˢ (Set.univ : Set C(I, ℝ))))) ∩
        ((fun x : DLoc × (ℕ → C(I, ℝ)) => x.2 (cellRank a b δ x.1)) ⁻¹' B) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_image, mem_prod, mem_univ, and_true]
      cases h : cellPayload a b δ x.1 with
      | inl u => simp [freshCellPayload, h]
      | inr p =>
        simp only [freshCellPayload, h]
        constructor
        · rintro ⟨q, ⟨hAq, hBq⟩, hq⟩
          have hq' : q = (p.1, x.2 (cellRank a b δ x.1)) := Sum.inr.inj hq
          subst hq'
          exact ⟨⟨p, hAq, rfl⟩, hBq⟩
        · rintro ⟨⟨q, hAq, hq⟩, hBp⟩
          have hq' : q = p := Sum.inr.inj hq
          subst q
          exact ⟨(p.1, x.2 (cellRank a b δ x.1)), ⟨hAq, hBp⟩, rfl⟩
    rw [hpre]
    exact (((measurable_cellPayload a b δ).comp measurable_fst)
        ((hA.prod MeasurableSet.univ).inr_image)).inter
      ((measurable_eval_comp_cellRank a b δ) hB)

lemma freshCellPayload_mem_sum_inr_inter_lifetimeAbove {a b δ : ℝ≥0} {f : DLoc}
    {seq : ℕ → C(I, ℝ)} {A : Set (Set.Ioi (0 : ℝ))} {B : Set C(I, ℝ)} :
    freshCellPayload a b δ f seq ∈ Sum.inr '' (A ×ˢ B) ↔
      freshCellPayload a b δ f seq ∈ Sum.inr '' ((A ∩ lifetimeAbove δ) ×ˢ B) := by
  constructor
  · rintro ⟨p, ⟨hpA, hpB⟩, hp⟩
    have hfresh : freshCellPayload a b δ f seq = Sum.inr p := hp.symm
    unfold freshCellPayload at hfresh
    cases hc : cellPayload a b δ f with
    | inl u =>
      rw [hc] at hfresh
      simp at hfresh
    | inr q =>
      rw [hc] at hfresh
      have hpq : (q.1, seq (cellRank a b δ f)) = p := Sum.inr.inj hfresh
      have hp1 : p.1 = q.1 := (congrArg Prod.fst hpq).symm
      exact ⟨p, ⟨⟨hpA, by rw [hp1]; exact payload_lifetime_gt hc⟩, hpB⟩, hp⟩
  · rintro ⟨p, ⟨⟨hpA, _⟩, hpB⟩, hp⟩
    exact ⟨p, ⟨hpA, hpB⟩, hp⟩

private lemma freshCellPayload_preimage_inr (a b δ : ℝ≥0)
    {A : Set (Set.Ioi (0 : ℝ))} {B : Set C(I, ℝ)} :
    (fun x : DLoc × (ℕ → C(I, ℝ)) => freshCellPayload a b δ x.1 x.2) ⁻¹'
      (Sum.inr '' (A ×ˢ B)) =
    {x | x.1 ∈ {f | cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ (Set.univ : Set C(I, ℝ)))} ∧
      x.2 (cellRank a b δ x.1) ∈ B} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, mem_image, mem_prod, mem_univ, and_true]
  cases h : cellPayload a b δ x.1 with
  | inl u => simp [freshCellPayload, h]
  | inr p =>
    simp only [freshCellPayload, h]
    constructor
    · rintro ⟨q, ⟨hAq, hBq⟩, hq⟩
      have hq' : q = (p.1, x.2 (cellRank a b δ x.1)) := Sum.inr.inj hq
      subst hq'
      exact ⟨⟨p, hAq, rfl⟩, hBq⟩
    · rintro ⟨⟨q, hAq, hq⟩, hBp⟩
      have hq' : q = p := Sum.inr.inj hq
      subst q
      exact ⟨(p.1, x.2 (cellRank a b δ x.1)), ⟨hAq, hBp⟩, rfl⟩

private lemma prod_measure_fresh_preimage (a b δ : ℝ≥0)
    {A : Set (Set.Ioi (0 : ℝ))} {B : Set C(I, ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((stableLocalLaw 2 : Measure DLoc).prod
        (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))))
      {x : DLoc × (ℕ → C(I, ℝ)) |
        x.1 ∈ {f | cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ (Set.univ : Set C(I, ℝ)))} ∧
        x.2 (cellRank a b δ x.1) ∈ B}
    = (stableLocalLaw 2 : Measure DLoc)
        {f | cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ (Set.univ : Set C(I, ℝ)))} *
        (excursionLaw : Measure C(I, ℝ)) B := by
  classical
  let P : Measure DLoc := stableLocalLaw 2
  let Q : Measure (ℕ → C(I, ℝ)) :=
    Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))
  let A₀ : Set DLoc := {f | cellPayload a b δ f ∈ Sum.inr '' (A ×ˢ (Set.univ : Set C(I, ℝ)))}
  have hA₀ : MeasurableSet A₀ :=
    (measurable_cellPayload a b δ) ((hA.prod MeasurableSet.univ).inr_image)
  let E : Set (DLoc × (ℕ → C(I, ℝ))) :=
    {x | x.1 ∈ A₀ ∧ x.2 (cellRank a b δ x.1) ∈ B}
  have hE : MeasurableSet E :=
    (hA₀.preimage measurable_fst).inter ((measurable_eval_comp_cellRank a b δ) hB)
  rw [Measure.prod_apply hE]
  have hsec : ∀ f, Q (Prod.mk f ⁻¹' E) =
      A₀.indicator (fun _ => (excursionLaw : Measure C(I, ℝ)) B) f := by
    intro f
    by_cases hf : f ∈ A₀
    · have hpre : Prod.mk f ⁻¹' E =
          (fun seq : ℕ → C(I, ℝ) => seq (cellRank a b δ f)) ⁻¹' B := by
        ext seq
        simp [E, hf]
      rw [hpre, ← Measure.map_apply (measurable_pi_apply (cellRank a b δ f)) hB,
        Measure.infinitePi_map_eval]
      simp [Set.indicator_of_mem hf]
    · have hpre : Prod.mk f ⁻¹' E = ∅ := by
        ext seq
        simp [E, hf]
      rw [hpre, measure_empty]
      simp [Set.indicator_of_notMem hf]
  conv_lhs => arg 2; ext f; rw [hsec f]
  rw [lintegral_indicator_const hA₀, mul_comm]

/-- **E2.3 (c), one-cell version.** Replacing the normalized mark by a fresh mark of law
`excursionLaw` at the global rank does not change the law of a single cell payload. -/
theorem freshCellPayload_law {a b δ : ℝ≥0} (hab : a ≤ b) (hδ : 0 < δ) :
    ((stableLocalLaw 2 : Measure DLoc).prod
        (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ))))).map
      (fun x : DLoc × (ℕ → C(I, ℝ)) => freshCellPayload a b δ x.1 x.2) =
    (stableLocalLaw 2 : Measure DLoc).map (fun f : DLoc => cellPayload a b δ f) := by
  classical
  let P : Measure DLoc := stableLocalLaw 2
  let Q : Measure (ℕ → C(I, ℝ)) :=
    Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))
  let μ₁ : Measure CellPayload := (P.prod Q).map (fun x => freshCellPayload a b δ x.1 x.2)
  let μ₂ : Measure CellPayload := P.map (fun f => cellPayload a b δ f)
  refine ext_of_generate_finite cellPayloadPi generateFrom_cellPayloadPi.symm
    isPiSystem_cellPayloadPi (μ := μ₁) (ν := μ₂) ?_ ?_
  · intro S hS
    simp only [cellPayloadPi, mem_union, mem_singleton_iff, mem_ofPred_eq] at hS
    rcases hS with rfl | ⟨A, B, hA, hB, rfl⟩
    · have hpre : (fun x : DLoc × (ℕ → C(I, ℝ)) => freshCellPayload a b δ x.1 x.2) ⁻¹'
          ({Sum.inl ()} : Set CellPayload) =
          {f : DLoc | cellPayload a b δ f = Sum.inl ()} ×ˢ Set.univ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_univ, and_true]
        change freshCellPayload a b δ x.1 x.2 = Sum.inl () ↔ cellPayload a b δ x.1 = Sum.inl ()
        constructor
        · intro hfresh
          by_cases hc : cellPayload a b δ x.1 = Sum.inl ()
          · exact hc
          · exfalso
            cases hcell : cellPayload a b δ x.1 with
            | inl u =>
              exact hc (hcell.trans (congrArg Sum.inl (Subsingleton.elim u ())))
            | inr p =>
              simp [freshCellPayload, hcell] at hfresh
        · intro hc
          simp [freshCellPayload, hc]
      have hpre2 : (fun f : DLoc => cellPayload a b δ f) ⁻¹' ({Sum.inl ()} : Set CellPayload) =
          {f : DLoc | cellPayload a b δ f = Sum.inl ()} := by
        ext f
        simp
      simp only [μ₁, μ₂]
      rw [Measure.map_apply (measurable_freshCellPayload a b δ) measurableSet_cellPayload_inl,
        Measure.map_apply (measurable_cellPayload a b δ) measurableSet_cellPayload_inl,
        hpre, hpre2, Measure.prod_prod, measure_univ, mul_one]
    · let A' : Set (Set.Ioi (0 : ℝ)) := A ∩ lifetimeAbove δ
      have hA' : MeasurableSet A' := hA.inter (measurableSet_lifetimeAbove δ)
      have hA'δ : ∀ u ∈ A', (δ : ℝ) < (u : ℝ) := fun u hu => hu.2
      have hμ₁ : μ₁ (Sum.inr '' (A ×ˢ B)) = μ₁ (Sum.inr '' (A' ×ˢ B)) := by
        simp only [μ₁]
        rw [Measure.map_apply (measurable_freshCellPayload a b δ) ((hA.prod hB).inr_image),
          Measure.map_apply (measurable_freshCellPayload a b δ) ((hA'.prod hB).inr_image)]
        congr 1
        ext x
        exact freshCellPayload_mem_sum_inr_inter_lifetimeAbove
      have hμ₂ : μ₂ (Sum.inr '' (A ×ˢ B)) = μ₂ (Sum.inr '' (A' ×ˢ B)) := by
        simp only [μ₂]
        rw [Measure.map_apply (measurable_cellPayload a b δ) ((hA.prod hB).inr_image),
          Measure.map_apply (measurable_cellPayload a b δ) ((hA'.prod hB).inr_image)]
        congr 1
        ext f
        exact cellPayload_mem_sum_inr_inter_lifetimeAbove
      rw [hμ₁, hμ₂]
      simp only [μ₁, μ₂]
      rw [Measure.map_apply (measurable_freshCellPayload a b δ) ((hA'.prod hB).inr_image),
        Measure.map_apply (measurable_cellPayload a b δ) ((hA'.prod hB).inr_image),
        freshCellPayload_preimage_inr, prod_measure_fresh_preimage a b δ hA' hB]
      have hrect := cellPayload_rect_law (a := a) (b := b) hab hδ hA' hA'δ hB
      have hrect_univ := cellPayload_rect_law (a := a) (b := b) hab hδ hA' hA'δ
        (B := Set.univ) MeasurableSet.univ
      simp only [measure_univ, mul_one] at hrect_univ
      change (stableLocalLaw 2 : Measure DLoc)
          {f | cellPayload a b δ f ∈ Sum.inr '' (A' ×ˢ (Set.univ : Set C(I, ℝ)))} *
          (excursionLaw : Measure C(I, ℝ)) B =
        (stableLocalLaw 2 : Measure DLoc) {f | cellPayload a b δ f ∈ Sum.inr '' (A' ×ˢ B)}
      rw [hrect_univ, hrect]
  · simp [μ₁, μ₂, P, Q]


