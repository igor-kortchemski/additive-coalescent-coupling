module

public import AdditiveCoalescentCoupling.Nodes.ExcursionMarkingLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Conditional law of ranked normalized excursion marks

Finite cell vectors retain their law under independent resampling at distinct occupied
indices. Fine grids recover bounded truncated configurations. Countable hit probes then
recover the ordered marks and the passage data for Lemma 3.16.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal NNRat Topology unitInterval

namespace AdditiveCoalescentCoupling

open BGW.Skorokhod BGW.StableTrees BGW.Probability

private abbrev Mark := C(I, ℝ)
private noncomputable abbrev P : Measure DLoc := stableLocalLaw 2
private noncomputable abbrev E : Measure Mark := excursionLaw
private noncomputable abbrev Q : Measure (ℕ → Mark) :=
  Measure.infinitePi (fun _ : ℕ => E)

private lemma freshCoordinates_law {ι κ : Type*} [Fintype ι]
    (r : ι → κ) (hr : Function.Injective r) :
    (Measure.infinitePi (fun _ : κ => E)).map (fun seq i => seq (r i)) = Measure.pi (fun _ : ι => E) := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  let T (n : κ) : Set Mark := if h : ∃ i, r i = n then s h.choose else univ
  have hT (i : ι) : T (r i) = s i := by
    have hex : ∃ j, r j = r i := ⟨i, rfl⟩
    simp only [T, dite_eq_left hex, hr hex.choose_spec]
  have hset : (fun (seq : κ → Mark) i => seq (r i)) ⁻¹' univ.pi s =
      Set.pi (↑(Finset.univ.map ⟨r, hr⟩) : Set κ) T := by
    ext seq
    simp [Set.mem_pi, hT]
  rw [Measure.map_apply (Measurable.of_eval fun i => measurable_pi_apply (r i))
    (.univ_pi hs), hset, Measure.infinitePi_pi, Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ => congrArg (fun S : Set Mark => E S) (hT i)
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
    change MeasurableSet (T (r i))
    rw [hT i]
    exact hs i

def ExcursionMarkingCond.resample (p : CellPayload) (e : C(I, ℝ)) : CellPayload :=
  Sum.elim (fun _ => Sum.inl ()) (fun q => Sum.inr (q.1, e)) p

open ExcursionMarkingCond
private lemma measurable_resample :
    Measurable (fun x : CellPayload × Mark => resample x.1 x.2) := by
  classical
  let lifetime : CellPayload → Set.Ioi (0 : ℝ) :=
    Sum.elim (fun _ => ⟨1, zero_lt_one⟩) Prod.fst
  have hl : Measurable lifetime := measurable_const.sumElim measurable_fst
  have hempty : MeasurableSet ({Sum.inl ()} : Set CellPayload) := by
    have heq : ({Sum.inl ()} : Set CellPayload) = Sum.inl '' (univ : Set Unit) := by
      ext p
      cases p <;> simp
    rw [heq]
    exact MeasurableSet.univ.inl_image
  have heq : (fun x : CellPayload × Mark => resample x.1 x.2) =
      fun x => if x.1 ∈ ({Sum.inl ()} : Set CellPayload) then Sum.inl ()
        else Sum.inr (lifetime x.1, x.2) := by
    funext x
    rcases x with ⟨p, e⟩
    cases p <;> simp [resample, lifetime]
  rw [heq]
  exact measurable_const.piecewise (measurable_fst hempty)
    (measurable_inr.comp ((hl.comp measurable_fst).prodMk measurable_snd))

private lemma fresh_eq_resample (a b δ : ℝ≥0) (f : DLoc) (seq : ℕ → Mark) :
    freshCellPayload a b δ f seq =
      resample (cellPayload a b δ f) (seq (cellRank a b δ f)) := by
  cases h : cellPayload a b δ f with
  | inl u => cases u; simp [freshCellPayload, resample, h]
  | inr p => simp [freshCellPayload, resample, h]

private lemma resample_joint_law {ι : Type*} [Fintype ι]
    (μ : ι → Measure CellPayload) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi μ).prod (Measure.pi (fun _ : ι => E))).map
        (fun x i => resample (x.1 i) (x.2 i)) =
      Measure.pi (fun i => ((μ i).prod E).map (fun x => resample x.1 x.2)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow CellPayload Mark ι
  rw [← (measurePreserving_arrowProdEquivProdArrow CellPayload Mark ι μ
    (fun _ => E)).map_eq, Measure.map_map]
  · exact Measure.pi_map_pi (fun _ => measurable_resample.aemeasurable)
  · apply Measurable.of_eval
    intro i
    exact measurable_resample.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd) :
        Measurable (fun x : (ι → CellPayload) × (ι → Mark) => (x.1 i, x.2 i)))
  · exact e.measurable

private lemma fresh_section {ι : Type*} [Fintype ι] (p : ι → CellPayload)
    (r : ι → ℕ)
    (hr : ∀ i j, (∃ x, p i = Sum.inr x) → (∃ x, p j = Sum.inr x) →
      r i = r j → i = j)
    {S : Set (ι → CellPayload)} (hS : MeasurableSet S) :
    Q {seq | (fun i => resample (p i) (seq (r i))) ∈ S} =
      Measure.pi (fun _ : ι => E) {marks | (fun i => resample (p i) (marks i)) ∈ S} := by
  classical
  let A := {i | ∃ x, p i = Sum.inr x}
  let : Fintype A := Fintype.ofFinite A
  let restore (m : A → Mark) (i : ι) : CellPayload :=
    if hi : i ∈ A then resample (p i) (m ⟨i, hi⟩) else Sum.inl ()
  have hrestore (m : ι → Mark) :
      restore (fun i : A => m i) = fun i => resample (p i) (m i) := by
    funext i
    cases hp : p i with
    | inl u =>
      have hi : i ∉ A := by intro ⟨q, hq⟩; rw [hp] at hq; cases hq
      simp [restore, hi, resample]
    | inr q =>
      have hi : i ∈ A := ⟨q, hp⟩
      simp [restore, hi, hp]
  have hm : Measurable restore := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ A
    · simp only [restore, dite_eq_left hi]
      exact measurable_resample.comp (measurable_const.prodMk
        (measurable_pi_apply (X := fun _ : A => Mark) ⟨i, hi⟩))
    · simp only [restore, dite_eq_right hi]
      exact measurable_const
  have hinj : Function.Injective (fun i : A => r i) :=
    fun i j h => Subtype.ext (hr i j i.2 j.2 h)
  have hinj' : Function.Injective (fun i : A => i.1) := Subtype.val_injective
  let U := restore ⁻¹' S
  have hleft := congrArg (fun μ : Measure (A → Mark) => μ U)
    (freshCoordinates_law _ hinj)
  have hrestrict :
      (Measure.pi (fun _ : ι => E)).map (fun m (i : A) => m i) =
        Measure.pi (fun _ : A => E) := by
    rw [← Measure.infinitePi_eq_pi]
    exact freshCoordinates_law _ hinj'
  change Q.map (fun seq (i : A) => seq (r i)) U = _ at hleft
  rw [Measure.map_apply (Measurable.of_eval fun i : A => measurable_pi_apply (r i))
    (hm hS)] at hleft
  have hright' := congrArg (fun μ : Measure (A → Mark) => μ U) hrestrict
  change (Measure.pi (fun _ : ι => E)).map (fun m (i : A) => m i) U = _ at hright'
  rw [Measure.map_apply (Measurable.of_eval fun i : A => measurable_pi_apply i.1)
    (hm hS)] at hright'
  have h := hleft.trans hright'.symm
  change Q {seq | restore (fun i : A => (fun j : ι => seq (r j)) i) ∈ S} =
    Measure.pi (fun _ : ι => E) {m | restore (fun i : A => m i) ∈ S} at h
  simp only [hrestore] at h
  convert h using 2
  ext seq
  exact Iff.of_eq (congrArg (fun v => v ∈ S) (hrestore (fun j => seq (r j))).symm)

private lemma measurable_selectedMark {Ω : Type*} [MeasurableSpace Ω]
    {r : Ω → ℕ} (hr : Measurable r) :
    Measurable (fun x : Ω × (ℕ → Mark) => x.2 (r x.1)) := by
  intro S hS
  have heq : (fun x : Ω × (ℕ → Mark) => x.2 (r x.1)) ⁻¹' S =
      ⋃ n : ℕ, (r ⁻¹' {n}) ×ˢ ((fun seq : ℕ → Mark => seq n) ⁻¹' S) := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (hr (measurableSet_singleton n)).prod (measurable_pi_apply n hS)

/-- Replace the mark of a singleton payload by the selected coordinate of an independent
sequence. The index may depend on the original path. -/
noncomputable def freshCellPayloadWith (a b δ : ℝ≥0) (r : DLoc → ℕ)
    (x : DLoc × (ℕ → C(I, ℝ))) : CellPayload :=
  resample (cellPayload a b δ x.1) (x.2 (r x.1))

theorem measurable_freshCellPayloadWith (a b δ : ℝ≥0) {r : DLoc → ℕ} (hr : Measurable r) :
    Measurable (freshCellPayloadWith a b δ r) :=
  measurable_resample.comp
    (((measurable_cellPayload a b δ).comp measurable_fst).prodMk (measurable_selectedMark hr))

private lemma resample_cell_law {a b δ : ℝ≥0} (hab : a ≤ b) (hδ : 0 < δ) :
    ((P.map (cellPayload a b δ)).prod E).map (fun x => resample x.1 x.2) =
      P.map (cellPayload a b δ) := by
  let F := freshCellPayloadWith a b δ (cellRank a b δ)
  have hF : Measurable F := measurable_freshCellPayloadWith _ _ _ (measurable_cellRank _ _ _)
  have hLaw : (P.prod Q).map F = P.map (cellPayload a b δ) := by
    have heq : F = fun x => freshCellPayload a b δ x.1 x.2 := by
      funext x
      exact (fresh_eq_resample a b δ x.1 x.2).symm
    rw [heq]
    exact freshCellPayload_law hab hδ
  have hprod := Measure.map_prod_map P E (measurable_cellPayload a b δ) measurable_id
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map measurable_resample
    ((measurable_cellPayload _ _ _).prodMap measurable_id), ← hLaw]
  ext S hS
  let G (x : DLoc × Mark) := resample (cellPayload a b δ x.1) x.2
  have hG : Measurable G :=
    measurable_resample.comp (((measurable_cellPayload _ _ _).comp measurable_fst).prodMk
      measurable_snd)
  change ((P.prod E).map G) S = ((P.prod Q).map F) S
  rw [Measure.map_apply hG hS, Measure.map_apply hF hS,
    Measure.prod_apply (hG hS), Measure.prod_apply (hF hS)]
  refine lintegral_congr fun f => ?_
  let U := (fun e => resample (cellPayload a b δ f) e) ⁻¹' S
  have hU : MeasurableSet U :=
    (measurable_resample.comp (measurable_const.prodMk measurable_id)) hS
  have h := congrArg (fun μ : Measure Mark => μ U)
    (Measure.infinitePi_map_eval (fun _ : ℕ => E) (cellRank a b δ f))
  change Q.map (fun seq => seq (cellRank a b δ f)) U = E U at h
  rw [Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ => Mark)
    (cellRank a b δ f)) hU] at h
  exact h.symm

/-- The joint fresh-mark comparison on a finite partition, for any measurable indexing
that assigns distinct coordinates to distinct occupied cells almost surely. -/
theorem freshCellPayloadWith_joint_law {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : Monotone t)
    {δ : ℝ≥0} (hδ : 0 < δ) (r : Fin k → DLoc → ℕ) (hr : ∀ i, Measurable (r i))
    (hinj : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), ∀ (i j : Fin k),
      (∃ p, cellPayload (t i.castSucc) (t i.succ) δ f = Sum.inr p) →
      (∃ p, cellPayload (t j.castSucc) (t j.succ) δ f = Sum.inr p) →
      r i f = r j f → i = j) :
    ((stableLocalLaw 2 : Measure DLoc).prod
      (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ))))).map
      (fun x i => freshCellPayloadWith (t i.castSucc) (t i.succ) δ (r i) x) =
    (stableLocalLaw 2 : Measure DLoc).map
      (fun f (i : Fin k) => cellPayload (t i.castSucc) (t i.succ) δ f) := by
  let p (f : DLoc) (i : Fin k) := cellPayload (t i.castSucc) (t i.succ) δ f
  let F (x : DLoc × (ℕ → Mark)) (i : Fin k) :=
    freshCellPayloadWith (t i.castSucc) (t i.succ) δ (r i) x
  let R : Measure (Fin k → Mark) := Measure.pi (fun _ => E)
  let μ (i : Fin k) := P.map (fun f => p f i)
  have hμ (i : Fin k) : IsProbabilityMeasure (μ i) := by
    dsimp [μ]
    infer_instance
  have hp : Measurable p := Measurable.of_eval fun _ => measurable_cellPayload _ _ _
  have hF : Measurable F :=
    Measurable.of_eval fun i => measurable_freshCellPayloadWith _ _ _ (hr i)
  let G (x : (Fin k → CellPayload) × (Fin k → Mark)) (i : Fin k) :=
    resample (x.1 i) (x.2 i)
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    exact measurable_resample.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd) :
        Measurable (fun x : (Fin k → CellPayload) × (Fin k → Mark) => (x.1 i, x.2 i)))
  have hFubini : (P.prod Q).map F = ((P.map p).prod R).map G := by
    have hprod := Measure.map_prod_map P R hp measurable_id
    rw [Measure.map_id] at hprod
    rw [hprod, Measure.map_map hG (hp.prodMap measurable_id)]
    ext S hS
    have hcomp := hG.comp (hp.prodMap (measurable_id (α := Fin k → Mark)))
    rw [Measure.map_apply hF hS, Measure.map_apply hcomp hS,
      Measure.prod_apply (hF hS), Measure.prod_apply (hcomp hS)]
    apply lintegral_congr_ae
    filter_upwards [hinj] with f hf
    exact fresh_section (p f) (fun i => r i f) hf hS
  change (P.prod Q).map F = P.map p
  rw [hFubini, show P.map p = Measure.pi μ from cellPayload_joint_law t ht hδ]
  change ((Measure.pi μ).prod R).map G = Measure.pi μ
  rw [show ((Measure.pi μ).prod R).map G = Measure.pi
      (fun i => ((μ i).prod E).map (fun x => resample x.1 x.2)) from resample_joint_law μ]
  congr 1
  funext i
  exact resample_cell_law (ht (Fin.castSucc_le_succ i)) hδ

/-- The sealed fresh payloads have the same joint law as the original payloads
over a finite partition. -/
theorem freshCellPayload_joint_law {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (ht : Monotone t)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ((stableLocalLaw 2 : Measure DLoc).prod
      (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ))))).map
      (fun x (i : Fin k) => freshCellPayload (t i.castSucc) (t i.succ) δ x.1 x.2) =
    (stableLocalLaw 2 : Measure DLoc).map
      (fun f (i : Fin k) => cellPayload (t i.castSucc) (t i.succ) δ f) := by
  simp_rw [fresh_eq_resample]
  apply freshCellPayloadWith_joint_law t ht hδ
    (fun i => cellRank (t i.castSucc) (t i.succ) δ)
    (fun i => measurable_cellRank (t i.castSucc) (t i.succ) δ)
  apply ae_of_all
  intro f i j hi hj heq
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact cellRank_ne_of_disjoint (Ioc_disjoint_Ioc_of_le (ht hle)) hp hq heq
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact hji
    exact cellRank_ne_of_disjoint (Ioc_disjoint_Ioc_of_le (ht hle)) hq hp heq.symm

/-- Passage jump levels retained in a bounded window at a positive lifetime cutoff. -/
def retainedPassageLevels (f : DLoc) (K δ : ℝ≥0) : Set ℝ≥0 :=
  {x ∈ passageJumpSet f | x ≤ K ∧ δ < (jumpExcursion x f).lifetime}

theorem finite_retainedPassageLevels {f : DLoc} (hf : GoodPassagePath f)
    {K δ : ℝ≥0} (hδ : 0 < δ) :
    (retainedPassageLevels f K δ).Finite := by
  have h := excursionPointMeasure_window_lt_top hf (K := K) hδ
  rw [excursionPointMeasure_apply hf.jumpSet_countable
    (measurableSet_Ioc.prod (measurableSet_retainedExcursion δ))] at h
  have heq : {x ∈ passageJumpSet f |
      (x, jumpExcursion x f) ∈ Ioc 0 K ×ˢ retainedExcursion δ} =
      retainedPassageLevels f K δ := by
    ext x
    constructor
    · exact fun ⟨hx, hwin, hlife⟩ => ⟨hx, hwin.2, hlife⟩
    · exact fun ⟨hx, hK, hlife⟩ => ⟨hx, ⟨hx.1, hK⟩, hlife⟩
  rw [heq] at h
  by_contra hn
  rw [Set.Infinite.encard_eq hn, ENat.toENNReal_top] at h
  exact lt_irrefl _ h

private lemma eventually_gridWidth_lt (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (K : ℝ) / (n + 1 : ℝ) < ε := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)).comp (tendsto_add_atTop_nat 1)
  exact (h.eventually_lt_const hε).mono fun n hn => by simpa [Nat.cast_add] using hn

private lemma grid_dist_lt_width {K x y : ℝ≥0} {n : ℕ} (i : Fin (n + 1))
    (hx : x ∈ Ioc (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)))
    (hy : y ∈ Ioc (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1))) :
    |(x : ℝ) - (y : ℝ)| < (K : ℝ) / (n + 1 : ℝ) := by
  let a := pointGridTime K (n + 1) i
  let b := pointGridTime K (n + 1) (i + 1)
  have hab : a ≤ b := hx.1.le.trans hx.2
  have hw := congrArg NNReal.toReal (pointGridTime_width K (i := i.val) (Nat.succ_ne_zero n))
  change ((b - a : ℝ≥0) : ℝ) = ((K / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) at hw
  push_cast [NNReal.coe_sub hab] at hw
  rw [← hw, abs_lt]
  exact ⟨by linarith [NNReal.coe_lt_coe.mpr hx.1, NNReal.coe_le_coe.mpr hy.2],
    by linarith [NNReal.coe_lt_coe.mpr hy.1, NNReal.coe_le_coe.mpr hx.2]⟩

/-- At fixed lifetime cutoff and level bound, sufficiently fine uniform partitions
separate all retained passage jumps. -/
theorem eventually_retainedPassageLevels_separated {f : DLoc} (hf : GoodPassagePath f)
    {K δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin (n + 1)) (x y : ℝ≥0),
      x ∈ retainedPassageLevels f K δ → y ∈ retainedPassageLevels f K δ →
      x ∈ Ioc (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)) →
      y ∈ Ioc (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)) →
      x = y := by
  have hfin := finite_retainedPassageLevels hf (K := K) hδ
  have he := hfin.eventually_all.mpr fun x _ => hfin.eventually_all.mpr fun y _ =>
    show ∀ᶠ n : ℕ in atTop,
        x ≠ y → (K : ℝ) / (n + 1 : ℝ) < |(x : ℝ) - (y : ℝ)| from by
      by_cases h : x = y
      · exact Eventually.of_forall fun _ hne => (hne h).elim
      · have hp : (0 : ℝ) < |(x : ℝ) - (y : ℝ)| :=
          abs_pos.mpr (sub_ne_zero.mpr (fun heq => h (NNReal.coe_injective heq)))
        exact (eventually_gridWidth_lt K hp).mono fun _ hn _ => hn
  filter_upwards [he] with n hn i x y hx hy hxi hyi
  by_contra hne
  exact (hn x hx y hy hne).not_gt (grid_dist_lt_width i hxi hyi)

/-- Eventually each retained jump is represented by its lifetime and normalized mark
in a singleton cell of the grid. -/
theorem eventually_cellPayload_recovers_retainedPassageLevels {f : DLoc} (hf : GoodGroundPath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {K δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ retainedPassageLevels f K δ, ∃ i : Fin (n + 1),
      x ∈ Ioc (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)) ∧
      cellPayload (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)) δ f =
        Sum.inr ((jumpExcursion x f).lifetimePos, normalizedShape (jumpExcursion x f)) := by
  filter_upwards [eventually_retainedPassageLevels_separated hf.toGoodPassagePath (K := K) hδ]
    with n hn x hx
  obtain ⟨i, hi⟩ := exists_grid_box (Nat.succ_ne_zero n) (show x ∈ Ioc 0 K from ⟨hx.1.1, hx.2.1⟩)
  have hb : pointGridTime K (n + 1) (i + 1) ≤ K := by
    calc
      _ ≤ pointGridTime K (n + 1) (n + 1) :=
        pointGridTime_monotone K (Nat.succ_ne_zero n) i.isLt
      _ = K := pointGridTime_end K (Nat.succ_ne_zero n)
  obtain ⟨_, hp, heq⟩ := cellPayload_eq_sum_inr hf hξ hδ hx.1 hi.1 hi.2 hx.2.2
    (fun y hy hay hyb hyl => hn i y x ⟨hy, hyb.trans hb, hyl⟩ hx ⟨hay, hyb⟩ hi)
  exact ⟨i, hi, hp.trans (congrArg Sum.inr heq)⟩

/-- The diagonal level and lifetime truncations exhaust the positive passage jump set.
The bounded-window recovery theorem can therefore be used on any finite collection
of passage jumps with a single choice of truncation. -/
theorem eventually_retainedPassageLevels_contains {f : DLoc} {S : Set ℝ≥0}
    (hS : S.Finite) (hSJ : S ⊆ passageJumpSet f) :
    ∀ᶠ K : ℕ in atTop, S ⊆ retainedPassageLevels f (K : ℝ≥0) (1 / (K + 1 : ℝ≥0)) := by
  apply hS.eventually_all.mpr
  intro x hx
  have hj := hSJ hx
  have hK : ∀ᶠ K : ℕ in atTop, x ≤ (K : ℝ≥0) :=
    tendsto_atTop.1 tendsto_natCast_atTop_atTop x
  have hδ := eventually_gridWidth_lt 1 (NNReal.coe_pos.mpr (jumpExcursion x f).lifetime_pos)
  filter_upwards [hK, hδ] with K hK hδ
  refine ⟨hj, hK, ?_⟩
  exact_mod_cast hδ

/-- A finite family of passage jumps is retained for every sufficiently large bound
and every sufficiently small lifetime cutoff. -/
theorem exists_truncation_contains_passageLevels {f : DLoc} {S : Set ℝ≥0}
    (hS : S.Finite) (hSJ : S ⊆ passageJumpSet f) :
    ∃ K δ : ℝ≥0, 0 < δ ∧ ∀ K' δ' : ℝ≥0, K ≤ K' → δ' ≤ δ →
      S ⊆ retainedPassageLevels f K' δ' := by
  obtain ⟨K, hK⟩ := (eventually_retainedPassageLevels_contains hS hSJ).exists
  refine ⟨(K : ℝ≥0), 1 / (K + 1 : ℝ≥0), by positivity, ?_⟩
  intro K' δ' hKK hδδ x hx
  obtain ⟨hxJ, hxK, hxδ⟩ := hK hx
  exact ⟨hxJ, hxK.trans hKK, hδδ.trans_lt hxδ⟩

private lemma ae_lift_path {p : DLoc → Prop} (hp : ∀ᵐ f ∂P, p f) :
    ∀ᵐ x ∂P.prod Q, p x.1 := by
  have hmap : (P.prod Q).map Prod.fst = P := by simp
  rw [← hmap] at hp
  exact ae_of_ae_map measurable_fst.aemeasurable hp

private lemma cellPayload_occupied_iff {f : DLoc} (hf : GoodGroundPath f)
    (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {a b δ : ℝ≥0} (hδ : 0 < δ) {p : Set.Ioi (0 : ℝ) × Mark} :
    cellPayload a b δ f = Sum.inr p ↔
      ∃ x ∈ passageJumpSet f, x ∈ Ioc a b ∧ δ < (jumpExcursion x f).lifetime ∧
        (∀ y ∈ passageJumpSet f, y ∈ Ioc a b → δ < (jumpExcursion y f).lifetime → y = x) ∧
        p = ((jumpExcursion x f).lifetimePos, normalizedShape (jumpExcursion x f)) := by
  constructor
  · intro hp
    have hc : natCount (measurableExcursionPointMeasure f) (Ioc a b ×ˢ retainedExcursion δ) = 1 :=
      by_contradiction fun hn => Sum.inl_ne_inr
        ((cellPayload_eq_inl_of_natCount_ne_one hn).symm.trans hp)
    obtain ⟨x, hx, ha, hb, hδx, hunique⟩ := (natCount_cell_eq_one_iff hf hξ hδ).mp hc
    obtain ⟨_, hp', heq⟩ := cellPayload_eq_sum_inr hf hξ hδ hx ha hb hδx hunique
    exact ⟨x, hx, ⟨ha, hb⟩, hδx, fun y hy hywin => hunique y hy hywin.1 hywin.2,
      (Sum.inr.inj (hp.symm.trans hp')).trans heq⟩
  · rintro ⟨x, hx, ha, hδx, hu, rfl⟩
    obtain ⟨_, hp, heq⟩ := cellPayload_eq_sum_inr hf hξ hδ hx ha.1 ha.2 hδx
      (fun y hy hay hyb => hu y hy ⟨hay, hyb⟩)
    exact hp.trans (congrArg Sum.inr heq)

private lemma ratLabel_cellRank_eq {f : DLoc} {a b δ : ℝ≥0}
    {p : Set.Ioi (0 : ℝ) × Mark} (hp : cellPayload a b δ f = Sum.inr p)
    {x : ℝ≥0}
    (hu : ∀ y ∈ passageJumpSet f, y ∈ Ioc a b → δ < (jumpExcursion y f).lifetime → y = x) :
    ratLabel (cellRank a b δ f) f = x := by
  have hc := cellCandidate_cellRank hp
  exact hu _ hc.2.2.1 ⟨hc.1, hc.2.1⟩ hc.2.2.2

private abbrev Probe (ι : Type*) := ℚ≥0 × ℚ≥0 × ℚ≥0 × ι

private def truncatedHit {ι : Type*} (B : ι → Set Mark) (f : DLoc)
    (m : ℝ≥0 → Mark) (K δ : ℝ≥0) (q : Probe ι) : Prop :=
  ∃ x ∈ retainedPassageLevels f K δ, x ∈ Ioc (q.1 : ℝ≥0) (q.2.1 : ℝ≥0) ∧
    (q.2.2.1 : ℝ≥0) < (jumpExcursion x f).lifetime ∧ m x ∈ B q.2.2.2

private def gridHit {ι : Type*} (B : ι → Set Mark) (K : ℝ≥0) (n : ℕ)
    (p : Fin (n + 1) → CellPayload) (q : Probe ι) : Prop :=
  ∃ i : Fin (n + 1),
    (q.1 : ℝ≥0) ≤ pointGridTime K (n + 1) i ∧ pointGridTime K (n + 1) i < (q.2.1 : ℝ≥0) ∧
      p i ∈ Sum.inr '' (lifetimeAbove (q.2.2.1 : ℝ≥0) ×ˢ B q.2.2.2)

private lemma measurable_gridHit {ι : Type*} {B : ι → Set Mark} (hB : ∀ i, MeasurableSet (B i))
    (K : ℝ≥0) (n : ℕ) :
    Measurable (gridHit B K n) := by
  apply Measurable.of_eval
  intro q
  apply measurable_to_prop
  have heq : {p | gridHit B K n p q} = ⋃ i : Fin (n + 1),
      {p | (q.1 : ℝ≥0) ≤ pointGridTime K (n + 1) i ∧ pointGridTime K (n + 1) i < (q.2.1 : ℝ≥0)} ∩
        (fun p : Fin (n + 1) → CellPayload => p i) ⁻¹'
          (Sum.inr '' (lifetimeAbove (q.2.2.1 : ℝ≥0) ×ˢ B q.2.2.2)) := by
    ext p
    simp [gridHit, and_assoc]
  simp only [preimage, mem_singleton_iff, eq_iff_iff, iff_true]
  rw [heq]
  refine MeasurableSet.iUnion fun i => .inter ?_ (measurable_pi_apply i
    (((measurableSet_lifetimeAbove _).prod (hB _)).inr_image))
  by_cases h : (q.1 : ℝ≥0) ≤ pointGridTime K (n + 1) i ∧
      pointGridTime K (n + 1) i < (q.2.1 : ℝ≥0) <;> simp [h]

private lemma eventually_gridHit_window {f : DLoc} (hf : GoodPassagePath f)
    {K δ a b : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ retainedPassageLevels f K δ, ∀ i : Fin (n + 1),
      x ∈ Ioc (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)) →
      (a ≤ pointGridTime K (n + 1) i ∧ pointGridTime K (n + 1) i < b ↔ x ∈ Ioc a b) := by
  apply (finite_retainedPassageLevels hf (K := K) hδ).eventually_all.mpr
  intro x _
  have small (z : ℝ≥0) :
      ∀ᶠ n : ℕ in atTop, z < x → (K : ℝ) / (n + 1 : ℝ) < (x : ℝ) - (z : ℝ) := by
    by_cases hz : z < x
    · exact (eventually_gridWidth_lt K (sub_pos.mpr (NNReal.coe_lt_coe.mpr hz))).mono
        fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h => (hz h).elim
  filter_upwards [small a, small b] with n ha hb i hxi
  let L := pointGridTime K (n + 1) i
  let R := pointGridTime K (n + 1) (i + 1)
  have hLR : L ≤ R := hxi.1.le.trans hxi.2
  have hw := congrArg NNReal.toReal (pointGridTime_width K (i := i.val) (Nat.succ_ne_zero n))
  change ((R - L : ℝ≥0) : ℝ) = ((K / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) at hw
  push_cast [NNReal.coe_sub hLR] at hw
  have le_left (z : ℝ≥0) (hz : (K : ℝ) / (n + 1 : ℝ) < (x : ℝ) - (z : ℝ)) : z ≤ L :=
    NNReal.coe_le_coe.mp (by linarith [NNReal.coe_le_coe.mpr hxi.2])
  constructor
  · rintro ⟨hal, hlb⟩
    refine ⟨hal.trans_lt hxi.1, le_of_not_gt fun hbx => ?_⟩
    exact hlb.not_ge (le_left b (hb hbx))
  · intro hx
    exact ⟨le_left a (ha hx.1), hxi.1.trans_le hx.2⟩

private lemma eventually_gridHit {ι : Type*} (B : ι → Set Mark) {f : DLoc}
    (hf : GoodGroundPath f) (hξ : measurableExcursionPointMeasure f = excursionPointMeasure f)
    {K δ : ℝ≥0} (hδ : 0 < δ) (m : ℝ≥0 → Mark) (q : Probe ι)
    (p : (n : ℕ) → Fin (n + 1) → CellPayload)
    (hp : ∀ n i, p n i =
      (cellPayload (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)) δ f).map
        id (fun e => (e.1, m (ratLabel
          (cellRank (pointGridTime K (n + 1) i) (pointGridTime K (n + 1) (i + 1)) δ f) f)))) :
    ∀ᶠ n : ℕ in atTop, gridHit B K n (p n) q ↔ truncatedHit B f m K δ q := by
  have hwin := eventually_gridHit_window hf.toGoodPassagePath (K := K)
    (a := (q.1 : ℝ≥0)) (b := (q.2.1 : ℝ≥0)) hδ
  filter_upwards [hwin, eventually_retainedPassageLevels_separated hf.toGoodPassagePath
    (K := K) hδ] with n hn hsep
  have hupper (i : Fin (n + 1)) : pointGridTime K (n + 1) (i + 1) ≤ K :=
    (pointGridTime_monotone K (Nat.succ_ne_zero n) i.isLt).trans_eq
      (pointGridTime_end K (Nat.succ_ne_zero n))
  let a (i : Fin (n + 1)) := pointGridTime K (n + 1) i
  let b (i : Fin (n + 1)) := pointGridTime K (n + 1) (i + 1)
  have hspec (i : Fin (n + 1)) (e : Set.Ioi (0 : ℝ) × Mark) :
      p n i = Sum.inr e ↔
        ∃ x ∈ retainedPassageLevels f K δ, x ∈ Ioc (a i) (b i) ∧
          e = ((jumpExcursion x f).lifetimePos, m x) := by
    rw [hp]
    cases hc : cellPayload (a i) (b i) δ f with
    | inl u =>
      refine ⟨fun h => (Sum.inl_ne_inr h).elim, ?_⟩
      rintro ⟨x, hx, hxi, _⟩
      have hu y (hy : y ∈ passageJumpSet f) (hyi : y ∈ Ioc (a i) (b i))
          (hδy : δ < (jumpExcursion y f).lifetime) : y = x :=
        hsep i y x ⟨hy, hyi.2.trans (hupper i), hδy⟩ hx hyi hxi
      have he := (cellPayload_occupied_iff hf hξ hδ).mpr
        ⟨x, hx.1, hxi, hx.2.2, hu, rfl⟩
      exact (Sum.inl_ne_inr (hc.symm.trans he)).elim
    | inr v =>
      obtain ⟨x, hx, hxi, hδx, hu, hv⟩ := (cellPayload_occupied_iff hf hξ hδ).mp hc
      have hret : x ∈ retainedPassageLevels f K δ := ⟨hx, hxi.2.trans (hupper i), hδx⟩
      have hr := ratLabel_cellRank_eq hc hu
      change Sum.inr (v.1, m (ratLabel (cellRank (a i) (b i) δ f) f)) = Sum.inr e ↔ _
      rw [hr, hv, Sum.inr.injEq]
      constructor
      · intro he
        exact ⟨x, hret, hxi, he.symm⟩
      · rintro ⟨y, hy, hyi, he⟩
        rw [hu y hy.1 hyi hy.2.2] at he
        exact he.symm
  have hlife (x : ℝ≥0) : (jumpExcursion x f).lifetimePos ∈ lifetimeAbove (q.2.2.1 : ℝ≥0) ↔
      (q.2.2.1 : ℝ≥0) < (jumpExcursion x f).lifetime := by
    simp only [lifetimeAbove, mem_ofPred_eq, Excursion.lifetimePos]
    exact NNReal.coe_lt_coe
  constructor
  · rintro ⟨i, ha, hb, e, he, hpe⟩
    obtain ⟨x, hx, hxi, rfl⟩ := (hspec i e).mp hpe.symm
    exact ⟨x, hx, (hn x hx i hxi).mp ⟨ha, hb⟩, (hlife x).mp he.1, he.2⟩
  · rintro ⟨x, hx, hxwin, hxδ, hxB⟩
    obtain ⟨i, hi⟩ := exists_grid_box (Nat.succ_ne_zero n)
      (show x ∈ Ioc 0 K from ⟨hx.1.1, hx.2.1⟩)
    obtain ⟨ha, hb⟩ := (hn x hx i hi).mpr hxwin
    exact ⟨i, ha, hb, _, ⟨(hlife x).mpr hxδ, hxB⟩, ((hspec i _).mpr ⟨x, hx, hi, rfl⟩).symm⟩

private def eventualCode {Ω ι : Type*} (F : ℕ → Ω → ι → Prop) (x : Ω) (i : ι) : Prop :=
  ∀ᶠ n in atTop, F n x i

private lemma measurable_eventualCode {Ω ι : Type*} [MeasurableSpace Ω]
    {F : ℕ → Ω → ι → Prop} (hF : ∀ n, Measurable (F n)) :
    Measurable (eventualCode F) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_prop
  simp only [preimage, mem_singleton_iff, eq_iff_iff, iff_true]
  have heq : {x | eventualCode F x i} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | F n x i} := by
    ext x
    simp [eventualCode, eventually_atTop]
  rw [heq]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => by
      simpa only [preimage, mem_singleton_iff, Function.comp_apply, eq_iff_iff, iff_true] using
        ((measurable_pi_apply i).comp (hF n)) (measurableSet_singleton True)

private lemma ae_eventualCode_eq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ι → Prop} {g : Ω → ι → Prop}
    (h : ∀ᵐ x ∂μ, ∀ i, ∀ᶠ n in atTop, F n x i ↔ g x i) :
    eventualCode F =ᵐ[μ] g := by
  filter_upwards [h] with x hx
  funext i
  apply propext
  change (∀ᶠ n in atTop, F n x i) ↔ _
  rw [Filter.eventually_congr (hx i)]
  exact eventually_const

private lemma map_apply_tendsto_of_eventually_mem {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : ℕ → Ω → Y} {g : Ω → Y} (hF : ∀ n, AEMeasurable (F n) μ) (hg : AEMeasurable g μ)
    {S : Set Y} (hS : MeasurableSet S)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, F n x ∈ S ↔ g x ∈ S) :
    Tendsto (fun n => (μ.map (F n)) S) atTop (𝓝 ((μ.map g) S)) := by
  classical
  simp_rw [Measure.map_apply_of_aemeasurable (hF _) hS]
  rw [Measure.map_apply_of_aemeasurable hg hS]
  have hI : ∀ n, AEMeasurable ((F n ⁻¹' S).indicator (fun _ : Ω => (1 : ℝ≥0∞))) μ :=
    fun n => aemeasurable_const.indicator₀ ((hF n).nullMeasurableSet_preimage hS)
  have hc := tendsto_lintegral_of_dominated_convergence' (μ := μ) (fun _ : Ω => (1 : ℝ≥0∞))
    hI (f := (g ⁻¹' S).indicator (fun _ : Ω => (1 : ℝ≥0∞)))
    (fun n => ae_of_all _ fun x => Set.indicator_le_self' (fun _ _ => zero_le) x)
    (by simp) ?_
  · have hInt (n : ℕ) : (∫⁻ x, (F n ⁻¹' S).indicator (fun _ => 1) x ∂μ) =
        μ (F n ⁻¹' S) := lintegral_indicator_one₀ ((hF n).nullMeasurableSet_preimage hS)
    have hgInt : (∫⁻ x, (g ⁻¹' S).indicator (fun _ => 1) x ∂μ) =
        μ (g ⁻¹' S) := lintegral_indicator_one₀ (hg.nullMeasurableSet_preimage hS)
    simpa only [hInt, hgInt] using hc
  · filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    exact hx.mono fun n hn => by simp only [Set.indicator, mem_preimage, hn]

private lemma map_code_eq_of_eventually {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : ℕ → Ω → ι → Prop} {G : ℕ → Ω' → ι → Prop}
    {f : Ω → ι → Prop} {g : Ω' → ι → Prop}
    (hF : ∀ n, AEMeasurable (F n) μ) (hG : ∀ n, AEMeasurable (G n) ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hflim : ∀ᵐ x ∂μ, ∀ i, ∀ᶠ n in atTop, F n x i ↔ f x i)
    (hglim : ∀ᵐ y ∂ν, ∀ i, ∀ᶠ n in atTop, G n y i ↔ g y i)
    (heq : ∀ n, μ.map (F n) = ν.map (G n)) :
    μ.map f = ν.map g := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by simp)
  intro S hS
  have hm := MeasurableSet.of_mem_measurableCylinders hS
  obtain ⟨J, U, _, rfl⟩ := (mem_measurableCylinders S).mp hS
  have hμ : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, F n x ∈ cylinder J U ↔ f x ∈ cylinder J U := by
    filter_upwards [hflim] with x hx
    apply ((eventually_all_finite J.finite_toSet).mpr (fun i _ => hx i)).mono
    intro n hn
    have hr : J.restrict (F n x) = J.restrict (f x) := by
      funext i
      exact propext (hn i i.2)
    change J.restrict (F n x) ∈ U ↔ J.restrict (f x) ∈ U
    rw [hr]
  have hν : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, G n y ∈ cylinder J U ↔ g y ∈ cylinder J U := by
    filter_upwards [hglim] with y hy
    apply ((eventually_all_finite J.finite_toSet).mpr (fun i _ => hy i)).mono
    intro n hn
    have hr : J.restrict (G n y) = J.restrict (g y) := by
      funext i
      exact propext (hn i i.2)
    change J.restrict (G n y) ∈ U ↔ J.restrict (g y) ∈ U
    rw [hr]
  apply tendsto_nhds_unique (map_apply_tendsto_of_eventually_mem hF hf hm hμ)
  simpa only [heq] using map_apply_tendsto_of_eventually_mem hG hg hm hν

/-- Countable probes of the passage configuration marked by a level-indexed family of shapes. -/
def markedPassageHitCode {ι : Type*} (B : ι → Set C(I, ℝ)) (f : DLoc)
    (m : ℝ≥0 → C(I, ℝ)) (q : ℚ≥0 × ℚ≥0 × ℚ≥0 × ι) : Prop :=
  ∃ x ∈ passageJumpSet f, x ∈ Ioc (q.1 : ℝ≥0) (q.2.1 : ℝ≥0) ∧
    (q.2.2.1 : ℝ≥0) < (jumpExcursion x f).lifetime ∧ m x ∈ B q.2.2.2

private lemma eventually_truncatedHit {ι : Type*} (B : ι → Set Mark) (f : DLoc)
    (m : ℝ≥0 → Mark) (q : Probe ι) :
    ∀ᶠ K : ℕ in atTop, truncatedHit B f m K (1 / (K + 1 : ℝ≥0)) q ↔
      markedPassageHitCode B f m q := by
  by_cases h : markedPassageHitCode B f m q
  · obtain ⟨x, hx, hxwin, hxδ, hxB⟩ := h
    have he := eventually_retainedPassageLevels_contains (Set.finite_singleton x)
      (singleton_subset_iff.mpr hx)
    exact he.mono fun _ hK =>
      ⟨fun ⟨y, hy, hywin, hyδ, hyB⟩ => ⟨y, hy.1, hywin, hyδ, hyB⟩,
        fun _ => ⟨x, hK (mem_singleton x), hxwin, hxδ, hxB⟩⟩
  · exact Eventually.of_forall fun _ =>
      ⟨fun ⟨y, hy, hywin, hyδ, hyB⟩ => ⟨y, hy.1, hywin, hyδ, hyB⟩, fun hh => (h hh).elim⟩

private lemma measurable_cellLevel (a b δ : ℝ≥0) :
    Measurable (fun f : DLoc => ratLabel (cellRank a b δ f) f) := by
  let time (n : ℕ) : ℝ≥0 := ratTimeEnum n
  have ht : Measurable time := measurable_of_countable time
  have hpair : Measurable (fun f : DLoc => (time (cellRank a b δ f), f)) :=
    (ht.comp (measurable_cellRank a b δ)).prodMk measurable_id
  have h := (measurable_localTime_uncurry.comp hpair).real_toNNReal
  exact h

private lemma resample_eq_map (p : CellPayload) (e : Mark) :
    resample p e = p.map id (fun v => (v.1, e)) := by
  cases p with
  | inl u => cases u; rfl
  | inr v => rfl

private theorem markedPassageHitCode_fresh_law_aux {ι : Type*} [Countable ι]
    (B : ι → Set C(I, ℝ)) (hB : ∀ j, MeasurableSet (B j))
    (r : DLoc → ℝ≥0 → ℕ) (hr : Measurable (fun x : DLoc × ℝ≥0 => r x.1 x.2))
    (hinj : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), Set.InjOn (r f) (passageJumpSet f)) :
    let F (f : DLoc) := markedPassageHitCode B f (fun x => normalizedShape (jumpExcursion x f))
    let G (z : DLoc × (ℕ → Mark)) := markedPassageHitCode B z.1 (fun x => z.2 (r z.1 x))
    AEMeasurable F P ∧ AEMeasurable G (P.prod Q) ∧ P.map F = (P.prod Q).map G := by
  let m (f : DLoc) (x : ℝ≥0) := normalizedShape (jumpExcursion x f)
  let m' (z : DLoc × (ℕ → Mark)) (x : ℝ≥0) := z.2 (r z.1 x)
  let t (K : ℝ≥0) (n : ℕ) (i : Fin (n + 2)) := pointGridTime K (n + 1) i
  let a (K : ℝ≥0) (n : ℕ) (i : Fin (n + 1)) := t K n i.castSucc
  let b (K : ℝ≥0) (n : ℕ) (i : Fin (n + 1)) := t K n i.succ
  let r' K δ n i (f : DLoc) := r f (ratLabel (cellRank (a K n i) (b K n i) δ f) f)
  have hr' K δ n i : Measurable (r' K δ n i) :=
    hr.comp (measurable_id.prodMk (measurable_cellLevel _ _ _))
  let p K δ n (f : DLoc) i := cellPayload (a K n i) (b K n i) δ f
  let p' K δ n (z : DLoc × (ℕ → Mark)) i :=
    freshCellPayloadWith (a K n i) (b K n i) δ (r' K δ n i) z
  let F K δ n := (gridHit B K n) ∘ p K δ n
  let G K δ n := (gridHit B K n) ∘ p' K δ n
  have hF K δ n : Measurable (F K δ n) :=
    (measurable_gridHit hB K n).comp (Measurable.of_eval fun _ => measurable_cellPayload _ _ _)
  have hG K δ n : Measurable (G K δ n) :=
    (measurable_gridHit hB K n).comp
      (Measurable.of_eval fun i => measurable_freshCellPayloadWith _ _ _ (hr' K δ n i))
  have hlaw K δ (hδ : 0 < δ) n : P.map (F K δ n) = (P.prod Q).map (G K δ n) := by
    have hind : ∀ᵐ f ∂P, ∀ (i j : Fin (n + 1)),
        (∃ e, p K δ n f i = Sum.inr e) → (∃ e, p K δ n f j = Sum.inr e) →
        r' K δ n i f = r' K δ n j f → i = j := by
      filter_upwards [hinj] with f hf i j hi hj hij
      obtain ⟨e, he⟩ := hi
      obtain ⟨v, hv⟩ := hj
      have hci := cellCandidate_cellRank he
      have hcj := cellCandidate_cellRank hv
      have hrank := hf hci.2.2.1 hcj.2.2.1 hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hbai : b K n i ≤ a K n j := pointGridTime_monotone K (Nat.succ_ne_zero n) hlt
        exact (hci.2.1.trans hbai).not_gt (hrank ▸ hcj.1)
      · have hbai : b K n j ≤ a K n i := pointGridTime_monotone K (Nat.succ_ne_zero n) hlt
        exact (hcj.2.1.trans hbai).not_gt (hrank.symm ▸ hci.1)
    have h := freshCellPayloadWith_joint_law (t K n)
      (fun i j hij => pointGridTime_monotone K (Nat.succ_ne_zero n) hij)
      hδ (r' K δ n) (hr' K δ n) hind
    change (P.prod Q).map (p' K δ n) = P.map (p K δ n) at h
    rw [show P.map (F K δ n) = _ from (Measure.map_map (measurable_gridHit hB K n)
        (Measurable.of_eval fun _ => measurable_cellPayload _ _ _)).symm,
      show (P.prod Q).map (G K δ n) = _ from (Measure.map_map (measurable_gridHit hB K n)
        (Measurable.of_eval fun i => measurable_freshCellPayloadWith _ _ _ (hr' K δ n i))).symm,
      h]
  let L K δ f := truncatedHit B f (m f) K δ
  let M K δ z := truncatedHit B z.1 (m' z) K δ
  have hL K δ (hδ : 0 < δ) : ∀ᵐ f ∂P, ∀ q, ∀ᶠ n in atTop,
      F K δ n f q ↔ L K δ f q := by
    filter_upwards [ae_goodGroundPath, ae_measurableExcursionPointMeasure] with f hf hξ q
    apply eventually_gridHit B hf hξ hδ (m f) q (fun n => p K δ n f)
    intro n i
    change p K δ n f i = (p K δ n f i).map id _
    cases he : p K δ n f i with
    | inl u => rfl
    | inr e =>
      obtain ⟨x, _, _, _, hu, hmark⟩ := (cellPayload_occupied_iff hf hξ hδ).mp he
      have hx := ratLabel_cellRank_eq he hu
      simp only [Sum.map_inr]
      rw [show ratLabel (cellRank (pointGridTime K (n + 1) i)
        (pointGridTime K (n + 1) (i + 1)) δ f) f = x from hx, hmark]
  have hM K δ (hδ : 0 < δ) : ∀ᵐ z ∂P.prod Q, ∀ q, ∀ᶠ n in atTop,
      G K δ n z q ↔ M K δ z q := by
    filter_upwards [ae_lift_path ae_goodGroundPath, ae_lift_path ae_measurableExcursionPointMeasure]
      with z hz hξ q
    apply eventually_gridHit B hz hξ hδ (m' z) q (fun n => p' K δ n z)
    intro n i
    change resample (p K δ n z.1 i) _ = (p K δ n z.1 i).map id _
    exact resample_eq_map _ _
  have hLm K δ (hδ : 0 < δ) : AEMeasurable (L K δ) P :=
    ⟨_, measurable_eventualCode (hF K δ), (ae_eventualCode_eq (hL K δ hδ)).symm⟩
  have hMm K δ (hδ : 0 < δ) : AEMeasurable (M K δ) (P.prod Q) :=
    ⟨_, measurable_eventualCode (hG K δ), (ae_eventualCode_eq (hM K δ hδ)).symm⟩
  let δ (K : ℕ) : ℝ≥0 := 1 / (K + 1 : ℝ≥0)
  have hδ K : 0 < δ K := by dsimp [δ]; positivity
  let L' (K : ℕ) := L (K : ℝ≥0) (δ K)
  let M' (K : ℕ) := M (K : ℝ≥0) (δ K)
  have hL' K : AEMeasurable (L' K) P := hLm _ _ (hδ K)
  have hM' K : AEMeasurable (M' K) (P.prod Q) := hMm _ _ (hδ K)
  have hLlim : ∀ᵐ f ∂P, ∀ q, ∀ᶠ K : ℕ in atTop,
      L' K f q ↔ markedPassageHitCode B f (m f) q :=
    ae_of_all _ fun f q => eventually_truncatedHit B f (m f) q
  have hMlim : ∀ᵐ z ∂P.prod Q, ∀ q, ∀ᶠ K : ℕ in atTop,
      M' K z q ↔ markedPassageHitCode B z.1 (m' z) q :=
    ae_of_all _ fun z q => eventually_truncatedHit B z.1 (m' z) q
  have hmeas_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      {V : ℕ → Ω → Probe ι → Prop} {v : Ω → Probe ι → Prop}
      (hv : ∀ n, AEMeasurable (V n) μ)
      (hlim : ∀ᵐ x ∂μ, ∀ q, ∀ᶠ n in atTop, V n x q ↔ v x q) : AEMeasurable v μ := by
    refine ⟨_, measurable_eventualCode (fun n => (hv n).measurable_mk), ?_⟩
    apply (ae_eventualCode_eq ?_).symm
    filter_upwards [hlim, ae_all_iff.mpr (fun n => (hv n).ae_eq_mk)] with x hx he q
    exact (hx q).mono fun n hn => he n ▸ hn
  have hactual := hmeas_limit hL' hLlim
  have hfresh := hmeas_limit hM' hMlim
  refine ⟨hactual, hfresh, ?_⟩
  apply map_code_eq_of_eventually hL' hM' hactual hfresh hLlim hMlim
  intro K
  exact map_code_eq_of_eventually
    (fun n => (hF _ _ n).aemeasurable) (fun n => (hG _ _ n).aemeasurable)
    (hL' K) (hM' K) (hL _ _ (hδ K)) (hM _ _ (hδ K)) (hlaw _ _ (hδ K))

/-- The marked configuration, tested on any countable family of measurable mark sets,
has the same law after independent resampling at an injective measurable indexing
of the passage jumps. -/
theorem markedPassageHitCode_fresh_law {ι : Type*} [Countable ι]
    (B : ι → Set C(I, ℝ)) (hB : ∀ j, MeasurableSet (B j))
    (r : DLoc → ℝ≥0 → ℕ) (hr : Measurable (fun x : DLoc × ℝ≥0 => r x.1 x.2))
    (hinj : ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), Set.InjOn (r f) (passageJumpSet f)) :
    (stableLocalLaw 2 : Measure DLoc).map
      (fun f => markedPassageHitCode B f (fun x => normalizedShape (jumpExcursion x f))) =
    ((stableLocalLaw 2 : Measure DLoc).prod
      (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ))))).map
      (fun z : DLoc × (ℕ → C(I, ℝ)) => markedPassageHitCode B z.1 (fun x => z.2 (r z.1 x))) :=
  (markedPassageHitCode_fresh_law_aux B hB r hr hinj).2.2

private abbrev Window := ℚ≥0 × ℚ≥0 × ℚ≥0
private abbrev Ground := Window → Prop

private def singletonWindow (g : Ground) (w : Window) : Prop :=
  g w ∧ ¬ ∃ c : ℚ≥0, w.1 < c ∧ c < w.2.1 ∧
    g (w.1, c, w.2.2) ∧ g (c, w.2.1, w.2.2)

private lemma measurable_singletonWindow (w : Window) :
    Measurable (fun g : Ground => singletonWindow g w) := by
  have he : Measurable (fun g : Ground => ∃ c : ℚ≥0, w.1 < c ∧ c < w.2.1 ∧
      g (w.1, c, w.2.2) ∧ g (c, w.2.1, w.2.2)) := by
    apply Measurable.exists
    intro c
    exact measurable_const.and (measurable_const.and
      ((measurable_pi_apply (w.1, c, w.2.2)).and
        (measurable_pi_apply (c, w.2.1, w.2.2))))
  exact (measurable_pi_apply w).and he.not

private def inWindow (f : DLoc) (w : Window) : Set ℝ≥0 :=
  {x ∈ passageJumpSet f | x ∈ Ioc (w.1 : ℝ≥0) (w.2.1 : ℝ≥0) ∧
    (w.2.2 : ℝ≥0) < (jumpExcursion x f).lifetime}

private lemma singletonWindow_groundCode_iff {f : DLoc} {w : Window} :
    singletonWindow (groundCode f) w ↔ ∃ x ∈ inWindow f w, ∀ y ∈ inWindow f w, y = x := by
  constructor
  · intro ⟨⟨x, hx, ha, hb, hδ⟩, hno⟩
    refine ⟨x, ⟨hx, ⟨ha, hb⟩, hδ⟩, ?_⟩
    rintro y ⟨hy, ⟨hya, hyb⟩, hyδ⟩
    by_contra hne
    obtain hlt | hlt := lt_or_gt_of_ne hne
    · obtain ⟨c, hyc, hcx⟩ := BGW.Probability.exists_nnrat_btwn hlt
      exact hno ⟨c, by exact_mod_cast hya.trans hyc, by exact_mod_cast hcx.trans_le hb,
        ⟨y, hy, hya, hyc.le, hyδ⟩, ⟨x, hx, hcx, hb, hδ⟩⟩
    · obtain ⟨c, hxc, hcy⟩ := BGW.Probability.exists_nnrat_btwn hlt
      exact hno ⟨c, by exact_mod_cast ha.trans hxc, by exact_mod_cast hcy.trans_le hyb,
        ⟨x, hx, ha, hxc.le, hδ⟩, ⟨y, hy, hcy, hyb, hyδ⟩⟩
  · rintro ⟨x, ⟨hx, ⟨ha, hb⟩, hδ⟩, hu⟩
    refine ⟨⟨x, hx, ha, hb, hδ⟩, ?_⟩
    rintro ⟨c, _, _, ⟨y, hy, hya, hyc, hyδ⟩, ⟨z, hz, hcz, hzb, hzδ⟩⟩
    have hcA : (w.1 : ℝ≥0) < z := hya.trans_le (hyc.trans hcz.le)
    have hcB : y ≤ (w.2.1 : ℝ≥0) := hyc.trans (hcz.le.trans hzb)
    rw [hu y ⟨hy, ⟨hya, hcB⟩, hyδ⟩] at hyc
    rw [hu z ⟨hz, ⟨hcA, hzb⟩, hzδ⟩] at hcz
    exact hcz.not_ge hyc

private noncomputable def windowLevel (g : Ground) (w : Window) : ℝ≥0 := by
  classical
  exact ⨅ b : ℚ≥0, if g (w.1, min b w.2.1, w.2.2) then (b : ℝ≥0) else (w.2.1 : ℝ≥0)

private lemma measurable_windowLevel (w : Window) : Measurable (fun g => windowLevel g w) := by
  classical
  exact Measurable.iInf fun b : ℚ≥0 =>
    measurable_const.ite (measurable_pi_apply (w.1, min b w.2.1, w.2.2)).setOf measurable_const

private lemma windowLevel_groundCode_eq {f : DLoc} {w : Window} {x : ℝ≥0}
    (hx : x ∈ inWindow f w) (hu : ∀ y ∈ inWindow f w, y = x) :
    windowLevel (groundCode f) w = x := by
  classical
  have htest (b : ℚ≥0) : groundCode f (w.1, min b w.2.1, w.2.2) ↔ x ≤ (b : ℝ≥0) := by
    have hmin : ((min b w.2.1 : ℚ≥0) : ℝ≥0) = min (b : ℝ≥0) (w.2.1 : ℝ≥0) := by
      exact Monotone.map_min (f := fun q : ℚ≥0 => (q : ℝ≥0))
        (fun a b h => show (a : ℝ≥0) ≤ (b : ℝ≥0) by exact_mod_cast h)
    change (∃ y ∈ passageJumpSet f, (w.1 : ℝ≥0) < y ∧
      y ≤ ((min b w.2.1 : ℚ≥0) : ℝ≥0) ∧ (w.2.2 : ℝ≥0) < (jumpExcursion y f).lifetime) ↔ _
    rw [hmin]
    constructor
    · rintro ⟨y, hy, ha, hb, hδ⟩
      have hh := le_min_iff.mp hb
      exact hu y ⟨hy, ⟨ha, hh.2⟩, hδ⟩ ▸ hh.1
    · exact fun hb => ⟨x, hx.1, hx.2.1.1, le_min hb hx.2.1.2, hx.2.2⟩
  unfold windowLevel
  apply le_antisymm
  · by_contra! h
    obtain ⟨b, hxb, hbl⟩ := BGW.Probability.exists_nnrat_btwn h
    have hle := ciInf_le
      (f := fun b : ℚ≥0 => if groundCode f (w.1, min b w.2.1, w.2.2)
        then (b : ℝ≥0) else (w.2.1 : ℝ≥0)) (OrderBot.bddBelow _) b
    rw [ite_eq_left ((htest b).mpr hxb.le)] at hle
    exact hbl.not_ge hle
  · apply le_ciInf
    intro b
    split_ifs with h
    · exact (htest b).mp h
    · exact hx.2.1.2

private lemma exists_singletonWindow {f : DLoc} (hf : GoodGroundPath f)
    {x : ℝ≥0} (hx : x ∈ passageJumpSet f) :
    ∃ w, singletonWindow (groundCode f) w ∧ windowLevel (groundCode f) w = x := by
  obtain ⟨a, b, d, _, ha, hb, hd, hu⟩ := exists_isolating_window hf.toGoodPassagePath hx
  let w : Window := (a, b, d)
  have hmem : x ∈ inWindow f w := ⟨hx, ⟨ha, hb⟩, hd⟩
  have huniq (y : ℝ≥0) (hy : y ∈ inWindow f w) : y = x :=
    hu y hy.1 hy.2.1.1 hy.2.1.2 hy.2.2
  exact ⟨w, singletonWindow_groundCode_iff.mpr ⟨x, hmem, huniq⟩,
    windowLevel_groundCode_eq hmem huniq⟩

private abbrev WindowList := Σ n : ℕ, Fin n → Window

private def validWindows (g : Ground) (K : ℚ≥0) (W : WindowList) : Prop :=
  (∀ i, 0 < (W.2 i).2.2 ∧ ((W.2 i).1 : ℝ≥0) < ((W.2 i).2.1 : ℝ≥0) ∧
    ((W.2 i).2.1 : ℝ≥0) ≤ (K : ℝ≥0)) ∧
  (∀ i j, i ≠ j → Disjoint (Ioc ((W.2 i).1 : ℝ≥0) ((W.2 i).2.1 : ℝ≥0))
    (Ioc ((W.2 j).1 : ℝ≥0) ((W.2 j).2.1 : ℝ≥0))) ∧ ∀ i, g (W.2 i)

private noncomputable def decodedSkeleton (g : Ground) (K : ℚ≥0) : ℝ≥0 := by
  classical
  exact (⨆ W : WindowList, if validWindows g K W then ∑ i, ((W.2 i).2.2 : ℝ) else 0).toNNReal

private lemma measurable_decodedSkeleton (K : ℚ≥0) :
    Measurable (fun g => decodedSkeleton g K) := by
  classical
  refine Measurable.real_toNNReal (Measurable.iSup fun W : WindowList => ?_)
  have hv : Measurable (fun g => validWindows g K W) :=
    measurable_const.and (measurable_const.and
      (Measurable.forall fun i : Fin W.1 => measurable_pi_apply (W.2 i)))
  exact measurable_const.ite hv.setOf measurable_const

private lemma decodedSkeleton_groundCode {f : DLoc} (hf : GoodGroundPath f) (K : ℚ≥0) :
    decodedSkeleton (groundCode f) K = passageTime (K : ℝ≥0) f := by
  classical
  let F (W : WindowList) : ℝ :=
    if validWindows (groundCode f) K W then ∑ i, ((W.2 i).2.2 : ℝ) else 0
  have hr : range F = groundWindowSums f K := by
    ext x
    constructor
    · rintro ⟨⟨n, w⟩, rfl⟩
      by_cases hw : validWindows (groundCode f) K ⟨n, w⟩
      · exact ⟨n, fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2,
          hw.1, hw.2.1, hw.2.2, ite_eq_left hw⟩
      · have hz : F ⟨n, w⟩ = 0 := ite_eq_right hw
        rw [hz]
        exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, (by intro i; exact Fin.elim0 i), (by intro i; exact Fin.elim0 i),
          (by intro i; exact Fin.elim0 i), by simp⟩
    · rintro ⟨n, a, b, δ, h1, h2, h3, rfl⟩
      let w : WindowList := ⟨n, fun i => (a i, b i, δ i)⟩
      exact ⟨w, ite_eq_left (show validWindows (groundCode f) K w from ⟨h1, h2, h3⟩)⟩
  change (sSup (range F)).toNNReal = _
  rw [hr, ← passageTime_eq_sSup_groundWindowSums hf.toGoodPassagePath K]
  simp

private noncomputable def decodedPassage (g : Ground) (x : ℝ≥0) : ℝ≥0 := by
  classical
  exact (⨅ q : ℚ≥0, if x < (q : ℝ≥0) then (decodedSkeleton g q : ℝ≥0∞) else ⊤).toNNReal

private noncomputable def decodedPassageMinus (g : Ground) (x : ℝ≥0) : ℝ≥0 := by
  classical
  exact ⨆ q : ℚ≥0, if (q : ℝ≥0) < x then decodedSkeleton g q else 0

private lemma measurable_decodedPassage :
    Measurable (fun gx : Ground × ℝ≥0 => decodedPassage gx.1 gx.2) := by
  classical
  exact ENNReal.measurable_toNNReal.comp (Measurable.iInf fun q : ℚ≥0 =>
    Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      (measurable_coe_nnreal_ennreal.comp ((measurable_decodedSkeleton q).comp measurable_fst))
      measurable_const)

private lemma measurable_decodedPassageMinus :
    Measurable (fun gx : Ground × ℝ≥0 => decodedPassageMinus gx.1 gx.2) := by
  classical
  exact Measurable.iSup fun q : ℚ≥0 =>
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_decodedSkeleton q).comp measurable_fst) measurable_const

private lemma decodedPassage_groundCode {f : DLoc} (hf : GoodGroundPath f) (x : ℝ≥0) :
    decodedPassage (groundCode f) x = passageTime x f := by
  classical
  obtain ⟨q, hq, _⟩ := BGW.Probability.exists_nnrat_btwn (lt_add_of_pos_right x zero_lt_one)
  have : Nonempty {q : ℚ≥0 // x < (q : ℝ≥0)} := ⟨⟨q, hq⟩⟩
  have he :
      passageTime x f = ⨅ q : {q : ℚ≥0 // x < (q : ℝ≥0)}, passageTime (q.1 : ℝ≥0) f := by
    apply NNReal.coe_injective
    rw [NNReal.coe_iInf]
    exact passageTime_eq_iInf_rat hf.toGoodPassagePath x
  unfold decodedPassage
  suffices hh : (⨅ q : ℚ≥0, if x < (q : ℝ≥0) then
      (decodedSkeleton (groundCode f) q : ℝ≥0∞) else ⊤) =
      (passageTime x f : ℝ≥0∞) by rw [hh, ENNReal.toNNReal_coe]
  rw [he, ENNReal.coe_iInf]
  apply le_antisymm
  · apply le_iInf
    intro q
    exact (iInf_le _ q.1).trans_eq (by rw [ite_eq_left q.2, decodedSkeleton_groundCode hf])
  · apply le_iInf
    intro q
    split_ifs with h
    · rw [decodedSkeleton_groundCode hf]
      exact iInf_le (fun b : {b : ℚ≥0 // x < (b : ℝ≥0)} =>
        (passageTime (b.1 : ℝ≥0) f : ℝ≥0∞)) ⟨q, h⟩
    · exact le_top

private lemma decodedPassageMinus_groundCode {f : DLoc} (hf : GoodGroundPath f) {x : ℝ≥0}
    (hx : 0 < x) : decodedPassageMinus (groundCode f) x = passageTimeMinus x f := by
  classical
  obtain ⟨q, _, hq⟩ := BGW.Probability.exists_nnrat_btwn hx
  have : Nonempty {q : ℚ≥0 // (q : ℝ≥0) < x} := ⟨⟨q, hq⟩⟩
  have he :
      passageTimeMinus x f = ⨆ q : {q : ℚ≥0 // (q : ℝ≥0) < x}, passageTime (q.1 : ℝ≥0) f := by
    apply NNReal.coe_injective
    rw [NNReal.coe_iSup]
    exact passageTimeMinus_eq_iSup_rat hf.toGoodPassagePath hx
  have hb (q : ℚ≥0) (hq : (q : ℝ≥0) < x) : passageTime (q : ℝ≥0) f ≤ passageTimeMinus x f := by
    have hlim := hf.tendsto_left x hx
    have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
    apply ge_of_tendsto hlim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hq)] with t ht
    exact hf.strictMono.monotone (le_of_lt ht)
  unfold decodedPassageMinus
  apply le_antisymm
  · apply ciSup_le
    intro q
    split_ifs with h
    · rw [decodedSkeleton_groundCode hf]
      exact hb q h
    · exact zero_le
  · rw [he]
    apply ciSup_le
    intro q
    have hbd : BddAbove (range (fun q : ℚ≥0 =>
        if (q : ℝ≥0) < x then decodedSkeleton (groundCode f) q else 0)) := by
      refine ⟨passageTimeMinus x f, ?_⟩
      rintro _ ⟨b, rfl⟩
      dsimp
      split_ifs with hb'
      · rw [decodedSkeleton_groundCode hf]
        exact hb b hb'
      · exact zero_le
    have hh := le_ciSup hbd q.1
    rwa [ite_eq_left q.2, decodedSkeleton_groundCode hf] at hh

private noncomputable def decodedScore (g : Ground) (x : ℝ≥0) : ℝ :=
  ((decodedPassage g x : ℝ) - (decodedPassageMinus g x : ℝ)) /
    ((1 + (decodedPassageMinus g x : ℝ)) * (1 + (decodedPassage g x : ℝ)))

private lemma measurable_decodedScore :
    Measurable (fun gx : Ground × ℝ≥0 => decodedScore gx.1 gx.2) := by
  have h := measurable_decodedPassage.coe_nnreal_real
  have h' := measurable_decodedPassageMinus.coe_nnreal_real
  exact (h.sub h').div ((measurable_const.add h').mul (measurable_const.add h))

private lemma decodedScore_groundCode {f : DLoc} (hf : GoodGroundPath f)
    {x : ℝ≥0} (hx : 0 < x) : decodedScore (groundCode f) x = passageScore f x := by
  simp only [decodedScore, decodedPassage_groundCode hf, decodedPassageMinus_groundCode hf hx,
    passageScore]

private def decodedPred (g : Ground) (x : ℝ≥0) : Set ℝ≥0 :=
  {y | ∃ w, singletonWindow g w ∧ windowLevel g w = y ∧
    (decodedScore g x < decodedScore g y ∨
      (decodedScore g y = decodedScore g x ∧ y < x))}

private noncomputable def decodedRank (g : Ground) (x : ℝ≥0) : ℕ∞ :=
  (decodedPred g x).encard

private lemma measurable_encard_enum {Ω ι Y : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableEq Y]
    (v : ι → Ω → Y) (p : ι → Ω → Prop)
    (hv : ∀ i, Measurable (v i)) (hp : ∀ i, Measurable (p i)) :
    Measurable (fun x => ({y | ∃ i, p i x ∧ v i x = y} : Set Y).encard) := by
  let c (x : Ω) : ℕ∞ := ({y | ∃ i, p i x ∧ v i x = y} : Set Y).encard
  have hge (n : ℕ) : Measurable (fun x => (n : ℕ∞) ≤ c x) := by
    have he (x : Ω) : (n : ℕ∞) ≤ c x ↔ ∃ w : Fin n → ι,
        Function.Injective (fun i => v (w i) x) ∧ ∀ i, p (w i) x := by
      simp only [c, Set.le_encard_iff_exists_fin_injective]
      constructor
      · rintro ⟨u, hm, hu⟩
        choose w hw hwu using hm
        exact ⟨w, by simpa only [hwu] using hu, hw⟩
      · rintro ⟨w, hw, hwm⟩
        exact ⟨_, fun i => ⟨w i, hwm i, rfl⟩, hw⟩
    simp_rw [he]
    apply Measurable.exists
    intro w
    have hinj : Measurable (fun x => Function.Injective (fun i => v (w i) x)) := by
      apply Measurable.forall
      intro i
      apply Measurable.forall
      intro j
      have heq : Measurable (fun x => v (w i) x = v (w j) x) :=
        measurableSet_setOfPred.mp (measurableSet_eq_fun (hv (w i)) (hv (w j)))
      exact heq.imp measurable_const
    exact hinj.and (Measurable.forall fun i => hp (w i))
  have ht : Measurable (fun x => c x = ⊤) := by
    have he (m : ℕ∞) : m = ⊤ ↔ ∀ n : ℕ, (n : ℕ∞) ≤ m := by
      rw [← top_le_iff, ← ENat.forall_natCast_le_iff_le]
      simp
    simp_rw [he]
    exact Measurable.forall hge
  change Measurable c
  apply measurable_to_countable'
  intro m
  induction m using ENat.recTopCoe with
  | top => exact ht.setOf
  | coe n =>
    have he : ∀ a : ℕ∞, a = n ↔ (n : ℕ∞) ≤ a ∧ ¬ ((n + 1 : ℕ) : ℕ∞) ≤ a := by
      intro a
      induction a using ENat.recTopCoe with
      | top => simp
      | coe a => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega
    simpa only [preimage, mem_singleton_iff, he] using ((hge n).and ((hge (n + 1)).not)).setOf

private lemma measurable_rank_from_tests {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (v : Ω → ι → ℝ≥0) (p : Ω → ι → Prop) (s : Ω → ℝ≥0 → ℝ)
    (hv : ∀ i, Measurable (fun z => v z i)) (hp : ∀ i, Measurable (fun z => p z i))
    (hs : Measurable (fun zx : Ω × ℝ≥0 => s zx.1 zx.2)) :
    Measurable (fun zx : Ω × ℝ≥0 =>
      ({y | ∃ i, p zx.1 i ∧ v zx.1 i = y ∧
        (s zx.1 zx.2 < s zx.1 y ∨ (s zx.1 y = s zx.1 zx.2 ∧ y < zx.2))} : Set ℝ≥0).encard) := by
  let V (i : ι) (zx : Ω × ℝ≥0) := v zx.1 i
  let H (i : ι) (zx : Ω × ℝ≥0) :=
    p zx.1 i ∧ (s zx.1 zx.2 < s zx.1 (V i zx) ∨
      (s zx.1 (V i zx) = s zx.1 zx.2 ∧ V i zx < zx.2))
  have hV i : Measurable (V i) := (hv i).comp measurable_fst
  have hH i : Measurable (H i) := by
    have hs' : Measurable (fun zx : Ω × ℝ≥0 => s zx.1 (V i zx)) :=
      hs.comp (measurable_fst.prodMk (hV i))
    have hlt : Measurable (fun zx : Ω × ℝ≥0 => s zx.1 zx.2 < s zx.1 (V i zx)) :=
      measurableSet_setOfPred.mp (measurableSet_lt hs hs')
    have heq : Measurable (fun zx : Ω × ℝ≥0 => s zx.1 (V i zx) = s zx.1 zx.2) :=
      measurableSet_setOfPred.mp (measurableSet_eq_fun hs' hs)
    have htime : Measurable (fun zx : Ω × ℝ≥0 => V i zx < zx.2) :=
      measurableSet_setOfPred.mp (measurableSet_lt (hV i) measurable_snd)
    exact ((hp i).comp measurable_fst).and (hlt.or (heq.and htime))
  have he (zx : Ω × ℝ≥0) :
      {y | ∃ i, p zx.1 i ∧ v zx.1 i = y ∧
        (s zx.1 zx.2 < s zx.1 y ∨ (s zx.1 y = s zx.1 zx.2 ∧ y < zx.2))} =
      {y | ∃ i, H i zx ∧ V i zx = y} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl, hprec⟩
      exact ⟨i, ⟨hi, hprec⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hprec⟩, rfl⟩
      exact ⟨i, hi, rfl, hprec⟩
  simpa only [he] using measurable_encard_enum V H hV hH

private lemma measurable_decodedRank :
    Measurable (fun gx : Ground × ℝ≥0 => decodedRank gx.1 gx.2) :=
  measurable_rank_from_tests windowLevel singletonWindow decodedScore measurable_windowLevel
    measurable_singletonWindow measurable_decodedScore

private def passagePred (f : DLoc) (x : ℝ≥0) : Set ℝ≥0 :=
  {y ∈ passageJumpSet f | passageScore f x < passageScore f y ∨
    (passageScore f y = passageScore f x ∧ y < x)}

private lemma decodedPred_groundCode {f : DLoc} (hf : GoodGroundPath f) {x : ℝ≥0} (hx : 0 < x) :
    decodedPred (groundCode f) x = passagePred f x := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl, hprec⟩
    obtain ⟨z, hz, hzuniq⟩ := singletonWindow_groundCode_iff.mp hw
    rw [windowLevel_groundCode_eq hz hzuniq, decodedScore_groundCode hf hx,
      decodedScore_groundCode hf hz.1.1] at hprec
    rw [windowLevel_groundCode_eq hz hzuniq]
    exact ⟨hz.1, hprec⟩
  · rintro ⟨hy, hprec⟩
    obtain ⟨w, hw, hlevel⟩ := exists_singletonWindow hf hy
    refine ⟨w, hw, hlevel, ?_⟩
    rw [decodedScore_groundCode hf hx, decodedScore_groundCode hf hy.1]
    exact hprec

private lemma finite_largeJumps {p : ℝ≥0 → ℝ} (hp : Antitone p)
    (h0 : ∀ t, 0 ≤ p t) (h1 : ∀ t, p t ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    {t | ε ≤ jumpSize p t}.Finite := by
  let k (t : ℝ≥0) := ⌊p t / ε⌋₊
  let N := ⌊1 / ε⌋₊ + 1
  have hk (t : ℝ≥0) : k t < N :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (h1 t) hε.le))
  have hki {s t : ℝ≥0} (hst : s < t) (ht : ε ≤ jumpSize p t) : k t < k s := by
    have hst' : p t + ε ≤ p s := by
      unfold jumpSize at ht
      linarith [hp.leftLim_le hst]
    have hdiv : p t / ε + 1 ≤ p s / ε := by
      apply (le_div_iff₀ hε).mpr
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
      exact hst'
    apply Nat.lt_of_succ_le
    apply (Nat.le_floor_iff (div_nonneg (h0 s) hε.le)).mpr
    push_cast
    linarith [Nat.floor_le (div_nonneg (h0 t) hε.le)]
  refine Set.Finite.of_injOn (f := k) (t := (↑(Finset.range N) : Set ℕ))
    (fun t _ => Finset.mem_range.mpr (hk t)) ?_ (Finset.finite_toSet _)
  intro s hs t ht heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hki hlt ht).ne heq.symm
  · exact (hki hlt hs).ne heq

private lemma finite_pred_of_antitone {p : ℝ≥0 → ℝ} (hp : Antitone p)
    (h0 : ∀ t, 0 ≤ p t) (h1 : ∀ t, p t ≤ 1) {t : ℝ≥0} (ht : IsJumpTime p t) :
    (predSet p t).Finite := by
  have hε : 0 < jumpSize p t :=
    lt_of_le_of_ne (sub_nonneg.mpr (hp.le_leftLim le_rfl)) (Ne.symm ht)
  refine (finite_largeJumps hp h0 h1 hε).subset ?_
  rintro s ⟨_, h | ⟨h, _⟩⟩
  · exact h.le
  · exact h.symm.le

private lemma jumpRank_lt_of_pred {p : ℝ≥0 → ℝ}
    (hfin : ∀ t, IsJumpTime p t → (predSet p t).Finite)
    {s t : ℝ≥0} (hst : s ∈ predSet p t) : jumpRank p s < jumpRank p t := by
  have hsub : predSet p s ⊆ predSet p t := by
    rintro u ⟨hu, h₁ | ⟨h₁, ht₁⟩⟩ <;> rcases hst.2 with h₂ | ⟨h₂, ht₂⟩
    · exact ⟨hu, Or.inl (h₂.trans h₁)⟩
    · exact ⟨hu, Or.inl (h₂ ▸ h₁)⟩
    · exact ⟨hu, Or.inl (h₁.symm ▸ h₂)⟩
    · exact ⟨hu, Or.inr ⟨h₁.trans h₂, ht₁.trans ht₂⟩⟩
  have hnsub : ¬ predSet p t ⊆ predSet p s := by
    intro h
    rcases (h hst).2 with hlt | ⟨_, hlt⟩
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ hlt
  exact (hfin s hst.1).encard_lt_encard ⟨hsub, hnsub⟩

private lemma jumpRank_toNat_lt_of_pred {p : ℝ≥0 → ℝ}
    (hfin : ∀ t, IsJumpTime p t → (predSet p t).Finite)
    {s t : ℝ≥0} (hst : s ∈ predSet p t) (ht : IsJumpTime p t) :
    (jumpRank p s).toNat < (jumpRank p t).toNat := by
  have h := jumpRank_lt_of_pred hfin hst
  change (predSet p s).encard < (predSet p t).encard at h
  rw [← ENat.natCast_toNat (hfin s hst.1).encard_lt_top.ne,
    ← ENat.natCast_toNat (hfin t ht).encard_lt_top.ne] at h
  exact_mod_cast h

private lemma jumpRank_toNat_injOn {p : ℝ≥0 → ℝ}
    (hfin : ∀ t, IsJumpTime p t → (predSet p t).Finite) :
    Set.InjOn (fun t => (jumpRank p t).toNat) {t | IsJumpTime p t} := by
  intro s hs t ht heq
  by_contra hne
  have hprec : s ∈ predSet p t ∨ t ∈ predSet p s := by
    rcases lt_trichotomy (jumpSize p s) (jumpSize p t) with h | h | h
    · exact Or.inr ⟨ht, Or.inl h⟩
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl ⟨hs, Or.inr ⟨h, hlt⟩⟩
      · exact Or.inr ⟨ht, Or.inr ⟨h.symm, hlt⟩⟩
    · exact Or.inl ⟨hs, Or.inl h⟩
  rcases hprec with h | h
  · exact (jumpRank_toNat_lt_of_pred hfin h ht).ne heq
  · exact (jumpRank_toNat_lt_of_pred hfin h hs).ne heq.symm

private lemma exists_jumpRank {p : ℝ≥0 → ℝ}
    (hfin : ∀ t, IsJumpTime p t → (predSet p t).Finite)
    (hinf : {t | IsJumpTime p t}.Infinite) (i : ℕ) :
    ∃ t, IsJumpTime p t ∧ jumpRank p t = i := by
  let r (t : ℝ≥0) := (jumpRank p t).toNat
  have hinj : Set.InjOn r {t | IsJumpTime p t} := jumpRank_toNat_injOn hfin
  have he : ∃ t, IsJumpTime p t ∧ i < r t := by
    by_contra hn
    have hm : Set.MapsTo r {t | IsJumpTime p t} (↑(Finset.range (i + 1)) : Set ℕ) := by
      intro t ht
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt (fun h => hn ⟨t, ht, h⟩)))
    exact hinf (Set.Finite.of_injOn hm hinj (Finset.finite_toSet _))
  obtain ⟨t, ht, hi⟩ := he
  have hsub : r '' predSet p t ⊆ {j | j < r t} := by
    rintro _ ⟨s, hs, rfl⟩
    exact jumpRank_toNat_lt_of_pred hfin hs ht
  have hinj' : Set.InjOn r (predSet p t) := hinj.mono fun _ h => h.1
  have hcard : (r '' predSet p t).encard = (r t : ℕ∞) :=
    hinj'.encard_image.trans (ENat.natCast_toNat (hfin t ht).encard_lt_top.ne).symm
  have heq : r '' predSet p t = {j | j < r t} :=
    ((hfin t ht).image r).eq_of_subset_of_encard_le hsub (by
      rw [Nat.encard_range, hcard])
  have himg : i ∈ r '' predSet p t := heq.symm ▸ hi
  obtain ⟨s, hs, hrs⟩ := himg
  exact ⟨s, hs.1, by rw [← hrs]; exact (ENat.natCast_toNat (hfin s hs.1).encard_lt_top.ne).symm⟩

private lemma sqrt_two_pos : (0 : ℝ≥0) < NNReal.sqrt 2 := by positivity

private lemma canonicalZ_antitone {f : DLoc} (hf : GoodPassagePath f) : Antitone (canonicalZ f) := by
  intro s t hst
  unfold canonicalZ canonicalS
  apply one_div_le_one_div_of_le (by positivity)
  have he := hf.strictMono.monotone (mul_le_mul_of_nonneg_left hst (zero_le (a := NNReal.sqrt 2)))
  linarith [NNReal.coe_le_coe.mpr he]

private lemma canonicalZ_bounds (f : DLoc) (t : ℝ≥0) : 0 ≤ canonicalZ f t ∧ canonicalZ f t ≤ 1 := by
  unfold canonicalZ canonicalS
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by simp)⟩

private lemma jumpSize_canonicalZ {f : DLoc} (hf : GoodGroundPath f) {t : ℝ≥0} (ht : 0 < t) :
    jumpSize (canonicalZ f) t = passageScore f (NNReal.sqrt 2 * t) := by
  rw [jumpSize, hf.z_leftLim t ht]
  unfold canonicalZ canonicalS passageScore
  have h1 : (1 : ℝ) + (passageTime (NNReal.sqrt 2 * t) f : ℝ) ≠ 0 := by positivity
  have h2 : (1 : ℝ) + (passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma canonicalZ_jump_iff {f : DLoc} (hf : GoodGroundPath f) (t : ℝ≥0) :
    IsJumpTime (canonicalZ f) t ↔ NNReal.sqrt 2 * t ∈ passageJumpSet f := by
  by_cases ht : 0 < t
  · have hx : 0 < NNReal.sqrt 2 * t := mul_pos sqrt_two_pos ht
    have hle : passageTimeMinus (NNReal.sqrt 2 * t) f ≤ passageTime (NNReal.sqrt 2 * t) f := by
      have h := (Monotone.leftLim_le (f := fun x => (passageTime x f : ℝ))
        (fun i j hij => NNReal.coe_le_coe.mpr (hf.strictMono.monotone hij)) (le_refl (NNReal.sqrt 2 * t)))
      rwa [hf.leftLim_eq _ hx, NNReal.coe_le_coe] at h
    rw [IsJumpTime, jumpSize_canonicalZ hf ht]
    unfold passageJumpSet passageScore
    simp only [mem_ofPred_eq, hx, true_and, ne_eq, div_eq_zero_iff, mul_eq_zero]
    have h1 : (1 : ℝ) + (passageTime (NNReal.sqrt 2 * t) f : ℝ) ≠ 0 := by positivity
    have h2 : (1 : ℝ) + (passageTimeMinus (NNReal.sqrt 2 * t) f : ℝ) ≠ 0 := by positivity
    rw [or_iff_left (not_or_intro h2 h1), sub_eq_zero, NNReal.coe_inj]
    exact ⟨fun h => lt_of_le_of_ne hle (Ne.symm h), fun h => h.ne.symm⟩
  · have hz : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
    subst t
    simp [IsJumpTime, jumpSize, leftLim_eq_of_isBot isBot_zero, passageJumpSet]

private lemma canonicalZ_pred_image {f : DLoc} (hf : GoodGroundPath f)
    {t : ℝ≥0} (ht : 0 < t) :
    (fun s : ℝ≥0 => NNReal.sqrt 2 * s) '' predSet (canonicalZ f) t =
      passagePred f (NNReal.sqrt 2 * t) := by
  have hsqrt := sqrt_two_pos
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsJ := (canonicalZ_jump_iff hf s).mp hs.1
    have hsp : 0 < s := pos_of_mul_pos_right hsJ.1 zero_le
    have hprec := hs.2
    rw [jumpSize_canonicalZ hf ht, jumpSize_canonicalZ hf hsp] at hprec
    exact ⟨hsJ, hprec.imp id (fun ⟨h, hst⟩ => ⟨h, mul_lt_mul_of_pos_left hst hsqrt⟩)⟩
  · rintro ⟨hx, hprec⟩
    let s := x / NNReal.sqrt 2
    have hs : NNReal.sqrt 2 * s = x := by rw [mul_comm, div_mul_cancel₀ _ hsqrt.ne']
    have hsJ := (canonicalZ_jump_iff hf s).mpr (hs.symm ▸ hx)
    have hsp : 0 < s := div_pos hx.1 hsqrt
    refine ⟨s, ⟨hsJ, ?_⟩, hs⟩
    rw [jumpSize_canonicalZ hf ht, jumpSize_canonicalZ hf hsp, hs]
    exact hprec.imp id (fun ⟨h, hst⟩ => ⟨h, lt_of_mul_lt_mul_left (hs.symm ▸ hst) hsqrt.le⟩)

private lemma decodedRank_canonicalZ {f : DLoc} (hf : GoodGroundPath f)
    {t : ℝ≥0} (ht : 0 < t) :
    decodedRank (groundCode f) (NNReal.sqrt 2 * t) = jumpRank (canonicalZ f) t := by
  rw [decodedRank, decodedPred_groundCode hf (mul_pos sqrt_two_pos ht),
    ← canonicalZ_pred_image hf ht]
  have hmul : StrictMono (fun s : ℝ≥0 => NNReal.sqrt 2 * s) :=
    fun _ _ h => mul_lt_mul_of_pos_left h sqrt_two_pos
  exact hmul.injective.encard_image _

private lemma canonicalZ_rank_finite {f : DLoc} (hf : GoodGroundPath f)
    (t : ℝ≥0) (ht : IsJumpTime (canonicalZ f) t) : (predSet (canonicalZ f) t).Finite :=
  finite_pred_of_antitone (canonicalZ_antitone hf.toGoodPassagePath)
    (fun s => (canonicalZ_bounds f s).1) (fun s => (canonicalZ_bounds f s).2) ht

private lemma canonicalZ_jumpTime_spec {f : DLoc} (hf : GoodGroundPath f) (i : ℕ) :
    IsJumpTime (canonicalZ f) (jumpTime (canonicalZ f) i) ∧
      jumpRank (canonicalZ f) (jumpTime (canonicalZ f) i) = i := by
  have hinf : {t | IsJumpTime (canonicalZ f) t}.Infinite := by
    intro h
    apply hf.jumpSet_infinite
    refine (h.image (fun t => NNReal.sqrt 2 * t)).subset ?_
    intro x hx
    have he : NNReal.sqrt 2 * (x / NNReal.sqrt 2) = x := by
      rw [mul_comm, div_mul_cancel₀ _ sqrt_two_pos.ne']
    exact ⟨x / NNReal.sqrt 2, (canonicalZ_jump_iff hf _).mpr (he.symm ▸ hx), he⟩
  obtain ⟨t, ht, hr⟩ := exists_jumpRank (canonicalZ_rank_finite hf) hinf i
  have hex : ∃ t, IsJumpTime (canonicalZ f) t ∧ jumpRank (canonicalZ f) t = i := ⟨t, ht, hr⟩
  unfold jumpTime
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Passage level of the zero-based jump in the ordering by decreasing contact jump
size, with ties broken by increasing time. -/
noncomputable def rankedPassageLevel (f : DLoc) (i : ℕ) : ℝ≥0 :=
  NNReal.sqrt 2 * jumpTime (canonicalZ f) i

/-- The Brownian-excursion-normalized marks in contact-jump order. -/
noncomputable def rankedNormalizedMarks (f : DLoc) (i : ℕ) : C(I, ℝ) :=
  normalizedShape (jumpExcursion (rankedPassageLevel f i) f)

private lemma decodedRank_at_level {f : DLoc} (hf : GoodGroundPath f) {x : ℝ≥0} (hx : 0 < x) :
    decodedRank (groundCode f) x = jumpRank (canonicalZ f) (x / NNReal.sqrt 2) := by
  have h := decodedRank_canonicalZ hf (div_pos hx sqrt_two_pos)
  rwa [mul_comm (NNReal.sqrt 2), div_mul_cancel₀ _ sqrt_two_pos.ne'] at h

private lemma decodedRank_toNat_injOn {f : DLoc} (hf : GoodGroundPath f) :
    Set.InjOn (fun x => (decodedRank (groundCode f) x).toNat) (passageJumpSet f) := by
  intro x hx y hy he
  change (decodedRank (groundCode f) x).toNat = (decodedRank (groundCode f) y).toNat at he
  rw [decodedRank_at_level hf hx.1, decodedRank_at_level hf hy.1] at he
  have hscale (x : ℝ≥0) : NNReal.sqrt 2 * (x / NNReal.sqrt 2) = x := by
    rw [mul_comm, div_mul_cancel₀ _ sqrt_two_pos.ne']
  have hxJ := (canonicalZ_jump_iff hf (x / NNReal.sqrt 2)).mpr ((hscale x).symm ▸ hx)
  have hyJ := (canonicalZ_jump_iff hf (y / NNReal.sqrt 2)).mpr ((hscale y).symm ▸ hy)
  have hh := jumpRank_toNat_injOn (canonicalZ_rank_finite hf) hxJ hyJ he
  exact (hscale x).symm.trans ((congrArg (NNReal.sqrt 2 * ·) hh).trans (hscale y))

private lemma rankedPassageLevel_spec {f : DLoc} (hf : GoodGroundPath f) (i : ℕ) :
    rankedPassageLevel f i ∈ passageJumpSet f ∧
      decodedRank (groundCode f) (rankedPassageLevel f i) = i := by
  obtain ⟨hj, hr⟩ := canonicalZ_jumpTime_spec hf i
  have hJ := (canonicalZ_jump_iff hf _).mp hj
  have hpos := pos_of_mul_pos_right hJ.1 (zero_le (a := NNReal.sqrt 2))
  exact ⟨hJ, (decodedRank_canonicalZ hf hpos).trans hr⟩

/-- Every passage jump occurs in the enumeration by contact jump size and time. -/
theorem range_rankedPassageLevel {f : DLoc} (hf : GoodGroundPath f) :
    range (rankedPassageLevel f) = passageJumpSet f := by
  apply Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact (rankedPassageLevel_spec hf i).1
  · intro x hx
    let i := (decodedRank (groundCode f) x).toNat
    obtain ⟨hi, hr⟩ := rankedPassageLevel_spec hf i
    refine ⟨i, decodedRank_toNat_injOn hf hi hx ?_⟩
    change (decodedRank (groundCode f) (rankedPassageLevel f i)).toNat = i
    rw [hr, ENat.toNat_natCast]

private lemma ae_groundCodeMod_eq : groundCodeMod =ᵐ[P] groundCode := by
  filter_upwards [ae_goodGroundPath, ae_groundConfigurationMod] with f hf hmod
  funext w
  exact propext (ae_groundHit_iff_groundHitMod hf.toGoodPassagePath hmod w.1 w.2.1 w.2.2).symm

/-- The unmarked probe and the countable Borel tests for normalized excursion shapes. -/
def rankedMarkTests : Option ℕ → Set C(I, ℝ)
  | none => univ
  | some n => MeasurableSpace.natGeneratingSequence C(I, ℝ) n

private lemma measurableSet_rankedMarkTests (i : Option ℕ) : MeasurableSet (rankedMarkTests i) := by
  cases i with
  | none => exact MeasurableSet.univ
  | some n => exact MeasurableSpace.measurableSet_natGeneratingSequence _

private abbrev RankedCode := Probe (Option ℕ) → Prop

private def groundFromMarked (c : RankedCode) (w : Window) : Prop :=
  c (w.1, w.2.1, w.2.2, none)

private lemma measurable_groundFromMarked : Measurable groundFromMarked :=
  Measurable.of_eval fun w => measurable_pi_apply (w.1, w.2.1, w.2.2, none)

private lemma groundFromMarked_eq (f : DLoc) (m : ℝ≥0 → Mark) :
    groundFromMarked (markedPassageHitCode rankedMarkTests f m) = groundCode f := by
  funext w
  apply propext
  constructor
  · rintro ⟨x, hx, ⟨ha, hb⟩, hδ, _⟩
    exact ⟨x, hx, ha, hb, hδ⟩
  · rintro ⟨x, hx, ha, hb, hδ⟩
    exact ⟨x, hx, ⟨ha, hb⟩, hδ, mem_univ _⟩

private def rankedMarkBit (c : RankedCode) (i j : ℕ) : Prop :=
  ∃ w : Window, singletonWindow (groundFromMarked c) w ∧
    decodedRank (groundFromMarked c) (windowLevel (groundFromMarked c) w) = i ∧
    c (w.1, w.2.1, w.2.2, some j)

private lemma measurable_rankedMarkBit (i j : ℕ) :
    Measurable (fun c : RankedCode => rankedMarkBit c i j) := by
  apply Measurable.exists
  intro w
  have hpair : Measurable (fun g : Ground => (g, windowLevel g w)) :=
    measurable_id.prodMk (measurable_windowLevel w)
  have hmeas : Measurable (fun g : Ground => decodedRank g (windowLevel g w)) :=
    Measurable.comp (g := fun y : Ground × ℝ≥0 => decodedRank y.1 y.2)
      measurable_decodedRank hpair
  exact ((measurable_singletonWindow w).comp measurable_groundFromMarked).and
    (((hmeas.comp measurable_groundFromMarked).eq_const (i : ℕ∞)).and
      (measurable_pi_apply (w.1, w.2.1, w.2.2, some j)))

private lemma rankedMarkBit_iff {f : DLoc} (hf : GoodGroundPath f)
    (m : ℝ≥0 → Mark) (i j : ℕ) :
    rankedMarkBit (markedPassageHitCode rankedMarkTests f m) i j ↔
      m (rankedPassageLevel f i) ∈ MeasurableSpace.natGeneratingSequence Mark j := by
  unfold rankedMarkBit
  rw [groundFromMarked_eq]
  have hi := rankedPassageLevel_spec hf i
  constructor
  · rintro ⟨w, hw, hr, x, hx, hwin, hδ, hm⟩
    obtain ⟨y, hy, hunique⟩ := singletonWindow_groundCode_iff.mp hw
    have hxy := hunique x ⟨hx, hwin, hδ⟩
    rw [windowLevel_groundCode_eq hy hunique] at hr
    have hRankEq : (decodedRank (groundCode f) y).toNat =
        (decodedRank (groundCode f) (rankedPassageLevel f i)).toNat := by rw [hr, hi.2]
    have hyi := decodedRank_toNat_injOn hf hy.1 hi.1 hRankEq
    exact (hxy.trans hyi) ▸ hm
  · intro hm
    obtain ⟨w, hw, hxw⟩ := exists_singletonWindow hf hi.1
    obtain ⟨y, hy, hunique⟩ := singletonWindow_groundCode_iff.mp hw
    have hyi : y = rankedPassageLevel f i := (windowLevel_groundCode_eq hy hunique).symm.trans hxw
    refine ⟨w, hw, hxw ▸ hi.2, y, hy.1, hy.2.1, hy.2.2, ?_⟩
    exact hyi.symm ▸ hm

private lemma markBitsEmbedding :
    MeasurableEmbedding (MeasurableSpace.mapNatBool Mark) :=
  (MeasurableSpace.measurable_mapNatBool Mark).measurableEmbedding
    (MeasurableSpace.injective_mapNatBool Mark)

private noncomputable def decodeRankedMarks (c : RankedCode) (i : ℕ) : Mark := by
  classical
  exact markBitsEmbedding.invFun (fun j => decide (rankedMarkBit c i j))

private lemma measurable_decodeRankedMarks : Measurable decodeRankedMarks := by
  classical
  apply Measurable.of_eval
  intro i
  apply markBitsEmbedding.measurable_invFun.comp
  apply Measurable.of_eval
  intro j
  apply measurable_to_bool
  simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using (measurable_rankedMarkBit i j).setOf

/-- The countable marked hit code measurably recovers the sequence of marks at the
passage jumps, with the jump ordering of the reciprocal passage process. -/
theorem markedPassageHitCode_recovers_rankedMarks :
    ∃ d : ((ℚ≥0 × ℚ≥0 × ℚ≥0 × Option ℕ) → Prop) → ℕ → C(I, ℝ), Measurable d ∧
      ∀ f : DLoc, GoodGroundPath f → ∀ m : ℝ≥0 → C(I, ℝ),
        d (markedPassageHitCode rankedMarkTests f m) = fun i => m (rankedPassageLevel f i) := by
  classical
  refine ⟨decodeRankedMarks, measurable_decodeRankedMarks, ?_⟩
  intro f hf m
  funext i
  have hbits : (fun j => decide (rankedMarkBit (markedPassageHitCode rankedMarkTests f m) i j)) =
      MeasurableSpace.mapNatBool Mark (m (rankedPassageLevel f i)) := by
    funext j
    simp only [MeasurableSpace.mapNatBool, decide_eq_decide]
    exact rankedMarkBit_iff hf m i j
  unfold decodeRankedMarks
  rw [hbits]
  exact markBitsEmbedding.leftInverse_invFun _

private theorem groundCode_rankedNormalizedMarks_joint_law_aux :
    AEMeasurable (fun f => (groundCodeMod f, rankedNormalizedMarks f)) P ∧
    P.map (fun f => (groundCodeMod f, rankedNormalizedMarks f)) = (P.map groundCodeMod).prod Q := by
  let r (f : DLoc) (x : ℝ≥0) := (decodedRank (groundCodeMod f) x).toNat
  have hpair : Measurable (fun x : DLoc × ℝ≥0 => (groundCodeMod x.1, x.2)) :=
    (measurable_groundCodeMod.comp measurable_fst).prodMk measurable_snd
  have hrank : Measurable (fun x : DLoc × ℝ≥0 => decodedRank (groundCodeMod x.1) x.2) :=
    Measurable.comp (g := fun z : Ground × ℝ≥0 => decodedRank z.1 z.2)
      measurable_decodedRank hpair
  have hr : Measurable (fun x : DLoc × ℝ≥0 => r x.1 x.2) :=
    (measurable_of_countable ENat.toNat).comp hrank
  have hinj : ∀ᵐ f ∂P, Set.InjOn (r f) (passageJumpSet f) := by
    filter_upwards [ae_goodGroundPath, ae_groundCodeMod_eq] with f hf hg
    simpa only [r, hg] using decodedRank_toNat_injOn hf
  obtain ⟨hA, hB, hAB⟩ :=
    markedPassageHitCode_fresh_law_aux rankedMarkTests measurableSet_rankedMarkTests r hr hinj
  let A (f : DLoc) := markedPassageHitCode rankedMarkTests f
    (fun x => normalizedShape (jumpExcursion x f))
  let B (z : DLoc × (ℕ → Mark)) := markedPassageHitCode rankedMarkTests z.1
    (fun x => z.2 (r z.1 x))
  let F (f : DLoc) := (groundCodeMod f, rankedNormalizedMarks f)
  let G (z : DLoc × (ℕ → Mark)) := (groundCodeMod z.1, z.2)
  obtain ⟨d, hd, hdrec⟩ := markedPassageHitCode_recovers_rankedMarks
  let D (c : RankedCode) := (groundFromMarked c, d c)
  have hD : Measurable D := measurable_groundFromMarked.prodMk hd
  have hleft : D ∘ A =ᵐ[P] F := by
    filter_upwards [ae_goodGroundPath, ae_groundCodeMod_eq] with f hf hg
    change (groundFromMarked (A f), d (A f)) = F f
    simp only [F, A, groundFromMarked_eq, hg, hdrec f hf]
    rfl
  have hright : D ∘ B =ᵐ[P.prod Q] G := by
    filter_upwards [ae_lift_path ae_goodGroundPath, ae_lift_path ae_groundCodeMod_eq] with z hz hg
    change (groundFromMarked (B z), d (B z)) = G z
    simp only [G, B, groundFromMarked_eq, hg, hdrec z.1 hz]
    congr 1
    funext i
    have hi := (rankedPassageLevel_spec hz i).2
    simp only [r, hg, hi, ENat.toNat_natCast]
  have hmaps : P.map (D ∘ A) = (P.prod Q).map (D ∘ B) := by
    change AEMeasurable A P at hA
    change AEMeasurable B (P.prod Q) at hB
    change P.map A = (P.prod Q).map B at hAB
    rw [← hD.aemeasurable.map_map_of_aemeasurable hA,
      ← hD.aemeasurable.map_map_of_aemeasurable hB, hAB]
  have hprod := Measure.map_prod_map P Q measurable_groundCodeMod (measurable_id (α := ℕ → Mark))
  rw [Measure.map_id] at hprod
  refine ⟨(hD.comp_aemeasurable hA).congr hleft, ?_⟩
  exact (Measure.map_congr hleft.symm).trans (hmaps.trans
    ((Measure.map_congr hright).trans hprod.symm))

/-- The ground code and the normalized excursion marks in contact-jump order have
joint law equal to the ground law times the countable product of excursion laws. -/
theorem groundCode_rankedNormalizedMarks_joint_law :
    (stableLocalLaw 2 : Measure DLoc).map (fun f => (groundCodeMod f, rankedNormalizedMarks f)) =
      ((stableLocalLaw 2 : Measure DLoc).map groundCodeMod).prod
        (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))) :=
  groundCode_rankedNormalizedMarks_joint_law_aux.2

private theorem rankedNormalizedMarks_hasLaw_of_decoder {X : Type*} [MeasurableSpace X]
    (g : DLoc → X) (d : Ground → X) (hd : Measurable d)
    (hgd : (fun f => d (groundCodeMod f)) =ᵐ[P] g) :
    HasLaw (fun f => (g f, rankedNormalizedMarks f)) ((P.map g).prod Q) P := by
  obtain ⟨hm, hlaw⟩ := groundCode_rankedNormalizedMarks_joint_law_aux
  let F (f : DLoc) := (groundCodeMod f, rankedNormalizedMarks f)
  let D := Prod.map d (id : (ℕ → Mark) → (ℕ → Mark))
  have hD : Measurable D := hd.prodMap measurable_id
  have heq : D ∘ F =ᵐ[P] fun f => (g f, rankedNormalizedMarks f) := by
    filter_upwards [hgd] with f hf
    exact congrArg (fun x => (x, rankedNormalizedMarks f)) hf
  refine ⟨(hD.comp_aemeasurable hm).congr heq, ?_⟩
  have hprod := Measure.map_prod_map (P.map groundCodeMod) Q hd (measurable_id (α := ℕ → Mark))
  have hgmap : P.map (d ∘ groundCodeMod) = P.map g := Measure.map_congr hgd
  rw [Measure.map_id, Measure.map_map hd measurable_groundCodeMod, hgmap] at hprod
  calc
    _ = P.map (D ∘ F) := Measure.map_congr heq.symm
    _ = (P.map F).map D := (hD.aemeasurable.map_map_of_aemeasurable hm).symm
    _ = (P.map g).prod Q := by rw [show P.map F = _ from hlaw]; exact hprod.symm

private lemma measurable_decodedPassage_at (x : ℝ≥0) :
    Measurable (fun g : Ground => decodedPassage g x) := by
  have hp : Measurable (fun g : Ground => (g, x)) :=
    measurable_id.prodMk measurable_const
  exact Measurable.comp (g := fun y : Ground × ℝ≥0 => decodedPassage y.1 y.2)
    measurable_decodedPassage hp

/-- The full passage process and the normalized excursion marks in contact-jump order
have product law. In particular the marks are i.i.d. with the excursion law. -/
theorem passageProcess_rankedNormalizedMarks_hasLaw :
    HasLaw (fun f => ((fun x : ℝ≥0 => passageTime x f), rankedNormalizedMarks f))
      (((stableLocalLaw 2 : Measure DLoc).map (fun f (x : ℝ≥0) => passageTime x f)).prod
        (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))))
      (stableLocalLaw 2 : Measure DLoc) := by
  let d (g : Ground) (x : ℝ≥0) := decodedPassage g x
  have hd : Measurable d := Measurable.of_eval measurable_decodedPassage_at
  apply rankedNormalizedMarks_hasLaw_of_decoder _ d hd
  filter_upwards [ae_goodGroundPath, ae_groundCodeMod_eq] with f hf hg
  funext x
  exact (congrArg (fun g => decodedPassage g x) hg).trans (decodedPassage_groundCode hf x)

/-- The positive reciprocal passage process has the product law with the ordered marks
used for the contact-process identification in Lemma 3.16. -/
theorem positiveCanonicalZ_rankedNormalizedMarks_hasLaw :
    HasLaw
      (fun f => ((fun t : {t : ℝ≥0 // 0 < t} => canonicalZ f t.1), rankedNormalizedMarks f))
      (((stableLocalLaw 2 : Measure DLoc).map
        (fun f (t : {t : ℝ≥0 // 0 < t}) => canonicalZ f t.1)).prod
        (Measure.infinitePi (fun _ : ℕ => (excursionLaw : Measure C(I, ℝ)))))
      (stableLocalLaw 2 : Measure DLoc) := by
  let d (g : Ground) (t : {t : ℝ≥0 // 0 < t}) :=
    (1 : ℝ) / (1 + (decodedPassage g (NNReal.sqrt 2 * t.1) : ℝ))
  have hd : Measurable d := by
    apply Measurable.of_eval
    intro t
    have h := measurable_decodedPassage_at (NNReal.sqrt 2 * t.1)
    exact measurable_const.div (measurable_const.add h.coe_nnreal_real)
  apply rankedNormalizedMarks_hasLaw_of_decoder _ d hd
  filter_upwards [ae_goodGroundPath, ae_groundCodeMod_eq] with f hf hg
  funext t
  simp only [d, hg, decodedPassage_groundCode hf, canonicalZ, canonicalS]

end AdditiveCoalescentCoupling
