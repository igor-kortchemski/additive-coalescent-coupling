module

public import AdditiveCoalescentCoupling.Nodes.ArcEvent
public import AdditiveCoalescentCoupling.Nodes.BridgeData
public import AdditiveCoalescentCoupling.Nodes.CutTreeGeometry
public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Cut-tree tails, uniform tail bounds and small cut distance (Node B6D1)

Deterministic consequences of the bridge data `BridgeData` and the arc event `ArcGood`:
distance formulas on the concrete cut-tree carrier (D1), tail-mass positivity, antitonicity
and convergence (D2), the tail Lipschitz bound (D3), uniformity over all labels (D4), and
small cut distance of points that are still together (D5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

/-! ## Tail and prefix masses -/

section TailMasses

variable (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)

/-- The tail mass of the component of label `i` after time `t`. -/
noncomputable def tailMass (i : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Ici t, brownianCutMass f u p i s

/-- The mass of the component of label `i` up to time `t`. -/
noncomputable def prefixMass (i : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Ico 0 t, brownianCutMass f u p i s

end TailMasses

/-! ## D1: distance formulas on the concrete carrier -/

section DistanceFormulas

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "M" => brownianCutMass f u p
local notation "S" => RealTree.segment

/-- D1: the root-to-label distance is the integral of the component mass. -/
theorem dist_root_cutLabel (h : BridgeData f u p) (i : ℕ) :
    dist r (L i) = ∫ s in Ici 0, M i s := by
  rw [dist_cutTreeRoot_cutLabel f u p h.valid i]
  rfl

/-- D1: the cut distance between two labels is the integral of the sum of their component
masses over the separation domain. -/
theorem dist_cutLabel_eq_integral (h : BridgeData f u p) (i j : ℕ) :
    dist (L i) (L j) =
      ∫ s in {s : ℝ | 0 ≤ s ∧ separation f u p i j ≤ ENNReal.ofReal s},
        M i s + M j s := by
  rw [dist_cutLabel f u p h.valid i j]
  rfl

/-- D1: at the first hit time of the arc between two labels, the cut distance is the sum of
the two tail masses. -/
theorem dist_cutLabel_of_firstHit (h : BridgeData f u p)
    {i j : ℕ} {a : ℝ} (ha : FirstHit f u p (S (U i) (U j)) a) :
    dist (L i) (L j) = tailMass f u p i a + tailMass f u p j a := by
  have hset : {s : ℝ | 0 ≤ s ∧ separation f u p i j ≤ ENNReal.ofReal s} = Ici a := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hs, hsep⟩
      exact (ha.2 s).mp ((arc_hits_iff f u p h.first_sep i j hs).mpr hsep)
    · intro has
      have hs : 0 ≤ s := ha.1.trans has
      exact ⟨hs, (arc_hits_iff f u p h.first_sep i j hs).mp ((ha.2 s).mpr has)⟩
  rw [dist_cutLabel_eq_integral h i j, hset, integral_add]
  · rfl
  · exact (h.integrable i).mono_set (Ici_subset_Ici.2 ha.1)
  · exact (h.integrable j).mono_set (Ici_subset_Ici.2 ha.1)

/-- D1: the height of the meet of two labels at their first hit time is the prefix mass. -/
theorem meet_height_of_firstHit (h : BridgeData f u p)
    {i j : ℕ} {a : ℝ} (ha : FirstHit f u p (S (U i) (U j)) a) :
    dist r (meet r (L i) (L j)) = prefixMass f u p i a := by
  have hsplit : ∀ k : ℕ, ∫ s in Ici 0, M k s =
      prefixMass f u p k a + tailMass f u p k a := by
    intro k
    have hI : Ici (0 : ℝ) = Ico 0 a ∪ Ici a := by
      ext s
      simp only [mem_Ici, mem_union, mem_Ico]
      constructor
      · intro hs
        by_cases hsa : s < a
        · exact Or.inl ⟨hs, hsa⟩
        · exact Or.inr (le_of_not_gt hsa)
      · rintro (⟨hs, _⟩ | hs)
        · exact hs
        · exact ha.1.trans hs
    have hint : IntegrableOn (M k) (Ici 0) volume := h.integrable k
    have hIco : IntegrableOn (M k) (Ico 0 a) volume :=
      hint.mono_set fun s hs => hs.1
    have hIci : IntegrableOn (M k) (Ici a) volume :=
      hint.mono_set (Ici_subset_Ici.2 ha.1)
    have hdisj : Disjoint (Ico (0 : ℝ) a) (Ici a) := by
      rw [Set.disjoint_left]
      intro s hs hIs
      exact not_lt_of_ge hIs hs.2
    rw [hI, setIntegral_union hdisj measurableSet_Ici hIco hIci]
    rfl
  have hprefix : prefixMass f u p i a = prefixMass f u p j a := by
    unfold prefixMass
    apply setIntegral_congr_fun measurableSet_Ico
    intro s hs
    rcases hs with ⟨hs0, hsa⟩
    have hlt : ENNReal.ofReal s < separation f u p i j := by
      by_contra hnot
      have hle : separation f u p i j ≤ ENNReal.ofReal s := le_of_not_gt hnot
      have hne : (S (U i) (U j) ∩ K s).Nonempty :=
        (arc_hits_iff f u p h.first_sep i j hs0).mpr hle
      exact (not_le_of_gt hsa) ((ha.2 s).mp hne)
    exact BGW.Fragmentation.fullComponentMass_eq_of_lt_firstSeparation
      (Coding.mass (codedExcursion f)).toFiniteMeasure hs0 hlt
  have hdi := dist_root_cutLabel h i
  have hdj := dist_root_cutLabel h j
  have hdij := dist_cutLabel_of_firstHit h ha
  have hsi := hsplit i
  have hsj := hsplit j
  have hmh := meet_height h.tree r (L i) (L j)
  rw [hdi, hdj] at hmh
  rw [hsi, hsj, hprefix, hdij] at hmh
  linarith

end DistanceFormulas

/-! ## D2: pointwise tail convergence -/

section PointwiseTails

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "M" => brownianCutMass f u p

/-- D2: each tail mass is nonnegative. -/
theorem tailMass_nonneg (i : ℕ) (t : ℝ) :
    0 ≤ tailMass f u p i t := by
  unfold tailMass
  apply setIntegral_nonneg measurableSet_Ici
  intro s _
  exact measureReal_nonneg

/-- D2: each tail mass is antitone on `[0, ∞)`. -/
theorem tailMass_anti (h : BridgeData f u p) (i : ℕ) :
    AntitoneOn (tailMass f u p i) (Ici 0) := by
  intro s hs t _ht hst
  apply setIntegral_mono_set
  · exact (h.integrable i).mono_set (Ici_subset_Ici.2 hs)
  · exact Eventually.of_forall fun x => measureReal_nonneg
  · exact Eventually.of_forall fun x hx => hst.trans hx

/-- D2: each tail mass tends to `0` as time tends to infinity. -/
theorem tailMass_tendsto_zero (h : BridgeData f u p) (i : ℕ) :
    Tendsto (fun n : ℕ => tailMass f u p i n) atTop (𝓝 0) := by
  have hfi : IntegrableOn (M i) (Ici 0) volume := h.integrable i
  have hIco := MeasureTheory.tendsto_integral_Ico_integral_Ici
    (b := (0 : ℝ)) (f := M i) (μ := volume)
    (a := fun n : ℕ => (n : ℝ)) hfi (tendsto_natCast_atTop_atTop (R := ℝ))
  have htail : ∀ n : ℕ, tailMass f u p i n =
      (∫ s in Ici (0 : ℝ), M i s) - ∫ s in Ico (0 : ℝ) (n : ℝ), M i s := by
    intro n
    have hsub := intervalIntegral.integral_Ici_sub_Ici
      (f := M i) (μ := volume) (a := (0 : ℝ)) (b := (n : ℝ))
      hfi (Nat.cast_nonneg n)
    unfold tailMass
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (∫ s in Ici (0 : ℝ), M i s) - ∫ s in Ico (0 : ℝ) (n : ℝ), M i s) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => ∫ s in Ici (0 : ℝ), M i s) atTop
        (𝓝 (∫ s in Ici (0 : ℝ), M i s)) := tendsto_const_nhds
    have h := hconst.sub hIco
    simpa using h
  exact hlim.congr fun n => (htail n).symm

end PointwiseTails

/-! ## D3: the tail Lipschitz bound -/

section TailLipschitz

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "M" => brownianCutMass f u p
local notation "S" => RealTree.segment

/-- D3: the difference of two tail masses at a common time is bounded by the cut distance
between the labels. -/
theorem tailMass_le_tailMass_add_dist (h : BridgeData f u p) (ha : ArcGood f u p)
    (i j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    tailMass f u p i t ≤ tailMass f u p j t + dist (L i) (L j) := by
  by_cases hij : U i = U j
  · have hmass : M i = M j := by
      funext s
      simp only [brownianCutMass, hij]
    have htail : tailMass f u p i t = tailMass f u p j t := by
      simp only [tailMass, hmass]
    rw [htail]
    linarith [dist_nonneg (x := L i) (y := L j)]
  · obtain ⟨n, c, hcOpen, hcK⟩ :=
      ha.hit i j (U i) (U j) (RealTree.left_mem_segment _ _)
        (RealTree.right_mem_segment _ _) hij
    have hcseg : c ∈ S (U i) (U j) := (RealTree.mem_openSegment_iff.mp hcOpen).1
    obtain ⟨a, hfirst, _⟩ := exists_firstHit_of_subset f u p i j
      (ha.finite i j) (subset_refl _) ⟨n, c, hcseg, hcK⟩
    have hdist := dist_cutLabel_of_firstHit h hfirst
    have hM_eq : ∀ s ∈ Ico t a, M i s = M j s := by
      intro s hs
      rcases hs with ⟨hst, hsa⟩
      have hs0 : 0 ≤ s := ht.trans hst
      have hlt : ENNReal.ofReal s < separation f u p i j := by
        by_contra hnot
        have hle : separation f u p i j ≤ ENNReal.ofReal s := le_of_not_gt hnot
        have hne : (S (U i) (U j) ∩ K s).Nonempty :=
          (arc_hits_iff f u p h.first_sep i j hs0).mpr hle
        exact (not_le_of_gt hsa) ((hfirst.2 s).mp hne)
      exact BGW.Fragmentation.fullComponentMass_eq_of_lt_firstSeparation
        (Coding.mass (codedExcursion f)).toFiniteMeasure hs0 hlt
    rcases le_total a t with hat | hta_ge
    · have hti : tailMass f u p i t ≤ tailMass f u p i a :=
        tailMass_anti h i hfirst.1 ht hat
      have hja : 0 ≤ tailMass f u p j a := tailMass_nonneg j a
      have hjt : 0 ≤ tailMass f u p j t := tailMass_nonneg j t
      linarith
    · have hta : t ≤ a := hta_ge
      have hsplit : ∀ k : ℕ, tailMass f u p k t =
          (∫ s in Ico t a, M k s) + tailMass f u p k a := by
        intro k
        have hsub := intervalIntegral.integral_Ici_sub_Ici
          (f := M k) (μ := volume) (a := t) (b := a)
          ((h.integrable k).mono_set (Ici_subset_Ici.2 ht)) hta
        unfold tailMass
        linarith
      have hint_eq : (∫ s in Ico t a, M i s) = ∫ s in Ico t a, M j s :=
        setIntegral_congr_fun measurableSet_Ico hM_eq
      have hja : 0 ≤ tailMass f u p j a := tailMass_nonneg j a
      rw [hsplit i, hsplit j, hint_eq, hdist]
      linarith

end TailLipschitz

/-! ## D4: uniformity over all labels -/

section UniformTails

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "Y" => CutTreeCarrier f u p
local notation "L" => cutLabel f u p

/-- D4: for every positive `ε`, all tail masses are below `ε` for all sufficiently large
natural times, uniformly over all labels. -/
theorem uniform_tailMass (h : BridgeData f u p) (ha : ArcGood f u p) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ n ≥ N, ∀ i : ℕ, tailMass f u p i n < ε := by
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcover : (univ : Set Y) ⊆ ⋃ k : ℕ, Metric.ball (L (k + 1)) δ := by
    intro x _
    obtain ⟨k, hk⟩ := h.dense.exists_dist_lt x hδ
    exact mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr hk⟩
  obtain ⟨F, hF⟩ := h.compact.elim_finite_subcover
    (fun k : ℕ => Metric.ball (L (k + 1)) δ) (fun _ => Metric.isOpen_ball) hcover
  have hNk : ∀ k ∈ F, ∃ Nk : ℕ, ∀ n ≥ Nk, tailMass f u p (k + 1) (n : ℝ) < δ := by
    intro k _
    obtain ⟨Nk, hNk⟩ := Metric.tendsto_atTop.mp (tailMass_tendsto_zero h (k + 1)) δ hδ
    refine ⟨Nk, fun n hn => ?_⟩
    have hdist := hNk n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (tailMass_nonneg (f := f) (u := u) (p := p) (i := k + 1) (t := (n : ℝ)))]
      at hdist
  let bound : ℕ → ℕ := fun k => if hk : k ∈ F then (hNk k hk).choose else 0
  let N : ℕ := F.sup bound
  refine ⟨N, fun n hn i => ?_⟩
  have hmem := hF (mem_univ (L i))
  rw [mem_iUnion₂] at hmem
  obtain ⟨k, hkF, hik⟩ := hmem
  have hik' : dist (L i) (L (k + 1)) < δ := Metric.mem_ball.mp hik
  have hk_bound : bound k ≤ N := Finset.le_sup (f := bound) hkF
  have hbound_spec : ∀ m ≥ bound k, tailMass f u p (k + 1) (m : ℝ) < δ := by
    have hk_eq : bound k = (hNk k hkF).choose := by
      simp [bound, hkF]
    rw [hk_eq]
    exact (hNk k hkF).choose_spec
  have htail : tailMass f u p (k + 1) (n : ℝ) < δ := hbound_spec n (hk_bound.trans hn)
  have hle := tailMass_le_tailMass_add_dist h ha i (k + 1) (Nat.cast_nonneg n)
  have hδ' : δ + δ = 2 * ε / 3 := by
    dsimp [δ]
    ring
  have hlt : δ + δ < ε := by
    rw [hδ']
    linarith
  linarith

end UniformTails

/-! ## D5: small cut distance of points still together -/

section SmallCutDistance

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "M" => brownianCutMass f u p
local notation "S" => RealTree.segment

/-- D5: if two points survive together until time `t`, their cut distance is bounded by the sum
of their tail masses at `t`. -/
theorem dist_le_tails_of_disjoint (h : BridgeData f u p)
    {i j : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hd : Disjoint (S (U i) (U j)) (K t)) :
    dist (L i) (L j) ≤ tailMass f u p i t + tailMass f u p j t := by
  rw [dist_cutLabel_eq_integral h i j]
  have hsub : {s : ℝ | 0 ≤ s ∧ separation f u p i j ≤ ENNReal.ofReal s} ⊆ Ici t := by
    intro s hs
    rcases hs with ⟨hs0, hsep⟩
    by_contra hst
    have hlt : s < t := lt_of_not_ge hst
    have hne : (S (U i) (U j) ∩ K s).Nonempty :=
      (arc_hits_iff f u p h.first_sep i j hs0).mpr hsep
    obtain ⟨c, hcS, hcKs⟩ := hne
    exact Set.disjoint_left.mp hd hcS (cutSet_mono f u p (le_of_lt hlt) hcKs)
  have hnonneg : ∀ s, 0 ≤ M i s + M j s := fun _ =>
    add_nonneg measureReal_nonneg measureReal_nonneg
  have hInt : IntegrableOn (fun s => M i s + M j s) (Ici t) volume := by
    have hi : IntegrableOn (M i) (Ici t) volume :=
      (h.integrable i).mono_set (Ici_subset_Ici.2 ht)
    have hj : IntegrableOn (M j) (Ici t) volume :=
      (h.integrable j).mono_set (Ici_subset_Ici.2 ht)
    exact hi.add hj
  calc
    (∫ s in {s : ℝ | 0 ≤ s ∧ separation f u p i j ≤ ENNReal.ofReal s}, M i s + M j s)
        ≤ ∫ s in Ici t, M i s + M j s := by
          apply setIntegral_mono_set
          · exact hInt
          · exact Eventually.of_forall hnonneg
          · exact ae_of_all volume fun s hs => hsub hs
    _ = tailMass f u p i t + tailMass f u p j t := by
          rw [integral_add]
          · rfl
          · exact (h.integrable i).mono_set (Ici_subset_Ici.2 ht)
          · exact (h.integrable j).mono_set (Ici_subset_Ici.2 ht)

/-- D5: uniformly in both labels, if two points are still together at time `n`, their cut
distance is below `ε` for all sufficiently large `n`. -/
theorem uniform_dist_of_survival (h : BridgeData f u p) (ha : ArcGood f u p) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ i j : ℕ,
      Disjoint (S (U i) (U j)) (K n) →
        dist (L i) (L j) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_tailMass h ha (ε / 2) (by positivity)
  refine ⟨N, fun n hn i j hdisj => ?_⟩
  have ht : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hle := dist_le_tails_of_disjoint h ht hdisj
  have hi := hN n hn i
  have hj := hN n hn j
  linarith

end SmallCutDistance

end AdditiveCoalescentCoupling
