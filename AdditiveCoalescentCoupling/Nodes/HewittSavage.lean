module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Hewitt–Savage zero–one law for iid sequences (L3)

For an iid sequence `w : ℕ → I` with product law `U = Measure.infinitePi (fun _ => μ)`, any
measurable event that is invariant under finitely supported permutations of the coordinates has
`U`-measure zero or one. Consequently, any measurable function `f` of an iid sequence that is
invariant under finitely supported permutations is almost surely constant for two independent
copies.

The proof approximates an invariant measurable event by a finite-coordinate cylinder and swaps two
disjoint blocks of coordinates, so that the translated cylinder is independent of the original
one while having the same measure.

In the application to Theorem 1.1, `w : ℕ → I` is the iid sequence of positive-label probes (the
root label zero is deterministic and is not a coordinate of `w`), so finite permutations of the
positive labels act on `w` by precomposition on all coordinates.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff

namespace AdditiveCoalescentCoupling

/-! ### Block swap and invariance of the product law -/

/-- Swap the two blocks `{0, …, N - 1}` and `{N, …, 2N - 1}` of `ℕ` and fix all other
coordinates. This map is an involution. -/
private def blockSwap (N n : ℕ) : ℕ :=
  if n < N then n + N else if n < 2 * N then n - N else n

private lemma blockSwap_involutive (N : ℕ) : Function.Involutive (blockSwap N) := by
  intro n
  by_cases h1 : n < N
  · have hnot : ¬ (n + N < N) := by omega
    have hlt : n + N < 2 * N := by omega
    have hsub : n + N - N = n := by omega
    simp [blockSwap, h1, hnot, hlt, hsub]
  · by_cases h2 : n < 2 * N
    · have hlt : n - N < N := by omega
      have hadd : n - N + N = n := by omega
      simp [blockSwap, h1, h2, hlt, hadd]
    · simp [blockSwap, h1, h2]

/-- The block swap as a permutation of `ℕ`. -/
private noncomputable def blockSwapPerm (N : ℕ) : Equiv.Perm ℕ :=
  (blockSwap_involutive N).toPerm (blockSwap N)

private lemma blockSwapPerm_apply (N n : ℕ) :
    blockSwapPerm N n = blockSwap N n := rfl

private lemma blockSwapPerm_lt (N : ℕ) {n : ℕ} (hn : n < N) :
    blockSwapPerm N n = n + N := by
  simp [blockSwapPerm_apply, blockSwap, hn]

private lemma blockSwapPerm_finSupport (N : ℕ) :
    ∃ M, ∀ n ≥ M, blockSwapPerm N n = n := by
  refine ⟨2 * N, fun n hn => ?_⟩
  have h1 : ¬ (n < N) := by omega
  have h2 : ¬ (n < 2 * N) := by omega
  simp [blockSwapPerm_apply, blockSwap, h1, h2]

/-- Precomposition by any injective self-map of `ℕ` preserves the iid product law. -/
private lemma map_comp_infinitePi_of_injective
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun w : ℕ → I => w ∘ f) =
      Measure.infinitePi (fun _ : ℕ => μ) := by
  simpa [Function.comp_def] using
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) hf)

/-- Precomposition by a permutation preserves the measure of every measurable set. -/
private lemma measure_preimage_comp_perm
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (σ : Equiv.Perm ℕ) {B : Set (ℕ → I)} (hB : MeasurableSet B) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {w : ℕ → I | w ∘ σ ∈ B} =
      (Measure.infinitePi (fun _ : ℕ => μ)) B := by
  have hmeas : Measurable (fun w : ℕ → I => w ∘ σ) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ i))
  calc
    (Measure.infinitePi (fun _ : ℕ => μ)) {w : ℕ → I | w ∘ σ ∈ B}
        = (Measure.infinitePi (fun _ : ℕ => μ))
            ((fun w : ℕ → I => w ∘ σ) ⁻¹' B) := rfl
    _ = ((Measure.infinitePi (fun _ : ℕ => μ)).map (fun w : ℕ → I => w ∘ σ)) B :=
          (Measure.map_apply hmeas hB).symm
    _ = (Measure.infinitePi (fun _ : ℕ => μ)) B := by
          rw [map_comp_infinitePi_of_injective μ σ.injective]

/-! ### Independence of cylinders on disjoint coordinates -/

private lemma measure_inter_eq_mul_of_disjoint_cylinder
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    {s t : Finset ℕ} (hst : Disjoint s t)
    {S : Set (∀ _ : s, I)} (hS : MeasurableSet S)
    {T : Set (∀ _ : t, I)} (hT : MeasurableSet T) :
    (Measure.infinitePi (fun _ : ℕ => μ)) (cylinder s S ∩ cylinder t T) =
      (Measure.infinitePi (fun _ : ℕ => μ)) (cylinder s S) *
        (Measure.infinitePi (fun _ : ℕ => μ)) (cylinder t T) := by
  set U : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => μ)
  change U (cylinder s S ∩ cylinder t T) = U (cylinder s S) * U (cylinder t T)
  have hIndep : iIndepFun (fun i (w : ℕ → I) => w i)
      (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ (x : I) => x)
      (fun _ => measurable_id)
  have h := (hIndep.indepFun_finset s t hst
    (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul S T hS hT
  change U ((fun w : ℕ → I => fun i : s => w i) ⁻¹' S ∩
      (fun w : ℕ → I => fun i : t => w i) ⁻¹' T) =
    U ((fun w : ℕ → I => fun i : s => w i) ⁻¹' S) *
      U ((fun w : ℕ → I => fun i : t => w i) ⁻¹' T)
  exact h

/-! ### Zero–one law for invariant events -/

/-- The bound `|U(A) - U(A)^2| ≤ 4 U(A ∆ C)` for an invariant event `A` and a measurable
cylinder `C`. -/
private lemma abs_measureReal_sub_sq_le_of_cylinder
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (A : Set (ℕ → I)) (hA : MeasurableSet A)
    (hInv : ∀ σ : Equiv.Perm ℕ, (∃ N, ∀ n ≥ N, σ n = n) →
      ∀ w : ℕ → I, w ∈ A ↔ w ∘ σ ∈ A)
    {C : Set (ℕ → I)} (hC : C ∈ measurableCylinders (fun _ : ℕ => I)) :
    |(Measure.infinitePi (fun _ : ℕ => μ)).real A -
        ((Measure.infinitePi (fun _ : ℕ => μ)).real A) ^ 2| ≤
      4 * (Measure.infinitePi (fun _ : ℕ => μ)).real (A ∆ C) := by
  set U : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => μ)
  let s : Finset ℕ := measurableCylinders.finset hC
  let S : Set (∀ i : s, I) := measurableCylinders.set hC
  have hCeq : C = cylinder s S := measurableCylinders.eq_cylinder hC
  have hS : MeasurableSet S := measurableCylinders.measurableSet hC
  have hCmeas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
  let N : ℕ := s.sup id + 1
  have hsN : ∀ i ∈ s, i < N := by
    intro i hi
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
    omega
  let σ : Equiv.Perm ℕ := blockSwapPerm N
  have hσfin : ∃ M, ∀ n ≥ M, σ n = n := blockSwapPerm_finSupport N
  have hAinv : ∀ w : ℕ → I, w ∈ A ↔ w ∘ σ ∈ A := hInv σ hσfin
  let C' : Set (ℕ → I) := {w | w ∘ σ ∈ C}
  have hσmeas : Measurable (fun w : ℕ → I => w ∘ σ) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ i))
  have hC'meas : MeasurableSet C' := hCmeas.preimage hσmeas
  have hC'measure : U C' = U C := measure_preimage_comp_perm μ σ hCmeas
  have hACmeasure : U (C' ∆ A) = U (A ∆ C) := by
    have hpre : C' ∆ A = {w : ℕ → I | w ∘ σ ∈ C ∆ A} := by
      ext w
      simp only [C', Set.mem_symmDiff, Set.mem_ofPred_eq]
      rw [hAinv w]
    rw [hpre, measure_preimage_comp_perm μ σ (hCmeas.symmDiff hA), symmDiff_comm]
  -- The two cylinders depend on disjoint finite sets of coordinates.
  have hdisj : Disjoint s (s.image σ) := by
    rw [Finset.disjoint_left]
    intro i hi hmem
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    have hiN : i < N := hsN i hi
    have hjN : j < N := hsN j hj
    have hσj : σ j = j + N := blockSwapPerm_lt N hjN
    omega
  let e : s → s.image σ := fun i =>
    ⟨σ i.1, Finset.mem_image_of_mem σ i.2⟩
  let Φ : (∀ j : s.image σ, I) → (∀ i : s, I) := fun f i => f (e i)
  have hΦmeas : Measurable Φ :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))
  let T : Set (∀ j : s.image σ, I) := Φ ⁻¹' S
  have hT : MeasurableSet T := hΦmeas hS
  have hC'eq : C' = cylinder (s.image σ) T := by
    ext w
    simp only [C', hCeq, cylinder, Set.mem_preimage, T, Φ, e, Finset.restrict,
      Function.comp_def]
    rfl
  have hIndep : U (C ∩ C') = U C * U C' := by
    rw [hCeq, hC'eq]
    exact measure_inter_eq_mul_of_disjoint_cylinder μ hdisj hS hT
  -- Real-valued bounds.
  have h1 : |U.real A - U.real C| ≤ U.real (A ∆ C) :=
    abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hCmeas.nullMeasurableSet
  have h2 : |U.real C - U.real A| ≤ U.real (A ∆ C) := by
    simpa [symmDiff_comm] using
      (abs_measureReal_sub_le_measureReal_symmDiff hCmeas.nullMeasurableSet hA.nullMeasurableSet)
  have h3 : |U.real A - U.real (C ∩ C')| ≤ 2 * U.real (A ∆ C) := by
    have hsub : A ∆ (C ∩ C') ⊆ (A ∆ C) ∪ (A ∆ C') := by
      intro w hw
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_inter_iff] at hw ⊢
      tauto
    have hle : U.real (A ∆ (C ∩ C')) ≤ U.real ((A ∆ C) ∪ (A ∆ C')) :=
      measureReal_mono hsub (by finiteness)
    have hunion : U.real ((A ∆ C) ∪ (A ∆ C')) ≤
        U.real (A ∆ C) + U.real (A ∆ C') :=
      measureReal_union_le _ _
    have hC'A : U.real (A ∆ C') = U.real (A ∆ C) := by
      change (U (A ∆ C')).toReal = (U (A ∆ C)).toReal
      rw [symmDiff_comm A C', hACmeasure]
    calc
      |U.real A - U.real (C ∩ C')|
          ≤ U.real (A ∆ (C ∩ C')) :=
            abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
              (hCmeas.inter hC'meas).nullMeasurableSet
      _ ≤ U.real ((A ∆ C) ∪ (A ∆ C')) := hle
      _ ≤ U.real (A ∆ C) + U.real (A ∆ C') := hunion
      _ = 2 * U.real (A ∆ C) := by rw [hC'A]; ring
  have hsq : U.real (C ∩ C') = (U.real C) ^ 2 := by
    change (U (C ∩ C')).toReal = ((U C).toReal) ^ 2
    rw [hIndep, hC'measure, ENNReal.toReal_mul]
    ring
  have hC_le : U.real C ≤ 1 := measureReal_le_one
  have hA_le : U.real A ≤ 1 := measureReal_le_one
  have hC_nonneg : 0 ≤ U.real C := measureReal_nonneg
  have hA_nonneg : 0 ≤ U.real A := measureReal_nonneg
  have h4 : |(U.real C) ^ 2 - (U.real A) ^ 2| ≤ 2 * U.real (A ∆ C) := by
    have hfactor : |(U.real C) ^ 2 - (U.real A) ^ 2| =
        |U.real C - U.real A| * |U.real C + U.real A| := by
      rw [← abs_mul]
      ring_nf
    rw [hfactor]
    have hsum : |U.real C + U.real A| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hmul := mul_le_mul h2 hsum (abs_nonneg _) (measureReal_nonneg)
    nlinarith
  calc
    |U.real A - (U.real A) ^ 2|
        ≤ |U.real A - U.real (C ∩ C')| + |U.real (C ∩ C') - (U.real A) ^ 2| :=
          abs_sub_le _ _ _
    _ = |U.real A - U.real (C ∩ C')| + |(U.real C) ^ 2 - (U.real A) ^ 2| := by
          rw [hsq]
    _ ≤ 2 * U.real (A ∆ C) + 2 * U.real (A ∆ C) := add_le_add h3 h4
    _ = 4 * U.real (A ∆ C) := by ring

/-- Hewitt–Savage zero–one law for measurable events invariant under finitely supported
permutations of the coordinates of an iid sequence. -/
theorem measure_event_eq_zero_or_one_of_fin_support_perm
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (A : Set (ℕ → I)) (hA : MeasurableSet A)
    (hInv : ∀ σ : Equiv.Perm ℕ, (∃ N, ∀ n ≥ N, σ n = n) →
      ∀ w : ℕ → I, w ∈ A ↔ w ∘ σ ∈ A) :
    (Measure.infinitePi (fun _ : ℕ => μ)) A = 0 ∨
      (Measure.infinitePi (fun _ : ℕ => μ)) A = 1 := by
  set U : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => μ)
  have hcycl : ∀ C ∈ measurableCylinders (fun _ : ℕ => I),
      |U.real A - (U.real A) ^ 2| ≤ 4 * U.real (A ∆ C) :=
    fun C hC => abs_measureReal_sub_sq_le_of_cylinder μ A hA hInv hC
  have hfix : U.real A = (U.real A) ^ 2 := by
    by_contra hne
    have hpos : 0 < |U.real A - (U.real A) ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := |U.real A - (U.real A) ^ 2| / 8
    have hε : 0 < ε := by positivity
    -- Approximate `A` by a measurable cylinder.
    have hring : IsSetRing (measurableCylinders (fun _ : ℕ => I)) :=
      isSetRing_measurableCylinders
    have hcover : ∃ D : Set (Set (ℕ → I)), D.Countable ∧
        D ⊆ measurableCylinders (fun _ : ℕ => I) ∧ U (⋃₀ D)ᶜ = 0 := by
      refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
      · intro D hD
        rw [Set.mem_singleton_iff.mp hD]
        exact univ_mem_measurableCylinders _
      · simp
    have hgen : (MeasurableSpace.pi : MeasurableSpace (ℕ → I)) =
        MeasurableSpace.generateFrom (measurableCylinders (fun _ : ℕ => I)) :=
      generateFrom_measurableCylinders.symm
    obtain ⟨C, hC, hCA⟩ :=
      exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := U)
        hring hcover hgen hA (ENNReal.ofReal_pos.mpr hε)
    have hCAreal : U.real (C ∆ A) < ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt (by finiteness)).mp hCA
    have hCAreal' : U.real (A ∆ C) < ε := by
      simpa [symmDiff_comm] using hCAreal
    have hbound := hcycl C hC
    have hbound' : |U.real A - (U.real A) ^ 2| < 4 * ε := by
      calc
        |U.real A - (U.real A) ^ 2| ≤ 4 * U.real (A ∆ C) := hbound
        _ < 4 * ε := by gcongr
    have : |U.real A - (U.real A) ^ 2| < |U.real A - (U.real A) ^ 2| / 2 := by
      calc
        |U.real A - (U.real A) ^ 2| < 4 * ε := hbound'
        _ = |U.real A - (U.real A) ^ 2| / 2 := by
              simp [ε]
              ring
    linarith
  have hprod : U.real A * (1 - U.real A) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hprod with h0 | h1
  · left
    have h : U.real A = 0 := h0
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (by finiteness)
  · right
    have h : U.real A = 1 := by linarith
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at h
    exact h

/-! ### Zero–one law for functions of an iid sequence -/

/-- Hewitt–Savage zero–one law for real-valued measurable functions of an iid sequence that
are invariant under finitely supported permutations. -/
theorem ae_eq_real_of_fin_support_perm
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (g : (ℕ → I) → ℝ) (hg : Measurable g)
    (hInv : ∀ σ : Equiv.Perm ℕ, (∃ N, ∀ n ≥ N, σ n = n) →
      ∀ w : ℕ → I, g (w ∘ σ) = g w) :
    ∀ᵐ p ∂((Measure.infinitePi (fun _ : ℕ => μ)).prod
      (Measure.infinitePi (fun _ : ℕ => μ))), g p.1 = g p.2 := by
  set U : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => μ)
  have hzero_one : ∀ q : ℚ, U {w | (q : ℝ) < g w} = 0 ∨ U {w | (q : ℝ) < g w} = 1 := by
    intro q
    apply measure_event_eq_zero_or_one_of_fin_support_perm μ
    · exact hg measurableSet_Ioi
    · intro σ hσ w
      simp only [Set.mem_ofPred_eq]
      rw [hInv σ hσ w]
  have hae : ∀ q : ℚ, ∀ᵐ p ∂(U.prod U),
      ((q : ℝ) < g p.1 ↔ (q : ℝ) < g p.2) := by
    intro q
    let A : Set (ℕ → I) := {w | (q : ℝ) < g w}
    have hAmeas : MeasurableSet A := hg measurableSet_Ioi
    have hA_zero_one : U A = 0 ∨ U A = 1 := hzero_one q
    let B : Set ((ℕ → I) × (ℕ → I)) := {p | p.1 ∈ A ↔ p.2 ∈ A}
    have hBmeas : MeasurableSet B := by
      have h : MeasurableSet {p : (ℕ → I) × (ℕ → I) | p.1 ∈ A ∧ p.2 ∈ A} :=
        (hAmeas.preimage measurable_fst).inter (hAmeas.preimage measurable_snd)
      have h' : MeasurableSet {p : (ℕ → I) × (ℕ → I) | p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ} :=
        (hAmeas.compl.preimage measurable_fst).inter
          (hAmeas.compl.preimage measurable_snd)
      have hEq : B = {p : (ℕ → I) × (ℕ → I) | p.1 ∈ A ∧ p.2 ∈ A} ∪
          {p : (ℕ → I) × (ℕ → I) | p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ} := by
        ext p
        simp only [B, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
        tauto
      rw [hEq]
      exact h.union h'
    have hBone : (U.prod U) B = 1 := by
      have hEq : B = (A ×ˢ A) ∪ (Aᶜ ×ˢ Aᶜ) := by
        ext p
        simp [B, Set.mem_prod]
        tauto
      have hdisj : Disjoint (A ×ˢ A) (Aᶜ ×ˢ Aᶜ) := by
        rw [Set.disjoint_left]
        intro p hp1 hp2
        simp only [Set.mem_prod, Set.mem_compl_iff] at hp1 hp2
        exact hp2.1 hp1.1
      have hAc_meas : MeasurableSet Aᶜ := hAmeas.compl
      rw [hEq, measure_union hdisj (hAc_meas.prod hAc_meas),
        Measure.prod_prod, Measure.prod_prod]
      rcases hA_zero_one with h0 | h1
      · have hAc : U Aᶜ = 1 := by
          rw [measure_compl hAmeas (by finiteness), h0, tsub_zero, measure_univ]
        rw [h0, hAc]
        simp
      · have hAc : U Aᶜ = 0 := by
          rw [measure_compl hAmeas (by finiteness), h1, measure_univ, tsub_self]
        rw [h1, hAc]
        simp
    have hcompl : (U.prod U) Bᶜ = 0 := by
      rw [measure_compl hBmeas (by finiteness), hBone, measure_univ, tsub_self]
    rw [ae_iff]
    exact hcompl
  filter_upwards [MeasureTheory.ae_all_iff.mpr hae] with p hp
  refine le_antisymm ?_ ?_
  · by_contra hle
    have hlt : g p.2 < g p.1 := not_le.mp hle
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have := (hp q).mp hq2
    linarith
  · by_contra hle
    have hlt : g p.1 < g p.2 := not_le.mp hle
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have := (hp q).mpr hq2
    linarith

/-- Hewitt–Savage zero–one law for measurable functions of an iid sequence with values in a
space admitting a measurable embedding into `ℝ`, invariant under finitely supported permutations
of the coordinates. -/
theorem ae_eq_of_fin_support_perm_of_measurableEmbedding
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    {E : Type*} [MeasurableSpace E] {J : E → ℝ} (hJ : MeasurableEmbedding J)
    (f : (ℕ → I) → E) (hf : Measurable f)
    (hInv : ∀ σ : Equiv.Perm ℕ, (∃ N, ∀ n ≥ N, σ n = n) →
      ∀ w : ℕ → I, f (w ∘ σ) = f w) :
    ∀ᵐ p ∂((Measure.infinitePi (fun _ : ℕ => μ)).prod
      (Measure.infinitePi (fun _ : ℕ => μ))), f p.1 = f p.2 := by
  have hgmeas : Measurable (fun w : ℕ → I => J (f w)) := hJ.measurable.comp hf
  have hginv : ∀ σ : Equiv.Perm ℕ, (∃ N, ∀ n ≥ N, σ n = n) →
      ∀ w : ℕ → I, (fun w => J (f w)) (w ∘ σ) = (fun w => J (f w)) w := by
    intro σ hσ w
    simp only
    rw [hInv σ hσ w]
  have hae := ae_eq_real_of_fin_support_perm μ
    (fun w : ℕ → I => J (f w)) hgmeas hginv
  filter_upwards [hae] with p hp
  exact hJ.injective hp

/-- Hewitt–Savage zero–one law for measurable functions of an iid sequence with values in a
standard Borel space, invariant under finitely supported permutations of the coordinates. -/
theorem ae_eq_of_fin_support_perm
    {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (f : (ℕ → I) → E) (hf : Measurable f)
    (hInv : ∀ σ : Equiv.Perm ℕ, (∃ N, ∀ n ≥ N, σ n = n) →
      ∀ w : ℕ → I, f (w ∘ σ) = f w) :
    ∀ᵐ p ∂((Measure.infinitePi (fun _ : ℕ => μ)).prod
      (Measure.infinitePi (fun _ : ℕ => μ))), f p.1 = f p.2 :=
  ae_eq_of_fin_support_perm_of_measurableEmbedding μ
    (measurableEmbedding_embeddingReal E) f hf hInv

end AdditiveCoalescentCoupling
