module

public import AdditiveCoalescentCoupling.Nodes.BrownianTools
public import AdditiveCoalescentCoupling.Nodes.Reflection
public import AdditiveCoalescentCoupling.Nodes.PitmanOneStep
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite-dimensional Pitman theorem (route of Lemma 3.16)

We prove the finite-dimensional distributional identity for the Pitman transform
`R t = B t + 2 M t` of the running minimum of Brownian motion under the index-two local law `Q`.

**Packaging.** A grid of `n` positive times is indexed by `s : Fin (n + 1) → ℝ≥0` with
`s 0 = 0` and `StrictMono s`; the positive grid times are `s 1, …, s n` (that is,
`s ∘ Fin.succ : Fin n → ℝ≥0`), and `gap s k = s (k + 1) - s k` for `k < n`. This convention
makes the `n = 0` case the empty vector with `M 0 = 0` and `uniformRadius 0 = dirac 0`. For
every measurable nonnegative test function `G`,

`∫⁻ f, G (fun i : Fin n => R (s i.succ) f) (M (s (Fin.last n)) f) ∂Q
  = ∫⁻ r, radialW (gap s) 0 r * (∫⁻ a, G r a ∂(uniformRadius (lastCoord r)))
      ∂(Measure.pi fun _ : Fin n => volume.restrict (Ioi 0))`.

The proof is by induction on `n`, using the pathwise update formulas for `(R, M)` across a
time shift, the conditional joint density of the future minimum and drawup, and the one-step
Pitman identity. We also record the regulator-free integral identity `pitman_finite_integral`
and the measure equality `map_pitman_finite_eq_radialW`, directly comparable with
`Radial.lump` at `Y0 = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory Real
open scoped NNReal ENNReal Topology

open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees.StandardBrownianExcursion

namespace AdditiveCoalescentCoupling.Pitman

/-! ## Grids and coordinate conventions -/

/-- The last coordinate of a finite vector, with value `0` for the empty vector. -/
def lastCoord : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, r => r (Fin.last _)

@[simp] lemma lastCoord_zero (r : Fin 0 → ℝ) : lastCoord r = 0 := rfl

@[simp] lemma lastCoord_succ {n : ℕ} (r : Fin (n + 1) → ℝ) :
    lastCoord r = r (Fin.last n) := rfl

/-- The gaps of a grid `s : Fin (n + 1) → ℝ≥0`, as a sequence indexed by `ℕ` (the values at
indices `≥ n` are irrelevant to `radialW` and set to `0`). -/
noncomputable def gap {n : ℕ} (s : Fin (n + 1) → ℝ≥0) : ℕ → ℝ :=
  fun k => if hk : k < n then
    ((s ⟨k + 1, Nat.succ_lt_succ hk⟩ : ℝ) - (s ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩ : ℝ))
  else 0

lemma gap_of_lt {n : ℕ} (s : Fin (n + 1) → ℝ≥0) {k : ℕ} (hk : k < n) :
    gap s k = (s ⟨k + 1, Nat.succ_lt_succ hk⟩ : ℝ) - (s ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩ : ℝ) := by
  simp [gap, hk]

lemma gap_pos {n : ℕ} {s : Fin (n + 1) → ℝ≥0} (hs : StrictMono s) {k : ℕ} (hk : k < n) :
    0 < gap s k := by
  rw [gap_of_lt s hk]
  have hlt : s ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩ < s ⟨k + 1, Nat.succ_lt_succ hk⟩ :=
    hs (by simp)
  exact sub_pos.mpr (by exact_mod_cast hlt)

/-! ## Pathwise update formulas across a shift -/

private lemma bddBelow_future_range (f : DLoc) (s t : ℝ≥0) :
    BddBelow (Set.range (fun u : Set.Iic t => f.1 (s + u))) := by
  apply (bddBelow_runningInf_range f (s + t)).mono
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨s + u, add_le_add le_rfl u.2⟩, rfl⟩

private lemma runningInfLoc_shift_eq (f : DLoc) (s t : ℝ≥0) :
    runningInfLoc (DLoc.shift s f) t =
      (⨅ u : Set.Iic t, f.1 (s + u)) - f.1 s := by
  let A : ℝ := ⨅ u : Set.Iic t, f.1 (s + u)
  have hA (u : Set.Iic t) : A ≤ f.1 (s + u) :=
    ciInf_le (bddBelow_future_range f s t) u
  apply le_antisymm
  · apply le_of_forall_gt
    intro a ha
    have ha' : A < a + f.1 s := by linarith
    obtain ⟨u, hu⟩ := (ciInf_lt_iff (bddBelow_future_range f s t)).mp ha'
    exact (ciInf_le (bddBelow_runningInf_range (DLoc.shift s f) t) u).trans_lt
      (by change f.1 (s + u) - f.1 s < a; linarith)
  · apply le_ciInf
    intro u
    exact sub_le_sub_right (hA u) (f.1 s)

private lemma runningInfLoc_add_eq_min (f : DLoc) (s t : ℝ≥0) :
    runningInfLoc f (s + t) =
      min (runningInfLoc f s) (f.1 s + runningInfLoc (DLoc.shift s f) t) := by
  let A : ℝ := ⨅ u : Set.Iic t, f.1 (s + u)
  have hA (u : Set.Iic t) : A ≤ f.1 (s + u) :=
    ciInf_le (bddBelow_future_range f s t) u
  have hshift : f.1 s + runningInfLoc (DLoc.shift s f) t = A := by
    rw [runningInfLoc_shift_eq]
    dsimp [A]
    ring
  rw [hshift]
  apply le_antisymm
  · apply le_min
    · exact runningInfLoc_antitone f (by simp)
    · apply le_ciInf
      intro u
      exact runningInfLoc_le_eval f (s + t) ⟨s + u, add_le_add le_rfl u.2⟩
  · apply le_ciInf
    intro v
    by_cases hvs : (v : ℝ≥0) ≤ s
    · exact (min_le_left _ _).trans (runningInfLoc_le_eval f s ⟨v, hvs⟩)
    · have hsv : s ≤ (v : ℝ≥0) := le_of_not_ge hvs
      let u : ℝ≥0 := (v : ℝ≥0) - s
      have hut : u ≤ t := by
        apply tsub_le_iff_right.mpr
        have hv : (v : ℝ≥0) ≤ s + t := v.2
        simpa only [add_comm t s] using hv
      have huv : s + u = (v : ℝ≥0) := add_tsub_cancel_of_le hsv
      rw [← huv]
      exact (min_le_right _ _).trans (hA ⟨u, hut⟩)

/-- The running minimum of `B` decomposes at a shift. -/
lemma M_add_eq_max (f : DLoc) (s t : ℝ≥0) :
    M (s + t) f = max (M s f) (M t (DLoc.shift s f) - B s f) := by
  have h := runningInfLoc_add_eq_min f s t
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [M, localTime, B]
  rw [h]
  have hc : 0 ≤ (Real.sqrt 2)⁻¹ := (inv_pos.mpr hsqrt).le
  have hmin : -(min (runningInfLoc f s) (f.1 s + runningInfLoc (DLoc.shift s f) t)) / Real.sqrt 2 =
      max (-runningInfLoc f s / Real.sqrt 2)
        (-(f.1 s + runningInfLoc (DLoc.shift s f) t) / Real.sqrt 2) := by
    rcases le_total (runningInfLoc f s) (f.1 s + runningInfLoc (DLoc.shift s f) t) with hle | hle
    · have hle' : -(f.1 s + runningInfLoc (DLoc.shift s f) t) / Real.sqrt 2 ≤
          -runningInfLoc f s / Real.sqrt 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hle) hc
      rw [min_eq_left hle, max_eq_left hle']
    · have hle' : -runningInfLoc f s / Real.sqrt 2 ≤
          -(f.1 s + runningInfLoc (DLoc.shift s f) t) / Real.sqrt 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hle) hc
      rw [min_eq_right hle, max_eq_right hle']
  rw [hmin]
  congr 1
  ring

/-- The Brownian increment after a shift. -/
lemma B_shift_eq (f : DLoc) (s t : ℝ≥0) :
    B t (DLoc.shift s f) = B (s + t) f - B s f := by
  simp only [B, DLoc.shift, Subtype.coe_mk, sub_div]

/-- The updated regulator is the shifted running minimum. -/
lemma M_add_eq_newRegulator (f : DLoc) (s t : ℝ≥0) :
    M (s + t) f = newRegulator (R s f) (M s f) (M t (DLoc.shift s f)) := by
  rw [M_add_eq_max]
  unfold newRegulator
  have hB : B s f = R s f - 2 * M s f := by
    rw [R]
    ring
  rw [hB]
  have h : M t (DLoc.shift s f) - (R s f - 2 * M s f) =
      M s f + (M t (DLoc.shift s f) - R s f + M s f) := by ring
  rw [h]
  rcases le_total (0 : ℝ) (M t (DLoc.shift s f) - R s f + M s f) with hx | hx
  · rw [max_eq_right (by linarith), max_eq_left hx]
  · rw [max_eq_left (by linarith), max_eq_right hx]
    ring

/-- A compact arithmetic form of `newRadius`. -/
lemma newRadius_eq (r a m d : ℝ) :
    newRadius r a m d = r + (d - m) + 2 * max (m - r + a) 0 := by
  unfold newRadius newRegulator
  have hx : r - a - m = -(m - r + a) := by ring
  rw [hx]
  rcases le_total (0 : ℝ) (m - r + a) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

/-- The updated radius is the shifted Pitman transform. -/
lemma R_add_eq_newRadius (f : DLoc) (s t : ℝ≥0) :
    R (s + t) f = newRadius (R s f) (M s f) (M t (DLoc.shift s f))
      (B t (DLoc.shift s f) + M t (DLoc.shift s f)) := by
  have hM := M_add_eq_newRegulator f s t
  have hBt : B (s + t) f = B s f + B t (DLoc.shift s f) := by
    linarith [B_shift_eq f s t]
  rw [R, hM, hBt, newRadius_eq, R]
  unfold newRegulator
  have harg : M t (DLoc.shift s f) - (B s f + 2 * M s f) + M s f =
      M t (DLoc.shift s f) - B s f - M s f := by ring
  rw [harg]
  ring


/-! ## Measurability of the shifted future pair -/

/-- The σ-algebra of the future Brownian increment process after time `s`. -/
@[instance_reducible]
private noncomputable def futureSigma (s : ℝ≥0) : MeasurableSpace DLoc :=
  MeasurableSpace.comap (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) inferInstance

private lemma futureSigma_le (s : ℝ≥0) : futureSigma s ≤ DLoc.instMeasurableSpace := by
  have hg_meas : Measurable (fun f : DLoc => fun u : ℝ≥0 => B (s + u) f - B s f) := by
    rw [measurable_pi_iff]
    intro u
    exact (measurable_B (s + u)).sub (measurable_B s)
  exact measurable_iff_comap_le.mp hg_meas

private lemma measurable_shift_eval_futureSigma (s : ℝ≥0) (u : ℝ≥0) :
    Measurable[futureSigma s] (fun f : DLoc => DLoc.eval u (DLoc.shift s f)) := by
  have hfun : (fun f : DLoc => DLoc.eval u (DLoc.shift s f)) =
      fun f => Real.sqrt 2 * (B (s + u) f - B s f) := by
    funext f
    simp only [DLoc.shift, DLoc.eval, B, Subtype.coe_mk]
    rw [← sub_div, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  rw [hfun]
  have hfuture : Measurable[futureSigma s]
      (fun f : DLoc => fun v : ℝ≥0 => B (s + v) f - B s f) :=
    comap_measurable _
  exact measurable_const.mul ((measurable_pi_apply u).comp hfuture)

private lemma measurable_shift_futureSigma (s : ℝ≥0) :
    Measurable[futureSigma s] (DLoc.shift s) := by
  rw [measurable_iff_comap_le]
  change (⨆ u : ℝ≥0, MeasurableSpace.comap (DLoc.eval u) inferInstance).comap (DLoc.shift s) ≤
    futureSigma s
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_shift_eval_futureSigma s u)

private lemma measurable_shift_M_futureSigma (s : ℝ≥0) (δ : ℝ≥0) :
    Measurable[futureSigma s] (fun f : DLoc => M δ (DLoc.shift s f)) :=
  (measurable_M δ).comp (measurable_shift_futureSigma s)

private lemma measurable_shift_B_futureSigma (s : ℝ≥0) (δ : ℝ≥0) :
    Measurable[futureSigma s] (fun f : DLoc => B δ (DLoc.shift s f)) :=
  (measurable_B δ).comp (measurable_shift_futureSigma s)

/-- The future pair `(M_δ ∘ shift_s, (B_δ + M_δ) ∘ shift_s)` is measurable for the future
`σ`-algebra. -/
private lemma measurable_futurePair_futureSigma (s δ : ℝ≥0) :
    Measurable[futureSigma s] (fun f : DLoc =>
      (M δ (DLoc.shift s f), B δ (DLoc.shift s f) + M δ (DLoc.shift s f))) :=
  (measurable_shift_M_futureSigma s δ).prodMk
    ((measurable_shift_B_futureSigma s δ).add (measurable_shift_M_futureSigma s δ))

/-- The future pair is globally measurable. -/
private lemma measurable_futurePair (s δ : ℝ≥0) :
    Measurable (fun f : DLoc =>
      (M δ (DLoc.shift s f), B δ (DLoc.shift s f) + M δ (DLoc.shift s f))) :=
  (measurable_futurePair_futureSigma s δ).mono (futureSigma_le s) le_rfl

/-- The law of the shifted future pair `(M_δ ∘ shift_s, (B_δ + M_δ) ∘ shift_s)`. -/
private lemma lintegral_futurePair_shift {s δ : ℝ≥0} (hδ : 0 < δ)
    {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ f, Φ (M δ (DLoc.shift s f), B δ (DLoc.shift s f) + M δ (DLoc.shift s f)) ∂Q)
      = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (δ : ℝ) (m + d)) * Φ (m, d) := by
  have h := lintegral_shift_joint_density (s := s) (h := δ) hδ
    (F := fun m d => Φ (m, d)) (hF := hΦ) (A := Set.univ) MeasurableSet.univ
  simpa only [setLIntegral_univ, Q_univ, one_mul] using h

/-- Conditional law of the future pair given the filtration at time `s`, in integrated form. -/
private lemma lintegral_indep_futurePair
    {s : ℝ≥0} {δ : ℝ≥0} (hδ : 0 < δ)
    {α : Type*} [MeasurableSpace α] {P : DLoc → α}
    (hP : Measurable[DLoc.filtration s] P)
    {Φ : α → ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    (∫⁻ f, Φ (P f) (M δ (DLoc.shift s f), B δ (DLoc.shift s f) + M δ (DLoc.shift s f)) ∂Q)
      = ∫⁻ f, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (δ : ℝ) (m + d)) * Φ (P f) (m, d)) ∂Q := by
  let Y : DLoc → ℝ × ℝ := fun f =>
    (M δ (DLoc.shift s f), B δ (DLoc.shift s f) + M δ (DLoc.shift s f))
  have hY_future : Measurable[futureSigma s] Y := measurable_futurePair_futureSigma s δ
  have hY : Measurable Y := measurable_futurePair s δ
  have hP_global : Measurable P := hP.mono (DLoc.filtration.le s) le_rfl
  have hP_le : MeasurableSpace.comap P inferInstance ≤ DLoc.filtration s :=
    measurable_iff_comap_le.mp hP
  have hY_le : MeasurableSpace.comap Y inferInstance ≤ futureSigma s :=
    measurable_iff_comap_le.mp hY_future
  have hIndep : IndepFun P Y Q := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le (indep_filtration_B_shift s) hP_le hY_le
  have hprod : Q.map (fun f => (P f, Y f)) = (Q.map P).prod (Q.map Y) :=
    hIndep.map_prod_eq_prod_map_map hP_global.aemeasurable hY.aemeasurable
  have hmeas_int : Measurable (fun x : α => ∫⁻ y, Φ x y ∂(Q.map Y)) :=
    hΦ.lintegral_prod_right'
  calc
    (∫⁻ f, Φ (P f) (Y f) ∂Q)
        = ∫⁻ p : α × (ℝ × ℝ), Φ p.1 p.2 ∂(Q.map (fun f => (P f, Y f))) :=
          (lintegral_map hΦ (hP_global.prodMk hY)).symm
    _ = ∫⁻ p : α × (ℝ × ℝ), Φ p.1 p.2 ∂((Q.map P).prod (Q.map Y)) := by rw [hprod]
    _ = ∫⁻ x, ∫⁻ y, Φ x y ∂(Q.map Y) ∂(Q.map P) :=
          lintegral_prod (fun p : α × (ℝ × ℝ) => Φ p.1 p.2) hΦ.aemeasurable
    _ = ∫⁻ f, ∫⁻ y, Φ (P f) y ∂(Q.map Y) ∂Q :=
          lintegral_map hmeas_int hP_global
    _ = ∫⁻ f, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (δ : ℝ) (m + d)) * Φ (P f) (m, d)) ∂Q := by
          apply lintegral_congr
          intro f
          have hΨ : Measurable (fun y : ℝ × ℝ => Φ (P f) y) :=
            hΦ.comp (measurable_const.prodMk measurable_id)
          calc
            (∫⁻ y, Φ (P f) y ∂(Q.map Y))
                = ∫⁻ g, Φ (P f) (Y g) ∂Q :=
                  lintegral_map hΨ hY
            _ = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
                  ENNReal.ofReal (k (δ : ℝ) (m + d)) * Φ (P f) (m, d) :=
                  lintegral_futurePair_shift hδ hΨ

/-- At time zero the Pitman transform `R` vanishes almost surely. -/
lemma ae_R_zero : ∀ᵐ f ∂Q, R 0 f = 0 := by
  filter_upwards [ae_eval_zero_B, ae_M_zero] with f hB hM
  simp only [R, hB, hM, mul_zero, add_zero]


/-! ## The radial kernel factorization -/

private lemma cons_zero_last {n : ℕ} (r : Fin n → ℝ) :
    (Fin.cons 0 r : Fin (n + 1) → ℝ) (Fin.last n) = lastCoord r := by
  cases n with
  | zero => rfl
  | succ m => rfl

/-- Appending the last radius multiplies `radialW` by the final kernel factor. -/
private lemma radialW_snoc_zero (h : ℕ → ℝ) {n : ℕ} (r : Fin n → ℝ) (y : ℝ) :
    Radial.radialW h 0 (Fin.snoc r y) =
      Radial.radialW h 0 r * ENNReal.ofReal (Radial.radialKernel (h n) (lastCoord r) y) := by
  unfold Radial.radialW
  rw [Fin.cons_snoc_eq_snoc_cons]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    simp [Fin.snoc_castSucc]
  · simp [Fin.snoc_last, cons_zero_last]

private lemma gap_castSucc {n : ℕ} (s : Fin (n + 2) → ℝ≥0) (k : ℕ) (hk : k < n) :
    gap (fun i : Fin (n + 1) => s i.castSucc) k = gap s k := by
  rw [gap_of_lt _ hk, gap_of_lt s (Nat.lt_succ_of_lt hk)]
  have h1 : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (n + 1)).castSucc =
      (⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hk)⟩ : Fin (n + 2)) := Fin.ext rfl
  have h2 : (⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩ : Fin (n + 1)).castSucc =
      (⟨k, Nat.lt_trans (Nat.lt_succ_of_lt hk) (Nat.lt_succ_self (n + 1))⟩ : Fin (n + 2)) :=
    Fin.ext rfl
  rw [h1, h2]

private lemma radialW_gap_castSucc {n : ℕ} (s : Fin (n + 2) → ℝ≥0) (r : Fin n → ℝ) :
    Radial.radialW (gap (fun i : Fin (n + 1) => s i.castSucc)) 0 r =
      Radial.radialW (gap s) 0 r := by
  unfold Radial.radialW
  refine Finset.prod_congr rfl ?_
  intro k _
  rw [gap_castSucc s k.val k.isLt]

private lemma gap_last {n : ℕ} (s : Fin (n + 2) → ℝ≥0) :
    gap s n = (s (Fin.last (n + 1)) : ℝ) - (s (Fin.last n).castSucc : ℝ) := by
  rw [gap_of_lt s (Nat.lt_succ_self n)]
  have h1 : (⟨n + 1, Nat.succ_lt_succ (Nat.lt_succ_self n)⟩ : Fin (n + 2)) =
      Fin.last (n + 1) := Fin.ext rfl
  have h2 : (⟨n, Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1))⟩ : Fin (n + 2)) =
      (Fin.last n).castSucc := Fin.ext rfl
  rw [h1, h2]


/-! ## The finite-dimensional Pitman theorem -/

/-- The reference measure on `(0, ∞)^n`. -/
noncomputable def ν (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ))

instance instSigmaFiniteNu (n : ℕ) : SigmaFinite (ν n) := by
  unfold ν
  infer_instance

private lemma lastCoord_snoc {n : ℕ} (r : Fin n → ℝ) (y : ℝ) :
    lastCoord (Fin.snoc r y) = y := by
  simp [lastCoord, Fin.snoc_last]

private lemma measurable_lastCoord : ∀ {n : ℕ}, Measurable (lastCoord : (Fin n → ℝ) → ℝ)
  | 0 => measurable_const
  | _ + 1 => measurable_pi_apply (Fin.last _)

private lemma measurable_newRadius :
    Measurable (fun q : ℝ × ℝ × ℝ × ℝ => newRadius q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold newRadius newRegulator
  fun_prop

private lemma measurable_newRegulator :
    Measurable (fun q : ℝ × ℝ × ℝ => newRegulator q.1 q.2.1 q.2.2) := by
  unfold newRegulator
  fun_prop

private lemma ae_lastCoord_nonneg (n : ℕ) :
    ∀ᵐ r ∂ν n, 0 ≤ lastCoord r := by
  cases n with
  | zero => exact ae_of_all _ fun r => by simp [lastCoord]
  | succ m =>
    have hnull : ν (m + 1) (Function.eval (Fin.last m) ⁻¹' Iio (0 : ℝ)) = 0 :=
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin (m + 1) =>
        (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (Fin.last m)).preimage_null
        (by
          rw [Measure.restrict_apply measurableSet_Iio]
          have hdisj : Iio (0 : ℝ) ∩ Ioi (0 : ℝ) = ∅ := by
            rw [inter_comm, Ioi_inter_Iio, Ioo_self]
          rw [hdisj, measure_empty])
    filter_upwards [compl_mem_ae_iff.mpr hnull] with r hr
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iio, not_lt] at hr
    simpa [lastCoord] using hr

private lemma piFinSuccAbove_symm_last_apply {n : ℕ} {α : Type*} [MeasurableSpace α]
    (y : α) (r : Fin n → α) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (Fin.last n)).symm (y, r) =
      Fin.snoc r y := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  | cast j =>
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma radialW_ne_top (h : ℕ → ℝ) (x : ℝ) {m : ℕ} (r : Fin m → ℝ) :
    Radial.radialW h x r ≠ ∞ := by
  unfold Radial.radialW
  simp [ENNReal.prod_ne_top]


private lemma measurable_cons_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (i : Fin (m + 1)) :
    Measurable (fun p : X × (Fin m → X) => (Fin.cons p.1 p.2 : Fin (m + 1) → X) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_radialKernel (h : ℝ) :
    Measurable (fun p : ℝ × ℝ => Radial.radialKernel h p.1 p.2) := by
  have hpdf := Radial.measurable_pdf h
  unfold Radial.radialKernel
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_ <;>
    fun_prop

lemma measurable_radialW_zero (h : ℕ → ℝ) (n : ℕ) :
    Measurable (fun r : Fin n → ℝ => Radial.radialW h 0 r) := by
  unfold Radial.radialW
  refine Finset.measurable_prod _ fun k _ => ?_
  have h1 : Measurable (fun r : Fin n → ℝ =>
      (Fin.cons 0 r : Fin (n + 1) → ℝ) k.castSucc) :=
    (measurable_cons_apply (X := ℝ) k.castSucc).comp (measurable_const.prodMk measurable_id)
  have h2 : Measurable (fun r : Fin n → ℝ => r k) := measurable_pi_apply k
  simpa [Function.comp_def] using ENNReal.measurable_ofReal.comp
    ((measurable_radialKernel (h k)).comp (h1.prodMk h2))

private lemma measurable_lintegral_uniformRadius
    {α : Type*} [MeasurableSpace α] {K : (α × ℝ) → ℝ → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) :
    Measurable (fun p : α × ℝ => ∫⁻ c, K p c ∂(uniformRadius p.2)) := by
  have hEq : (fun p : α × ℝ => ∫⁻ c, K p c ∂(uniformRadius p.2)) =
      fun p => if 0 < p.2 then
        (ENNReal.ofReal p.2)⁻¹ * ∫⁻ c, (Icc (0 : ℝ) p.2).indicator (fun c => K p c) c
      else K p 0 := by
    funext p
    by_cases hp : 0 < p.2
    · rw [ite_eq_left hp, uniformRadius_of_pos hp, lintegral_smul_measure, smul_eq_mul]
      congr 1
      rw [← lintegral_indicator measurableSet_Icc]
    · rw [ite_eq_right hp, uniformRadius, ite_eq_right hp, lintegral_dirac]
  rw [hEq]
  have hmeas_ind : Measurable (fun p : α × ℝ =>
      ∫⁻ c, (Icc (0 : ℝ) p.2).indicator (fun c => K p c) c) := by
    have hset : MeasurableSet {q : (α × ℝ) × ℝ | q.2 ∈ Icc (0 : ℝ) q.1.2} := by
      have h1 : Measurable (fun q : (α × ℝ) × ℝ => q.2) := measurable_snd
      have h2 : Measurable (fun q : (α × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
      exact (measurableSet_le measurable_const h1).inter (measurableSet_le h1 h2)
    have hjoint : Measurable (fun q : (α × ℝ) × ℝ =>
        if q.2 ∈ Icc (0 : ℝ) q.1.2 then K q.1 q.2 else 0) :=
      Measurable.ite hset hK measurable_const
    have hmeas_ind' : Measurable (fun p : α × ℝ =>
        ∫⁻ c, if c ∈ Icc (0 : ℝ) p.2 then K p c else 0) :=
      hjoint.lintegral_prod_right'
    simpa [Set.indicator] using hmeas_ind'
  have hcoef : Measurable (fun p : α × ℝ => (ENNReal.ofReal p.2)⁻¹) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (hcoef.mul hmeas_ind)
    (by simpa [Function.comp_def] using hK.comp (measurable_id.prodMk measurable_const))

private theorem pitman_finite_aux (n : ℕ) :
    ∀ (s : Fin (n + 1) → ℝ≥0), s 0 = 0 → StrictMono s →
    ∀ {G : (Fin n → ℝ) → ℝ → ℝ≥0∞}, Measurable (Function.uncurry G) →
    (∫⁻ f, G (fun i : Fin n => R (s i.succ) f) (M (s (Fin.last n)) f) ∂Q)
      = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
          (∫⁻ a, G r a ∂(uniformRadius (lastCoord r))) ∂ν n := by
  induction n with
  | zero =>
    intro s hs0 _ G hG
    have hM0 : s (Fin.last 0) = 0 := hs0
    rw [hM0]
    have hL : (∫⁻ f, G (fun i : Fin 0 => R (s i.succ) f) (M 0 f) ∂Q) =
        G (fun i : Fin 0 => i.elim0) 0 := by
      have : (∫⁻ f, G (fun i : Fin 0 => R (s i.succ) f) (M 0 f) ∂Q) =
          ∫⁻ _ : DLoc, G (fun i : Fin 0 => i.elim0) 0 ∂Q := by
        apply lintegral_congr_ae
        filter_upwards [ae_M_zero] with f hf
        have hempty : (fun i : Fin 0 => R (s i.succ) f) = fun i : Fin 0 => i.elim0 := by
          funext i; exact i.elim0
        rw [hempty, hf]
      rw [this]
      simp
    have hR : (∫⁻ r : Fin 0 → ℝ, Radial.radialW (gap s) 0 r *
        (∫⁻ a, G r a ∂(uniformRadius (lastCoord r))) ∂ν 0) =
        G (fun i : Fin 0 => i.elim0) 0 := by
      rw [ν, Measure.pi_of_empty, lintegral_dirac]
      simp only [Radial.radialW, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        lastCoord_zero, uniformRadius_zero, lintegral_dirac]
      congr 1
    rw [hL, hR]
  | succ n ih =>
    intro s hs0 hs G hG
    let s_prefix : Fin (n + 1) → ℝ≥0 := fun i => s i.castSucc
    have hs_prefix_0 : s_prefix 0 = 0 := by
      simpa [s_prefix] using hs0
    have hs_prefix : StrictMono s_prefix := by
      intro i j hij
      exact hs (by simpa using hij)
    set s₀ : ℝ≥0 := s_prefix (Fin.last n)
    set t : ℝ≥0 := s (Fin.last (n + 1))
    set δ : ℝ≥0 := t - s₀ with hδdef
    have hs₀_eq : s₀ = s (Fin.last n).castSucc := rfl
    have hs₀_lt_t : s₀ < t := by
      apply hs
      simp [Fin.last]
    have hδ : 0 < δ := tsub_pos_of_lt hs₀_lt_t
    have ht_eq : s₀ + δ = t := add_tsub_cancel_of_le hs₀_lt_t.le
    have hδ_eq_gap : (δ : ℝ) = gap s n := by
      rw [gap_last s]
      simpa [δ, t, s₀, hs₀_eq] using NNReal.coe_sub hs₀_lt_t.le
    let P : DLoc → (Fin n → ℝ) × ℝ × ℝ := fun f =>
      ((fun j : Fin n => R (s j.castSucc.succ) f), R s₀ f, M s₀ f)
    have hR_le : ∀ j : Fin n,
        Measurable[DLoc.filtration s₀] (fun f : DLoc => R (s j.castSucc.succ) f) := by
      intro j
      have hle : s j.castSucc.succ ≤ s₀ := by
        apply hs.monotone
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        simp [Fin.val_last]
      exact ((stronglyAdapted_R (s j.castSucc.succ)).mono
        (DLoc.filtration.mono hle)).measurable
    have hP : Measurable[DLoc.filtration s₀] P := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · rw [@measurable_pi_iff DLoc _ (fun _ : Fin n => ℝ) (DLoc.filtration s₀) _]
        exact hR_le
      · exact (stronglyAdapted_R s₀).measurable
      · exact (stronglyAdapted_M s₀).measurable
    have hsnoc_R : ∀ f : DLoc,
        (fun i : Fin (n + 1) => R (s i.succ) f) =
          Fin.snoc (fun j : Fin n => R (s j.castSucc.succ) f) (R t f) := by
      intro f
      funext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last, t]
      | cast j => simp [Fin.snoc_castSucc]
    let Gdecomp : ((Fin n → ℝ) × ℝ) → ℝ → ℝ≥0∞ := fun p c => G (Fin.snoc p.1 p.2) c
    have hsnoc_meas : Measurable (fun p : (Fin n → ℝ) × ℝ =>
        (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) := by
      rw [measurable_pi_iff]
      intro i
      cases i using Fin.lastCases with
      | last => simpa using measurable_snd
      | cast j => simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
    have hGdecomp : Measurable (Function.uncurry Gdecomp) := by
      dsimp only [Gdecomp, Function.uncurry]
      exact hG.comp (hsnoc_meas.comp measurable_fst |>.prodMk measurable_snd)
    let Φ : ((Fin n → ℝ) × ℝ × ℝ) → ℝ × ℝ → ℝ≥0∞ := fun p q =>
      Gdecomp (p.1, newRadius p.2.1 p.2.2 q.1 q.2) (newRegulator p.2.1 p.2.2 q.1)
    have hΦ : Measurable (Function.uncurry Φ) := by
      dsimp only [Φ, Function.uncurry]
      unfold newRadius newRegulator
      fun_prop
    have hLHS1 : (∫⁻ f, G (fun i : Fin (n + 1) => R (s i.succ) f)
          (M (s (Fin.last (n + 1))) f) ∂Q)
        = ∫⁻ f, Φ (P f) (M δ (DLoc.shift s₀ f),
            B δ (DLoc.shift s₀ f) + M δ (DLoc.shift s₀ f)) ∂Q := by
      apply lintegral_congr
      intro f
      rw [hsnoc_R f]
      have hMt' : M (s (Fin.last (n + 1))) f = M (s₀ + δ) f := by rw [ht_eq]
      have hRt' : R (s (Fin.last (n + 1))) f = R (s₀ + δ) f := by rw [ht_eq]
      rw [hMt', hRt', M_add_eq_newRegulator, R_add_eq_newRadius]
    have hLHS2 := lintegral_indep_futurePair (s := s₀) (δ := δ) hδ hP hΦ
    let G' : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun r a =>
      ∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (k (δ : ℝ) (m + d)) *
          Gdecomp (r, newRadius (lastCoord r) a m d) (newRegulator (lastCoord r) a m)
    have hG' : Measurable (Function.uncurry G') := by
      have hlast : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (ℝ × ℝ) => lastCoord q.1.1) :=
        measurable_lastCoord.comp (measurable_fst.comp measurable_fst)
      have hK : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (ℝ × ℝ) =>
          ENNReal.ofReal (k (δ : ℝ) (q.2.1 + q.2.2))) := by
        apply ENNReal.measurable_ofReal.comp
        exact (measurable_k (δ : ℝ)).comp
          ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))
      have hinner : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (ℝ × ℝ) =>
          ENNReal.ofReal (k (δ : ℝ) (q.2.1 + q.2.2)) *
            Gdecomp (q.1.1, newRadius (lastCoord q.1.1) q.1.2 q.2.1 q.2.2)
              (newRegulator (lastCoord q.1.1) q.1.2 q.2.1)) := by
        unfold newRadius newRegulator
        fun_prop
      have hmeas1 : Measurable (fun p : (Fin n → ℝ) × ℝ =>
          ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (k (δ : ℝ) (q.1 + q.2)) *
            Gdecomp (p.1, newRadius (lastCoord p.1) p.2 q.1 q.2)
              (newRegulator (lastCoord p.1) p.2 q.1) ∂
                (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
                  ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))))) :=
        hinner.lintegral_prod_right'
      dsimp only [Function.uncurry, G']
      convert hmeas1 using 1
      funext p
      have hf : AEMeasurable (fun q : ℝ × ℝ =>
          ENNReal.ofReal (k (δ : ℝ) (q.1 + q.2)) *
            Gdecomp (p.1, newRadius (lastCoord p.1) p.2 q.1 q.2)
              (newRegulator (lastCoord p.1) p.2 q.1))
          (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
            ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
        (hinner.comp (measurable_const.prodMk measurable_id)).aemeasurable
      rw [lintegral_prod _ hf]
      rfl
    have hae_last : ∀ᵐ f ∂Q, R s₀ f = lastCoord (fun j : Fin n => R (s j.castSucc.succ) f) := by
      cases n with
      | zero =>
        have hs₀_zero : s₀ = 0 := by simp [s₀, s_prefix, hs0]
        filter_upwards [ae_R_zero] with f hf
        simpa [hs₀_zero, lastCoord] using hf
      | succ m =>
        have hfin : (Fin.last m).castSucc.succ = (Fin.last (m + 1)).castSucc := Fin.ext rfl
        simp [lastCoord, s₀, s_prefix, hfin]
    have hLHS3 : (∫⁻ f, (∫⁻ m in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
          ENNReal.ofReal (k (δ : ℝ) (m + d)) * Φ (P f) (m, d)) ∂Q)
        = ∫⁻ f, G' (fun j : Fin n => R (s j.castSucc.succ) f) (M s₀ f) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hae_last] with f hf
      simp only [G', Φ, Gdecomp, P, hf]
    have hIH := ih s_prefix hs_prefix_0 hs_prefix (G := G') hG'
    have hs_prefix_succ : ∀ j : Fin n, s_prefix j.succ = s j.castSucc.succ :=
      fun j => congrArg s (Fin.ext rfl)
    have hIH' : (∫⁻ f, G' (fun j : Fin n => R (s j.castSucc.succ) f) (M s₀ f) ∂Q)
        = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s_prefix) 0 r *
            (∫⁻ a, G' r a ∂(uniformRadius (lastCoord r))) ∂ν n := by
      have h := hIH
      simp only [hs_prefix_succ] at h
      exact h
    have hRHS1 : (∫⁻ r : Fin n → ℝ, Radial.radialW (gap s_prefix) 0 r *
            (∫⁻ a, G' r a ∂(uniformRadius (lastCoord r))) ∂ν n)
        = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
            (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel (δ : ℝ) (lastCoord r) y) *
              ∫⁻ c', Gdecomp (r, y) c' ∂(uniformRadius y)) ∂ν n := by
      apply lintegral_congr_ae
      filter_upwards [ae_lastCoord_nonneg n] with r hr
      rw [radialW_gap_castSucc s r]
      congr 1
      have hF : Measurable (Function.uncurry (fun y c : ℝ => Gdecomp (r, y) c)) := by
        have hm : Measurable (fun q : ℝ × ℝ => (r, q.1)) :=
          measurable_const.prodMk measurable_fst
        exact hGdecomp.comp (hm.prodMk measurable_snd)
      exact pitman_one_step (h := (δ : ℝ)) (r := lastCoord r)
        (NNReal.coe_pos.mpr hδ) hr hF
    have hRHS2 : (∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
            (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel (δ : ℝ) (lastCoord r) y) *
              ∫⁻ c', Gdecomp (r, y) c' ∂(uniformRadius y)) ∂ν n)
        = ∫⁻ r' : Fin (n + 1) → ℝ, Radial.radialW (gap s) 0 r' *
            (∫⁻ a, G r' a ∂(uniformRadius (lastCoord r'))) ∂ν (n + 1) := by
      set ν₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
      have he : MeasurePreserving e.symm (ν₁.prod (ν n)) (ν (n + 1)) := by
        have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν₁) (Fin.last n)).symm
        simpa [ν, ν₁, e] using h
      let Φ_final : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun r' =>
        Radial.radialW (gap s) 0 r' *
          (∫⁻ a, G r' a ∂(uniformRadius (lastCoord r')))
      have hfinal : (∫⁻ q : ℝ × (Fin n → ℝ), Φ_final (e.symm q) ∂(ν₁.prod (ν n)))
          = ∫⁻ r' : Fin (n + 1) → ℝ, Φ_final r' ∂ν (n + 1) :=
        he.lintegral_comp_emb e.symm.measurableEmbedding Φ_final
      let F : (Fin n → ℝ) × ℝ → ℝ≥0∞ := fun p =>
        Radial.radialW (gap s) 0 p.1 *
          (ENNReal.ofReal (Radial.radialKernel (δ : ℝ) (lastCoord p.1) p.2) *
            ∫⁻ c', Gdecomp p c' ∂(uniformRadius p.2))
      have hFmeas : Measurable F := by
        have hW : Measurable (fun p : (Fin n → ℝ) × ℝ => Radial.radialW (gap s) 0 p.1) :=
          (measurable_radialW_zero (gap s) n).comp measurable_fst
        have hK : Measurable (fun p : (Fin n → ℝ) × ℝ =>
            ENNReal.ofReal (Radial.radialKernel (δ : ℝ) (lastCoord p.1) p.2)) :=
          ENNReal.measurable_ofReal.comp ((measurable_radialKernel (δ : ℝ)).comp
            ((measurable_lastCoord.comp measurable_fst).prodMk measurable_snd))
        have hX : Measurable (fun p : (Fin n → ℝ) × ℝ =>
            ∫⁻ c', Gdecomp p c' ∂(uniformRadius p.2)) :=
          measurable_lintegral_uniformRadius (α := Fin n → ℝ) (K := Gdecomp) hGdecomp
        exact hW.mul (hK.mul hX)
      have hA : (∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
              (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel (δ : ℝ) (lastCoord r) y) *
                ∫⁻ c', Gdecomp (r, y) c' ∂(uniformRadius y)) ∂ν n)
          = ∫⁻ p : (Fin n → ℝ) × ℝ, F p ∂((ν n).prod ν₁) := by
        have h1 : (∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
                (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Radial.radialKernel (δ : ℝ) (lastCoord r) y) *
                  ∫⁻ c', Gdecomp (r, y) c' ∂(uniformRadius y)) ∂ν n)
            = ∫⁻ r : Fin n → ℝ, ∫⁻ y, F (r, y) ∂ν₁ ∂ν n := by
          apply lintegral_congr
          intro r
          rw [lintegral_const_mul' _ _ (radialW_ne_top (gap s) 0 r)]
        rw [h1]
        exact (lintegral_prod F hFmeas.aemeasurable).symm
      have hF_eq : ∀ q : ℝ × (Fin n → ℝ), F q.swap = Φ_final (e.symm q) := by
        rintro ⟨y, r⟩
        dsimp only [F, Φ_final, Prod.swap_prod_mk, e]
        rw [piFinSuccAbove_symm_last_apply, radialW_snoc_zero, lastCoord_snoc, hδ_eq_gap]
        dsimp only [Gdecomp]
        rw [mul_assoc]
      have hB : (∫⁻ p : (Fin n → ℝ) × ℝ, F p ∂((ν n).prod ν₁))
          = ∫⁻ q : ℝ × (Fin n → ℝ), Φ_final (e.symm q) ∂(ν₁.prod (ν n)) := by
        rw [← lintegral_prod_swap (μ := ν n) (ν := ν₁) F]
        apply lintegral_congr
        intro q
        rw [hF_eq q]
      exact hA.trans (hB.trans hfinal)
    change (∫⁻ f, G (fun i : Fin (n + 1) => R (s i.succ) f)
        (M (s (Fin.last (n + 1))) f) ∂Q) =
      ∫⁻ r : Fin (n + 1) → ℝ, Radial.radialW (gap s) 0 r *
        (∫⁻ a, G r a ∂(uniformRadius (lastCoord r))) ∂ν (n + 1)
    rw [hLHS1, hLHS2, hLHS3, hIH', hRHS1, hRHS2]


/-- **Finite-dimensional Pitman theorem** (route of Lemma 3.16): for a grid
`s : Fin (n + 1) → ℝ≥0` with `s 0 = 0` and `StrictMono s`, the law of the vector of radii
`(R (s 1), …, R (s n))` together with the final regulator `M (s n)` is given by the radial
kernel weights `radialW (gap s) 0` followed by an independent uniform draw from
`[0, R (s n)]`. The grid is indexed by `Fin (n + 1)` with initial value `0`, so `n = 0` is
the empty vector with `M 0 = 0`. -/
theorem pitman_finite {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs0 : s 0 = 0) (hs : StrictMono s)
    {G : (Fin n → ℝ) → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ f, G (fun i : Fin n => R (s i.succ) f) (M (s (Fin.last n)) f) ∂Q)
      = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
          (∫⁻ a, G r a ∂(uniformRadius (lastCoord r))) ∂ν n :=
  pitman_finite_aux n s hs0 hs hG

/-- The uniform measure on `[0, r]` (or `δ_0` at `r = 0`) is a probability measure. -/
lemma uniformRadius_univ (r : ℝ) : uniformRadius r Set.univ = 1 := by
  by_cases hr : 0 < r
  · rw [uniformRadius_of_pos hr, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      Real.volume_Icc]
    simp only [sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  · rw [uniformRadius, ite_eq_right hr]
    simp

private lemma lintegral_const_uniformRadius (r : ℝ) (c : ℝ≥0∞) :
    (∫⁻ _ : ℝ, c ∂(uniformRadius r)) = c := by
  rw [lintegral_const, uniformRadius_univ, mul_one]

/-- Regulator-free form of the finite-dimensional Pitman theorem: the law of
`(R (s i.succ))_{i : Fin n}` under `Q` is `radialW (gap s) 0 · (pi of volume on (0, ∞))`.
This is in the same integral form as `Radial.lump` at `Y0 = 0`. -/
theorem pitman_finite_integral {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs0 : s 0 = 0)
    (hs : StrictMono s) {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ f, G (fun i : Fin n => R (s i.succ) f) ∂Q)
      = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r * G r ∂ν n := by
  have hG' : Measurable (Function.uncurry (fun r : Fin n → ℝ => fun _ : ℝ => G r)) := by
    exact hG.comp measurable_fst
  have h := pitman_finite s hs0 hs hG'
  calc
    (∫⁻ f, G (fun i : Fin n => R (s i.succ) f) ∂Q)
        = ∫⁻ f, (fun r : Fin n → ℝ => fun _ : ℝ => G r)
            (fun i : Fin n => R (s i.succ) f) (M (s (Fin.last n)) f) ∂Q := rfl
    _ = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
          (∫⁻ a, G r ∂(uniformRadius (lastCoord r))) ∂ν n := h
    _ = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r * G r ∂ν n := by
          apply lintegral_congr
          intro r
          rw [lintegral_const_uniformRadius]

/-- Measure-equality form of the regulator-free finite-dimensional Pitman theorem: the law of
`(R (s i.succ))_{i : Fin n}` under `Q` is the radial chain law
`(ν n).withDensity (radialW (gap s) 0)`. -/
theorem map_pitman_finite_eq_radialW {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs0 : s 0 = 0)
    (hs : StrictMono s) :
    Q.map (fun f : DLoc => fun i : Fin n => R (s i.succ) f) =
      (ν n).withDensity (Radial.radialW (gap s) 0) := by
  have hmeas : Measurable (fun f : DLoc => fun i : Fin n => R (s i.succ) f) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_R (s i.succ)
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hmeas hA, withDensity_apply _ hA]
  have hL : (∫⁻ f, (A.indicator (fun _ : Fin n → ℝ => 1))
        (fun i : Fin n => R (s i.succ) f) ∂Q)
      = Q ((fun f : DLoc => fun i : Fin n => R (s i.succ) f) ⁻¹' A) := by
    calc
      (∫⁻ f, (A.indicator (fun _ : Fin n → ℝ => 1))
          (fun i : Fin n => R (s i.succ) f) ∂Q)
          = ∫⁻ f, ((fun f : DLoc => fun i : Fin n => R (s i.succ) f) ⁻¹' A).indicator
              (fun _ : DLoc => 1) f ∂Q := by
            apply lintegral_congr
            intro f
            by_cases hf : (fun i : Fin n => R (s i.succ) f) ∈ A
            · rw [Set.indicator_of_mem hf, Set.indicator_of_mem (Set.mem_preimage.mpr hf)]
            · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem (by simpa using hf)]
      _ = Q ((fun f : DLoc => fun i : Fin n => R (s i.succ) f) ⁻¹' A) := by
            rw [lintegral_indicator (hmeas hA)]
            simp
  have hR : (∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
        (A.indicator (fun _ : Fin n → ℝ => 1)) r ∂ν n)
      = ∫⁻ r in A, Radial.radialW (gap s) 0 r ∂ν n := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro r
    by_cases hr : r ∈ A <;> simp [Set.indicator, hr]
  calc
    Q ((fun f : DLoc => fun i : Fin n => R (s i.succ) f) ⁻¹' A)
        = ∫⁻ f, (A.indicator (fun _ : Fin n → ℝ => 1))
            (fun i : Fin n => R (s i.succ) f) ∂Q := hL.symm
    _ = ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r *
          (A.indicator (fun _ : Fin n → ℝ => 1)) r ∂ν n :=
        pitman_finite_integral s hs0 hs (measurable_const.indicator hA)
    _ = ∫⁻ r in A, Radial.radialW (gap s) 0 r ∂ν n := hR

end AdditiveCoalescentCoupling.Pitman
