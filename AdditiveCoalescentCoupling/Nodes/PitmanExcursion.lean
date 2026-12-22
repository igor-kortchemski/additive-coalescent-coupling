module

public import AdditiveCoalescentCoupling.Nodes.BrownianTools
public import AdditiveCoalescentCoupling.Nodes.PitmanFinite
public import AdditiveCoalescentCoupling.Defs.Source
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.ContinuumTrees.StandardBrownianExcursionAuxGrid
public import BGW.ContinuumTrees.StandardBrownianExcursionAuxRadial
public import BGW.ContinuumTrees.StandardBrownianExcursionAuxIdentification
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.HasLaw

/-!
# Time inversion of the excursion and a measurable Pitman realization (route of Lemma 3.16)

We first identify the finite-dimensional laws of the time-inverted standard Brownian excursion
with the finite-dimensional laws of the Pitman transform `R` under the index-two local stable law
`Q`. We then use the Lusin–Souslin measurable-embedding theorem to obtain a measurable map
`pitmanExcursion : DLoc → C(I, ℝ)` whose law under `Q` is the standard excursion law and which
recovers `R` almost surely under time inversion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology unitInterval

open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees
open BGW.ContinuumTrees.BrownianD
open BGW.ContinuumTrees.StandardBrownianExcursion
open BGW.ContinuumTrees.BrownianBridge
open BGW.ContinuumTrees.StandardBrownianExcursion.Radial

namespace AdditiveCoalescentCoupling.Pitman

/-! ## Time inversion of paths -/

/-- The time inversion `s ↦ 1 / (1 + s)` from `ℝ≥0` to the unit interval. -/
noncomputable def inverseTime (s : ℝ≥0) : I :=
  ⟨1 / (1 + (s : ℝ)), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith [s.coe_nonneg]⟩

@[simp] theorem inverseTime_coe (s : ℝ≥0) :
    (inverseTime s : ℝ) = 1 / (1 + (s : ℝ)) := rfl

@[simp] theorem inverseTime_zero : inverseTime 0 = 1 := by
  ext
  simp [inverseTime]

/-- The scalar time inversion `(1 + s) f (1 / (1 + s))` of a continuous path on `[0, 1]`. -/
noncomputable def scalarInversion (f : C(I, ℝ)) (s : ℝ≥0) : ℝ :=
  (1 + (s : ℝ)) * f (inverseTime s)

@[simp] theorem scalarInversion_zero (f : C(I, ℝ)) : scalarInversion f 0 = f 1 := by
  simp [scalarInversion]

theorem measurable_scalarInversion (s : ℝ≥0) : Measurable (fun f : C(I, ℝ) => scalarInversion f s) :=
  measurable_const.mul (ContinuousMap.measurable_eval (inverseTime s))

theorem continuous_inverseTime : Continuous inverseTime := by
  apply Continuous.subtype_mk
  change Continuous (fun s : ℝ≥0 => (1 : ℝ) / (1 + (s : ℝ)))
  exact continuous_const.div (continuous_const.add continuous_subtype_val)
    (fun s => by positivity)

theorem measurable_inverseTime : Measurable (inverseTime : ℝ≥0 → I) :=
  continuous_inverseTime.measurable

theorem measurable_scalarInversion_uncurry :
    Measurable (fun p : ℝ≥0 × C(I, ℝ) => scalarInversion p.2 p.1) := by
  have hcoef : Measurable (fun p : ℝ≥0 × C(I, ℝ) => (1 + (p.1 : ℝ) : ℝ)) :=
    measurable_const.add (measurable_subtype_coe.comp measurable_fst)
  have heval : Measurable (fun p : ℝ≥0 × C(I, ℝ) => p.2 (inverseTime p.1)) := by
    have hmk : Measurable (fun p : ℝ≥0 × C(I, ℝ) => (p.2, inverseTime p.1)) :=
      measurable_snd.prodMk (measurable_inverseTime.comp measurable_fst)
    have hev : Measurable (fun q : C(I, ℝ) × I => q.1 q.2) :=
      (continuous_eval : Continuous fun q : C(I, ℝ) × I => q.1 q.2).measurable
    exact hev.comp hmk
  convert hcoef.mul heval using 1
  funext p
  rfl

/-- Time inversion of the bridge is a Gaussian process. -/
theorem isGaussianProcess_scalarInversion_bridge :
    IsGaussianProcess (fun s (f : C(I, ℝ)) => scalarInversion f s)
      (BrownianBridge.law : Measure C(I, ℝ)) := by
  have h0 : IsGaussianProcess (fun s (f : C(I, ℝ)) => f (inverseTime s))
      (BrownianBridge.law : Measure C(I, ℝ)) :=
    BrownianBridge.isGaussianProcess_eval.comp_right inverseTime
  have h1 := h0.smul (fun s : ℝ≥0 => (1 + (s : ℝ) : ℝ))
  simpa [scalarInversion, smul_eq_mul] using h1

theorem integral_scalarInversion_bridge (s : ℝ≥0) :
    ∫ f : C(I, ℝ), scalarInversion f s ∂(BrownianBridge.law : Measure C(I, ℝ)) = 0 := by
  change ∫ f : C(I, ℝ), (1 + (s : ℝ)) * f (inverseTime s)
      ∂(BrownianBridge.law : Measure C(I, ℝ)) = 0
  rw [integral_const_mul, BrownianBridge.integral_eval, mul_zero]

theorem covariance_scalarInversion_bridge (s t : ℝ≥0) :
    cov[fun f : C(I, ℝ) => scalarInversion f s,
      fun f : C(I, ℝ) => scalarInversion f t;
      (BrownianBridge.law : Measure C(I, ℝ))] = min (s : ℝ) (t : ℝ) := by
  change cov[fun f : C(I, ℝ) => (1 + (s : ℝ)) * f (inverseTime s),
    fun f : C(I, ℝ) => (1 + (t : ℝ)) * f (inverseTime t);
    (BrownianBridge.law : Measure C(I, ℝ))] = min (s : ℝ) (t : ℝ)
  rw [covariance_const_mul_left, covariance_const_mul_right,
    BrownianBridge.covariance_eval]
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · have hs : 0 ≤ (s : ℝ) := s.2
    have ht : 0 ≤ (t : ℝ) := t.2
    have h1 : (inverseTime t : ℝ) ≤ (inverseTime s : ℝ) := by
      simp only [inverseTime_coe]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [min_eq_right h1, min_eq_left hst]
    simp only [inverseTime_coe]
    field_simp
    ring
  · have hs : 0 ≤ (s : ℝ) := s.2
    have ht : 0 ≤ (t : ℝ) := t.2
    have h1 : (inverseTime s : ℝ) ≤ (inverseTime t : ℝ) := by
      simp only [inverseTime_coe]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [min_eq_left h1, min_eq_right hts]
    simp only [inverseTime_coe]
    field_simp
    ring

/-- On every finite grid of nonnegative times, the time-inverted Brownian bridge has the same
law as the Brownian coordinate `B` under `Q`. -/
theorem map_scalarInversion_eq_map_B {n : ℕ} (t : Fin n → ℝ≥0) :
    (BrownianBridge.law : Measure C(I, ℝ)).map
        (fun f i => scalarInversion f (t i)) =
      Q.map (fun w i => B (t i) w) := by
  have hX : IsGaussianProcess (fun i (f : C(I, ℝ)) => scalarInversion f (t i))
      (BrownianBridge.law : Measure C(I, ℝ)) :=
    isGaussianProcess_scalarInversion_bridge.comp_right t
  have hY : IsGaussianProcess (fun i (w : DLoc) => B (t i) w) Q :=
    isGaussianProcess_B.comp_right t
  have hmap := map_finset_eq_of_isGaussianProcess
    (P := (BrownianBridge.law : Measure C(I, ℝ)))
    (Q' := Q)
    (X := fun i (f : C(I, ℝ)) => scalarInversion f (t i))
    (Y := fun i (w : DLoc) => B (t i) w)
    (ι := Fin n)
    hX hY
    (fun i => by rw [integral_scalarInversion_bridge, integral_eval_B])
    (fun i j => by rw [covariance_scalarInversion_bridge, covariance_eval_B])
    (Finset.univ : Finset (Fin n))
  let e : (↑(Finset.univ : Finset (Fin n)) : Type) ≃ Fin n :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hmeas1 : Measurable (fun f : C(I, ℝ) =>
      fun i : (↑(Finset.univ : Finset (Fin n)) : Type) => scalarInversion f (t i.1)) :=
    Measurable.of_eval fun i => measurable_scalarInversion (t i.1)
  have hmeas2 : Measurable (fun w : DLoc =>
      fun i : (↑(Finset.univ : Finset (Fin n)) : Type) => B (t i.1) w) :=
    Measurable.of_eval fun i => measurable_B (t i.1)
  have hE := congrArg (fun μ : Measure ((↑(Finset.univ : Finset (Fin n)) : Type) → ℝ) =>
    μ.map E) hmap
  simp only [Measure.map_map E.measurable hmeas1, Measure.map_map E.measurable hmeas2,
    Function.comp_def] at hE
  have hE_apply (x : (↑(Finset.univ : Finset (Fin n)) : Type) → ℝ) (i : Fin n) :
      E x i = x (e.symm i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e x (e.symm i)
    simpa [E] using h
  have hsymm (i : Fin n) : (e.symm i).1 = i := by
    simp [e]
  have hcomp1 : (fun f : C(I, ℝ) =>
      E (fun i : (↑(Finset.univ : Finset (Fin n)) : Type) => scalarInversion f (t i.1))) =
      fun (f : C(I, ℝ)) (i : Fin n) => scalarInversion f (t i) := by
    funext f i
    rw [hE_apply]
    simp [hsymm i]
  have hcomp2 : (fun w : DLoc =>
      E (fun i : (↑(Finset.univ : Finset (Fin n)) : Type) => B (t i.1) w)) =
      fun (w : DLoc) (i : Fin n) => B (t i) w := by
    funext w i
    rw [hE_apply]
    simp [hsymm i]
  rw [hcomp1, hcomp2] at hE
  exact hE

/-! ## The cumulative-sum linear equivalence and the spatial density -/

/-- Successive differences on `Fin n → ℝ`. -/
private noncomputable def incLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x k :=
    x k - if h : (k : ℕ) = 0 then 0 else x ⟨(k : ℕ) - 1, by
      have hk := k.isLt
      omega⟩
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Cumulative sums on `Fin n → ℝ`, the inverse of `incLin`. -/
private noncomputable def cumLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x k :=
    ∑ i ∈ Finset.range ((k : ℕ) + 1),
      if hi : i < n then x ⟨i, hi⟩ else 0
  map_add' x y := by
    funext k
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

private lemma incLin_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    incLin n x k = x k - if h : (k : ℕ) = 0 then 0 else x ⟨(k : ℕ) - 1, by
      have hk := k.isLt
      omega⟩ := rfl

private lemma cumLin_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    cumLin n x k = ∑ i ∈ Finset.range ((k : ℕ) + 1),
      if hi : i < n then x ⟨i, hi⟩ else 0 := rfl

private lemma incLin_cumLin (n : ℕ) : (incLin n).comp (cumLin n) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext k
  rcases n with _ | m
  · exact k.elim0
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [LinearMap.comp_apply, incLin_apply, cumLin_apply]
    simp
  · rw [LinearMap.comp_apply, incLin_apply]
    have hk : ((j.succ : Fin (m + 1)) : ℕ) ≠ 0 := by simp
    have hpred : (⟨((j.succ : Fin (m + 1)) : ℕ) - 1, by
        have := (j.succ : Fin (m + 1)).isLt; omega⟩ : Fin (m + 1)) = j.castSucc := by
      ext; simp
    rw [dite_eq_right hk, hpred, cumLin_apply, cumLin_apply]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [Finset.sum_range_succ]
    simp
    congr 1

private lemma cumLin_incLin (n : ℕ) : (cumLin n).comp (incLin n) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext k
  rcases n with _ | m
  · exact k.elim0
  refine Fin.induction ?_ (fun i ih => ?_) k
  · simp [LinearMap.comp_apply, cumLin_apply, incLin_apply]
  · have hval : ((i.succ : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := rfl
    have hc : ((i.castSucc : Fin (m + 1)) : ℕ) = (i : ℕ) := rfl
    rw [LinearMap.comp_apply, cumLin_apply, hval, Finset.sum_range_succ]
    have hprev : (∑ j ∈ Finset.range ((i : ℕ) + 1),
        if hj : j < m + 1 then incLin (m + 1) x ⟨j, hj⟩ else 0) = x i.castSucc := by
      rw [LinearMap.comp_apply, cumLin_apply, LinearMap.id_apply] at ih
      simpa [hc] using ih
    rw [hprev]
    have hlast : (if hi : (i : ℕ) + 1 < m + 1 then
        incLin (m + 1) x ⟨(i : ℕ) + 1, hi⟩ else 0) = incLin (m + 1) x i.succ := by
      have hi : (i : ℕ) + 1 < m + 1 := by have := i.isLt; omega
      rw [dite_eq_left hi]
      rw [show (⟨(i : ℕ) + 1, hi⟩ : Fin (m + 1)) = i.succ from Fin.ext rfl]
    rw [hlast, incLin_apply]
    have hne : ((i.succ : Fin (m + 1)) : ℕ) ≠ 0 := by simp
    rw [dite_eq_right hne]
    have hpred : (⟨((i.succ : Fin (m + 1)) : ℕ) - 1, by
        have := (i.succ : Fin (m + 1)).isLt; omega⟩ : Fin (m + 1)) = i.castSucc := by
      ext; simp
    rw [hpred, LinearMap.id_apply]
    ring

private lemma measurePreserving_of_det_one {n : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (h : LinearMap.det L = 1) :
    MeasurePreserving L (Measure.pi fun _ => (volume : Measure ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ)) := by
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := L) (by rw [h]; norm_num)
  rw [h] at this
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at this
  rw [← volume_pi]
  exact this

private lemma cumLin_single (n : ℕ) (j k : Fin n) :
    cumLin n (Pi.single j 1) k = if j ≤ k then 1 else 0 := by
  rw [cumLin_apply]
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk]
    have hmem : (j : ℕ) ∈ Finset.range ((k : ℕ) + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Fin.le_def.mp hjk)
    rw [Finset.sum_eq_single (j : ℕ)]
    · simp [j.isLt, Pi.single_eq_same]
    · intro b hb hbj
      have hb' : b < n := by
        have hlt := Finset.mem_range.mp hb
        have hk := k.isLt
        omega
      have hbeq : (⟨b, hb'⟩ : Fin n) ≠ j := by
        intro h
        exact hbj (congrArg Fin.val h)
      simp [Pi.single_eq_of_ne hbeq]
    · intro h
      exact (h hmem).elim
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun b hb => ?_
    by_cases hbn : b < n
    · have hne : (⟨b, hbn⟩ : Fin n) ≠ j := by
        intro h
        apply hjk
        have hb_le : b ≤ (k : ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        have hle : (⟨b, hbn⟩ : Fin n) ≤ k := Fin.le_def.mpr hb_le
        exact h ▸ hle
      simp [hbn, Pi.single_eq_of_ne hne]
    · simp [hbn]

private lemma det_cumLin (n : ℕ) : LinearMap.det (cumLin n) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun k _ => ?_
    rw [LinearMap.toMatrix'_apply, cumLin_single]
    simp
  · intro i j hij
    rw [LinearMap.toMatrix'_apply, cumLin_single]
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hnot : ¬ j ≤ i := by
      rw [Fin.le_def]
      omega
    simp [hnot]

private lemma det_incLin (n : ℕ) : LinearMap.det (incLin n) = 1 := by
  have hcomp : (incLin n).comp (cumLin n) = LinearMap.id := incLin_cumLin n
  have h := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, det_cumLin] at h
  simpa using h

private lemma measurePreserving_cumLin (n : ℕ) :
    MeasurePreserving (cumLin n) (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
  measurePreserving_of_det_one _ (det_cumLin n)

private lemma measurePreserving_incLin (n : ℕ) :
    MeasurePreserving (incLin n) (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
  measurePreserving_of_det_one _ (det_incLin n)


/-! ## The spatial Gaussian density of Brownian positions -/

/-- A positive extension of the finite grid gaps `gap s` to all natural numbers. -/
noncomputable def gapExt {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (k : ℕ) : ℝ :=
  if _hk : k < n then gap s k else 1

lemma gapExt_of_lt {n : ℕ} (s : Fin (n + 1) → ℝ≥0) {k : ℕ} (hk : k < n) :
    gapExt s k = gap s k := by
  simp [gapExt, hk]

lemma gapExt_pos {n : ℕ} {s : Fin (n + 1) → ℝ≥0} (hs : StrictMono s) (k : ℕ) :
    0 < gapExt s k := by
  by_cases hk : k < n
  · rw [gapExt_of_lt s hk]
    exact gap_pos hs hk
  · simp [gapExt, hk]

private lemma radialW_gapExt_eq {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (r : Fin n → ℝ) :
    Radial.radialW (gapExt s) 0 r = Radial.radialW (gap s) 0 r := by
  rw [Radial.radialW, Radial.radialW]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [gapExt_of_lt s k.isLt]

private lemma spatialW_gapExt_eq {n : ℕ} (s : Fin (n + 1) → ℝ≥0)
    (Y : Fin n → Fin 3 → ℝ) :
    Radial.spatialW (gapExt s) 0 Y = Radial.spatialW (gap s) 0 Y := by
  rw [Radial.spatialW, Radial.spatialW]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [gapExt_of_lt s k.isLt]

private lemma incLin_pos_eq_increments {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs0 : s 0 = 0)
    (f : DLoc) (hf : B 0 f = 0) :
    incLin n (fun i => B (s i.succ) f) =
      fun i => B (s i.succ) f - B (s i.castSucc) f := by
  rcases n with _ | m
  · funext i
    exact i.elim0
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [incLin_apply]
    simp only [Fin.val_zero, ↓reduceDIte, sub_zero, Fin.castSucc_zero]
    rw [hs0, hf, sub_zero]
  · rw [incLin_apply]
    have hne : ((j.succ : Fin (m + 1)) : ℕ) ≠ 0 := by simp
    have hpred : (⟨((j.succ : Fin (m + 1)) : ℕ) - 1, by
        have := (j.succ : Fin (m + 1)).isLt; omega⟩ : Fin (m + 1)) = j.castSucc := by
      ext; simp
    rw [dite_eq_right hne, hpred]
    congr 2

private lemma q_positions_eq_density {n : ℕ} (s : Fin (n + 1) → ℝ≥0) (hs0 : s 0 = 0)
    (hs : StrictMono s) :
    Q.map (fun f (i : Fin n) => B (s i.succ) f) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i : Fin n, gaussianPDF 0 (s i.succ - s i.castSucc) (incLin n x i)) := by
  let v : Fin n → ℝ≥0 := fun i => s i.succ - s i.castSucc
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    exact ne_of_gt (tsub_pos_of_lt (hs Fin.castSucc_lt_succ))
  let pos : DLoc → Fin n → ℝ := fun f i => B (s i.succ) f
  let inc : DLoc → Fin n → ℝ := fun f i => B (s i.succ) f - B (s i.castSucc) f
  let ρ : (Fin n → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin n, gaussianPDF 0 (v i) (x i)
  have hρ : Measurable ρ :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 (v i)).comp (measurable_pi_apply i)
  have hmeas_inc : Measurable inc := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_B _).sub (measurable_B _)
  have hmeas_cum : Measurable (cumLin n) :=
    (cumLin n).continuous_of_finiteDimensional.measurable
  have hinc_law : Q.map inc = Measure.pi (fun i : Fin n => gaussianReal 0 (v i)) := by
    simpa [inc, v] using map_increments_B s hs.monotone
  have hae : pos =ᵐ[Q] cumLin n ∘ inc := by
    filter_upwards [ae_eval_zero_B] with f hf
    funext i
    have hpos : incLin n (fun j => B (s j.succ) f) = inc f :=
      incLin_pos_eq_increments s hs0 f hf
    have h := congrArg (fun L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) =>
      L (fun j => B (s j.succ) f)) (cumLin_incLin n)
    calc
      pos f i = (cumLin n (incLin n (fun j => B (s j.succ) f))) i := (congrFun h.symm i)
      _ = (cumLin n ∘ inc) f i := by
        rw [hpos]
        rfl
  have hmap_pos : Q.map pos = Q.map (cumLin n ∘ inc) := Measure.map_congr hae
  rw [hmap_pos, ← Measure.map_map hmeas_cum hmeas_inc, hinc_law]
  calc
    (Measure.pi (fun i : Fin n => gaussianReal 0 (v i))).map (cumLin n)
        = ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity ρ).map (cumLin n) := by
          rw [GridAux.pi_gaussianReal_eq v hv]
    _ = (((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity (ρ ∘ incLin n)).map (incLin n)).map (cumLin n) := by
          congr 1
          have hmp := GridAux.map_withDensity_comp
            (μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (N := incLin n)
            ((incLin n).continuous_of_finiteDimensional.measurable) hρ
          have hvol : (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).map (incLin n) =
              Measure.pi fun _ : Fin n => (volume : Measure ℝ) :=
            (measurePreserving_incLin n).map_eq
          rw [hvol] at hmp
          exact hmp
    _ = ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity (ρ ∘ incLin n)).map
          (cumLin n ∘ incLin n) := by
          rw [Measure.map_map hmeas_cum (incLin n).continuous_of_finiteDimensional.measurable]
    _ = (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity (ρ ∘ incLin n) := by
          have hid : cumLin n ∘ incLin n = id := by
            funext x
            exact congrArg (fun L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) => L x) (cumLin_incLin n)
          rw [hid, Measure.map_id]
    _ = (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
          (fun x => ∏ i : Fin n, gaussianPDF 0 (s i.succ - s i.castSucc) (incLin n x i)) := rfl


private lemma gap_sub_cast {n : ℕ} {s : Fin (n + 1) → ℝ≥0} (hs : StrictMono s) (k : Fin n) :
    ((s k.succ - s k.castSucc : ℝ≥0) : ℝ) = gapExt s k := by
  rw [gapExt_of_lt s k.isLt, gap_of_lt s k.isLt]
  exact NNReal.coe_sub (le_of_lt (hs Fin.castSucc_lt_succ))

private lemma incLin_fun_apply {n : ℕ} (y : Fin n → Fin 3 → ℝ) (k : Fin n) (c : Fin 3) :
    incLin n (fun j => y j c) k =
      y k c - (Fin.cons (0 : Fin 3 → ℝ) y : Fin (n + 1) → Fin 3 → ℝ) k.castSucc c := by
  rcases n with _ | m
  · exact k.elim0
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [incLin_apply]
    simp
  · rw [incLin_apply]
    have hne : ((j.succ : Fin (m + 1)) : ℕ) ≠ 0 := by simp
    have hpred : (⟨((j.succ : Fin (m + 1)) : ℕ) - 1, by
        have := (j.succ : Fin (m + 1)).isLt; omega⟩ : Fin (m + 1)) = j.castSucc := by
      ext; simp
    rw [dite_eq_right hne, hpred]
    rw [← Fin.succ_castSucc j, Fin.cons_succ]

private lemma prod_scalar_density_eq_spatialW {n : ℕ} {s : Fin (n + 1) → ℝ≥0}
    (hs : StrictMono s) (y : Fin n → Fin 3 → ℝ) :
    (∏ c : Fin 3, ∏ i : Fin n, gaussianPDF 0 (s i.succ - s i.castSucc)
      (incLin n (fun j => y j c) i)) =
      Radial.spatialW (gapExt s) 0 y := by
  rw [Finset.prod_comm, Radial.spatialW]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hv : (gapExt s k).toNNReal = s k.succ - s k.castSucc := by
    apply NNReal.eq
    rw [Real.coe_toNNReal]
    · exact (gap_sub_cast hs k).symm
    · exact le_of_lt (gapExt_pos hs k)
  have hpdf (c : Fin 3) :
      gaussianPDF 0 (s k.succ - s k.castSucc)
          (incLin n (fun j => y j c) k) =
        ENNReal.ofReal (Radial.pdf (gapExt s k)
          ((y k - (Fin.cons (0 : Fin 3 → ℝ) y : Fin (n + 1) → Fin 3 → ℝ) k.castSucc) c)) := by
    rw [incLin_fun_apply]
    rw [gaussianPDF, Radial.pdf, hv]
    simp only [Pi.sub_apply]
  simp_rw [hpdf]
  rw [← ENNReal.ofReal_prod_of_nonneg (f := fun c : Fin 3 => Radial.pdf (gapExt s k)
    ((y k - (Fin.cons (0 : Fin 3 → ℝ) y : Fin (n + 1) → Fin 3 → ℝ) k.castSucc) c))
    (fun c _ => gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [Fin.prod_univ_three]
  rfl

private lemma measurable_spatialW_gapExt {n : ℕ} (s : Fin (n + 1) → ℝ≥0) :
    Measurable (fun Y : Fin n → Fin 3 → ℝ => Radial.spatialW (gapExt s) 0 Y) := by
  refine Finset.measurable_prod _ fun k _ => ?_
  have hP3 : Measurable (fun w : Fin 3 → ℝ => Radial.P3 (gapExt s k) w) := by
    unfold Radial.P3 Radial.pdf
    fun_prop
  have hcons (j : Fin (n + 1)) : Measurable (fun Y : Fin n → Fin 3 → ℝ =>
      (Fin.cons (0 : Fin 3 → ℝ) Y : Fin (n + 1) → Fin 3 → ℝ) j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact measurable_pi_apply i
  have hdiff : Measurable (fun Y : Fin n → Fin 3 → ℝ =>
      Y k - (Fin.cons (0 : Fin 3 → ℝ) Y : Fin (n + 1) → Fin 3 → ℝ) k.castSucc) :=
    (measurable_pi_apply k).sub (hcons k.castSucc)
  exact ENNReal.measurable_ofReal.comp (hP3.comp hdiff)

private lemma pi_Q_positions_eq_spatialW_density {n : ℕ} (s : Fin (n + 1) → ℝ≥0)
    (hs0 : s 0 = 0) (hs : StrictMono s) :
    (Measure.pi fun _ : Fin 3 => Q).map
        (fun f (i : Fin n) (c : Fin 3) => B (s i.succ) (f c)) =
      (Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))).withDensity
        (Radial.spatialW (gapExt s) 0) := by
  let posQ : DLoc → Fin n → ℝ := fun f i => B (s i.succ) f
  let v : Fin n → ℝ≥0 := fun i => s i.succ - s i.castSucc
  let ρ : (Fin n → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin n, gaussianPDF 0 (v i) (incLin n x i)
  have hρ : Measurable ρ :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDF 0 (v i)).comp
        ((measurable_pi_apply i).comp (incLin n).continuous_of_finiteDimensional.measurable)
  have hQpos : Q.map posQ = (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity ρ := by
    simpa [posQ, v, ρ] using q_positions_eq_density s hs0 hs
  have hQpos_sigma : SigmaFinite ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity ρ) := by
    rw [← hQpos]
    infer_instance
  have hmeas_posQ : Measurable posQ := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_B (s i.succ)
  have hpi : (Measure.pi fun _ : Fin 3 => Q).map
        (fun f (c : Fin 3) (i : Fin n) => B (s i.succ) (f c)) =
      Measure.pi (fun _ : Fin 3 => Q.map posQ) := by
    simpa [posQ] using Measure.pi_map_pi (μ := fun _ : Fin 3 => Q)
      (f := fun _ : Fin 3 => posQ) (fun _ => hmeas_posQ.aemeasurable)
  have hcoord : (Measure.pi fun _ : Fin 3 => Q).map
        (fun f (c : Fin 3) (i : Fin n) => B (s i.succ) (f c)) =
      (Measure.pi fun _ : Fin 3 => (volume : Measure (Fin n → ℝ))).withDensity
        (fun Y : Fin 3 → Fin n → ℝ => ∏ c : Fin 3, ρ (Y c)) := by
    rw [hpi]
    let nodeSigmaFiniteQpos : SigmaFinite ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity ρ) := hQpos_sigma
    conv_lhs => rw [show (fun _ : Fin 3 => Q.map posQ) =
      (fun _ : Fin 3 => (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity ρ) by
        funext c; exact hQpos]
    rw [Radial.pi_withDensity_eq (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) ρ hρ 3]
    rw [← volume_pi]
  let T : (Fin 3 → Fin n → ℝ) → (Fin n → Fin 3 → ℝ) := fun y i c => y c i
  let Tinv : (Fin n → Fin 3 → ℝ) → (Fin 3 → Fin n → ℝ) := fun z c i => z i c
  have hTmeas : Measurable T := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro c
    exact (measurable_pi_apply i).comp (measurable_pi_apply c)
  have hTinvmeas : Measurable Tinv := by
    apply Measurable.of_eval
    intro c
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply c).comp (measurable_pi_apply i)
  have hρcoord : Measurable (fun Y : Fin 3 → Fin n → ℝ => ∏ c : Fin 3, ρ (Y c)) :=
    Finset.measurable_prod _ fun c _ => hρ.comp (measurable_pi_apply c)
  have hmapT : (Measure.pi fun _ : Fin 3 => Q).map
        (fun f (i : Fin n) (c : Fin 3) => B (s i.succ) (f c)) =
      ((Measure.pi fun _ : Fin 3 => Q).map
        (fun f (c : Fin 3) (i : Fin n) => B (s i.succ) (f c))).map T := by
    have hcoord_meas : Measurable (fun f : Fin 3 → DLoc =>
        fun (c : Fin 3) (i : Fin n) => B (s i.succ) (f c)) := by
      apply Measurable.of_eval
      intro c
      apply Measurable.of_eval
      intro i
      exact (measurable_B (s i.succ)).comp (measurable_pi_apply c)
    rw [Measure.map_map hTmeas hcoord_meas]
    rfl
  rw [hmapT, hcoord]
  have hpush : ((Measure.pi fun _ : Fin 3 => (volume : Measure (Fin n → ℝ))).withDensity
        (fun Y : Fin 3 → Fin n → ℝ => ∏ c : Fin 3, ρ (Y c))).map T =
      (Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))).withDensity
        (fun Y : Fin n → Fin 3 → ℝ => ∏ c : Fin 3, ρ (fun i => Y i c)) := by
    have hcomp := GridAux.map_withDensity_comp
      (μ := Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))) (N := Tinv)
      hTinvmeas hρcoord
    have hTinvvol : (Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))).map Tinv =
        Measure.pi fun _ : Fin 3 => (volume : Measure (Fin n → ℝ)) := by
      simpa [Tinv] using (Radial.measurePreserving_transpose n 3).map_eq
    rw [hTinvvol] at hcomp
    have hmap := congrArg (fun μ : Measure (Fin 3 → Fin n → ℝ) => μ.map T) hcomp
    rw [Measure.map_map hTmeas hTinvmeas] at hmap
    have hid : T ∘ Tinv = id := by
      funext z i c
      rfl
    rw [hid, Measure.map_id] at hmap
    exact hmap
  rw [hpush]
  congr 1
  funext Y
  exact prod_scalar_density_eq_spatialW hs Y

private lemma map_norm_spatialW_eq_radialW {n : ℕ} (s : Fin (n + 1) → ℝ≥0)
    (hs : StrictMono s) :
    ((Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))).withDensity
        (Radial.spatialW (gapExt s) 0)).map
        (fun Y : Fin n → Fin 3 → ℝ => fun i => Real.sqrt (Radial.nsq (Y i))) =
      (ν n).withDensity (Radial.radialW (gap s) 0) := by
  let norm3 : (Fin n → Fin 3 → ℝ) → (Fin n → ℝ) :=
    fun Y i => Real.sqrt (Radial.nsq (Y i))
  have hnsq : Measurable (fun y : Fin 3 → ℝ => Radial.nsq y) := by
    unfold Radial.nsq
    fun_prop
  have hnorm : Measurable norm3 :=
    Measurable.of_eval fun i =>
      (Real.continuous_sqrt.measurable).comp (hnsq.comp (measurable_pi_apply i))
  have hsw : Measurable (fun Y : Fin n → Fin 3 → ℝ => Radial.spatialW (gapExt s) 0 Y) :=
    measurable_spatialW_gapExt s
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hnorm hA, withDensity_apply _ (hnorm hA), withDensity_apply _ hA]
  let G : (Fin n → ℝ) → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator hA
  have hL : (∫⁻ Y in norm3 ⁻¹' A, Radial.spatialW (gapExt s) 0 Y
        ∂(Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ)))) =
      ∫⁻ Y, Radial.spatialW (gapExt s) 0 Y * G (fun i => Real.sqrt (Radial.nsq (Y i)))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))) := by
    rw [← lintegral_indicator (hnorm hA)]
    refine lintegral_congr fun Y => ?_
    by_cases hY : Y ∈ norm3 ⁻¹' A
    · have hnY : (fun i => Real.sqrt (Radial.nsq (Y i))) ∈ A := hY
      simp [G, norm3, Set.indicator_of_mem hY, Set.indicator_of_mem hnY]
    · have hnY : (fun i => Real.sqrt (Radial.nsq (Y i))) ∉ A := hY
      simp [G, norm3, Set.indicator_of_notMem hY, Set.indicator_of_notMem hnY]
  rw [hL]
  have hvol : (Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))) =
      (volume : Measure (Fin n → Fin 3 → ℝ)) := volume_pi.symm
  rw [hvol]
  rw [Radial.lump n (gapExt s) (gapExt_pos hs) 0 G hG]
  rw [show Real.sqrt (Radial.nsq (0 : Fin 3 → ℝ)) = 0 by simp [Radial.nsq]]
  have hrew : (∫⁻ r : Fin n → ℝ,
        Radial.radialW (gapExt s) 0 r * G r
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) =
      ∫⁻ r : Fin n → ℝ, Radial.radialW (gap s) 0 r * G r
          ∂(ν n) := by
    refine lintegral_congr fun r => ?_
    rw [radialW_gapExt_eq s r]
  rw [hrew]
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ A
  · simp [G, Set.indicator_of_mem hr]
  · simp [G, Set.indicator_of_notMem hr]


private lemma one_add_mul_sqrt_nsq {c : ℝ} (hc : 0 ≤ c) (x : Fin 3 → ℝ) :
    c * Real.sqrt (Radial.nsq x) = Real.sqrt (Radial.nsq (fun i => c * x i)) := by
  unfold Radial.nsq
  rw [show (c * x 0) ^ 2 + (c * x 1) ^ 2 + (c * x 2) ^ 2 =
      c ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) by ring]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Finite-dimensional identification of the time-inverted standard Brownian excursion with the
Pitman transform `R` under `Q`. -/
theorem map_excursionLaw_timeInversion_eq_radialW {n : ℕ} (s : Fin (n + 1) → ℝ≥0)
    (hs0 : s 0 = 0) (hs : StrictMono s) :
    ((excursionLaw : Measure C(I, ℝ)).map
        (fun e (i : Fin n) => (1 + (s i.succ : ℝ)) * e (inverseTime (s i.succ)))) =
      (ν n).withDensity (Radial.radialW (gap s) 0) := by
  let target : C(I, ℝ) → (Fin n → ℝ) :=
    fun e i => (1 + (s i.succ : ℝ)) * e (inverseTime (s i.succ))
  let Bcoord : (Fin 3 → C(I, ℝ)) → (Fin n → Fin 3 → ℝ) :=
    fun b i c => scalarInversion (b c) (s i.succ)
  let BcoordCoord : (Fin 3 → C(I, ℝ)) → (Fin 3 → Fin n → ℝ) :=
    fun b c i => scalarInversion (b c) (s i.succ)
  let T3 : (Fin 3 → Fin n → ℝ) → (Fin n → Fin 3 → ℝ) := fun y i c => y c i
  let norm3 : (Fin n → Fin 3 → ℝ) → (Fin n → ℝ) :=
    fun Y i => Real.sqrt (Radial.nsq (Y i))
  have htarget : Measurable target := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.mul (ContinuousMap.measurable_eval (inverseTime (s i.succ)))
  have hBcoord : Measurable Bcoord := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro c
    exact (measurable_scalarInversion (s i.succ)).comp (measurable_pi_apply c)
  have hBcoordCoord : Measurable BcoordCoord := by
    apply Measurable.of_eval
    intro c
    apply Measurable.of_eval
    intro i
    exact (measurable_scalarInversion (s i.succ)).comp (measurable_pi_apply c)
  have hT3 : Measurable T3 := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro c
    exact (measurable_pi_apply i).comp (measurable_pi_apply c)
  have hnsq : Measurable (fun y : Fin 3 → ℝ => Radial.nsq y) := by
    unfold Radial.nsq
    fun_prop
  have hnorm3 : Measurable norm3 :=
    Measurable.of_eval fun i =>
      (Real.continuous_sqrt.measurable).comp (hnsq.comp (measurable_pi_apply i))
  have hcomp_path : target ∘ radialPath = norm3 ∘ Bcoord := by
    funext b i
    have hc : 0 ≤ 1 + (s i.succ : ℝ) := by positivity
    simp only [Function.comp_apply, target, Bcoord, norm3, scalarInversion,
      radialPath_apply, Radial.nsq]
    exact one_add_mul_sqrt_nsq hc (fun c : Fin 3 => b c (inverseTime (s i.succ)))
  have hbridge_law : (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
        BcoordCoord =
      (Measure.pi fun _ : Fin 3 => Q).map
        (fun f (c : Fin 3) (i : Fin n) => B (s i.succ) (f c)) := by
    have hpi1 := Measure.pi_map_pi (μ := fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ)))
      (f := fun _ (b : C(I, ℝ)) (i : Fin n) => scalarInversion b (s i.succ))
      (by
        intro c
        exact (Measurable.of_eval fun i : Fin n => measurable_scalarInversion (s i.succ)).aemeasurable)
    have hcoord_eq : (fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ)).map
          (fun (b : C(I, ℝ)) (i : Fin n) => scalarInversion b (s i.succ))) =
        (fun _ : Fin 3 => Q.map (fun (w : DLoc) (i : Fin n) => B (s i.succ) w)) := by
      funext c
      exact map_scalarInversion_eq_map_B (fun i : Fin n => s i.succ)
    rw [hpi1, hcoord_eq]
    exact (Measure.pi_map_pi (μ := fun _ : Fin 3 => Q)
      (f := fun _ (w : DLoc) (i : Fin n) => B (s i.succ) w)
      (by intro c; exact (Measurable.of_eval fun i : Fin n => measurable_B (s i.succ)).aemeasurable)).symm
  have hBcoord_law : (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
        Bcoord =
      (Measure.pi fun _ : Fin 3 => Q).map
        (fun f (i : Fin n) (c : Fin 3) => B (s i.succ) (f c)) := by
    have h1 : (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map Bcoord =
        ((Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map BcoordCoord).map T3 := by
      rw [Measure.map_map hT3 hBcoordCoord]
      rfl
    have h2 : (Measure.pi fun _ : Fin 3 => Q).map
          (fun f (i : Fin n) (c : Fin 3) => B (s i.succ) (f c)) =
        ((Measure.pi fun _ : Fin 3 => Q).map
          (fun f (c : Fin 3) (i : Fin n) => B (s i.succ) (f c))).map T3 := by
      have hmeas : Measurable (fun f : Fin 3 → DLoc =>
          fun (c : Fin 3) (i : Fin n) => B (s i.succ) (f c)) := by
        apply Measurable.of_eval
        intro c
        apply Measurable.of_eval
        intro i
        exact (measurable_B (s i.succ)).comp (measurable_pi_apply c)
      rw [Measure.map_map hT3 hmeas]
      rfl
    rw [h1, h2, hbridge_law]
  calc
    ((excursionLaw : Measure C(I, ℝ)).map target)
        = ((Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map radialPath).map
            target := by
          simp [excursionLaw]
    _ = (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
          (target ∘ radialPath) := by
          rw [Measure.map_map htarget measurable_radialPath]
    _ = (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map
          (norm3 ∘ Bcoord) := by rw [hcomp_path]
    _ = ((Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))).map Bcoord).map norm3 := by
          rw [Measure.map_map hnorm3 hBcoord]
    _ = ((Measure.pi fun _ : Fin 3 => Q).map
          (fun f (i : Fin n) (c : Fin 3) => B (s i.succ) (f c))).map norm3 := by
          rw [hBcoord_law]
    _ = ((Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))).withDensity
          (Radial.spatialW (gapExt s) 0)).map norm3 := by
          rw [pi_Q_positions_eq_spatialW_density s hs0 hs]
    _ = (ν n).withDensity (Radial.radialW (gap s) 0) :=
          map_norm_spatialW_eq_radialW s hs

/-- Finite-dimensional law equality between the time-inverted excursion and the Pitman
transform `R` under `Q`. -/
theorem map_excursionLaw_timeInversion_eq_map_R {n : ℕ} (s : Fin (n + 1) → ℝ≥0)
    (hs0 : s 0 = 0) (hs : StrictMono s) :
    ((excursionLaw : Measure C(I, ℝ)).map
        (fun e (i : Fin n) => (1 + (s i.succ : ℝ)) * e (inverseTime (s i.succ)))) =
      Q.map (fun w (i : Fin n) => R (s i.succ) w) :=
  (map_excursionLaw_timeInversion_eq_radialW s hs0 hs).trans
    (map_pitman_finite_eq_radialW s hs0 hs).symm

/-! ## Rational time sequences and finite-dimensional laws -/

/-- The time-inverted excursion evaluated at a nonnegative rational time. -/
noncomputable def rationalInversion (e : C(I, ℝ)) (q : ℚ≥0) : ℝ :=
  (1 + ((q : ℝ≥0) : ℝ)) * e (inverseTime (q : ℝ≥0))

/-- The Pitman transform `R` evaluated at a nonnegative rational time. -/
noncomputable def rationalR (w : DLoc) (q : ℚ≥0) : ℝ := R (q : ℝ≥0) w

/-- The finite-dimensional law identity for a finite set of positive rational times. -/
private lemma map_excursion_rational_eq_map_R_of_pos {J : Finset ℚ≥0}
    (h0 : (0 : ℚ≥0) ∉ J) :
    (excursionLaw : Measure C(I, ℝ)).map
        (fun e (q : J) => rationalInversion e q.1) =
      Q.map (fun w (q : J) => rationalR w q.1) := by
  let emb := J.orderEmbOfFin rfl
  let s : Fin (J.card + 1) → ℝ≥0 := Fin.cons 0 (fun i => (emb i : ℝ≥0))
  have hs0 : s 0 = 0 := rfl
  have hs : StrictMono s := by
    rw [show s = Fin.cons (0 : ℝ≥0) (fun i : Fin J.card => (emb i : ℝ≥0)) from rfl]
    rw [Fin.strictMono_cons]
    constructor
    · intro j
      have hmem : emb j ∈ J := J.orderEmbOfFin_mem rfl j
      have hne : (emb j : ℚ≥0) ≠ 0 := fun h => h0 (h ▸ hmem)
      exact NNReal.coe_pos.mpr (NNRat.cast_pos.mpr
        (lt_of_le_of_ne (emb j : ℚ≥0).2 (Ne.symm hne)))
    · intro i j hij
      exact NNReal.coe_lt_coe.mpr (NNRat.cast_lt.mpr (emb.strictMono hij))
  have hgrid0 := (map_excursionLaw_timeInversion_eq_radialW s hs0 hs).trans
    (map_pitman_finite_eq_radialW s hs0 hs).symm
  have hgrid : (excursionLaw : Measure C(I, ℝ)).map
        (fun e (i : Fin J.card) => rationalInversion e (emb i)) =
      Q.map (fun w (i : Fin J.card) => rationalR w (emb i)) := by
    simpa [s, rationalInversion, rationalR, emb] using hgrid0
  let eJ : J ≃ Fin J.card := (J.orderIsoOfFin rfl).toEquiv.symm
  let EJ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) eJ.symm
  have hEJ_apply (x : Fin J.card → ℝ) (q : J) : EJ x q = x (eJ q) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) eJ.symm x (eJ q)
    simpa [EJ] using h
  have hemb_eJ (q : J) : (emb (eJ q) : ℚ≥0) = q.1 := by
    change ((J.orderIsoOfFin rfl) (eJ q)).1 = q.1
    rw [show (J.orderIsoOfFin rfl) (eJ q) = q from (J.orderIsoOfFin rfl).apply_symm_apply q]
  have hmeas1 : Measurable (fun e : C(I, ℝ) =>
      fun i : Fin J.card => rationalInversion e (emb i)) :=
    Measurable.of_eval fun i => measurable_const.mul
      (ContinuousMap.measurable_eval (inverseTime ((emb i : ℚ≥0) : ℝ≥0)))
  have hmeas2 : Measurable (fun w : DLoc =>
      fun i : Fin J.card => rationalR w (emb i)) :=
    Measurable.of_eval fun i => measurable_R ((emb i : ℚ≥0) : ℝ≥0)
  have hmap := congrArg (fun μ : Measure (Fin J.card → ℝ) => μ.map EJ) hgrid
  rw [Measure.map_map EJ.measurable hmeas1, Measure.map_map EJ.measurable hmeas2] at hmap
  simp only [Function.comp_def] at hmap
  have hcomp1 : (fun e : C(I, ℝ) =>
        EJ (fun i : Fin J.card => rationalInversion e (emb i))) =
      fun e (q : J) => rationalInversion e q.1 := by
    funext e q
    rw [hEJ_apply]
    rw [hemb_eJ q]
  have hcomp2 : (fun w : DLoc =>
        EJ (fun i : Fin J.card => rationalR w (emb i))) =
      fun w (q : J) => rationalR w q.1 := by
    funext w q
    rw [hEJ_apply]
    rw [hemb_eJ q]
  rw [hcomp1, hcomp2] at hmap
  exact hmap


/-! Positive nonnegative rational times, used to code the positive time axis. -/

local instance pitmanExcursionCountableNNRat : Countable ℚ≥0 :=
  inferInstanceAs (Countable {q : ℚ // 0 ≤ q})

abbrev PosRatTime : Type := {q : ℚ≥0 // q ≠ 0}

private lemma map_excursion_posRat_eq_map_R (S : Finset PosRatTime) :
    (excursionLaw : Measure C(I, ℝ)).map
        (fun e (q : S) => rationalInversion e q.1.1) =
      Q.map (fun w (q : S) => rationalR w q.1.1) := by
  let J : Finset ℚ≥0 := S.image (fun q : PosRatTime => q.1)
  have h0 : (0 : ℚ≥0) ∉ J := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    exact a.2 ha
  have hJ := map_excursion_rational_eq_map_R_of_pos (J := J) h0
  let toJ : S → J := fun q => ⟨q.1.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩
  have htoJ_inj : Function.Injective toJ := by
    intro a b h
    have h1 : (toJ a).1 = (toJ b).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h1)
  have htoJ_surj : Function.Surjective toJ := by
    intro q
    obtain ⟨a, haS, haq⟩ := Finset.mem_image.mp q.2
    refine ⟨⟨a, haS⟩, ?_⟩
    exact Subtype.ext haq
  let eS : S ≃ J := Equiv.ofBijective toJ ⟨htoJ_inj, htoJ_surj⟩
  let EJ : (J → ℝ) ≃ᵐ (S → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) eS.symm
  have hEJ_apply (x : J → ℝ) (q : S) : EJ x q = x (eS q) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : S => ℝ) eS.symm x (eS q)
    simpa [EJ] using h
  have hmeas1 : Measurable (fun e : C(I, ℝ) =>
      fun q : J => rationalInversion e q.1) :=
    Measurable.of_eval fun q => measurable_const.mul
      (ContinuousMap.measurable_eval (inverseTime (q.1 : ℝ≥0)))
  have hmeas2 : Measurable (fun w : DLoc =>
      fun q : J => rationalR w q.1) :=
    Measurable.of_eval fun q => measurable_R (q.1 : ℝ≥0)
  have hmap := congrArg (fun μ : Measure (J → ℝ) => μ.map EJ) hJ
  rw [Measure.map_map EJ.measurable hmeas1, Measure.map_map EJ.measurable hmeas2] at hmap
  simp only [Function.comp_def] at hmap
  have hcomp1 : (fun e : C(I, ℝ) =>
        EJ (fun q : J => rationalInversion e q.1)) =
      fun e (q : S) => rationalInversion e q.1.1 := by
    funext e q
    rw [hEJ_apply]
    rfl
  have hcomp2 : (fun w : DLoc =>
        EJ (fun q : J => rationalR w q.1)) =
      fun w (q : S) => rationalR w q.1.1 := by
    funext w q
    rw [hEJ_apply]
    rfl
  rw [hcomp1, hcomp2] at hmap
  exact hmap


/-- The law of the rational-time restriction of the time-inverted excursion equals the law of
the rational-time restriction of `R` under `Q`. -/
private lemma map_excursion_posRat_eq_map_R_infinite :
    (excursionLaw : Measure C(I, ℝ)).map
        (fun e (q : PosRatTime) => rationalInversion e q.1) =
      Q.map (fun w (q : PosRatTime) => rationalR w q.1) := by
  have hmeasE : Measurable (fun e : C(I, ℝ) =>
      fun q : PosRatTime => rationalInversion e q.1) := by
    apply Measurable.of_eval
    intro q
    simpa [rationalInversion, scalarInversion] using
      measurable_scalarInversion ((q.1 : ℚ≥0) : ℝ≥0)
  have hmeasQ : Measurable (fun w : DLoc =>
      fun q : PosRatTime => rationalR w q.1) := by
    apply Measurable.of_eval
    intro q
    simpa only [rationalR] using measurable_R ((q.1 : ℚ≥0) : ℝ≥0)
  let P : ∀ S : Finset PosRatTime, Measure (S → ℝ) := fun S =>
    (excursionLaw : Measure C(I, ℝ)).map
      (fun e (q : S) => rationalInversion e q.1.1)
  have hEproj : IsProjectiveLimit
      ((excursionLaw : Measure C(I, ℝ)).map
        (fun e (q : PosRatTime) => rationalInversion e q.1)) P := by
    intro S
    change ((excursionLaw : Measure C(I, ℝ)).map
        (fun e (q : PosRatTime) => rationalInversion e q.1)).map S.restrict = _
    rw [Measure.map_map (Finset.measurable_restrict S) hmeasE]
    rfl
  have hQproj : IsProjectiveLimit
      (Q.map (fun w (q : PosRatTime) => rationalR w q.1)) P := by
    intro S
    change (Q.map (fun w (q : PosRatTime) => rationalR w q.1)).map S.restrict = _
    rw [Measure.map_map (Finset.measurable_restrict S) hmeasQ]
    exact (map_excursion_posRat_eq_map_R S).symm
  let nodeFiniteP : ∀ S : Finset PosRatTime, IsFiniteMeasure (P S) := fun S => by
    dsimp [P]
    infer_instance
  exact IsProjectiveLimit.unique hEproj hQproj


/-! ## Density and injectivity of rational time inversion -/

private lemma denseRange_posRatTime_coe :
    DenseRange (fun q : PosRatTime => ((q.1 : ℚ≥0) : ℝ≥0)) := by
  rw [Metric.denseRange_iff]
  intro x r hr
  let b : ℝ≥0 := ⟨(x : ℝ) + r / 2, by positivity⟩
  obtain ⟨q, hq0, hxq, hq⟩ :=
    (NNReal.lt_iff_exists_rat_btwn x b).mp (by
      change (x : ℝ) < (x : ℝ) + r / 2
      linarith)
  let qn : ℚ≥0 := ⟨q, hq0⟩
  have hq0R : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
  have hcoeq : ((qn : ℝ≥0) : ℝ) = (q : ℝ) := by
    calc
      ((qn : ℝ≥0) : ℝ) = (qn : ℝ) := by simp [NNRat.cast_def]
      _ = (q : ℝ) := by simp [qn]
  have htoNN : (qn : ℝ≥0) = Real.toNNReal q := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ hq0R]
    exact hcoeq
  have hq_ne : qn ≠ 0 := by
    intro h
    have hzero : (qn : ℝ≥0) = 0 := by simp [h]
    have hxqR : (x : ℝ) < ((qn : ℝ≥0) : ℝ) := by
      have h' := hxq
      rw [← htoNN] at h'
      exact_mod_cast h'
    rw [hzero] at hxqR
    exact (not_lt_of_ge x.2) hxqR
  refine ⟨⟨qn, hq_ne⟩, ?_⟩
  have hxq' : (x : ℝ) < (q : ℝ) := by
    have h' := hxq
    rw [← htoNN] at h'
    have h'' : (x : ℝ) < ((qn : ℝ≥0) : ℝ) := by exact_mod_cast h'
    rwa [hcoeq] at h''
  have hq' : (q : ℝ) < (x : ℝ) + r / 2 := by
    have h' := hq
    rw [← htoNN] at h'
    have h'' : ((qn : ℝ≥0) : ℝ) < (x : ℝ) + r / 2 := by
      exact_mod_cast h'
    rwa [hcoeq] at h''
  rw [NNReal.dist_eq, hcoeq, abs_lt]
  constructor <;> linarith [x.2]

private lemma denseRange_inverseTime_posRatTime :
    DenseRange (fun q : PosRatTime => inverseTime (q.1 : ℝ≥0)) := by
  rw [Metric.denseRange_iff]
  intro t ε hε
  by_cases ht0 : (t : ℝ) = 0
  · -- choose a large positive rational
    let m : ℕ := Nat.ceil (1 / ε) + 1
    have hm : 0 < m := Nat.succ_pos _
    let q : PosRatTime := ⟨(m : ℚ≥0), by exact_mod_cast (Nat.ne_of_gt hm)⟩
    refine ⟨q, ?_⟩
    have hqcoe : ((q.1 : ℚ≥0) : ℝ) = (m : ℝ) := by simp [q]
    have hm_gt : 1 / ε < (m : ℝ) := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (1 / ε) : ℝ) < (m : ℝ) := by
        dsimp [m]; push_cast; linarith
      exact lt_of_le_of_lt hceil this
    have hinv_lt : 1 / (1 + ((q.1 : ℚ≥0) : ℝ)) < ε := by
      rw [hqcoe]
      have hpos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have : 1 < ε * (m : ℝ) := by
        have h := (div_lt_iff₀ hε).mp hm_gt
        simpa [mul_comm] using h
      linarith
    rw [Subtype.dist_eq, Real.dist_eq, ht0, zero_sub, abs_neg,
      abs_of_nonneg (inverseTime _).2.1, inverseTime_coe]
    exact hinv_lt
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have htle : (t : ℝ) ≤ 1 := t.2.2
    let s0 : ℝ≥0 := ⟨1 / (t : ℝ) - 1, by
      have h1 : 1 ≤ 1 / (t : ℝ) := (one_le_div htpos).mpr htle
      linarith⟩
    have hinv0 : inverseTime s0 = t := by
      ext
      change (1 : ℝ) / (1 + ((1 / (t : ℝ) - 1) : ℝ)) = (t : ℝ)
      field_simp [htpos.ne']
      ring
    have hcont : ContinuousAt (fun s : ℝ≥0 => (inverseTime s : I)) s0 :=
      continuous_inverseTime.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδpos, hδ⟩ := hcont ε hε
    obtain ⟨q, hqdist⟩ := (Metric.denseRange_iff.mp denseRange_posRatTime_coe) s0 δ hδpos
    refine ⟨q, ?_⟩
    have hqdist' : dist ((q.1 : ℚ≥0) : ℝ≥0) s0 < δ := by
      simpa [dist_comm] using hqdist
    have h := hδ hqdist'
    rw [hinv0] at h
    simpa [dist_comm] using h


/-- The rational time inversion map on continuous paths is injective. -/
theorem rationalInversion_injective : Function.Injective rationalInversion := by
  intro e₁ e₂ h
  have hdense : DenseRange (fun q : PosRatTime => inverseTime (q.1 : ℝ≥0)) :=
    denseRange_inverseTime_posRatTime
  have heq_on : Set.EqOn (fun t : I => e₁ t) (fun t : I => e₂ t)
      (Set.range (fun q : PosRatTime => inverseTime (q.1 : ℝ≥0))) := by
    rintro t ⟨q, rfl⟩
    have hq := congrFun h q.1
    simp only [rationalInversion] at hq
    have hpos : (1 + ((q.1 : ℝ≥0) : ℝ)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos hq
  have hfun : (fun t : I => e₁ t) = (fun t : I => e₂ t) :=
    Continuous.ext_on hdense e₁.continuous e₂.continuous heq_on
  exact ContinuousMap.ext fun t => congrFun hfun t


/-! ## The rational code and the measurable realization -/

/-- The restriction of the time-inverted excursion to positive rational times. -/
noncomputable def rationalCode (e : C(I, ℝ)) : PosRatTime → ℝ :=
  fun q => rationalInversion e q.1

/-- The restriction of `R` to positive rational times. -/
noncomputable def rationalRCode (w : DLoc) : PosRatTime → ℝ :=
  fun q => rationalR w q.1

theorem measurable_rationalCode : Measurable rationalCode := by
  apply Measurable.of_eval
  intro q
  simpa [rationalCode, rationalInversion, scalarInversion] using
    measurable_scalarInversion ((q.1 : ℚ≥0) : ℝ≥0)

theorem measurable_rationalRCode : Measurable rationalRCode := by
  apply Measurable.of_eval
  intro q
  simpa only [rationalRCode, rationalR] using measurable_R ((q.1 : ℚ≥0) : ℝ≥0)

theorem map_rationalCode_eq_map_rationalRCode :
    (excursionLaw : Measure C(I, ℝ)).map rationalCode = Q.map rationalRCode := by
  change (excursionLaw : Measure C(I, ℝ)).map
      (fun e (q : PosRatTime) => rationalInversion e q.1) =
    Q.map (fun w (q : PosRatTime) => rationalR w q.1)
  exact map_excursion_posRat_eq_map_R_infinite

theorem rationalCode_injective : Function.Injective rationalCode := by
  intro e₁ e₂ h
  have heq_on : Set.EqOn (fun t : I => e₁ t) (fun t : I => e₂ t)
      (Set.range (fun q : PosRatTime => inverseTime (q.1 : ℝ≥0))) := by
    rintro t ⟨q, rfl⟩
    have hq := congrFun h q
    simp only [rationalCode, rationalInversion] at hq
    have hpos : (1 + ((q.1 : ℝ≥0) : ℝ)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos hq
  have hfun : (fun t : I => e₁ t) = (fun t : I => e₂ t) :=
    Continuous.ext_on denseRange_inverseTime_posRatTime e₁.continuous e₂.continuous heq_on
  exact ContinuousMap.ext fun t => congrFun hfun t

theorem measurableEmbedding_rationalCode : MeasurableEmbedding rationalCode :=
  measurable_rationalCode.measurableEmbedding rationalCode_injective

/-- The measurable realization of the standard Brownian excursion under the index-two local
stable law `Q`. -/
noncomputable def pitmanExcursion : DLoc → C(I, ℝ) :=
  fun w => measurableEmbedding_rationalCode.invFun (rationalRCode w)

theorem measurable_pitmanExcursion : Measurable pitmanExcursion :=
  measurableEmbedding_rationalCode.measurable_invFun.comp measurable_rationalRCode

private lemma rationalCode_pitmanExcursion_eq_ae :
    ∀ᵐ w ∂Q, rationalCode (pitmanExcursion w) = rationalRCode w := by
  have hrange_meas : MeasurableSet (Set.range rationalCode) :=
    measurableEmbedding_rationalCode.measurableSet_range
  have hae_push : ∀ᵐ y ∂(Q.map rationalRCode), y ∈ Set.range rationalCode := by
    rw [← map_rationalCode_eq_map_rationalRCode]
    exact ae_map_mem_range hrange_meas measurable_rationalCode.aemeasurable
  have hae_range : ∀ᵐ w ∂Q, rationalRCode w ∈ Set.range rationalCode :=
    (ae_map_iff measurable_rationalRCode.aemeasurable hrange_meas).mp hae_push
  filter_upwards [hae_range] with w hw
  obtain ⟨e, he⟩ := hw
  have hinv : measurableEmbedding_rationalCode.invFun (rationalCode e) = e :=
    measurableEmbedding_rationalCode.leftInverse_invFun e
  change rationalCode (measurableEmbedding_rationalCode.invFun (rationalRCode w)) = rationalRCode w
  rw [← he, hinv]

theorem hasLaw_pitmanExcursion :
    HasLaw pitmanExcursion (excursionLaw : Measure C(I, ℝ)) Q := by
  refine ⟨measurable_pitmanExcursion.aemeasurable, ?_⟩
  have hcomp : Q.map (rationalCode ∘ pitmanExcursion) = Q.map rationalRCode := by
    apply Measure.map_congr
    filter_upwards [rationalCode_pitmanExcursion_eq_ae] with w hw
    exact hw
  have h1 : Q.map (rationalCode ∘ pitmanExcursion) =
      (Q.map pitmanExcursion).map rationalCode := by
    rw [Measure.map_map measurable_rationalCode measurable_pitmanExcursion]
  have h2 : (Q.map pitmanExcursion).map rationalCode =
      (excursionLaw : Measure C(I, ℝ)).map rationalCode := by
    rw [← h1, hcomp, map_rationalCode_eq_map_rationalRCode]
  exact MeasurableEmbedding.map_injective measurableEmbedding_rationalCode h2

/-- Almost sure recovery of the Pitman transform from the measurable realization. -/
theorem ae_pitmanExcursion_eq_R :
    ∀ᵐ w ∂Q, ∀ s : ℝ≥0,
      (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w := by
  filter_upwards [rationalCode_pitmanExcursion_eq_ae, ae_continuous_R] with w hw hcont
  have hfcont : Continuous (fun s : ℝ≥0 =>
      (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s)) := by
    have h1 : Continuous (fun s : ℝ≥0 => (1 + (s : ℝ) : ℝ)) := by fun_prop
    have h2 : Continuous (fun s : ℝ≥0 => pitmanExcursion w (inverseTime s)) :=
      (pitmanExcursion w).continuous.comp continuous_inverseTime
    exact h1.mul h2
  have heqfun : (fun s : ℝ≥0 => (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s)) =
      fun s : ℝ≥0 => R s w := by
    apply DenseRange.equalizer denseRange_posRatTime_coe hfcont hcont
    funext q
    have hq := congrFun hw q
    simpa [rationalCode, rationalRCode, rationalInversion, rationalR] using hq
  intro s
  exact congrFun heqfun s

/-- Almost sure time-inversion identity in the coordinates `(w.1, localTime)`. -/
theorem ae_pitmanExcursion_timeInversion :
    ∀ᵐ w ∂Q, ∀ s : ℝ≥0,
      (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) =
        (w.1 s + 2 * localTime w s) / Real.sqrt 2 := by
  filter_upwards [ae_pitmanExcursion_eq_R] with w hw s
  rw [hw s, R_eq_add_localTime]

end AdditiveCoalescentCoupling.Pitman
