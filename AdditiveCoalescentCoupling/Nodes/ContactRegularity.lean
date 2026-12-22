module

public import AdditiveCoalescentCoupling.Defs.Contact
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Rat

/-!
# Contact regularity, measurable ranking and reconstruction (Proposition 3.15, Lemma 3.16)

Node F7: deterministic regularity of the contact process `P_t(f)`, measurability of `contactTime`,
rational reconstruction of a regular contact path, ranked jump enumeration with ties, measurability
of the rescaled jump pieces, and single-point reconstruction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace ContactRegularity

/-! ## F7.2 — Deterministic regularity of the contact process -/

/-- The set of positive contact points of `f` at level `t`. -/
def contactSet (f : C(I, ℝ)) (t : ℝ) : Set I :=
  {u : I | 0 < (u : ℝ) ∧ f u - t * (u : ℝ) = 0}

lemma contactTime_eq_sInf (f : C(I, ℝ)) (t : ℝ) :
    contactTime f t = sInf ((fun u : I => (u : ℝ)) '' contactSet f t) := rfl

lemma contactTime_nonneg (f : C(I, ℝ)) (t : ℝ) : 0 ≤ contactTime f t := by
  rw [contactTime_eq_sInf]
  rcases (contactSet f t).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h]; simp
  · refine le_csInf ⟨(u : ℝ), ⟨u, hu, rfl⟩⟩ ?_
    rintro x ⟨v, hv, rfl⟩
    exact le_of_lt hv.1

lemma contactTime_le_one (f : C(I, ℝ)) (t : ℝ) : contactTime f t ≤ 1 := by
  rw [contactTime_eq_sInf]
  rcases (contactSet f t).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h]; simp
  · have hle : sInf ((fun u : I => (u : ℝ)) '' contactSet f t) ≤ (u : ℝ) :=
      csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ⟨u, hu, rfl⟩
    exact hle.trans u.2.2

/-- When the contact time is positive, the infimum is attained. -/
lemma contactTime_apply_eq (f : C(I, ℝ)) (t : ℝ) (hP : 0 < contactTime f t) :
    f ⟨contactTime f t, le_of_lt hP, contactTime_le_one f t⟩ = t * contactTime f t := by
  set P := contactTime f t with hPdef
  set S : Set ℝ := (fun u : I => (u : ℝ)) '' contactSet f t with hSdef
  have hP_eq : P = sInf S := contactTime_eq_sInf f t
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h] at hP_eq
      simp at hP_eq
      linarith
    · exact h
  let g : ℝ → ℝ := fun x => f (projIcc (0 : ℝ) 1 zero_le_one x) -
    t * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hgcont : Continuous g := by
    fun_prop
  have hS_eq : S = Icc P 1 ∩ g ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨?_, u.2.2⟩, ?_⟩
      · exact csInf_le ⟨0, by rintro y ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ⟨u, hu, rfl⟩
      · have hx : (u : ℝ) ∈ Icc (0 : ℝ) 1 := u.2
        have hproj : projIcc (0 : ℝ) 1 zero_le_one (u : ℝ) = u :=
          projIcc_of_mem zero_le_one hx
        show g (u : ℝ) = 0
        simp only [g, hproj]
        exact hu.2
    · rintro ⟨⟨hPx, hx1⟩, hgx⟩
      have hx0 : 0 ≤ x := le_of_lt (lt_of_lt_of_le hP hPx)
      have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hproj : projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hmem⟩ :=
        projIcc_of_mem zero_le_one hmem
      refine ⟨⟨x, hmem⟩, ⟨lt_of_lt_of_le hP hPx, ?_⟩, rfl⟩
      change g x = 0 at hgx
      simp only [g, hproj] at hgx
      linarith
  have hclosed : IsClosed (Icc P 1 ∩ g ⁻¹' {0}) :=
    isClosed_Icc.inter (isClosed_singleton.preimage hgcont)
  have hAne : (Icc P 1 ∩ g ⁻¹' {0}).Nonempty := by
    rw [← hS_eq]; exact hSne
  have hbdd : BddBelow (Icc P 1 ∩ g ⁻¹' {0}) :=
    ⟨P, fun x hx => hx.1.1⟩
  have hmem : sInf (Icc P 1 ∩ g ⁻¹' {0}) ∈ Icc P 1 ∩ g ⁻¹' {0} :=
    hclosed.csInf_mem hAne hbdd
  have hsinf : sInf (Icc P 1 ∩ g ⁻¹' {0}) = P := by
    rw [← hS_eq]; exact hP_eq.symm
  rw [hsinf] at hmem
  have hgP : g P = 0 := hmem.2
  have hPmem : P ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hP, contactTime_le_one f t⟩
  have hproj : projIcc (0 : ℝ) 1 zero_le_one P = ⟨P, hPmem⟩ :=
    projIcc_of_mem zero_le_one hPmem
  simp only [g, hproj] at hgP
  have hsub_eq : (⟨P, hPmem⟩ : I) = ⟨contactTime f t, le_of_lt hP, contactTime_le_one f t⟩ := by
    ext
    exact hPdef.symm
  rw [hsub_eq] at hgP
  rw [hPdef] at hgP
  linarith

/-- A uniform absolute bound for a continuous function on `[0,1]`. -/
lemma exists_abs_bound_apply (f : C(I, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : I, |f u| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  have hu := hC u (mem_univ u)
  rw [Real.norm_eq_abs] at hu
  exact hu.trans (le_max_left _ _)

/-- Key comparison: before the first contact at a rational level, `f(u) / u > q`. -/
lemma ratio_gt_of_lt_contactTime (f : C(I, ℝ))
    (hpos : ∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ))
    (hlt : ∀ q : ℚ, 0 < q → contactTime f (q : ℝ) < 1)
    {q : ℚ} (hq : 0 < q) {u : I} (hu : 0 < (u : ℝ))
    (huP : (u : ℝ) < contactTime f (q : ℝ)) :
    (q : ℝ) < f u / (u : ℝ) := by
  by_contra hle
  push Not at hle
  have hfu_le : f u ≤ (q : ℝ) * (u : ℝ) := by
    rwa [div_le_iff₀ hu] at hle
  have hfu_lt : f u < (q : ℝ) * (u : ℝ) := by
    refine lt_of_le_of_ne hfu_le ?_
    intro heq
    have hu_set : u ∈ contactSet f (q : ℝ) := ⟨hu, by linarith⟩
    have hleP : contactTime f (q : ℝ) ≤ (u : ℝ) := by
      rw [contactTime_eq_sInf]
      exact csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ⟨u, hu_set, rfl⟩
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_abs_bound_apply f
  obtain ⟨q', hq'⟩ := exists_rat_gt (max (q : ℝ) (C / (u : ℝ)))
  have hq'q : (q : ℝ) < (q' : ℝ) := (le_max_left _ _).trans_lt hq'
  have hq'C : C / (u : ℝ) < (q' : ℝ) := (le_max_right _ _).trans_lt hq'
  have hq'pos : 0 < q' := Rat.cast_pos.mp (lt_trans (Rat.cast_pos.mpr hq) hq'q)
  set P' := contactTime f (q' : ℝ) with hP'def
  have hP'pos : 0 < P' := hpos q' hq'pos
  have hP'lt : P' < 1 := hlt q' hq'pos
  let v : I := ⟨P', le_of_lt hP'pos, le_of_lt hP'lt⟩
  have hv_eq : f v = (q' : ℝ) * P' := by
    simpa [v, P'] using contactTime_apply_eq f (q' : ℝ) hP'pos
  have hP'u : P' < (u : ℝ) := by
    by_contra hge
    push Not at hge
    have hratio_bound : f v / (v : ℝ) ≤ C / (u : ℝ) := by
      rw [div_le_div_iff₀ hP'pos hu]
      have hv1 : f v ≤ C := (le_abs_self _).trans (hC v)
      have hCu : C * (u : ℝ) ≤ C * P' := mul_le_mul_of_nonneg_left hge hC0
      exact (mul_le_mul_of_nonneg_right hv1 (le_of_lt hu)).trans hCu
    have hq'le : (q' : ℝ) ≤ C / (u : ℝ) := by
      have h1 : (q' : ℝ) = f v / P' := by
        rw [hv_eq]; field_simp
      rw [h1]
      exact hratio_bound
    linarith
  have hv_gt : (q : ℝ) * (v : ℝ) < f v := by
    rw [hv_eq]
    exact mul_lt_mul_of_pos_right hq'q hP'pos
  let φ : ℝ → ℝ := fun x => f (projIcc (0 : ℝ) 1 zero_le_one x) -
    (q : ℝ) * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hφcont : Continuous φ := by fun_prop
  have hφP' : 0 < φ P' := by
    have hmem : P' ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hP'pos, le_of_lt hP'lt⟩
    have hp : projIcc (0 : ℝ) 1 zero_le_one P' = v :=
      projIcc_of_mem zero_le_one hmem
    simp only [φ, hp, v]
    linarith
  have hφu : φ (u : ℝ) < 0 := by
    have hmem : (u : ℝ) ∈ Icc (0 : ℝ) 1 := u.2
    have hp : projIcc (0 : ℝ) 1 zero_le_one (u : ℝ) = u :=
      projIcc_of_mem zero_le_one hmem
    simp only [φ, hp]
    linarith
  have hIVT := intermediate_value_Icc' (le_of_lt hP'u) hφcont.continuousOn
  have hzero_mem : (0 : ℝ) ∈ Icc (φ (u : ℝ)) (φ P') := ⟨le_of_lt hφu, le_of_lt hφP'⟩
  obtain ⟨w, hwIcc, hwzero⟩ := hIVT hzero_mem
  have hw_gt : P' < w := by
    refine lt_of_le_of_ne hwIcc.1 ?_
    intro hweq
    rw [← hweq] at hwzero
    linarith
  have hw_lt_u : w < (u : ℝ) := by
    refine lt_of_le_of_ne hwIcc.2 ?_
    intro hweq
    rw [hweq] at hwzero
    linarith
  have hw0 : 0 ≤ w := le_of_lt (lt_trans hP'pos hw_gt)
  have hw1 : w ≤ 1 := le_of_lt (lt_trans hw_lt_u (lt_of_lt_of_le huP (contactTime_le_one f (q : ℝ))))
  let wI : I := ⟨w, hw0, hw1⟩
  have hprojw : projIcc (0 : ℝ) 1 zero_le_one w = wI :=
    projIcc_of_mem zero_le_one ⟨hw0, hw1⟩
  have hw_contact : wI ∈ contactSet f (q : ℝ) := by
    refine ⟨lt_trans hP'pos hw_gt, ?_⟩
    simp only [φ, hprojw] at hwzero
    linarith
  have hleP' : contactTime f (q : ℝ) ≤ w := by
    rw [contactTime_eq_sInf]
    exact csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ⟨wI, hw_contact, rfl⟩
  linarith

/-- `f(u)/u → ∞` as `u ↓ 0`. -/
lemma ratio_tendsto_atTop (f : C(I, ℝ))
    (hpos : ∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ))
    (hlt : ∀ q : ℚ, 0 < q → contactTime f (q : ℝ) < 1) :
    Tendsto (fun u : I => f u / (u : ℝ)) (𝓝[>] (0 : I)) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨q, hqM⟩ := exists_rat_gt (max M 0)
  have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt (le_max_right M 0) hqM)
  have hMq : M < (q : ℝ) := lt_of_le_of_lt (le_max_left M 0) hqM
  have hPpos : 0 < contactTime f (q : ℝ) := hpos q hqpos
  have hPlt : contactTime f (q : ℝ) < 1 := hlt q hqpos
  let δ : I := ⟨contactTime f (q : ℝ), le_of_lt hPpos, le_of_lt hPlt⟩
  have hδpos : (0 : I) < δ := hPpos
  have hmem : Ioo (0 : I) δ ∈ 𝓝[>] (0 : I) := Ioo_mem_nhdsGT hδpos
  refine Filter.mem_of_superset hmem ?_
  intro u hu
  have hu0 : 0 < (u : ℝ) := hu.1
  have huδ : (u : ℝ) < contactTime f (q : ℝ) := hu.2
  have := ratio_gt_of_lt_contactTime f hpos hlt hqpos hu0 huδ
  exact (lt_trans hMq this).le

/-- The endpoint value `f(1) = 0`. -/
lemma f_one_eq_zero (f : C(I, ℝ))
    (hpos : ∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ))
    (_hlt : ∀ q : ℚ, 0 < q → contactTime f (q : ℝ) < 1)
    (hlim : Tendsto (fun q : ℚ => contactTime f (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 1)) :
    f 1 = 0 := by
  have hproj : Tendsto (fun q : ℚ => projIcc (0 : ℝ) 1 zero_le_one (contactTime f (q : ℝ)))
      (𝓝[>] (0 : ℚ)) (𝓝 (1 : I)) := by
    rw [tendsto_subtype_rng]
    have hcont : Continuous (fun x : ℝ => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    have hc := (hcont.tendsto (1 : ℝ)).comp hlim
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    have h2 : (projIcc (0 : ℝ) 1 zero_le_one (1 : ℝ) : ℝ) = 1 := by
      simp [projIcc_right]
    simpa only [Function.comp_def, h1, h2] using hc
  have h1 : Tendsto (fun q : ℚ => f (projIcc (0 : ℝ) 1 zero_le_one (contactTime f (q : ℝ))))
      (𝓝[>] (0 : ℚ)) (𝓝 (f 1)) := (f.continuous.tendsto 1).comp hproj
  have hqcont : Continuous (fun q : ℚ => (q : ℝ)) :=
    Rat.isUniformEmbedding_coe_real.isEmbedding.continuous
  have hq0 : Tendsto (fun q : ℚ => (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 0) := by
    have h := (hqcont.tendsto (0 : ℚ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℚ)))
    simpa using h
  have h2 : Tendsto (fun q : ℚ => (q : ℝ) * contactTime f (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 0) := by
    have := hq0.mul hlim
    simpa using this
  have hEq : ∀ᶠ q : ℚ in 𝓝[>] (0 : ℚ),
      f (projIcc (0 : ℝ) 1 zero_le_one (contactTime f (q : ℝ))) =
        (q : ℝ) * contactTime f (q : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hP0 : 0 < contactTime f (q : ℝ) := hpos q hq
    have hPm : contactTime f (q : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hP0, contactTime_le_one f (q : ℝ)⟩
    rw [projIcc_of_mem zero_le_one hPm]
    exact contactTime_apply_eq f (q : ℝ) hP0
  have h1' : Tendsto (fun q : ℚ => (q : ℝ) * contactTime f (q : ℝ))
      (𝓝[>] (0 : ℚ)) (𝓝 (f 1)) := h1.congr' hEq
  exact tendsto_nhds_unique h1' h2

/-- `f > 0` on `(0,1)`. -/
lemma f_pos_of_mem_Ioo (f : C(I, ℝ))
    (hpos : ∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ))
    (hlt : ∀ q : ℚ, 0 < q → contactTime f (q : ℝ) < 1)
    (hlim : Tendsto (fun q : ℚ => contactTime f (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 1))
    {x : I} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) : 0 < f x := by
  by_contra hle
  push Not at hle
  have hev : ∀ᶠ q : ℚ in 𝓝[>] (0 : ℚ),
      0 < q ∧ (x : ℝ) < contactTime f (q : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (Ioi_mem_nhds hx1)] with q hq hqx
    exact ⟨hq, hqx⟩
  obtain ⟨q, hq0, hqx⟩ := hev.exists
  have hq := ratio_gt_of_lt_contactTime f hpos hlt hq0 hx0 hqx
  have hqf : (q : ℝ) * (x : ℝ) < f x := (lt_div_iff₀ hx0).mp hq
  have hpos' : 0 < (q : ℝ) * (x : ℝ) := mul_pos (Rat.cast_pos.mpr hq0) hx0
  linarith

/-- For `t > 0`, `P_t(f) > 0` and `P_t(f) < 1`. -/
lemma contactTime_pos_and_lt_one (f : C(I, ℝ)) (hf1 : f 1 = 0)
    (hratio : Tendsto (fun u : I => f u / (u : ℝ)) (𝓝[>] (0 : I)) atTop)
    {t : ℝ} (ht : 0 < t) : 0 < contactTime f t ∧ contactTime f t < 1 := by
  obtain ⟨a, ha0, hsub⟩ := (nhdsGT_basis_of_exists_gt (a := (0 : I)) ⟨1, by simp⟩).mem_iff.1
    (hratio.eventually (Ioi_mem_atTop t))
  have ha0R : (0 : ℝ) < (a : ℝ) := ha0
  have ha_le1 : (a : ℝ) ≤ 1 := a.2.2
  let b : I := ⟨min ((a : ℝ) / 2) (1 / 2), le_min (by linarith) (by norm_num), by
    exact (min_le_right _ _).trans (by norm_num)⟩
  have hb0 : 0 < (b : ℝ) := by
    simp only [b]; exact lt_min (by linarith) (by norm_num)
  have hb_le_half : (b : ℝ) ≤ (a : ℝ) / 2 := min_le_left _ _
  have hb_lt_a : (b : ℝ) < (a : ℝ) := by linarith
  have hb_lt1 : (b : ℝ) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hfb : t < f b / (b : ℝ) := hsub ⟨hb0, hb_lt_a⟩
  have hfb' : t * (b : ℝ) < f b := (lt_div_iff₀ hb0).mp hfb
  let φ : ℝ → ℝ := fun x => f (projIcc (0 : ℝ) 1 zero_le_one x) -
    t * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hφcont : Continuous φ := by fun_prop
  have hφb : 0 < φ (b : ℝ) := by
    have hp : projIcc (0 : ℝ) 1 zero_le_one (b : ℝ) = b :=
      projIcc_of_mem zero_le_one ⟨le_of_lt hb0, le_of_lt hb_lt1⟩
    simp only [φ, hp]
    linarith
  have hφ1 : φ 1 < 0 := by
    have hp : projIcc (0 : ℝ) 1 zero_le_one (1 : ℝ) = (1 : I) :=
      projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
    simp only [φ, hp, hf1]
    norm_num
    exact ht
  have hIVT := intermediate_value_Icc' (le_of_lt hb_lt1) hφcont.continuousOn
  have hzero_mem : (0 : ℝ) ∈ Icc (φ 1) (φ (b : ℝ)) := ⟨le_of_lt hφ1, le_of_lt hφb⟩
  obtain ⟨w, hwIcc, hwzero⟩ := hIVT hzero_mem
  have hw_gt : (b : ℝ) < w := by
    refine lt_of_le_of_ne hwIcc.1 ?_
    intro hweq
    rw [← hweq] at hwzero
    linarith
  have hw_lt1 : w < 1 := by
    refine lt_of_le_of_ne hwIcc.2 ?_
    intro hweq
    rw [hweq] at hwzero
    linarith
  have hw0 : 0 ≤ w := le_of_lt (lt_trans hb0 hw_gt)
  have hw1 : w ≤ 1 := le_of_lt hw_lt1
  let wI : I := ⟨w, hw0, hw1⟩
  have hpw : projIcc (0 : ℝ) 1 zero_le_one w = wI :=
    projIcc_of_mem zero_le_one ⟨hw0, hw1⟩
  have hw_contact : wI ∈ contactSet f t := by
    refine ⟨lt_trans hb0 hw_gt, ?_⟩
    simp only [φ, hpw] at hwzero
    linarith
  constructor
  · rw [contactTime_eq_sInf]
    have hw_mem : (wI : ℝ) ∈ (fun u : I => (u : ℝ)) '' contactSet f t :=
      ⟨wI, hw_contact, rfl⟩
    have hle_b : (b : ℝ) ≤ sInf ((fun u : I => (u : ℝ)) '' contactSet f t) := by
      refine le_csInf ⟨(wI : ℝ), hw_mem⟩ ?_
      rintro x ⟨v, hv, rfl⟩
      by_contra hlt'
      push Not at hlt'
      have hv_lt_a : (v : ℝ) < (a : ℝ) := lt_trans hlt' hb_lt_a
      have hratio := hsub (show v ∈ Ioo (0 : I) a from ⟨hv.1, hv_lt_a⟩)
      have htuv : t * (v : ℝ) < f v := (lt_div_iff₀ hv.1).mp hratio
      linarith [hv.2]
    exact lt_of_lt_of_le hb0 hle_b
  · rw [contactTime_eq_sInf]
    have hw_mem : (wI : ℝ) ∈ (fun u : I => (u : ℝ)) '' contactSet f t :=
      ⟨wI, hw_contact, rfl⟩
    exact (csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ hw_mem).trans_lt hw_lt1

/-- For `t > 0`, before the first contact at level `t`, `f(u) / u > t`. -/
lemma ratio_gt_of_lt_contactTime_of_pos (f : C(I, ℝ))
    (hratio : Tendsto (fun u : I => f u / (u : ℝ)) (𝓝[>] (0 : I)) atTop)
    {t : ℝ} (_ht : 0 < t) {u : I} (hu : 0 < (u : ℝ))
    (huP : (u : ℝ) < contactTime f t) :
    t < f u / (u : ℝ) := by
  by_contra hle
  push Not at hle
  have hfu_le : f u ≤ t * (u : ℝ) := by
    rwa [div_le_iff₀ hu] at hle
  have hfu_lt : f u < t * (u : ℝ) := by
    refine lt_of_le_of_ne hfu_le ?_
    intro heq
    have hu_set : u ∈ contactSet f t := ⟨hu, by linarith⟩
    have hleP : contactTime f t ≤ (u : ℝ) := by
      rw [contactTime_eq_sInf]
      exact csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ⟨u, hu_set, rfl⟩
    linarith
  obtain ⟨a, ha0, hsub⟩ := (nhdsGT_basis_of_exists_gt (a := (0 : I)) ⟨1, by simp⟩).mem_iff.1
    (hratio.eventually (Ioi_mem_atTop t))
  have ha0R : (0 : ℝ) < (a : ℝ) := ha0
  have hu_le1 : (u : ℝ) ≤ 1 := u.2.2
  let v : I := ⟨min ((a : ℝ) / 2) ((u : ℝ) / 2), le_min (by linarith) (by linarith), by
    have h1 : min ((a : ℝ) / 2) ((u : ℝ) / 2) ≤ (u : ℝ) / 2 := min_le_right _ _
    linarith⟩
  have hv0 : 0 < (v : ℝ) := by
    simp only [v]; exact lt_min (by linarith) (by linarith)
  have hv_lt_a : (v : ℝ) < (a : ℝ) := by
    have h1 : (v : ℝ) ≤ (a : ℝ) / 2 := min_le_left _ _
    linarith
  have hv_lt_u : (v : ℝ) < (u : ℝ) := by
    have h1 : (v : ℝ) ≤ (u : ℝ) / 2 := min_le_right _ _
    linarith
  have hfv : t < f v / (v : ℝ) := hsub ⟨hv0, hv_lt_a⟩
  have hfv' : t * (v : ℝ) < f v := (lt_div_iff₀ hv0).mp hfv
  let φ : ℝ → ℝ := fun x => f (projIcc (0 : ℝ) 1 zero_le_one x) -
    t * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hφcont : Continuous φ := by fun_prop
  have hv1 : (v : ℝ) ≤ 1 := le_of_lt (lt_trans hv_lt_u (lt_of_lt_of_le huP (contactTime_le_one f t)))
  have hφv : 0 < φ (v : ℝ) := by
    have hp : projIcc (0 : ℝ) 1 zero_le_one (v : ℝ) = v :=
      projIcc_of_mem zero_le_one ⟨le_of_lt hv0, hv1⟩
    simp only [φ, hp, v]
    linarith
  have hφu : φ (u : ℝ) < 0 := by
    have hp : projIcc (0 : ℝ) 1 zero_le_one (u : ℝ) = u :=
      projIcc_of_mem zero_le_one u.2
    simp only [φ, hp]
    linarith
  have hIVT := intermediate_value_Icc' (le_of_lt hv_lt_u) hφcont.continuousOn
  have hzero_mem : (0 : ℝ) ∈ Icc (φ (u : ℝ)) (φ (v : ℝ)) := ⟨le_of_lt hφu, le_of_lt hφv⟩
  obtain ⟨w, hwIcc, hwzero⟩ := hIVT hzero_mem
  have hw_gt : (v : ℝ) < w := by
    refine lt_of_le_of_ne hwIcc.1 ?_
    intro hweq
    rw [← hweq] at hwzero
    linarith
  have hw_lt_u : w < (u : ℝ) := by
    refine lt_of_le_of_ne hwIcc.2 ?_
    intro hweq
    rw [hweq] at hwzero
    linarith
  have hw0 : 0 ≤ w := le_of_lt (lt_trans hv0 hw_gt)
  have hw1 : w ≤ 1 := le_of_lt (lt_trans hw_lt_u (lt_of_lt_of_le huP (contactTime_le_one f t)))
  let wI : I := ⟨w, hw0, hw1⟩
  have hprojw : projIcc (0 : ℝ) 1 zero_le_one w = wI :=
    projIcc_of_mem zero_le_one ⟨hw0, hw1⟩
  have hw_contact : wI ∈ contactSet f t := by
    refine ⟨lt_trans hv0 hw_gt, ?_⟩
    simp only [φ, hprojw] at hwzero
    linarith
  have hleP : contactTime f t ≤ w := by
    rw [contactTime_eq_sInf]
    exact csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ⟨wI, hw_contact, rfl⟩
  linarith

/-- At level `0`, the contact time is `1`. -/
lemma contactTime_zero_eq_one (f : C(I, ℝ))
    (hfpos : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < f u) (hf1 : f 1 = 0) :
    contactTime f 0 = 1 := by
  rw [contactTime_eq_sInf]
  have hset : ((fun u : I => (u : ℝ)) '' contactSet f 0) = {1} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hfu : f u = 0 := by simpa using hu.2
      by_contra hne
      have hlt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hne
      exact (ne_of_gt (hfpos u hu.1 hlt)) hfu
    · intro hx
      rw [mem_singleton_iff] at hx
      refine ⟨(1 : I), ⟨zero_lt_one, ?_⟩, ?_⟩
      · simp [hf1]
      · exact hx.symm
  rw [hset]
  simp

/-- Strict antitonicity of the contact time on `[0, ∞)`. -/
lemma contactTime_strictAnti (f : C(I, ℝ))
    (hratio : Tendsto (fun u : I => f u / (u : ℝ)) (𝓝[>] (0 : I)) atTop)
    (hf1 : f 1 = 0)
    (hfpos : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < f u)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) : contactTime f s < contactTime f t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [contactTime_zero_eq_one f hfpos hf1]
    exact (contactTime_pos_and_lt_one f hf1 hratio hts).2
  · by_contra hle
    push Not at hle
    have hPt_pos : 0 < contactTime f t := (contactTime_pos_and_lt_one f hf1 hratio htpos).1
    have hPt_lt : contactTime f t < 1 := (contactTime_pos_and_lt_one f hf1 hratio htpos).2
    let uPt : I := ⟨contactTime f t, le_of_lt hPt_pos, le_of_lt hPt_lt⟩
    have huPt : (uPt : ℝ) = contactTime f t := rfl
    have hcont_t : f uPt = t * contactTime f t := contactTime_apply_eq f t hPt_pos
    have hPt_lt_Ps : contactTime f t < contactTime f s := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hPs_pos : 0 < contactTime f s := by rw [← heq]; exact hPt_pos
      have hsub : (⟨contactTime f s, le_of_lt hPs_pos,
          le_of_lt (by rw [← heq]; exact hPt_lt)⟩ : I) = uPt := by
        ext
        exact heq.symm
      have hcont_s : f uPt = s * contactTime f s := by
        rw [← hsub]
        exact contactTime_apply_eq f s hPs_pos
      have hmul : t * contactTime f t = s * contactTime f s := by
        rw [← hcont_t, hcont_s]
      rw [heq] at hmul
      have hzero : (t - s) * contactTime f s = 0 := by linarith
      have hts' : t - s = 0 := (mul_eq_zero.mp hzero).resolve_right hPs_pos.ne'
      linarith
    have hratio_ts : s < f uPt / (uPt : ℝ) :=
      ratio_gt_of_lt_contactTime_of_pos (t := s) f hratio (lt_trans htpos hts) hPt_pos (by
        rw [huPt]; exact hPt_lt_Ps)
    have hsmul : s * contactTime f t < f uPt := by
      rw [huPt] at hratio_ts
      exact (lt_div_iff₀ hPt_pos).mp hratio_ts
    nlinarith [hsmul, hcont_t, hPt_pos, hts]

/-- `P_t(f) → 0` as `t → ∞`. -/
lemma contactTime_tendsto_zero_atTop (f : C(I, ℝ)) :
    Tendsto (contactTime f) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_bound_apply f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let a : ℝ := min (ε / 2) (1 / 2)
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have ha_lt_eps : a < ε := by
    have : a ≤ ε / 2 := min_le_left _ _
    linarith
  let M : ℝ := C / a
  refine ⟨max M 0 + 1, fun t ht => ?_⟩
  have htM : M < t := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have hno_contact : ∀ u : I, (a : ℝ) ≤ (u : ℝ) → f u - t * (u : ℝ) < 0 := by
    intro u hu
    have hu0 : 0 < (u : ℝ) := lt_of_lt_of_le ha0 hu
    have hfu_le : f u ≤ |f u| := le_abs_self _
    have hfuC : |f u| ≤ C := hC u
    have hratio : f u / (u : ℝ) ≤ C / a := by
      rw [div_le_div_iff₀ hu0 ha0]
      have h1 : f u * (a : ℝ) ≤ C * (a : ℝ) :=
        mul_le_mul_of_nonneg_right (hfu_le.trans hfuC) (le_of_lt ha0)
      have h2 : C * (a : ℝ) ≤ C * (u : ℝ) := mul_le_mul_of_nonneg_left hu hC0
      linarith
    have hlt : f u / (u : ℝ) < t := lt_of_le_of_lt hratio htM
    have := (div_lt_iff₀ hu0).mp hlt
    linarith
  have hlt_a : contactTime f t < a := by
    rw [contactTime_eq_sInf]
    rcases (contactSet f t).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h]; simp; exact ha0
    · have hu_lt_a : (u : ℝ) < a := by
        by_contra hge
        push Not at hge
        have := hno_contact u hge
        linarith [hu.2]
      have hle : contactTime f t ≤ (u : ℝ) := by
        rw [contactTime_eq_sInf]
        exact csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ⟨u, hu, rfl⟩
      exact lt_of_le_of_lt hle hu_lt_a
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (contactTime_nonneg f t)]
  linarith

lemma contactProcess_antitone (f : C(I, ℝ))
    (hstrict : ∀ t s : ℝ, 0 ≤ t → t < s → contactTime f s < contactTime f t) :
    Antitone (contactProcess f) := by
  intro a b hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rcases eq_or_lt_of_le hab' with h | h
  · have hab_eq : a = b := Subtype.ext h
    rw [hab_eq]
  · exact le_of_lt (hstrict (a : ℝ) (b : ℝ) (by exact_mod_cast a.2) h)

/-- Right continuity of the contact process. -/
lemma contactProcess_rightContinuous (f : C(I, ℝ))
    (hpos_all : ∀ t : ℝ, 0 < t → 0 < contactTime f t)
    (hlt_all : ∀ t : ℝ, 0 < t → contactTime f t < 1)
    (hanti : ∀ t s : ℝ, 0 ≤ t → t < s → contactTime f s < contactTime f t)
    (t : ℝ≥0) : ContinuousWithinAt (contactProcess f) (Ioi t) t := by
  have hAnti : Antitone (contactProcess f) := contactProcess_antitone f hanti
  have hbdd' : BddAbove (contactProcess f '' Ioi t) :=
    ⟨contactProcess f t, by rintro y ⟨s', hs', rfl⟩; exact hAnti hs'.le⟩
  have hsup_eq : sSup (contactProcess f '' Ioi t) = contactProcess f t := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ?_ ?_
      · exact ⟨contactProcess f (t + 1), mem_image_of_mem _ (lt_add_one t)⟩
      · rintro y ⟨s', hs', rfl⟩
        exact hAnti hs'.le
    · let s : ℕ → ℝ≥0 := fun n => t + 1 / (n + 1 : ℕ)
      have hs_gt : ∀ n, t < s n := by
        intro n
        refine lt_add_of_pos_right t ?_
        exact one_div_pos.mpr (by positivity)
      have hs_pos : ∀ n, (0 : ℝ) < (s n : ℝ) := by
        intro n
        have h1 : (0 : ℝ≥0) < s n := lt_of_le_of_lt t.2 (hs_gt n)
        exact_mod_cast h1
      have hs_tendsto : Tendsto s atTop (𝓝[>] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_atTop.2 ⟨0, fun n _ => hs_gt n⟩⟩
        have h0 : Tendsto (fun n : ℕ => (1 / (n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
          rw [← NNReal.tendsto_coe]
          simp only [NNReal.coe_zero]
          have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          convert h using 1
          ext n
          push_cast
          ring
        simpa [s] using tendsto_const_nhds.add h0
      have hmono : Monotone (fun n => contactProcess f (s n)) := by
        intro n m hnm
        have hsm : s m ≤ s n := by
          have hnat : (n + 1 : ℕ) ≤ (m + 1 : ℕ) := Nat.add_le_add_right hnm 1
          have h1 : (1 : ℝ≥0) / (m + 1 : ℕ) ≤ 1 / (n + 1 : ℕ) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast hnat
          simpa [s, add_comm] using add_le_add_left h1 t
        exact hAnti hsm
      have hbdd : BddAbove (range (fun n => contactProcess f (s n))) := by
        refine ⟨contactProcess f t, ?_⟩
        rintro y ⟨n, rfl⟩
        exact hAnti (le_of_lt (hs_gt n))
      have hPconv : Tendsto (fun n => contactProcess f (s n)) atTop
          (𝓝 (⨆ n, contactProcess f (s n))) := tendsto_atTop_ciSup hmono hbdd
      set L : ℝ := ⨆ n, contactProcess f (s n) with hLdef
      have hL_ge : contactProcess f (s 0) ≤ L := le_ciSup hbdd 0
      have hL_pos : 0 < L := lt_of_lt_of_le (hpos_all (s 0 : ℝ) (hs_pos 0)) hL_ge
      have hL_le1 : L ≤ 1 := by
        refine ciSup_le ?_
        intro n
        exact contactTime_le_one f (s n : ℝ)
      have hsup_ge : L ≤ sSup (contactProcess f '' Ioi t) := by
        refine ciSup_le ?_
        intro n
        exact le_csSup hbdd' (mem_image_of_mem _ (hs_gt n))
      have hpos_sn : ∀ n, 0 < contactProcess f (s n) := fun n => hpos_all (s n : ℝ) (hs_pos n)
      have hlt_sn1 : ∀ n, contactProcess f (s n) < 1 := fun n => hlt_all (s n : ℝ) (hs_pos n)
      let uSeq : ℕ → I := fun n => ⟨contactProcess f (s n), le_of_lt (hpos_sn n), le_of_lt (hlt_sn1 n)⟩
      have hPconv' : Tendsto (fun n => contactProcess f (s n)) atTop (𝓝 L) := hPconv
      have hconv' : Tendsto uSeq atTop (𝓝 ⟨L, le_of_lt hL_pos, hL_le1⟩) := by
        rw [tendsto_subtype_rng]
        exact hPconv'
      have hleft : Tendsto (fun n => f (uSeq n)) atTop (𝓝 (f ⟨L, le_of_lt hL_pos, hL_le1⟩)) :=
        (f.continuous.tendsto _).comp hconv'
      have hseq : ∀ n, f (uSeq n) = (s n : ℝ) * contactProcess f (s n) := fun n =>
        contactTime_apply_eq f (s n : ℝ) (hpos_sn n)
      have hright : Tendsto (fun n => (s n : ℝ) * contactProcess f (s n)) atTop (𝓝 ((t : ℝ) * L)) := by
        have hs'_nn : Tendsto s atTop (𝓝 t) := (tendsto_nhdsWithin_iff.mp hs_tendsto).1
        have hs' : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (t : ℝ)) :=
          (continuous_subtype_val.tendsto t).comp hs'_nn
        exact hs'.mul hPconv'
      have hleft' : Tendsto (fun n => (s n : ℝ) * contactProcess f (s n))
          atTop (𝓝 (f ⟨L, le_of_lt hL_pos, hL_le1⟩)) :=
        hleft.congr (fun n => hseq n)
      have huniq : f ⟨L, le_of_lt hL_pos, hL_le1⟩ = (t : ℝ) * L :=
        tendsto_nhds_unique hleft' hright
      have hL_contact : (⟨L, le_of_lt hL_pos, hL_le1⟩ : I) ∈ contactSet f (t : ℝ) := by
        refine ⟨hL_pos, ?_⟩
        linarith
      have hPt_le_L : contactProcess f t ≤ L := by
        change contactTime f t ≤ L
        rw [contactTime_eq_sInf]
        refine csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩ ?_
        exact ⟨⟨L, le_of_lt hL_pos, hL_le1⟩, hL_contact, rfl⟩
      exact hPt_le_L.trans hsup_ge
  rw [ContinuousWithinAt, ← hsup_eq]
  exact hAnti.tendsto_nhdsGT t

/-- **Lemma 3.16, deterministic input (F7.2).** A continuous function `f` with `f(0) = 0` whose
contact times at all positive rational levels lie in `(0,1)` and tend to `1` as the level tends to
`0` has a regular contact process. -/
theorem regular_contact_of_rational_bounds (f : C(I, ℝ))
    (hf0 : f 0 = 0)
    (hpos : ∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ))
    (hlt : ∀ q : ℚ, 0 < q → contactTime f (q : ℝ) < 1)
    (hlim : Tendsto (fun q : ℚ => contactTime f (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 1)) :
    f 0 = 0 ∧ f 1 = 0 ∧
    (∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < f u) ∧
    Tendsto (fun u : I => f u / (u : ℝ)) (𝓝[>] (0 : I)) atTop ∧
    contactProcess f 0 = 1 ∧
    StrictAnti (contactProcess f) ∧
    IsCadlag (contactProcess f) ∧
    Tendsto (contactProcess f) atTop (𝓝 0) := by
  have hf1 : f 1 = 0 := f_one_eq_zero f hpos hlt hlim
  have hfpos : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < f u :=
    fun u hu0 hu1 => f_pos_of_mem_Ioo f hpos hlt hlim hu0 hu1
  have hratio := ratio_tendsto_atTop f hpos hlt
  have hP0 : contactTime f 0 = 1 := contactTime_zero_eq_one f hfpos hf1
  have hanti : ∀ t s : ℝ, 0 ≤ t → t < s → contactTime f s < contactTime f t :=
    fun t s ht hts => contactTime_strictAnti f hratio hf1 hfpos ht hts
  have hstrict : StrictAnti (contactProcess f) := by
    intro a b hab
    have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    exact hanti (a : ℝ) (b : ℝ) (by exact_mod_cast a.2) hab'
  have hpos_all : ∀ t : ℝ, 0 < t → 0 < contactTime f t :=
    fun t ht => (contactTime_pos_and_lt_one f hf1 hratio ht).1
  have hlt_all : ∀ t : ℝ, 0 < t → contactTime f t < 1 :=
    fun t ht => (contactTime_pos_and_lt_one f hf1 hratio ht).2
  have hright : IsRightContinuous (contactProcess f) :=
    fun t => contactProcess_rightContinuous f hpos_all hlt_all hanti t
  have hleft : ∀ x : ℝ≥0, ∃ l, Tendsto (contactProcess f) (𝓝[<] x) (𝓝 l) :=
    fun x => ⟨Function.leftLim (contactProcess f) x, hstrict.antitone.tendsto_leftLim x⟩
  have hzero : Tendsto (contactProcess f) atTop (𝓝 0) := by
    have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    exact (contactTime_tendsto_zero_atTop f).comp hcoe
  exact ⟨hf0, hf1, hfpos, hratio, hP0, hstrict, ⟨hright, hleft⟩, hzero⟩


/-! ## F7.1 — Measurability of the contact time -/

/-- The set of parameters `(f,t)` for which `f` has a contact with `t u` on the compact interval
`[a,b]`. -/
def contactParamSet (a b : ℝ) : Set (C(I, ℝ) × ℝ) :=
  {z | ∃ u : I, (a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b) ∧ z.1 u = z.2 * (u : ℝ)}

lemma isClosed_contactParamSet (a b : ℝ) : IsClosed (contactParamSet a b) := by
  let F : Set ((C(I, ℝ) × ℝ) × I) :=
    {p | (a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b) ∧ p.1.1 p.2 - p.1.2 * (p.2 : ℝ) = 0}
  have hcont1 : Continuous (fun p : (C(I, ℝ) × ℝ) × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hcont2 : Continuous (fun p : (C(I, ℝ) × ℝ) × I => p.1.1 p.2 - p.1.2 * (p.2 : ℝ)) := by
    fun_prop
  have hF1 : IsClosed ((fun p : (C(I, ℝ) × ℝ) × I => (p.2 : ℝ)) ⁻¹' Icc a b) :=
    isClosed_Icc.preimage hcont1
  have hF2 : IsClosed
      ((fun p : (C(I, ℝ) × ℝ) × I => p.1.1 p.2 - p.1.2 * (p.2 : ℝ)) ⁻¹' {0}) :=
    isClosed_singleton.preimage hcont2
  have hF : IsClosed F := by
    have hEq : F = ((fun p : (C(I, ℝ) × ℝ) × I => (p.2 : ℝ)) ⁻¹' Icc a b) ∩
        ((fun p : (C(I, ℝ) × ℝ) × I => p.1.1 p.2 - p.1.2 * (p.2 : ℝ)) ⁻¹' {0}) := by
      ext p; simp [F, and_assoc]
    rw [hEq]
    exact hF1.inter hF2
  have himage : contactParamSet a b = Prod.fst '' F := by
    ext z
    constructor
    · rintro ⟨u, hu, heq⟩
      refine ⟨(z, u), ⟨hu, ?_⟩, rfl⟩
      linarith
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp.1, by linarith [hp.2]⟩
  rw [himage]
  exact isClosedMap_fst_of_compactSpace F hF

/-- Joint measurability of the contact time on paths and real levels. -/
theorem measurable_contactTime : Measurable (fun z : C(I, ℝ) × ℝ => contactTime z.1 z.2) := by
  refine measurable_of_Iio ?_
  intro r
  change MeasurableSet {z : C(I, ℝ) × ℝ | contactTime z.1 z.2 < r}
  by_cases hr0 : r ≤ 0
  · have hempty : {z : C(I, ℝ) × ℝ | contactTime z.1 z.2 < r} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hr0.trans (contactTime_nonneg z.1 z.2)
    rw [hempty]
    exact MeasurableSet.empty
  · push Not at hr0
    by_cases hr1 : 1 < r
    · have huniv : {z : C(I, ℝ) × ℝ | contactTime z.1 z.2 < r} = univ := by
        ext z
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact (contactTime_le_one z.1 z.2).trans_lt hr1
      rw [huniv]
      exact MeasurableSet.univ
    · have hset : {z : C(I, ℝ) × ℝ | contactTime z.1 z.2 < r} =
          (⋃ n : ℕ, contactParamSet ((1 : ℝ) / (n + 1)) 1)ᶜ ∪
          (⋃ p : ℚ × ℚ, ⋃ (_ : 0 < p.1 ∧ p.1 < p.2 ∧ (p.2 : ℝ) < r),
            contactParamSet (p.1 : ℝ) (p.2 : ℝ)) := by
        ext z
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, not_exists]
        constructor
        · intro hP
          rcases (contactSet z.1 z.2).eq_empty_or_nonempty with h | ⟨u, hu⟩
          · left
            rintro n ⟨v, hv, hveq⟩
            have hv0 : 0 < (v : ℝ) := lt_of_lt_of_le (by positivity) hv.1
            have hv_mem : v ∈ contactSet z.1 z.2 := ⟨hv0, by linarith⟩
            rw [h] at hv_mem
            simp at hv_mem
          · right
            have hSne : ((fun u : I => (u : ℝ)) '' contactSet z.1 z.2).Nonempty :=
              ⟨(u : ℝ), ⟨u, hu, rfl⟩⟩
            have hlt : sInf ((fun u : I => (u : ℝ)) '' contactSet z.1 z.2) < r := by
              rwa [← contactTime_eq_sInf]
            obtain ⟨x, ⟨v, hv, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt hSne hlt
            have hv0 : 0 < (v : ℝ) := hv.1
            obtain ⟨q, h0q, hqv⟩ := exists_rat_btwn hv0
            obtain ⟨q', hvq', hq'r⟩ := exists_rat_btwn hxr
            have hqpos : 0 < q := Rat.cast_pos.mp h0q
            have hqq' : q < q' := Rat.cast_lt.mp (lt_trans hqv hvq')
            refine ⟨(q, q'), ⟨hqpos, hqq', hq'r⟩, v, ⟨le_of_lt hqv, le_of_lt hvq'⟩, ?_⟩
            linarith [hv.2]
        · rintro (hno | ⟨p, hp, u, hu, hveq⟩)
          · have hempty : contactSet z.1 z.2 = ∅ := by
              ext v
              simp only [mem_empty_iff_false, iff_false]
              intro hv
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hv.1
              exact hno n ⟨v, ⟨le_of_lt hn, v.2.2⟩, by linarith [hv.2]⟩
            rw [contactTime_eq_sInf, hempty]
            simpa using hr0
          · have hu0 : 0 < (u : ℝ) := lt_of_lt_of_le (Rat.cast_pos.mpr hp.1) hu.1
            have hu_lt_r : (u : ℝ) < r := lt_of_le_of_lt hu.2 hp.2.2
            have hu_contact : u ∈ contactSet z.1 z.2 := ⟨hu0, by linarith⟩
            have hle : contactTime z.1 z.2 ≤ (u : ℝ) := by
              rw [contactTime_eq_sInf]
              exact csInf_le ⟨0, by rintro x ⟨v, hv, rfl⟩; exact le_of_lt hv.1⟩
                ⟨u, hu_contact, rfl⟩
            exact lt_of_le_of_lt hle hu_lt_r
      rw [hset]
      refine MeasurableSet.union ?_ ?_
      · exact (MeasurableSet.iUnion fun n => (isClosed_contactParamSet _ _).measurableSet).compl
      · refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun hp => ?_
        exact (isClosed_contactParamSet _ _).measurableSet

/-- Coordinatewise measurability of the contact time. -/
lemma measurable_contactTime_apply (t : ℝ) :
    Measurable (fun f : C(I, ℝ) => contactTime f t) := by
  have h : Measurable (fun f : C(I, ℝ) => (f, t)) := measurable_id.prodMk measurable_const
  have h2 := measurable_contactTime.comp h
  convert h2 using 1
  ext f
  rfl

/-- Joint measurability of the contact process on `C(I, ℝ) × ℝ≥0`. -/
theorem measurable_contactProcess :
    Measurable (fun z : C(I, ℝ) × ℝ≥0 => contactProcess z.1 z.2) := by
  have h : Measurable (fun z : C(I, ℝ) × ℝ≥0 => (z.1, (z.2 : ℝ))) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have h2 := measurable_contactTime.comp h
  convert h2 using 1
  ext z
  rfl

/-- Joint measurability of the positive contact process. -/
theorem measurable_positiveContactProcess :
    Measurable (fun z : C(I, ℝ) × {t : ℝ≥0 // 0 < t} => positiveContactProcess z.1 z.2) := by
  have h : Measurable (fun z : C(I, ℝ) × {t : ℝ≥0 // 0 < t} => (z.1, ((z.2 : ℝ≥0) : ℝ))) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_snd))
  have h2 := measurable_contactTime.comp h
  convert h2 using 1
  ext z
  rfl


end ContactRegularity

open ContactRegularity

/-! ## Regular contact paths and their rational codes -/

/-- A regular contact path, as produced by Lemma 3.16's deterministic input. -/
structure IsRegularContact (f : C(I, ℝ)) : Prop where
  zero_at_zero : f 0 = 0
  zero_at_one : f 1 = 0
  pos_interior : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < f u
  ratio_atTop : Tendsto (fun u : I => f u / (u : ℝ)) (𝓝[>] (0 : I)) atTop
  contact_zero : contactProcess f 0 = 1
  strictAnti : StrictAnti (contactProcess f)
  cadlag : IsCadlag (contactProcess f)
  tendsto_zero : Tendsto (contactProcess f) atTop (𝓝 0)

/-- The deterministic hypotheses of F7.2 imply regularity. -/
lemma isRegularContact_of_rational_bounds (f : C(I, ℝ))
    (hf0 : f 0 = 0)
    (hpos : ∀ q : ℚ, 0 < q → 0 < contactTime f (q : ℝ))
    (hlt : ∀ q : ℚ, 0 < q → contactTime f (q : ℝ) < 1)
    (hlim : Tendsto (fun q : ℚ => contactTime f (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝 1)) :
    IsRegularContact f := by
  have h := regular_contact_of_rational_bounds f hf0 hpos hlt hlim
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

namespace IsRegularContact

variable {f : C(I, ℝ)} (hf : IsRegularContact f)
include hf

lemma antitone : Antitone (contactProcess f) := hf.strictAnti.antitone

lemma contactTime_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < contactTime f t := by
  rcases eq_or_lt_of_le (contactTime_nonneg f t) with h | h
  · exfalso
    have h0 : contactProcess f ⟨t, le_of_lt ht⟩ = 0 := h.symm
    have hlt : contactProcess f (⟨t + 1, by positivity⟩ : ℝ≥0) <
        contactProcess f ⟨t, le_of_lt ht⟩ :=
      hf.strictAnti (by exact_mod_cast (lt_add_one t))
    rw [h0] at hlt
    have hnonneg : 0 ≤ contactProcess f (⟨t + 1, by positivity⟩ : ℝ≥0) :=
      contactTime_nonneg f (t + 1)
    linarith
  · exact h

lemma contactTime_lt_one_of_pos {t : ℝ} (ht : 0 < t) : contactTime f t < 1 := by
  have hlt := hf.strictAnti (show (0 : ℝ≥0) < ⟨t, le_of_lt ht⟩ by exact_mod_cast ht)
  rw [hf.contact_zero] at hlt
  exact hlt

lemma contactProcess_pos {t : ℝ≥0} (ht : 0 < t) : 0 < contactProcess f t := by
  exact hf.contactTime_pos_of_pos (by exact_mod_cast ht)

lemma contactProcess_lt_one {t : ℝ≥0} (ht : 0 < t) : contactProcess f t < 1 := by
  exact hf.contactTime_lt_one_of_pos (by exact_mod_cast ht)

lemma contactTime_strictAnti_real {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) :
    contactTime f s < contactTime f t := by
  have hlt_nn : (⟨t, ht⟩ : ℝ≥0) < ⟨s, le_of_lt (lt_of_le_of_lt ht hts)⟩ := by
    exact_mod_cast hts
  have h := hf.strictAnti hlt_nn
  exact h

lemma contactTime_antitone_real {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    contactTime f t ≤ contactTime f s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hf.contactTime_strictAnti_real hs hlt)

end IsRegularContact

/-- Positive rational levels. -/
abbrev QPos := {q : ℚ // 0 < q}

instance qposNonempty : Nonempty QPos := ⟨⟨1, by norm_num⟩⟩

/-- The rational code of a contact path. -/
abbrev ContactCode := QPos → ℝ

/-- The code of a process indexed by nonnegative times. -/
noncomputable def pathCode (p : ℝ≥0 → ℝ) : ContactCode :=
  fun q => p ⟨(q : ℝ), le_of_lt (Rat.cast_pos.mpr q.2)⟩

/-- The code of the contact process of `f`. -/
noncomputable def contactCode (f : C(I, ℝ)) : ContactCode :=
  pathCode (contactProcess f)

/-- Clamp a real number into `[0,1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)

lemma clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  (projIcc (0 : ℝ) 1 zero_le_one x).2

lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := (clamp01_mem x).1

lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := (clamp01_mem x).2

lemma clamp01_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, projIcc_of_mem zero_le_one hx]

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_subtype_val.comp continuous_projIcc

lemma measurable_clamp01 : Measurable clamp01 := continuous_clamp01.measurable

/-- Total right-continuous reconstruction of a path from its rational code. -/
noncomputable def rightValue (z : ContactCode) (t : ℝ) : ℝ :=
  ⨆ q : QPos, if t < (q : ℝ) then clamp01 (z q) else 0

/-- Total left-limit reconstruction of a path from its rational code. -/
noncomputable def leftValue (z : ContactCode) (t : ℝ) : ℝ :=
  ⨅ q : QPos, if (q : ℝ) < t then clamp01 (z q) else 1

lemma measurable_rightValue : Measurable (fun zt : ContactCode × ℝ => rightValue zt.1 zt.2) := by
  refine Measurable.iSup fun q : QPos => ?_
  have hg : Measurable (fun zt : ContactCode × ℝ => clamp01 (zt.1 q)) :=
    measurable_clamp01.comp ((measurable_pi_apply q).comp measurable_fst)
  have hs : MeasurableSet {zt : ContactCode × ℝ | zt.2 < (q : ℝ)} :=
    measurableSet_lt measurable_snd measurable_const
  exact Measurable.ite hs hg measurable_const

lemma measurable_leftValue : Measurable (fun zt : ContactCode × ℝ => leftValue zt.1 zt.2) := by
  refine Measurable.iInf fun q : QPos => ?_
  have hg : Measurable (fun zt : ContactCode × ℝ => clamp01 (zt.1 q)) :=
    measurable_clamp01.comp ((measurable_pi_apply q).comp measurable_fst)
  have hs : MeasurableSet {zt : ContactCode × ℝ | (q : ℝ) < zt.2} :=
    measurableSet_lt measurable_const measurable_snd
  exact Measurable.ite hs hg measurable_const

/-- A general supremum formula for an antitone right-continuous process. -/
lemma sSup_Ioi_eq_of_antitone_continuousWithinAt {P : ℝ≥0 → ℝ} (hanti : Antitone P) {t : ℝ≥0}
    (hcont : ContinuousWithinAt P (Ioi t) t) : sSup (P '' Ioi t) = P t := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨P (t + 1), mem_image_of_mem _ (lt_add_one t)⟩ ?_
    rintro y ⟨s, hs, rfl⟩
    exact hanti hs.le
  · by_contra hlt
    push Not at hlt
    set y := (sSup (P '' Ioi t) + P t) / 2
    have hy1 : sSup (P '' Ioi t) < y := by simp [y]; linarith
    have hy2 : y < P t := by simp [y]; linarith
    have hev : ∀ᶠ s in 𝓝[>] t, y < P s := hcont.eventually (Ioi_mem_nhds hy2)
    obtain ⟨u, htu, hsub⟩ := (nhdsGT_basis t).mem_iff.mp hev
    have hmid : (t + u) / 2 ∈ Ioo t u := by
      rw [mem_Ioo]
      have htuR : (t : ℝ) < (u : ℝ) := htu
      constructor
      · rw [← NNReal.coe_lt_coe]
        push_cast
        linarith
      · rw [← NNReal.coe_lt_coe]
        push_cast
        linarith
    have hys : y < P ((t + u) / 2) := hsub hmid
    have hle : P ((t + u) / 2) ≤ sSup (P '' Ioi t) :=
      le_csSup ⟨P t, by rintro z ⟨s, hs, rfl⟩; exact hanti hs.le⟩
        (mem_image_of_mem _ hmid.1)
    linarith

noncomputable def ratToNNReal (q : QPos) : ℝ≥0 :=
  ⟨(q : ℝ), le_of_lt (Rat.cast_pos.mpr q.2)⟩

lemma exists_qpos_gt (t : ℝ) : ∃ q : QPos, t < (q : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine ⟨⟨(n : ℚ) + 1, by positivity⟩, ?_⟩
  have h1 : (n : ℝ) < ((n : ℚ) + 1 : ℚ) := by
    push_cast
    linarith
  linarith

lemma rightValue_eq_sSup (z : ContactCode) (t : ℝ) :
    rightValue z t =
      sSup ((fun q : QPos => clamp01 (z q)) '' {q : QPos | t < (q : ℝ)}) := by
  let S : Set ℝ := (fun q : QPos => clamp01 (z q)) '' {q : QPos | t < (q : ℝ)}
  change (⨆ q : QPos, if t < (q : ℝ) then clamp01 (z q) else 0) = sSup S
  have hbdd : BddAbove (range (fun q : QPos =>
      if t < (q : ℝ) then clamp01 (z q) else 0)) := by
    refine ⟨1, ?_⟩
    rintro y ⟨q, rfl⟩
    change (if t < (q : ℝ) then clamp01 (z q) else 0) ≤ 1
    split_ifs with hq
    · exact clamp01_le_one (z q)
    · norm_num
  refine le_antisymm ?_ ?_
  · refine ciSup_le ?_
    intro q
    change (if t < (q : ℝ) then clamp01 (z q) else 0) ≤ sSup S
    split_ifs with hq
    · exact le_csSup ⟨1, by rintro y ⟨q', hq', rfl⟩; exact clamp01_le_one (z q')⟩ ⟨q, hq, rfl⟩
    · obtain ⟨q', hq'⟩ := exists_qpos_gt t
      exact (clamp01_nonneg (z q')).trans
        (le_csSup ⟨1, by rintro y ⟨q'', hq'', rfl⟩; exact clamp01_le_one (z q'')⟩
          ⟨q', hq', rfl⟩)
  · refine csSup_le ?_ ?_
    · obtain ⟨q, hq⟩ := exists_qpos_gt t
      exact ⟨clamp01 (z q), q, hq, rfl⟩
    · rintro y ⟨q, hq, rfl⟩
      change clamp01 (z q) ≤ ⨆ q : QPos, if t < (q : ℝ) then clamp01 (z q) else 0
      have hterm : (if t < (q : ℝ) then clamp01 (z q) else 0) = clamp01 (z q) := ite_eq_left hq
      rw [← hterm]
      exact le_ciSup hbdd q

lemma leftValue_eq_sInf (z : ContactCode) (t : ℝ) :
    leftValue z t =
      sInf (insert 1 ((fun q : QPos => clamp01 (z q)) '' {q : QPos | (q : ℝ) < t})) := by
  let S : Set ℝ := (fun q : QPos => clamp01 (z q)) '' {q : QPos | (q : ℝ) < t}
  change (⨅ q : QPos, if (q : ℝ) < t then clamp01 (z q) else 1) = sInf (insert 1 S)
  have hbdd : BddBelow (range (fun q : QPos =>
      if (q : ℝ) < t then clamp01 (z q) else 1)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨q, rfl⟩
    change 0 ≤ (if (q : ℝ) < t then clamp01 (z q) else 1)
    split_ifs with hq
    · exact clamp01_nonneg (z q)
    · norm_num
  have hbdd' : BddBelow (insert 1 S) := by
    refine ⟨0, ?_⟩
    rintro y (hy | ⟨q, hq, rfl⟩)
    · rw [hy]; norm_num
    · exact clamp01_nonneg (z q)
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨1, Or.inl rfl⟩ ?_
    rintro y (hy | ⟨q, hq, rfl⟩)
    · subst hy
      by_cases hne : ∃ q : QPos, (q : ℝ) < t
      · obtain ⟨q, hq⟩ := hne
        have hle := ciInf_le hbdd q
        change (⨅ q : QPos, if (q : ℝ) < t then clamp01 (z q) else 1) ≤
          (if (q : ℝ) < t then clamp01 (z q) else 1) at hle
        simp only [hq, ↓reduceIte] at hle
        exact hle.trans (clamp01_le_one (z q))
      · have hall : ∀ q : QPos, (if (q : ℝ) < t then clamp01 (z q) else 1) = 1 := by
          intro q
          rw [ite_eq_right]
          intro hq
          exact hne ⟨q, hq⟩
        rw [show (⨅ q : QPos, if (q : ℝ) < t then clamp01 (z q) else 1) = 1 by
          simp only [hall]; exact ciInf_const]
    · have hq' : (q : ℝ) < t := hq
      have hle := ciInf_le hbdd q
      change (⨅ q : QPos, if (q : ℝ) < t then clamp01 (z q) else 1) ≤
        (if (q : ℝ) < t then clamp01 (z q) else 1) at hle
      simp only [hq', ↓reduceIte] at hle
      simpa using hle
  · refine le_ciInf ?_
    intro q
    change sInf (insert 1 S) ≤ (if (q : ℝ) < t then clamp01 (z q) else 1)
    split_ifs with hq
    · exact csInf_le hbdd' (Or.inr ⟨q, hq, rfl⟩)
    · exact csInf_le hbdd' (Or.inl rfl)

/-- Rational right reconstruction on a regular contact path. -/
theorem rightValue_contactCode {f : C(I, ℝ)} (hf : IsRegularContact f) {t : ℝ} (ht : 0 ≤ t) :
    rightValue (contactCode f) t = contactTime f t := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  have hval : ∀ q : QPos, clamp01 (contactCode f q) = contactTime f (q : ℝ) := by
    intro q
    have hq0 : 0 < contactTime f (q : ℝ) :=
      hf.contactTime_pos_of_pos (Rat.cast_pos.mpr q.2)
    have hq1 : contactTime f (q : ℝ) < 1 :=
      hf.contactTime_lt_one_of_pos (Rat.cast_pos.mpr q.2)
    exact clamp01_of_mem ⟨le_of_lt hq0, le_of_lt hq1⟩
  let S : Set ℝ := (fun q : QPos => contactTime f (q : ℝ)) '' {q : QPos | t < (q : ℝ)}
  have himg : (fun q : QPos => clamp01 (contactCode f q)) '' {q : QPos | t < (q : ℝ)} = S := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hval q).symm⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hval q)⟩
  have hS : rightValue (contactCode f) t = sSup S := by
    rw [rightValue_eq_sSup, himg]
  rw [hS]
  have hbdd : BddAbove S := ⟨contactTime f t, by
    rintro y ⟨q, hq, rfl⟩
    exact hf.contactTime_antitone_real ht hq.le⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · obtain ⟨q, hq⟩ := exists_qpos_gt t
      exact ⟨contactTime f (q : ℝ), q, hq, rfl⟩
    · rintro y ⟨q, hq, rfl⟩
      exact hf.contactTime_antitone_real ht hq.le
  · by_contra hlt
    push Not at hlt
    let y := (sSup S + contactTime f t) / 2
    have hy1 : sSup S < y := by dsimp only [y]; linarith
    have hy2 : y < contactTime f t := by dsimp only [y]; linarith
    have hcont : ContinuousWithinAt (contactProcess f) (Ioi tNN) tNN :=
      hf.cadlag.isRightContinuous tNN
    have hev : ∀ᶠ s in 𝓝[>] tNN, y < contactProcess f s :=
      hcont.eventually (Ioi_mem_nhds hy2)
    obtain ⟨u, htu, hsub⟩ := (nhdsGT_basis tNN).mem_iff.mp hev
    have htuR : t < (u : ℝ) := by exact_mod_cast htu
    obtain ⟨q, htq, hqu⟩ := exists_rat_btwn htuR
    have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt ht htq)
    let qNN : ℝ≥0 := ratToNNReal ⟨q, hqpos⟩
    have hmem : qNN ∈ Ioo tNN u := by
      rw [mem_Ioo]
      constructor
      · exact_mod_cast htq
      · exact_mod_cast hqu
    have hys : y < contactTime f (q : ℝ) := by
      have := hsub hmem
      exact this
    have hPq_in : contactTime f (q : ℝ) ∈ S := ⟨⟨q, hqpos⟩, htq, rfl⟩
    have hle : contactTime f (q : ℝ) ≤ sSup S := le_csSup hbdd hPq_in
    linarith

/-- Rational left reconstruction on a regular contact path, for positive real levels. -/
theorem leftValue_contactCode {f : C(I, ℝ)} (hf : IsRegularContact f) {t : ℝ} (ht : 0 < t) :
    leftValue (contactCode f) t =
      Function.leftLim (contactProcess f) ⟨t, le_of_lt ht⟩ := by
  let tNN : ℝ≥0 := ⟨t, le_of_lt ht⟩
  have hval : ∀ q : QPos, clamp01 (contactCode f q) = contactTime f (q : ℝ) := by
    intro q
    have hq0 : 0 < contactTime f (q : ℝ) :=
      hf.contactTime_pos_of_pos (Rat.cast_pos.mpr q.2)
    have hq1 : contactTime f (q : ℝ) < 1 :=
      hf.contactTime_lt_one_of_pos (Rat.cast_pos.mpr q.2)
    exact clamp01_of_mem ⟨le_of_lt hq0, le_of_lt hq1⟩
  let S : Set ℝ := (fun q : QPos => contactTime f (q : ℝ)) '' {q : QPos | (q : ℝ) < t}
  have himg : (fun q : QPos => clamp01 (contactCode f q)) '' {q : QPos | (q : ℝ) < t} = S := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hval q).symm⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hval q)⟩
  have hLV : leftValue (contactCode f) t = sInf (insert 1 S) := by
    rw [leftValue_eq_sInf, himg]
  rw [hLV]
  have hSne : S.Nonempty := by
    obtain ⟨q, h0q, hqt⟩ := exists_rat_btwn ht
    exact ⟨contactTime f (q : ℝ), ⟨q, Rat.cast_pos.mp h0q⟩, hqt, rfl⟩
  have hbddS : BddBelow S := ⟨0, by
    rintro y ⟨q, hq, rfl⟩
    exact contactTime_nonneg f (q : ℝ)⟩
  have hle1 : ∀ y ∈ S, y ≤ 1 := by
    rintro y ⟨q, hq, rfl⟩
    exact contactTime_le_one f (q : ℝ)
  have hbdd_ins : BddBelow (insert 1 S) := by
    rcases hbddS with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rintro y (hy | hy)
    · rw [hy]
      obtain ⟨y0, hy0⟩ := hSne
      exact (hb hy0).trans (hle1 y0 hy0)
    · exact hb hy
  have hsInf_insert : sInf (insert 1 S) = sInf S := by
    refine le_antisymm ?_ ?_
    · refine le_csInf hSne ?_
      intro y hy
      exact csInf_le hbdd_ins (Or.inr hy)
    · refine le_csInf ⟨1, Or.inl rfl⟩ ?_
      rintro y (hy | hyS)
      · rw [hy]
        obtain ⟨y0, hy0⟩ := hSne
        exact (csInf_le hbddS hy0).trans (hle1 y0 hy0)
      · exact csInf_le hbddS hyS
  rw [hsInf_insert]
  let T : Set ℝ := contactProcess f '' Iio tNN
  have h2 : sInf S = sInf T := by
    have hTne : T.Nonempty := ⟨contactProcess f 0, mem_image_of_mem _ (by
      rw [mem_Iio]
      exact_mod_cast ht)⟩
    have hbddT : BddBelow T := ⟨0, by
      rintro y ⟨s, hs, rfl⟩
      exact contactTime_nonneg f (s : ℝ)⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf hTne ?_
      rintro y ⟨s, hs, rfl⟩
      have hst : (s : ℝ) < t := by exact_mod_cast hs
      obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
      have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt s.2 hsq)
      have hle1' : sInf S ≤ contactTime f (q : ℝ) :=
        csInf_le hbddS ⟨⟨q, hqpos⟩, hqt, rfl⟩
      exact hle1'.trans (hf.contactTime_antitone_real s.2 hsq.le)
    · refine le_csInf hSne ?_
      rintro y ⟨q, hq, rfl⟩
      let qNN : ℝ≥0 := ratToNNReal q
      have hmem : qNN ∈ Iio tNN := by
        rw [mem_Iio]
        exact_mod_cast hq
      have hleT : sInf T ≤ contactProcess f qNN :=
        csInf_le hbddT (mem_image_of_mem _ hmem)
      exact hleT
  rw [h2]
  have hcont : Tendsto (contactProcess f) (𝓝[<] tNN)
      (𝓝 (sInf (contactProcess f '' Iio tNN))) := hf.antitone.tendsto_nhdsLT tNN
  have hne_lt : (𝓝[<] tNN).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by exact_mod_cast ht⟩
  exact (leftLim_eq_of_tendsto hcont).symm

/-- At level `0`, the left value is `1` for every code. -/
lemma leftValue_zero (z : ContactCode) : leftValue z 0 = 1 := by
  unfold leftValue
  have h : ∀ q : QPos, (if (q : ℝ) < 0 then clamp01 (z q) else 1) = 1 := by
    intro q
    rw [ite_eq_right (not_lt.mpr (Rat.cast_nonneg.mpr q.2.le))]
  simp only [h]
  exact ciInf_const


/-! ## F7.4 — Ranked jump enumeration including ties -/

/-- The predecessor set of `t` in the ranked jump ordering. This is the set whose `encard` is
`jumpRank p t`. -/
def predSet (p : ℝ≥0 → ℝ) (t : ℝ≥0) : Set ℝ≥0 :=
  {s | IsJumpTime p s ∧ (jumpSize p t < jumpSize p s ∨ (jumpSize p s = jumpSize p t ∧ s < t))}

lemma jumpRank_eq_encard_predSet (p : ℝ≥0 → ℝ) (t : ℝ≥0) :
    jumpRank p t = (predSet p t).encard := rfl

section JumpOrder

variable {f : C(I, ℝ)} (hf : IsRegularContact f)
include hf

lemma jumpSize_nonneg (t : ℝ≥0) : 0 ≤ jumpSize (contactProcess f) t := by
  unfold jumpSize
  exact sub_nonneg.mpr (hf.antitone.le_leftLim le_rfl)

lemma jumpSize_pos_of_jump {t : ℝ≥0} (ht : IsJumpTime (contactProcess f) t) :
    0 < jumpSize (contactProcess f) t :=
  lt_of_le_of_ne (jumpSize_nonneg hf t) (Ne.symm ht)

lemma leftLim_le_of_lt {t s : ℝ≥0} (hts : t < s) :
    Function.leftLim (contactProcess f) s ≤ contactProcess f t :=
  hf.antitone.leftLim_le hts

lemma le_leftLim_self (t : ℝ≥0) :
    contactProcess f t ≤ Function.leftLim (contactProcess f) t :=
  hf.antitone.le_leftLim le_rfl

omit hf in
lemma predSet_trans {u s t : ℝ≥0}
    (hus : u ∈ predSet (contactProcess f) s) (hst : s ∈ predSet (contactProcess f) t) :
    u ∈ predSet (contactProcess f) t := by
  rcases hus with ⟨huJ, hus'⟩
  rcases hst with ⟨hsJ, hst'⟩
  refine ⟨huJ, ?_⟩
  rcases hus' with h1 | ⟨h1, h1'⟩ <;> rcases hst' with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (by rw [h1]; exact h2)
  · exact Or.inr ⟨h1.trans h2, lt_trans h1' h2'⟩

omit hf in
lemma predSet_irrefl (t : ℝ≥0) : t ∉ predSet (contactProcess f) t := by
  rintro ⟨-, h | ⟨-, h⟩⟩
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

omit hf in
lemma predSet_total {s t : ℝ≥0} (hs : IsJumpTime (contactProcess f) s)
    (ht : IsJumpTime (contactProcess f) t) (hne : s ≠ t) :
    s ∈ predSet (contactProcess f) t ∨ t ∈ predSet (contactProcess f) s := by
  rcases lt_trichotomy (jumpSize (contactProcess f) s) (jumpSize (contactProcess f) t) with hlt | heq | hgt
  · exact Or.inr ⟨ht, Or.inl hlt⟩
  · rcases lt_or_gt_of_ne hne with hst | hts
    · exact Or.inl ⟨hs, Or.inr ⟨heq, hst⟩⟩
    · exact Or.inr ⟨ht, Or.inr ⟨heq.symm, hts⟩⟩
  · exact Or.inl ⟨hs, Or.inl hgt⟩

/-- Only finitely many jumps have size at least `ε`. -/
lemma finite_jumps_ge {ε : ℝ} (hε : 0 < ε) :
    {t : ℝ≥0 | IsJumpTime (contactProcess f) t ∧
      ε ≤ jumpSize (contactProcess f) t}.Finite := by
  have hε2 : 0 < ε / 2 := by linarith
  have hev : ∀ᶠ t in atTop, contactProcess f t < ε / 2 :=
    hf.tendsto_zero.eventually (Iio_mem_nhds hε2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  let N : ℕ := Nat.ceil (2 / ε) + 2
  let J : Set ℝ≥0 := {t : ℝ≥0 | IsJumpTime (contactProcess f) t ∧
    ε ≤ jumpSize (contactProcess f) t}
  let idx : ℝ≥0 → ℕ := fun t => Nat.floor (contactProcess f t / (ε / 2)) + 1
  have hmem_interval : ∀ t ∈ J, contactProcess f t < (idx t : ℝ) * (ε / 2) ∧
      (idx t : ℝ) * (ε / 2) < Function.leftLim (contactProcess f) t := by
    intro t ht
    have ht0 : 0 ≤ contactProcess f t := contactTime_nonneg f t
    constructor
    · have h := Nat.lt_floor_add_one (contactProcess f t / (ε / 2))
      have h' : contactProcess f t / (ε / 2) < (idx t : ℝ) := by simpa [idx] using h
      exact (div_lt_iff₀ hε2).mp h'
    · have hk : (idx t : ℝ) ≤ contactProcess f t / (ε / 2) + 1 := by
        simp only [idx, Nat.cast_add, Nat.cast_one]
        have hfloor := Nat.floor_le (div_nonneg ht0 (le_of_lt hε2))
        linarith
      have hmul : (idx t : ℝ) * (ε / 2) ≤ contactProcess f t + ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hk (le_of_lt hε2)
        have h2 : (contactProcess f t / (ε / 2) + 1) * (ε / 2) =
            contactProcess f t + ε / 2 := by
          field_simp
        linarith
      have hjump : ε ≤ jumpSize (contactProcess f) t := ht.2
      unfold jumpSize at hjump
      linarith
  have hlt_T : ∀ t ∈ J, t < T + 1 := by
    intro t ht
    by_contra hge
    push Not at hge
    have hTt : contactProcess f T < ε / 2 := hT T le_rfl
    have hgeR : (T : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hge
    have ht1 : (1 : ℝ≥0) ≤ t := (show (1 : ℝ≥0) ≤ T + 1 by simp).trans hge
    have hcoe_sub : ((t - 1 : ℝ≥0) : ℝ) = (t : ℝ) - 1 := by
      rw [NNReal.coe_sub ht1]
      norm_num
    have htm1_ge : T ≤ t - 1 := by
      rw [← NNReal.coe_le_coe]
      rw [hcoe_sub]
      linarith
    have htm1_lt : t - 1 < t := by
      rw [← NNReal.coe_lt_coe]
      rw [hcoe_sub]
      linarith
    have hl : Function.leftLim (contactProcess f) t ≤ contactProcess f (t - 1) :=
      leftLim_le_of_lt hf htm1_lt
    have hptm1 : contactProcess f (t - 1) ≤ contactProcess f T := hf.antitone htm1_ge
    have hj := ht.2
    unfold jumpSize at hj
    have hpt0 : 0 ≤ contactProcess f t := contactTime_nonneg f t
    linarith
  have hidx_lt_N : ∀ t ∈ J, idx t < N := by
    intro t ht
    have ht0 : 0 ≤ contactProcess f t := contactTime_nonneg f t
    have hle1 : contactProcess f t ≤ 1 := by
      have h := hf.antitone (show (0 : ℝ≥0) ≤ t from t.2)
      rwa [hf.contact_zero] at h
    have hk : (idx t : ℝ) ≤ contactProcess f t / (ε / 2) + 1 := by
      simp only [idx, Nat.cast_add, Nat.cast_one]
      have hfloor := Nat.floor_le (div_nonneg ht0 (le_of_lt hε2))
      linarith
    have hx_le : (idx t : ℝ) * (ε / 2) ≤ 1 + ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hk (le_of_lt hε2)
      have h2 : (contactProcess f t / (ε / 2) + 1) * (ε / 2) =
          contactProcess f t + ε / 2 := by
        field_simp
      linarith
    have hk_le : (idx t : ℝ) ≤ 2 / ε + 1 := by
      have h1 : (idx t : ℝ) * (ε / 2) ≤ (2 / ε + 1) * (ε / 2) := by
        refine hx_le.trans ?_
        have h2 : (2 / ε + 1) * (ε / 2) = 1 + ε / 2 := by
          field_simp
        linarith
      exact le_of_mul_le_mul_right h1 hε2
    have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil (2 / ε)
    have hN : (N : ℝ) = (Nat.ceil (2 / ε) : ℝ) + 2 := by simp [N]
    have hklt : (idx t : ℝ) < (N : ℝ) := by rw [hN]; linarith
    exact_mod_cast hklt
  have hidx_inj : ∀ s ∈ J, ∀ t ∈ J, s < t → idx s ≠ idx t := by
    intro s hs t ht hst heq
    have hxs := (hmem_interval s hs).1
    have hxtl := (hmem_interval t ht).2
    rw [heq] at hxs
    have hbound : Function.leftLim (contactProcess f) t ≤ contactProcess f s :=
      leftLim_le_of_lt hf hst
    linarith
  have hinj : Function.Injective (fun t : J => (⟨idx t.1, hidx_lt_N t.1 t.2⟩ : Fin N)) := by
    intro s t hst
    have hval : idx s.1 = idx t.1 := congrArg Fin.val hst
    refine Subtype.ext ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hidx_inj s.1 s.2 t.1 t.2 h hval
    · exact hidx_inj t.1 t.2 s.1 s.2 h hval.symm
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

lemma finite_predSet {t : ℝ≥0} (ht : IsJumpTime (contactProcess f) t) :
    (predSet (contactProcess f) t).Finite := by
  have hε : 0 < jumpSize (contactProcess f) t := jumpSize_pos_of_jump hf ht
  refine (finite_jumps_ge hf hε).subset ?_
  intro s hs
  rcases hs with ⟨hsJ, hs'⟩
  refine ⟨hsJ, ?_⟩
  rcases hs' with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h.symm

lemma jumpRank_lt_top {t : ℝ≥0} (ht : IsJumpTime (contactProcess f) t) :
    jumpRank (contactProcess f) t < ⊤ := by
  rw [jumpRank_eq_encard_predSet]
  exact (finite_predSet hf ht).encard_lt_top

lemma jumpRank_injective_on_jumps {s t : ℝ≥0}
    (hs : IsJumpTime (contactProcess f) s) (ht : IsJumpTime (contactProcess f) t)
    (hrank : jumpRank (contactProcess f) s = jumpRank (contactProcess f) t) : s = t := by
  by_contra hne
  rcases predSet_total hs ht hne with hst | hts
  · have hssub : predSet (contactProcess f) s ⊂ predSet (contactProcess f) t := by
      refine ⟨fun u hu => predSet_trans hu hst, ?_⟩
      intro hsub
      exact predSet_irrefl s (hsub hst)
    have hlt := (finite_predSet hf hs).encard_lt_encard hssub
    change (predSet (contactProcess f) s).encard =
      (predSet (contactProcess f) t).encard at hrank
    rw [hrank] at hlt
    exact lt_irrefl _ hlt
  · have htssub : predSet (contactProcess f) t ⊂ predSet (contactProcess f) s := by
      refine ⟨fun u hu => predSet_trans hu hts, ?_⟩
      intro hsub
      exact predSet_irrefl t (hsub hts)
    have hlt := (finite_predSet hf ht).encard_lt_encard htssub
    change (predSet (contactProcess f) s).encard =
      (predSet (contactProcess f) t).encard at hrank
    rw [← hrank] at hlt
    exact lt_irrefl _ hlt

end JumpOrder

/-! ### Measurable rational-gap cracking of jumps -/

/-- Rational levels strictly between `0` and `1`. -/
abbrev Q01 := {r : ℚ // 0 < r ∧ r < 1}

instance q01Nonempty : Nonempty Q01 := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

noncomputable def q01Enum : ℕ → Q01 := Classical.choose (exists_surjective_nat Q01)

lemma q01Enum_surjective : Function.Surjective q01Enum :=
  Classical.choose_spec (exists_surjective_nat Q01)

/-- For a code `z` and rational gap `r ∈ (0,1)`, the infimum of positive rationals `q` with
`z q < r`, defined via rational lower bounds so that it is total and measurable; the empty case
gives `0`. -/
noncomputable def gapTime (z : ContactCode) (r : Q01) : ℝ := by
  classical
  exact ⨆ y : ℚ, if (0 : ℝ) ≤ (y : ℝ) ∧
      ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) → (r : ℝ) ≤ clamp01 (z q)
    then (y : ℝ) else 0

lemma measurable_gapTime (r : Q01) : Measurable (fun z : ContactCode => gapTime z r) := by
  classical
  refine Measurable.iSup fun y : ℚ => ?_
  have hset : MeasurableSet {z : ContactCode | (0 : ℝ) ≤ (y : ℝ) ∧
      ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) → (r : ℝ) ≤ clamp01 (z q)} := by
    by_cases hy : (0 : ℝ) ≤ (y : ℝ)
    · simp only [hy, true_and]
      have hEq : {z : ContactCode | ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) →
            (r : ℝ) ≤ clamp01 (z q)} =
          ⋂ q : QPos, {z : ContactCode | (q : ℝ) ≤ (y : ℝ) →
            (r : ℝ) ≤ clamp01 (z q)} := by
        ext z; simp
      rw [hEq]
      refine MeasurableSet.iInter fun q => ?_
      by_cases hqy : (q : ℝ) ≤ (y : ℝ)
      · have hs : MeasurableSet {z : ContactCode | (r : ℝ) ≤ clamp01 (z q)} :=
          measurableSet_le measurable_const (measurable_clamp01.comp (measurable_pi_apply q))
        simpa [hqy] using hs
      · simp [hqy]
    · have hempty : {z : ContactCode | (0 : ℝ) ≤ (y : ℝ) ∧
          ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) → (r : ℝ) ≤ clamp01 (z q)} = ∅ := by
        ext z; simp [hy]
      rw [hempty]
      exact MeasurableSet.empty
  exact Measurable.ite hset (measurable_const : Measurable fun _ : ContactCode => (y : ℝ))
    (measurable_const : Measurable fun _ : ContactCode => (0 : ℝ))

lemma exists_rat_gt_zero (C : ℝ) : ∃ q : ℚ, 0 < q ∧ C < (q : ℝ) := by
  obtain ⟨q, hq⟩ := exists_rat_gt (max C 0)
  exact ⟨q, Rat.cast_pos.mp (lt_of_le_of_lt (le_max_right C 0) hq),
    lt_of_le_of_lt (le_max_left C 0) hq⟩

/-- The set of rational lower bounds of the contact levels of `z` at gap `r`. -/
def gapLowerSet (z : ContactCode) (r : Q01) : Set ℚ :=
  {y : ℚ | (0 : ℝ) ≤ (y : ℝ) ∧
    ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) → (r : ℝ) ≤ clamp01 (z q)}

lemma zero_mem_gapLowerSet (z : ContactCode) (r : Q01) : (0 : ℚ) ∈ gapLowerSet z r := by
  refine ⟨by norm_num, ?_⟩
  intro q hq
  have hq0 : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr q.2
  have hq' : (q : ℝ) ≤ 0 := by simpa using hq
  linarith

lemma gapTime_eq_sSup (z : ContactCode) (r : Q01) :
    gapTime z r = sSup ((fun y : ℚ => (y : ℝ)) '' gapLowerSet z r) := by
  classical
  have himg : range (fun y : ℚ => if (0 : ℝ) ≤ (y : ℝ) ∧
        ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) → (r : ℝ) ≤ clamp01 (z q)
      then (y : ℝ) else 0) = (fun y : ℚ => (y : ℝ)) '' gapLowerSet z r := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : (0 : ℝ) ≤ (y : ℝ) ∧
          ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) → (r : ℝ) ≤ clamp01 (z q)
      · dsimp only
        rw [ite_eq_left hy]
        exact ⟨y, hy, rfl⟩
      · dsimp only
        rw [ite_eq_right hy]
        exact ⟨0, zero_mem_gapLowerSet z r, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, ?_⟩
      dsimp only
      exact ite_eq_left hy
  rw [gapTime]
  change sSup (range (fun y : ℚ => if (0 : ℝ) ≤ (y : ℝ) ∧
      ∀ q : QPos, (q : ℝ) ≤ (y : ℝ) → (r : ℝ) ≤ clamp01 (z q)
    then (y : ℝ) else 0)) = _
  rw [himg]

lemma gapTime_nonneg (z : ContactCode) (r : Q01) : 0 ≤ gapTime z r := by
  rw [gapTime_eq_sSup]
  by_cases hbdd : BddAbove ((fun y : ℚ => (y : ℝ)) '' gapLowerSet z r)
  · exact le_csSup hbdd ⟨0, zero_mem_gapLowerSet z r, by simp⟩
  · rw [csSup_of_not_bddAbove hbdd]
    simp

/-- The rational-gap time is the infimum of positive rationals where the clamped code is below
`r`. -/
lemma gapTime_eq_sInf (z : ContactCode) (r : Q01) :
    gapTime z r =
      sInf ((fun q : QPos => (q : ℝ)) '' {q : QPos | clamp01 (z q) < (r : ℝ)}) := by
  classical
  let B := gapLowerSet z r
  let A : Set ℝ := (fun q : QPos => (q : ℝ)) '' {q : QPos | clamp01 (z q) < (r : ℝ)}
  rw [gapTime_eq_sSup]
  rcases A.eq_empty_or_nonempty with hA | hAne
  · have hnotbdd : ¬ BddAbove ((fun y : ℚ => (y : ℝ)) '' B) := by
      intro hbdd
      obtain ⟨C, hC⟩ := hbdd
      obtain ⟨q, hqpos, hqC⟩ := exists_rat_gt_zero C
      have hqB : q ∈ B := by
        refine ⟨le_of_lt (Rat.cast_pos.mpr hqpos), ?_⟩
        intro q' hq'
        by_contra hlt
        push Not at hlt
        have hmem : (q' : ℝ) ∈ A := ⟨q', hlt, rfl⟩
        rw [hA] at hmem
        exact hmem
      have hle : (q : ℝ) ≤ C := hC ⟨q, hqB, rfl⟩
      linarith
    rw [csSup_of_not_bddAbove hnotbdd]
    change sSup (∅ : Set ℝ) = sInf A
    rw [hA]
    simp
  · have hBne : ((fun y : ℚ => (y : ℝ)) '' B).Nonempty :=
      ⟨0, 0, zero_mem_gapLowerSet z r, by simp⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hBne ?_
      rintro x ⟨y, hy, rfl⟩
      refine le_csInf hAne ?_
      rintro x' ⟨q, hq, rfl⟩
      by_contra hlt
      push Not at hlt
      have hle : (q : ℝ) ≤ (y : ℝ) := le_of_lt hlt
      have hq' : clamp01 (z q) < (r : ℝ) := hq
      have := hy.2 q hle
      linarith
    · by_contra hlt
      push Not at hlt
      set x := (sInf A + sSup ((fun y : ℚ => (y : ℝ)) '' B)) / 2
      have hx1 : sSup ((fun y : ℚ => (y : ℝ)) '' B) < x := by dsimp only [x]; linarith
      have hx2 : x < sInf A := by dsimp only [x]; linarith
      have hbdd : BddAbove ((fun y : ℚ => (y : ℝ)) '' B) := by
        refine ⟨sInf A, ?_⟩
        rintro x' ⟨y, hy, rfl⟩
        refine le_csInf hAne ?_
        rintro x'' ⟨q, hq, rfl⟩
        by_contra hlt'
        push Not at hlt'
        have hle : (q : ℝ) ≤ (y : ℝ) := le_of_lt hlt'
        have hq' : clamp01 (z q) < (r : ℝ) := hq
        have := hy.2 q hle
        linarith
      have hxnonneg : 0 ≤ x := by
        by_contra hxneg
        push Not at hxneg
        have hge0 : (0 : ℝ) ≤ sSup ((fun y : ℚ => (y : ℝ)) '' B) :=
          le_csSup hbdd ⟨0, zero_mem_gapLowerSet z r, by simp⟩
        linarith
      obtain ⟨y, hxy, hys⟩ := exists_rat_btwn hx2
      have hyB : y ∈ B := by
        refine ⟨by linarith, ?_⟩
        intro q hq
        by_contra hqr
        push Not at hqr
        have hqA : (q : ℝ) ∈ A := ⟨q, hqr, rfl⟩
        have hle : sInf A ≤ (q : ℝ) := csInf_le ⟨0, by
          rintro z ⟨q', hq', rfl⟩
          exact le_of_lt (Rat.cast_pos.mpr q'.2)⟩ hqA
        linarith
      have hby : (y : ℝ) ≤ sSup ((fun y : ℚ => (y : ℝ)) '' B) :=
        le_csSup hbdd ⟨y, hyB, rfl⟩
      linarith

/-- The nonnegative candidate jump time associated with a rational gap `r`. -/
noncomputable def ratTime (z : ContactCode) (r : Q01) : ℝ≥0 :=
  Real.toNNReal (gapTime z r)

lemma measurable_ratTime (r : Q01) : Measurable (fun z : ContactCode => ratTime z r) :=
  measurable_real_toNNReal.comp (measurable_gapTime r)

lemma coe_ratTime (z : ContactCode) (r : Q01) : (ratTime z r : ℝ) = gapTime z r := by
  unfold ratTime
  exact Real.coe_toNNReal _ (gapTime_nonneg z r)

/-- The strict interval test: the reconstructed right value is below `r`, and the left value is
above `r`. -/
def gapTest (z : ContactCode) (r : Q01) : Prop :=
  rightValue z (ratTime z r : ℝ) < (r : ℝ) ∧ (r : ℝ) < leftValue z (ratTime z r : ℝ)

lemma measurableSet_gapTest (r : Q01) : MeasurableSet {z : ContactCode | gapTest z r} := by
  have ht : Measurable (fun z : ContactCode => (ratTime z r : ℝ)) :=
    measurable_subtype_coe.comp (measurable_ratTime r)
  have h1 : Measurable (fun z : ContactCode => rightValue z (ratTime z r : ℝ)) :=
    measurable_rightValue.comp (measurable_id.prodMk ht)
  have h2 : Measurable (fun z : ContactCode => leftValue z (ratTime z r : ℝ)) :=
    measurable_leftValue.comp (measurable_id.prodMk ht)
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt measurable_const h2)

lemma measurableSet_gapTest_gen {β : Type} [MeasurableSpace β] (π : β → ContactCode)
    (hπ : Measurable π) (r : Q01) : MeasurableSet {z : β | gapTest (π z) r} :=
  (measurableSet_gapTest r).preimage hπ

/-- The gap `p(t-) - p(t)` read from the code. -/
noncomputable def codeGap (z : ContactCode) (t : ℝ≥0) : ℝ :=
  leftValue z (t : ℝ) - rightValue z (t : ℝ)

/-- The ranked-jump predecessor relation read from the code. -/
def gapPrec (z : ContactCode) (s t : ℝ≥0) : Prop :=
  codeGap z t < codeGap z s ∨ (codeGap z s = codeGap z t ∧ s < t)

noncomputable def gapPred (z : ContactCode) (t : ℝ≥0) : Set ℝ≥0 :=
  {s | ∃ k : ℕ, gapTest z (q01Enum k) ∧ ratTime z (q01Enum k) = s ∧ gapPrec z s t}

noncomputable def gapRank (z : ContactCode) (t : ℝ≥0) : ℕ∞ :=
  (gapPred z t).encard

lemma measurableSet_gapPrec {s t : ContactCode → ℝ≥0} (hs : Measurable s) (ht : Measurable t) :
    MeasurableSet {z : ContactCode | gapPrec z (s z) (t z)} := by
  have hst : Measurable (fun z : ContactCode => (s z : ℝ)) := measurable_subtype_coe.comp hs
  have htt : Measurable (fun z : ContactCode => (t z : ℝ)) := measurable_subtype_coe.comp ht
  have hLs : Measurable (fun z : ContactCode => leftValue z (s z : ℝ)) :=
    measurable_leftValue.comp (measurable_id.prodMk hst)
  have hLt : Measurable (fun z : ContactCode => leftValue z (t z : ℝ)) :=
    measurable_leftValue.comp (measurable_id.prodMk htt)
  have hRs : Measurable (fun z : ContactCode => rightValue z (s z : ℝ)) :=
    measurable_rightValue.comp (measurable_id.prodMk hst)
  have hRt : Measurable (fun z : ContactCode => rightValue z (t z : ℝ)) :=
    measurable_rightValue.comp (measurable_id.prodMk htt)
  have hgs : Measurable (fun z : ContactCode => codeGap z (s z)) := hLs.sub hRs
  have hgt : Measurable (fun z : ContactCode => codeGap z (t z)) := hLt.sub hRt
  exact (measurableSet_lt hgt hgs).union ((measurableSet_eq_fun hgs hgt).inter (measurableSet_lt hst htt))

lemma measurableSet_gapPrec_gen {β : Type} [MeasurableSpace β] (π : β → ContactCode)
    (hπ : Measurable π) {s t : β → ℝ≥0} (hs : Measurable s) (ht : Measurable t) :
    MeasurableSet {z : β | gapPrec (π z) (s z) (t z)} := by
  have hst : Measurable (fun z : β => (s z : ℝ)) := measurable_subtype_coe.comp hs
  have htt : Measurable (fun z : β => (t z : ℝ)) := measurable_subtype_coe.comp ht
  have hLs : Measurable (fun z : β => leftValue (π z) (s z : ℝ)) :=
    measurable_leftValue.comp (hπ.prodMk hst)
  have hLt : Measurable (fun z : β => leftValue (π z) (t z : ℝ)) :=
    measurable_leftValue.comp (hπ.prodMk htt)
  have hRs : Measurable (fun z : β => rightValue (π z) (s z : ℝ)) :=
    measurable_rightValue.comp (hπ.prodMk hst)
  have hRt : Measurable (fun z : β => rightValue (π z) (t z : ℝ)) :=
    measurable_rightValue.comp (hπ.prodMk htt)
  have hgs : Measurable (fun z : β => codeGap (π z) (s z)) := hLs.sub hRs
  have hgt : Measurable (fun z : β => codeGap (π z) (t z)) := hLt.sub hRt
  exact (measurableSet_lt hgt hgs).union ((measurableSet_eq_fun hgs hgt).inter (measurableSet_lt hst htt))

/-- The cardinality bound `n ≤ gapRank` is measurable. -/
lemma measurableSet_le_gapRank_gen {β : Type} [MeasurableSpace β]
    (π : β → ContactCode) (hπ : Measurable π) {t : β → ℝ≥0} (ht : Measurable t) (n : ℕ) :
    MeasurableSet {z : β | (n : ℕ∞) ≤ gapRank (π z) (t z)} := by
  classical
  have hset_eq : {z : β | (n : ℕ∞) ≤ gapRank (π z) (t z)} =
      ⋃ k : Fin n → ℕ, {z : β |
        (∀ i, gapTest (π z) (q01Enum (k i))) ∧
        Function.Injective (fun i => ratTime (π z) (q01Enum (k i))) ∧
        (∀ i, gapPrec (π z) (ratTime (π z) (q01Enum (k i))) (t z))} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hle
      unfold gapRank at hle
      obtain ⟨f, hf_mem, hf_inj⟩ :=
        (Set.le_encard_iff_exists_fin_injective (gapPred (π z) (t z)) n).mp hle
      have hchoice : ∀ i : Fin n, ∃ k : ℕ, gapTest (π z) (q01Enum k) ∧
          ratTime (π z) (q01Enum k) = f i ∧ gapPrec (π z) (f i) (t z) := fun i => hf_mem i
      choose k hk using hchoice
      refine ⟨k, fun i => (hk i).1, ?_, ?_⟩
      · intro i j hij
        apply hf_inj
        rw [← (hk i).2.1, ← (hk j).2.1]
        exact hij
      · intro i
        rw [(hk i).2.1]
        exact (hk i).2.2
    · rintro ⟨k, htest, hinj, hprec⟩
      unfold gapRank
      rw [Set.le_encard_iff_exists_fin_injective]
      refine ⟨fun i => ratTime (π z) (q01Enum (k i)), ?_, ?_⟩
      · intro i
        exact ⟨k i, htest i, rfl, hprec i⟩
      · exact hinj
  rw [hset_eq]
  refine MeasurableSet.iUnion fun k => ?_
  have h1 : MeasurableSet {z : β | ∀ i, gapTest (π z) (q01Enum (k i))} := by
    simpa only [Set.ofPred_forall] using
      (MeasurableSet.iInter fun i : Fin n => measurableSet_gapTest_gen π hπ (q01Enum (k i)))
  have h2 : MeasurableSet {z : β |
      Function.Injective (fun i : Fin n => ratTime (π z) (q01Enum (k i)))} := by
    have hEq : {z : β |
        Function.Injective (fun i : Fin n => ratTime (π z) (q01Enum (k i)))} =
        ⋂ i : Fin n, ⋂ j : Fin n, {z : β |
          ratTime (π z) (q01Enum (k i)) = ratTime (π z) (q01Enum (k j)) → i = j} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter, Function.Injective]
    rw [hEq]
    refine MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun j : Fin n => ?_
    by_cases hij : i = j
    · simp [hij]
    · have hmeas : MeasurableSet {z : β |
          ratTime (π z) (q01Enum (k i)) = ratTime (π z) (q01Enum (k j))} :=
        measurableSet_eq_fun ((measurable_ratTime _).comp hπ) ((measurable_ratTime _).comp hπ)
      have hEq' : {z : β |
          ratTime (π z) (q01Enum (k i)) = ratTime (π z) (q01Enum (k j)) → i = j} =
          {z : β | ¬ (ratTime (π z) (q01Enum (k i)) = ratTime (π z) (q01Enum (k j)))} := by
        ext z
        simp [hij]
      rw [hEq']
      exact hmeas.compl
  have h3 : MeasurableSet {z : β |
      ∀ i, gapPrec (π z) (ratTime (π z) (q01Enum (k i))) (t z)} := by
    simpa only [Set.ofPred_forall, Function.comp_def] using
      (MeasurableSet.iInter fun i : Fin n =>
        measurableSet_gapPrec_gen π hπ ((measurable_ratTime _).comp hπ) ht)
  have h123 : {z : β |
      (∀ i, gapTest (π z) (q01Enum (k i))) ∧
      Function.Injective (fun i : Fin n => ratTime (π z) (q01Enum (k i))) ∧
      (∀ i, gapPrec (π z) (ratTime (π z) (q01Enum (k i))) (t z))} =
      {z : β | ∀ i, gapTest (π z) (q01Enum (k i))} ∩
      ({z : β | Function.Injective (fun i : Fin n => ratTime (π z) (q01Enum (k i)))} ∩
        {z : β | ∀ i, gapPrec (π z) (ratTime (π z) (q01Enum (k i))) (t z)}) := by
    ext z; simp
  rw [h123]
  exact h1.inter (h2.inter h3)

lemma measurableSet_le_gapRank {t : ContactCode → ℝ≥0} (ht : Measurable t) (n : ℕ) :
    MeasurableSet {z : ContactCode | (n : ℕ∞) ≤ gapRank z (t z)} :=
  measurableSet_le_gapRank_gen id measurable_id ht n

/-- Measurable ranked jump time reconstructed from the rational code. -/
noncomputable def rankedTime (z : ContactCode) (i : ℕ) : ℝ≥0 := by
  classical
  exact ⨆ k : ℕ, if gapTest z (q01Enum k) ∧
      gapRank z (ratTime z (q01Enum k)) = (i : ℕ∞)
    then ratTime z (q01Enum k) else 0

lemma measurableSet_gapRank_eq (r : Q01) (i : ℕ) :
    MeasurableSet {z : ContactCode | gapRank z (ratTime z r) = (i : ℕ∞)} := by
  have h1 : MeasurableSet {z : ContactCode | (i : ℕ∞) ≤ gapRank z (ratTime z r)} :=
    measurableSet_le_gapRank (measurable_ratTime r) i
  have h2 : MeasurableSet {z : ContactCode | ((i + 1 : ℕ) : ℕ∞) ≤ gapRank z (ratTime z r)} :=
    measurableSet_le_gapRank (measurable_ratTime r) (i + 1)
  have hEq : {z : ContactCode | gapRank z (ratTime z r) = (i : ℕ∞)} =
      {z : ContactCode | (i : ℕ∞) ≤ gapRank z (ratTime z r)} \
        {z : ContactCode | ((i + 1 : ℕ) : ℕ∞) ≤ gapRank z (ratTime z r)} := by
    ext z
    simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro h
      rw [h]
      refine ⟨le_rfl, ?_⟩
      exact_mod_cast Nat.not_succ_le_self i
    · rintro ⟨hle, hnot⟩
      cases hx : gapRank z (ratTime z r) using ENat.recTopCoe with
      | top =>
        rw [hx] at hnot
        exact absurd le_top hnot
      | coe m =>
        simp only [hx, ENat.natCast_le_natCast] at hle hnot
        simp only [ENat.natCast_inj]
        omega
  rw [hEq]
  exact h1.diff h2

lemma measurable_rankedTime (i : ℕ) : Measurable (fun z : ContactCode => rankedTime z i) := by
  classical
  refine Measurable.iSup fun k : ℕ => ?_
  have htest : MeasurableSet {z : ContactCode | gapTest z (q01Enum k)} :=
    measurableSet_gapTest (q01Enum k)
  have hrank : MeasurableSet {z : ContactCode |
      gapRank z (ratTime z (q01Enum k)) = (i : ℕ∞)} :=
    measurableSet_gapRank_eq (q01Enum k) i
  exact Measurable.ite (htest.inter hrank) (measurable_ratTime _) measurable_const

section RankedAgreement

variable {f : C(I, ℝ)} (hf : IsRegularContact f)
include hf

omit hf in
lemma jumpTime_pos {s : ℝ≥0} (hs : IsJumpTime (contactProcess f) s) : 0 < s := by
  by_contra hle
  push Not at hle
  have hs0 : s = 0 := le_antisymm hle s.2
  apply hs
  unfold jumpSize
  rw [hs0, leftLim_eq_of_isBot isBot_zero]
  ring

lemma codeGap_contactCode {s : ℝ≥0} (hs : 0 < s) :
    codeGap (contactCode f) s = jumpSize (contactProcess f) s := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hleft : leftValue (contactCode f) (s : ℝ) = Function.leftLim (contactProcess f) s := by
    rw [leftValue_contactCode hf hsR]
    congr 1
  have hright : rightValue (contactCode f) (s : ℝ) = contactProcess f s := by
    rw [rightValue_contactCode hf (le_of_lt hsR)]
    rfl
  rw [codeGap, jumpSize, hleft, hright]

lemma gapTime_contactCode (r : Q01) :
    gapTime (contactCode f) r =
      sInf ((fun q : QPos => (q : ℝ)) '' {q : QPos | contactTime f (q : ℝ) < (r : ℝ)}) := by
  have hset : {q : QPos | clamp01 (contactCode f q) < (r : ℝ)} =
      {q : QPos | contactTime f (q : ℝ) < (r : ℝ)} := by
    ext q
    have hq0 : 0 < contactTime f (q : ℝ) := hf.contactTime_pos_of_pos (Rat.cast_pos.mpr q.2)
    have hq1 : contactTime f (q : ℝ) < 1 := hf.contactTime_lt_one_of_pos (Rat.cast_pos.mpr q.2)
    simp only [mem_ofPred_eq]
    change clamp01 (contactTime f (q : ℝ)) < (r : ℝ) ↔ contactTime f (q : ℝ) < (r : ℝ)
    rw [clamp01_of_mem ⟨le_of_lt hq0, le_of_lt hq1⟩]
  rw [gapTime_eq_sInf, hset]

lemma gapTime_eq_of_jump_gap {s : ℝ≥0} (hsJ : IsJumpTime (contactProcess f) s)
    {r : Q01} (hlo : contactProcess f s < (r : ℝ))
    (hhi : (r : ℝ) < Function.leftLim (contactProcess f) s) :
    gapTime (contactCode f) r = (s : ℝ) := by
  rw [gapTime_contactCode hf]
  let S : Set ℝ := (fun q : QPos => (q : ℝ)) '' {q : QPos | contactTime f (q : ℝ) < (r : ℝ)}
  change sInf S = (s : ℝ)
  have hs_pos : 0 < s := jumpTime_pos hsJ
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hSne : S.Nonempty := by
    obtain ⟨q, hsq⟩ := exists_rat_gt (s : ℝ)
    have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt hsR.le hsq)
    refine ⟨(q : ℝ), ⟨⟨q, hqpos⟩, ?_, rfl⟩⟩
    exact lt_of_le_of_lt (hf.contactTime_antitone_real hsR.le hsq.le) hlo
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨q, hsq, hqs⟩ := exists_rat_btwn hlt
    have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt hsR.le hsq)
    have hqS : (q : ℝ) ∈ S := by
      refine ⟨⟨q, hqpos⟩, ?_, rfl⟩
      exact lt_of_le_of_lt (hf.contactTime_antitone_real hsR.le hsq.le) hlo
    have hle : sInf S ≤ (q : ℝ) := csInf_le ⟨0, by
      rintro z ⟨q', hq', rfl⟩
      exact le_of_lt (Rat.cast_pos.mpr q'.2)⟩ hqS
    linarith
  · refine le_csInf hSne ?_
    rintro x ⟨q, hq, rfl⟩
    by_contra hlt
    push Not at hlt
    let qNN : ℝ≥0 := ratToNNReal q
    have hqN_lt_s : qNN < s := by
      exact_mod_cast hlt
    have hl := leftLim_le_of_lt hf hqN_lt_s
    have hqval : contactProcess f qNN = contactTime f (q : ℝ) := rfl
    have hq' : contactTime f (q : ℝ) < (r : ℝ) := hq
    rw [hqval] at hl
    linarith

lemma ratTime_eq_of_jump_gap {s : ℝ≥0} (hsJ : IsJumpTime (contactProcess f) s)
    {r : Q01} (hlo : contactProcess f s < (r : ℝ))
    (hhi : (r : ℝ) < Function.leftLim (contactProcess f) s) :
    ratTime (contactCode f) r = s := by
  exact NNReal.coe_inj.mp (by rw [coe_ratTime, gapTime_eq_of_jump_gap hf hsJ hlo hhi])

lemma gapTest_contactCode_imp {r : Q01} (h : gapTest (contactCode f) r) :
    IsJumpTime (contactProcess f) (ratTime (contactCode f) r) ∧
      contactProcess f (ratTime (contactCode f) r) < (r : ℝ) ∧
      (r : ℝ) < Function.leftLim (contactProcess f) (ratTime (contactCode f) r) := by
  let t : ℝ≥0 := ratTime (contactCode f) r
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le t.2 with h0 | h0
    · exfalso
      have htR0 : (t : ℝ) = 0 := h0.symm
      have h1 : rightValue (contactCode f) (t : ℝ) = 1 := by
        rw [htR0, rightValue_contactCode hf le_rfl]
        exact hf.contact_zero
      have h2 : leftValue (contactCode f) (t : ℝ) = 1 := by
        rw [htR0]
        exact leftValue_zero _
      have hlow : rightValue (contactCode f) (t : ℝ) < (r : ℝ) := h.1
      have hhigh : (r : ℝ) < leftValue (contactCode f) (t : ℝ) := h.2
      rw [h1] at hlow
      rw [h2] at hhigh
      have hr1 : (r : ℝ) < 1 := by exact_mod_cast r.2.2
      linarith
    · exact h0
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  have hrt : rightValue (contactCode f) (t : ℝ) = contactProcess f t := by
    rw [rightValue_contactCode hf (le_of_lt htR)]
    rfl
  have hlt : leftValue (contactCode f) (t : ℝ) = Function.leftLim (contactProcess f) t := by
    rw [leftValue_contactCode hf htR]
    congr 1
  have hlow : contactProcess f t < (r : ℝ) := by
    have := h.1
    rw [hrt] at this
    exact this
  have hhigh : (r : ℝ) < Function.leftLim (contactProcess f) t := by
    have := h.2
    rw [hlt] at this
    exact this
  refine ⟨?_, hlow, hhigh⟩
  unfold IsJumpTime jumpSize
  linarith

lemma gapTest_contactCode_of_jump_gap {s : ℝ≥0} (hsJ : IsJumpTime (contactProcess f) s)
    {r : Q01} (hlo : contactProcess f s < (r : ℝ))
    (hhi : (r : ℝ) < Function.leftLim (contactProcess f) s) :
    gapTest (contactCode f) r ∧ ratTime (contactCode f) r = s := by
  have hs_pos : 0 < s := jumpTime_pos hsJ
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hrt : ratTime (contactCode f) r = s := ratTime_eq_of_jump_gap hf hsJ hlo hhi
  refine ⟨?_, hrt⟩
  rw [gapTest, hrt]
  have hrv : rightValue (contactCode f) (s : ℝ) = contactProcess f s := by
    rw [rightValue_contactCode hf (le_of_lt hsR)]
    rfl
  have hlv : leftValue (contactCode f) (s : ℝ) = Function.leftLim (contactProcess f) s := by
    rw [leftValue_contactCode hf hsR]
    congr 1
  rw [hrv, hlv]
  exact ⟨hlo, hhi⟩

lemma exists_gapTest_of_jump {s : ℝ≥0} (hsJ : IsJumpTime (contactProcess f) s) :
    ∃ k : ℕ, gapTest (contactCode f) (q01Enum k) ∧
      ratTime (contactCode f) (q01Enum k) = s := by
  have hs_pos : 0 < s := jumpTime_pos hsJ
  have hsize : 0 < jumpSize (contactProcess f) s := jumpSize_pos_of_jump hf hsJ
  have hs_lt : contactProcess f s < Function.leftLim (contactProcess f) s := by
    unfold jumpSize at hsize
    linarith
  have hlo0 : 0 ≤ contactProcess f s := contactTime_nonneg f (s : ℝ)
  have hhi1 : Function.leftLim (contactProcess f) s ≤ (1 : ℝ) := by
    have h := leftLim_le_of_lt hf hs_pos
    rw [hf.contact_zero] at h
    exact h
  obtain ⟨r, hlo, hhi⟩ := exists_rat_btwn hs_lt
  have hr0 : 0 < r := Rat.cast_pos.mp (lt_of_le_of_lt hlo0 hlo)
  have hr1 : r < 1 := by exact_mod_cast (lt_of_lt_of_le hhi hhi1)
  obtain ⟨k, hk⟩ := q01Enum_surjective ⟨r, hr0, hr1⟩
  refine ⟨k, ?_⟩
  have hg := gapTest_contactCode_of_jump_gap hf hsJ (r := ⟨r, hr0, hr1⟩)
    (by simpa using hlo) (by simpa using hhi)
  refine ⟨?_, ?_⟩
  · rw [hk]; exact hg.1
  · rw [hk]; exact hg.2

lemma gapPred_contactCode_eq_predSet {t : ℝ≥0} (htJ : IsJumpTime (contactProcess f) t) :
    gapPred (contactCode f) t = predSet (contactProcess f) t := by
  ext s
  constructor
  · rintro ⟨k, htest, hrt, hprec⟩
    have hs_imp := gapTest_contactCode_imp hf htest
    have hsJ : IsJumpTime (contactProcess f) s := by
      rw [← hrt]; exact hs_imp.1
    have hs_pos : 0 < s := jumpTime_pos hsJ
    have ht_pos : 0 < t := jumpTime_pos htJ
    have hgap_s : codeGap (contactCode f) s = jumpSize (contactProcess f) s :=
      codeGap_contactCode hf hs_pos
    have hgap_t : codeGap (contactCode f) t = jumpSize (contactProcess f) t :=
      codeGap_contactCode hf ht_pos
    refine ⟨hsJ, ?_⟩
    unfold gapPrec at hprec
    rw [hgap_s, hgap_t] at hprec
    exact hprec
  · rintro ⟨hsJ, hprec⟩
    obtain ⟨k, htest, hrt⟩ := exists_gapTest_of_jump hf hsJ
    have hs_pos : 0 < s := jumpTime_pos hsJ
    have ht_pos : 0 < t := jumpTime_pos htJ
    have hgap_s : codeGap (contactCode f) s = jumpSize (contactProcess f) s :=
      codeGap_contactCode hf hs_pos
    have hgap_t : codeGap (contactCode f) t = jumpSize (contactProcess f) t :=
      codeGap_contactCode hf ht_pos
    refine ⟨k, htest, hrt, ?_⟩
    unfold gapPrec
    rw [hgap_s, hgap_t]
    exact hprec

/-- **F7.4 agreement.** The measurably reconstructed `rankedTime` agrees with the frozen
`jumpTime` on every regular contact path. -/
theorem rankedTime_contactCode (i : ℕ) :
    rankedTime (contactCode f) i = jumpTime (contactProcess f) i := by
  classical
  by_cases h : ∃ t : ℝ≥0, IsJumpTime (contactProcess f) t ∧ jumpRank (contactProcess f) t = i
  · set t₀ := jumpTime (contactProcess f) i
    have ht0_spec : IsJumpTime (contactProcess f) t₀ ∧ jumpRank (contactProcess f) t₀ = i := by
      unfold t₀ jumpTime
      rw [dite_eq_left h]
      exact h.choose_spec
    have ht0J := ht0_spec.1
    have hrank0 := ht0_spec.2
    have hrank_gap : gapRank (contactCode f) t₀ = (i : ℕ∞) := by
      unfold gapRank
      rw [gapPred_contactCode_eq_predSet hf ht0J, ← jumpRank_eq_encard_predSet]
      exact hrank0
    obtain ⟨k₀, htest₀, hrt₀⟩ := exists_gapTest_of_jump hf ht0J
    have hcond₀ : gapTest (contactCode f) (q01Enum k₀) ∧
        gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k₀)) = (i : ℕ∞) := by
      refine ⟨htest₀, ?_⟩
      rw [hrt₀]
      exact hrank_gap
    have hterm_le : ∀ k : ℕ, (if gapTest (contactCode f) (q01Enum k) ∧
        gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) = (i : ℕ∞)
        then ratTime (contactCode f) (q01Enum k) else 0) ≤ t₀ := by
      intro k
      by_cases hk : gapTest (contactCode f) (q01Enum k) ∧
          gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) = (i : ℕ∞)
      · rw [ite_eq_left hk]
        have hs_imp := gapTest_contactCode_imp hf hk.1
        have hsJ : IsJumpTime (contactProcess f) (ratTime (contactCode f) (q01Enum k)) := hs_imp.1
        have hrank_s : jumpRank (contactProcess f) (ratTime (contactCode f) (q01Enum k)) = i := by
          have hg : gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) =
              jumpRank (contactProcess f) (ratTime (contactCode f) (q01Enum k)) := by
            unfold gapRank
            rw [gapPred_contactCode_eq_predSet hf hsJ, jumpRank_eq_encard_predSet]
          rw [← hg]
          exact hk.2
        have heq : ratTime (contactCode f) (q01Enum k) = t₀ :=
          jumpRank_injective_on_jumps hf hsJ ht0J (by rw [hrank_s, hrank0])
        rw [heq]
      · rw [ite_eq_right hk]
        exact t₀.2
    rw [rankedTime]
    refine le_antisymm (ciSup_le hterm_le) ?_
    have hbdd : BddAbove (range (fun k : ℕ => if gapTest (contactCode f) (q01Enum k) ∧
        gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) = (i : ℕ∞)
        then ratTime (contactCode f) (q01Enum k) else 0)) :=
      ⟨t₀, by rintro y ⟨k, rfl⟩; exact hterm_le k⟩
    have hterm₀ : (if gapTest (contactCode f) (q01Enum k₀) ∧
        gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k₀)) = (i : ℕ∞)
        then ratTime (contactCode f) (q01Enum k₀) else 0) = t₀ := by
      rw [ite_eq_left hcond₀, hrt₀]
    calc t₀ = _ := hterm₀.symm
      _ ≤ ⨆ k : ℕ, (if gapTest (contactCode f) (q01Enum k) ∧
        gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) = (i : ℕ∞)
        then ratTime (contactCode f) (q01Enum k) else 0) := le_ciSup hbdd k₀
  · have hzero : ∀ k : ℕ, ¬ (gapTest (contactCode f) (q01Enum k) ∧
        gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) = (i : ℕ∞)) := by
      intro k hk
      apply h
      have hs_imp := gapTest_contactCode_imp hf hk.1
      have hg : gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) =
          jumpRank (contactProcess f) (ratTime (contactCode f) (q01Enum k)) := by
        unfold gapRank
        rw [gapPred_contactCode_eq_predSet hf hs_imp.1, jumpRank_eq_encard_predSet]
      refine ⟨ratTime (contactCode f) (q01Enum k), hs_imp.1, ?_⟩
      rw [← hg]
      exact hk.2
    have hzero' : jumpTime (contactProcess f) i = 0 := by
      unfold jumpTime
      rw [dite_eq_right h]
    rw [hzero', rankedTime]
    have hfun : (fun k : ℕ => (if gapTest (contactCode f) (q01Enum k) ∧
        gapRank (contactCode f) (ratTime (contactCode f) (q01Enum k)) = (i : ℕ∞)
        then ratTime (contactCode f) (q01Enum k) else 0)) = fun _ => 0 := by
      funext k
      rw [ite_eq_right (hzero k)]
    rw [hfun]
    exact ciSup_const

end RankedAgreement

/-! ## F7.5 — Measurable piece representative and scaling -/

lemma affineInto_coe {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (u : I) :
    (affineInto a b u : ℝ) = a + (b - a) * (u : ℝ) := by
  have hmem : a + (b - a) * (u : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [u.2.1]
    · nlinarith [u.2.2]
  simp [affineInto, projIcc_of_mem zero_le_one hmem]

lemma sqrt_mul_rescaledPiece {f : C(I, ℝ)} {t a b : ℝ} (hab : a < b) (u : I) :
    Real.sqrt (b - a) * rescaledPiece f t a b u =
      f (affineInto a b u) - t * (affineInto a b u : ℝ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpow : Real.sqrt (b - a) * (b - a) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_add hba]
    norm_num
  rw [rescaledPiece]
  simp only [ContinuousMap.coe_mk]
  rw [← mul_assoc, hpow, one_mul]

lemma measurable_rpow_neg_half : Measurable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) := by
  refine measurable_of_countable_not_continuousAt ?_
  refine (Set.countable_singleton (0 : ℝ)).mono ?_
  intro x hx
  by_contra hx0
  exact hx (Real.continuousAt_rpow_const x (-(1 / 2)) (Or.inl hx0))

/-- Measurability of the rescaled piece `(f, t, a, b) ↦ rescaledPiece f t a b` on the full
product. -/
theorem measurable_rescaledPiece :
    Measurable (fun p : C(I, ℝ) × ℝ × ℝ × ℝ =>
      rescaledPiece p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro u
  let ab : C(I, ℝ) × ℝ × ℝ × ℝ → ℝ × ℝ := fun p => (p.2.2.1, p.2.2.2)
  have hab_cont : Continuous (fun p : C(I, ℝ) × ℝ × ℝ × ℝ => affineInto p.2.2.1 p.2.2.2 u) := by
    have hcont : Continuous (fun ab : ℝ × ℝ => affineInto ab.1 ab.2 u) := by
      have hlin : Continuous (fun ab : ℝ × ℝ => ab.1 + (ab.2 - ab.1) * (u : ℝ)) := by fun_prop
      exact (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp hlin
    have hproj : Continuous (fun p : C(I, ℝ) × ℝ × ℝ × ℝ => (p.2.2.1, p.2.2.2)) := by
      fun_prop
    exact hcont.comp hproj
  have hab_meas : Measurable (fun p : C(I, ℝ) × ℝ × ℝ × ℝ => affineInto p.2.2.1 p.2.2.2 u) :=
    hab_cont.measurable
  have hf_meas : Measurable (fun p : C(I, ℝ) × ℝ × ℝ × ℝ =>
      p.1 (affineInto p.2.2.1 p.2.2.2 u)) :=
    (continuous_eval.measurable).comp (measurable_fst.prodMk hab_meas)
  have ht_meas : Measurable (fun p : C(I, ℝ) × ℝ × ℝ × ℝ => p.2.1) :=
    measurable_fst.comp measurable_snd
  have haffR_meas : Measurable (fun p : C(I, ℝ) × ℝ × ℝ × ℝ =>
      (affineInto p.2.2.1 p.2.2.2 u : ℝ)) :=
    measurable_subtype_coe.comp hab_meas
  have hden_meas : Measurable (fun p : C(I, ℝ) × ℝ × ℝ × ℝ =>
      p.2.2.2 - p.2.2.1) :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hpow_meas : Measurable (fun p : C(I, ℝ) × ℝ × ℝ × ℝ =>
      (p.2.2.2 - p.2.2.1) ^ (-(1 / 2 : ℝ))) :=
    measurable_rpow_neg_half.comp hden_meas
  have hres : (fun p : C(I, ℝ) × ℝ × ℝ × ℝ =>
      rescaledPiece p.1 p.2.1 p.2.2.1 p.2.2.2 u) =
      fun p => (p.2.2.2 - p.2.2.1) ^ (-(1 / 2 : ℝ)) *
        (p.1 (affineInto p.2.2.1 p.2.2.2 u) - p.2.1 * (affineInto p.2.2.1 p.2.2.2 u : ℝ)) := by
    funext p
    rfl
  rw [hres]
  exact hpow_meas.mul (hf_meas.sub (ht_meas.mul haffR_meas))

lemma measurable_contactCode : Measurable (fun f : C(I, ℝ) => contactCode f) := by
  rw [measurable_pi_iff]
  intro q
  convert measurable_contactTime_apply (q : ℝ) using 1
  ext f
  rfl

lemma measurable_rankedTime_contactCode (i : ℕ) :
    Measurable (fun f : C(I, ℝ) => rankedTime (contactCode f) i) :=
  (measurable_rankedTime i).comp measurable_contactCode

lemma measurable_rightValue_contactCode (i : ℕ) :
    Measurable (fun f : C(I, ℝ) =>
      rightValue (contactCode f) (rankedTime (contactCode f) i : ℝ)) := by
  have h : Measurable (fun f : C(I, ℝ) =>
      (contactCode f, (rankedTime (contactCode f) i : ℝ))) :=
    measurable_contactCode.prodMk
      (measurable_subtype_coe.comp (measurable_rankedTime_contactCode i))
  exact measurable_rightValue.comp h

lemma measurable_leftValue_contactCode (i : ℕ) :
    Measurable (fun f : C(I, ℝ) =>
      leftValue (contactCode f) (rankedTime (contactCode f) i : ℝ)) := by
  have h : Measurable (fun f : C(I, ℝ) =>
      (contactCode f, (rankedTime (contactCode f) i : ℝ))) :=
    measurable_contactCode.prodMk
      (measurable_subtype_coe.comp (measurable_rankedTime_contactCode i))
  exact measurable_leftValue.comp h

/-- Measurable representative of the `i`-th jump piece. -/
noncomputable def piecesCode (f : C(I, ℝ)) (i : ℕ) : C(I, ℝ) :=
  rescaledPiece f (rankedTime (contactCode f) i : ℝ)
    (rightValue (contactCode f) (rankedTime (contactCode f) i : ℝ))
    (leftValue (contactCode f) (rankedTime (contactCode f) i : ℝ))

lemma measurable_piecesCode (i : ℕ) :
    Measurable (fun f : C(I, ℝ) => piecesCode f i) := by
  have htuple : Measurable (fun f : C(I, ℝ) =>
      (f, (rankedTime (contactCode f) i : ℝ),
        rightValue (contactCode f) (rankedTime (contactCode f) i : ℝ),
        leftValue (contactCode f) (rankedTime (contactCode f) i : ℝ))) :=
    measurable_id.prodMk
      ((measurable_subtype_coe.comp (measurable_rankedTime_contactCode i)).prodMk
        ((measurable_rightValue_contactCode i).prodMk (measurable_leftValue_contactCode i)))
  have h := measurable_rescaledPiece.comp htuple
  convert h using 1
  ext f
  rfl

lemma measurable_piecesCode_pi :
    Measurable (fun f : C(I, ℝ) => fun i : ℕ => piecesCode f i) :=
  measurable_pi_iff.mpr fun i => measurable_piecesCode i

lemma leftValue_contactCode_at_jumpTime {f : C(I, ℝ)} (hf : IsRegularContact f) (i : ℕ) :
    leftValue (contactCode f) (jumpTime (contactProcess f) i : ℝ) =
      Function.leftLim (contactProcess f) (jumpTime (contactProcess f) i) := by
  by_cases ht : (0 : ℝ) < (jumpTime (contactProcess f) i : ℝ)
  · rw [leftValue_contactCode hf ht]
    congr 1
  · have ht0R : (jumpTime (contactProcess f) i : ℝ) = 0 :=
      le_antisymm (le_of_not_gt ht) (by positivity)
    have ht0 : jumpTime (contactProcess f) i = 0 := by
      apply NNReal.coe_inj.mp
      exact ht0R
    rw [ht0]
    simp only [NNReal.coe_zero]
    rw [leftValue_zero, leftLim_eq_of_isBot isBot_zero, hf.contact_zero]

/-- **F7.5 agreement.** On regular contact paths the measurable representative `piecesCode` agrees
with the frozen `jumpPiece`. -/
theorem piecesCode_eq_jumpPiece {f : C(I, ℝ)} (hf : IsRegularContact f) (i : ℕ) :
    piecesCode f i = jumpPiece f i := by
  unfold piecesCode jumpPiece
  dsimp only
  rw [rankedTime_contactCode hf i]
  have hright : rightValue (contactCode f) (jumpTime (contactProcess f) i : ℝ) =
      contactProcess f (jumpTime (contactProcess f) i) := by
    rw [rightValue_contactCode hf (by exact_mod_cast (jumpTime (contactProcess f) i).2)]
    rfl
  have hleft := leftValue_contactCode_at_jumpTime hf i
  rw [hright, hleft]

/-! ## F7.6 — Single-point reconstruction -/

/-- The measurable level `τ(z,x) = sup {q > 0 : x < z_q}` reconstructed from the code. -/
noncomputable def levelTime (z : ContactCode) (x : ℝ) : ℝ := by
  classical
  exact ⨆ q : QPos, if x < clamp01 (z q) then (q : ℝ) else 0

lemma measurable_levelTime :
    Measurable (fun zx : ContactCode × ℝ => levelTime zx.1 zx.2) := by
  classical
  refine Measurable.iSup fun q : QPos => ?_
  have hs : MeasurableSet {zx : ContactCode × ℝ | zx.2 < clamp01 (zx.1 q)} :=
    measurableSet_lt measurable_snd
      (measurable_clamp01.comp ((measurable_pi_apply q).comp measurable_fst))
  exact Measurable.ite hs
    (measurable_const : Measurable fun _ : ContactCode × ℝ => (q : ℝ))
    (measurable_const : Measurable fun _ : ContactCode × ℝ => (0 : ℝ))

lemma levelTime_nonneg (z : ContactCode) (x : ℝ) : 0 ≤ levelTime z x := by
  classical
  by_cases hbdd : BddAbove (range (fun q : QPos =>
      if x < clamp01 (z q) then (q : ℝ) else 0))
  · have h := le_ciSup hbdd ⟨1, by norm_num⟩
    split_ifs at h with hq
    · exact (by positivity : (0 : ℝ) ≤ ((⟨1, by norm_num⟩ : QPos) : ℝ)).trans h
    · exact h
  · rw [levelTime]
    rw [ciSup_of_not_bddAbove hbdd]
    simp

/-- The nonnegative level `τ(z,x)`. -/
noncomputable def levelTimeNN (z : ContactCode) (x : ℝ) : ℝ≥0 :=
  Real.toNNReal (levelTime z x)

lemma measurable_levelTimeNN :
    Measurable (fun zx : ContactCode × ℝ => levelTimeNN zx.1 zx.2) :=
  measurable_real_toNNReal.comp measurable_levelTime

lemma coe_levelTimeNN (z : ContactCode) (x : ℝ) : (levelTimeNN z x : ℝ) = levelTime z x := by
  exact Real.coe_toNNReal _ (levelTime_nonneg z x)

/-- Measurability of the `encard` of `gapPred` at a measurable time. -/
lemma measurableSet_gapRank_eq_gen {β : Type} [MeasurableSpace β]
    (π : β → ContactCode) (hπ : Measurable π) {t : β → ℝ≥0} (ht : Measurable t) (n : ℕ) :
    MeasurableSet {z : β | gapRank (π z) (t z) = (n : ℕ∞)} := by
  have h1 : MeasurableSet {z : β | (n : ℕ∞) ≤ gapRank (π z) (t z)} :=
    measurableSet_le_gapRank_gen π hπ ht n
  have h2 : MeasurableSet {z : β | ((n + 1 : ℕ) : ℕ∞) ≤ gapRank (π z) (t z)} :=
    measurableSet_le_gapRank_gen π hπ ht (n + 1)
  have hEq : {z : β | gapRank (π z) (t z) = (n : ℕ∞)} =
      {z : β | (n : ℕ∞) ≤ gapRank (π z) (t z)} \
        {z : β | ((n + 1 : ℕ) : ℕ∞) ≤ gapRank (π z) (t z)} := by
    ext z
    simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self n⟩
    · rintro ⟨hle, hnot⟩
      cases hx : gapRank (π z) (t z) using ENat.recTopCoe with
      | top => rw [hx] at hnot; exact absurd le_top hnot
      | coe m =>
        simp only [hx, ENat.natCast_le_natCast] at hle hnot
        simp only [ENat.natCast_inj]
        omega
  rw [hEq]
  exact h1.diff h2

/-- The level time `τ(z,x)` on a regular contact path is the supremum of positive rationals where
the path exceeds `x`. -/
lemma levelTime_contactCode_eq {f : C(I, ℝ)} (hf : IsRegularContact f) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    levelTime (contactCode f) x =
      sSup ((fun q : QPos => (q : ℝ)) '' {q : QPos | x < contactTime f (q : ℝ)}) := by
  classical
  let S : Set ℝ := (fun q : QPos => (q : ℝ)) '' {q : QPos | x < contactTime f (q : ℝ)}
  have hval : ∀ q : QPos, clamp01 (contactCode f q) = contactTime f (q : ℝ) := by
    intro q
    have hq0 : 0 < contactTime f (q : ℝ) := hf.contactTime_pos_of_pos (Rat.cast_pos.mpr q.2)
    have hq1 : contactTime f (q : ℝ) < 1 := hf.contactTime_lt_one_of_pos (Rat.cast_pos.mpr q.2)
    exact clamp01_of_mem ⟨le_of_lt hq0, le_of_lt hq1⟩
  have hSne : S.Nonempty := by
    have hcont : Tendsto (contactProcess f) (𝓝[>] (0 : ℝ≥0)) (𝓝 (contactProcess f 0)) :=
      hf.cadlag.isRightContinuous 0
    have hmem : Ioi x ∈ 𝓝 (contactProcess f 0) := by
      rw [hf.contact_zero]; exact Ioi_mem_nhds hx1
    have hev := hcont.eventually hmem
    obtain ⟨u, hu0, hsub⟩ := (nhdsGT_basis_of_exists_gt (a := (0 : ℝ≥0)) ⟨1, by simp⟩).mem_iff.mp hev
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu0
    obtain ⟨q, h0q, hqu⟩ := exists_rat_btwn huR
    have hqpos : 0 < q := Rat.cast_pos.mp h0q
    let qNN : ℝ≥0 := ratToNNReal ⟨q, hqpos⟩
    have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hqpos
    have hqNN_coe : (qNN : ℝ) = (q : ℝ) := rfl
    have hmemu : qNN ∈ Ioo (0 : ℝ≥0) u := by
      rw [mem_Ioo]
      constructor
      · rw [← NNReal.coe_lt_coe, hqNN_coe]
        exact hqR
      · rw [← NNReal.coe_lt_coe, hqNN_coe]
        exact hqu
    have hxq : x < contactTime f (q : ℝ) := by
      have h := hsub hmemu
      change x < contactProcess f qNN at h
      have hval : contactProcess f qNN = contactTime f (q : ℝ) := by
        rw [show contactProcess f qNN = contactTime f (qNN : ℝ) from rfl, hqNN_coe]
      rwa [hval] at h
    exact ⟨(q : ℝ), ⟨⟨q, hqpos⟩, hxq, rfl⟩⟩
  -- bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hf.tendsto_zero.eventually (Iio_mem_nhds hx0))
  have hq_lt_T : ∀ q : QPos, x < contactTime f (q : ℝ) → (q : ℝ) < (T : ℝ) := by
    intro q hq
    by_contra hge
    push Not at hge
    have hqT : contactTime f (T : ℝ) < x := hT T le_rfl
    have hle : contactTime f (q : ℝ) ≤ contactTime f (T : ℝ) :=
      hf.contactTime_antitone_real (by exact_mod_cast T.2) hge
    linarith
  have hbddf : BddAbove (range (fun q : QPos =>
      if x < contactTime f (q : ℝ) then (q : ℝ) else 0)) := by
    refine ⟨T, ?_⟩
    rintro y ⟨q, rfl⟩
    dsimp only
    split_ifs with hq
    · exact le_of_lt (hq_lt_T q hq)
    · exact T.2
  have hbddS : BddAbove S := by
    rcases hbddf with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    have hterm : (fun q : QPos => if x < contactTime f (q : ℝ) then (q : ℝ) else 0) q =
        (q : ℝ) := ite_eq_left hq
    exact hC ⟨q, hterm⟩
  have hidx : (⨆ q : QPos, if x < contactTime f (q : ℝ) then (q : ℝ) else 0) = sSup S := by
    refine le_antisymm ?_ ?_
    · refine ciSup_le ?_
      intro q
      split_ifs with hq
      · exact le_csSup hbddS ⟨q, hq, rfl⟩
      · obtain ⟨y, hy⟩ := hSne
        have h0le : (0 : ℝ) ≤ sSup S := by
          rcases hy with ⟨q', hq', rfl⟩
          exact (le_of_lt (Rat.cast_pos.mpr q'.2)).trans (le_csSup hbddS ⟨q', hq', rfl⟩)
        exact h0le
    · refine csSup_le hSne ?_
      rintro y ⟨q, hq, rfl⟩
      have hterm : (if x < contactTime f (q : ℝ) then (q : ℝ) else 0) = (q : ℝ) := ite_eq_left hq
      change (q : ℝ) ≤ ⨆ q : QPos, (if x < contactTime f (q : ℝ) then (q : ℝ) else 0)
      rw [← hterm]
      exact le_ciSup hbddf q
  rw [levelTime]
  simp only [hval]
  exact hidx

/-- Measurable `A` term of single-point reconstruction. -/
noncomputable def reconA (z : ContactCode) (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then levelTime z x * x else 0

/-- Measurable `W` term of single-point reconstruction. -/
noncomputable def reconW (z : ContactCode) (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 ∧ rightValue z (levelTime z x) < leftValue z (levelTime z x)
  then Real.sqrt (leftValue z (levelTime z x) - rightValue z (levelTime z x)) else 0

/-- Measurable `J` term of single-point reconstruction. -/
noncomputable def reconJ (z : ContactCode) (x : ℝ) : ℕ :=
  if 0 < x ∧ x < 1 ∧ rightValue z (levelTime z x) < leftValue z (levelTime z x)
  then (gapRank z (levelTimeNN z x)).toNat else 0

/-- Measurable `U` term of single-point reconstruction. -/
noncomputable def reconU (z : ContactCode) (x : ℝ) : I :=
  if 0 < x ∧ x < 1 ∧ rightValue z (levelTime z x) < leftValue z (levelTime z x)
  then projIcc (0 : ℝ) 1 zero_le_one
    ((x - rightValue z (levelTime z x)) /
      (leftValue z (levelTime z x) - rightValue z (levelTime z x)))
  else 0

lemma measurable_reconA : Measurable (fun zx : ContactCode × ℝ => reconA zx.1 zx.2) := by
  classical
  have hmeas : MeasurableSet {zx : ContactCode × ℝ | 0 < zx.2 ∧ zx.2 < 1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hfun : Measurable (fun zx : ContactCode × ℝ => levelTime zx.1 zx.2 * zx.2) :=
    measurable_levelTime.mul measurable_snd
  exact Measurable.ite hmeas hfun measurable_const

lemma measurable_reconW : Measurable (fun zx : ContactCode × ℝ => reconW zx.1 zx.2) := by
  classical
  have hLX : Measurable (fun zx : ContactCode × ℝ => leftValue zx.1 (levelTime zx.1 zx.2)) :=
    measurable_leftValue.comp (measurable_fst.prodMk measurable_levelTime)
  have hRX : Measurable (fun zx : ContactCode × ℝ => rightValue zx.1 (levelTime zx.1 zx.2)) :=
    measurable_rightValue.comp (measurable_fst.prodMk measurable_levelTime)
  have hcond : MeasurableSet {zx : ContactCode × ℝ |
      0 < zx.2 ∧ zx.2 < 1 ∧ rightValue zx.1 (levelTime zx.1 zx.2) < leftValue zx.1 (levelTime zx.1 zx.2)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter (measurableSet_lt hRX hLX))
  have hfun : Measurable (fun zx : ContactCode × ℝ =>
      Real.sqrt (leftValue zx.1 (levelTime zx.1 zx.2) - rightValue zx.1 (levelTime zx.1 zx.2))) :=
    Real.continuous_sqrt.measurable.comp (hLX.sub hRX)
  exact Measurable.ite hcond hfun measurable_const

lemma measurable_reconJ : Measurable (fun zx : ContactCode × ℝ => reconJ zx.1 zx.2) := by
  classical
  let tNN : ContactCode × ℝ → ℝ≥0 := fun zx => levelTimeNN zx.1 zx.2
  have htNN : Measurable tNN := measurable_levelTimeNN
  have hLX : Measurable (fun zx : ContactCode × ℝ => leftValue zx.1 (levelTime zx.1 zx.2)) :=
    measurable_leftValue.comp (measurable_fst.prodMk measurable_levelTime)
  have hRX : Measurable (fun zx : ContactCode × ℝ => rightValue zx.1 (levelTime zx.1 zx.2)) :=
    measurable_rightValue.comp (measurable_fst.prodMk measurable_levelTime)
  have hcond : MeasurableSet {zx : ContactCode × ℝ |
      0 < zx.2 ∧ zx.2 < 1 ∧ rightValue zx.1 (levelTime zx.1 zx.2) < leftValue zx.1 (levelTime zx.1 zx.2)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter (measurableSet_lt hRX hLX))
  have htop : MeasurableSet {zx : ContactCode × ℝ | gapRank zx.1 (tNN zx) = ⊤} := by
    have hEq : {zx : ContactCode × ℝ | gapRank zx.1 (tNN zx) = ⊤} =
        (⋃ m : ℕ, {zx : ContactCode × ℝ | gapRank zx.1 (tNN zx) = (m : ℕ∞)})ᶜ := by
      ext zx
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h m; rw [h]; exact (ENat.natCast_ne_top m).symm
      · intro h
        cases hx : gapRank zx.1 (tNN zx) using ENat.recTopCoe with
        | top => rfl
        | coe m => exact absurd hx (h m)
    rw [hEq]
    exact (MeasurableSet.iUnion fun m => measurableSet_gapRank_eq_gen Prod.fst measurable_fst htNN m).compl
  have hrank_meas : Measurable (fun zx : ContactCode × ℝ => (gapRank zx.1 (tNN zx)).toNat) := by
    refine measurable_to_countable' fun n => ?_
    by_cases hn : n = 0
    · subst hn
      have hEq : (fun zx : ContactCode × ℝ => (gapRank zx.1 (tNN zx)).toNat) ⁻¹' {0} =
          {zx | gapRank zx.1 (tNN zx) = (0 : ℕ∞)} ∪
            {zx | gapRank zx.1 (tNN zx) = ⊤} := by
        ext zx
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, ENat.toNat_eq_zero]
      rw [hEq]
      exact (measurableSet_gapRank_eq_gen Prod.fst measurable_fst htNN 0).union htop
    · have hEq : (fun zx : ContactCode × ℝ => (gapRank zx.1 (tNN zx)).toNat) ⁻¹' {n} =
          {zx | gapRank zx.1 (tNN zx) = (n : ℕ∞)} := by
        ext zx
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, ENat.toNat_eq_iff hn]
      rw [hEq]
      exact measurableSet_gapRank_eq_gen Prod.fst measurable_fst htNN n
  exact Measurable.ite hcond hrank_meas measurable_const

lemma measurable_reconU : Measurable (fun zx : ContactCode × ℝ => reconU zx.1 zx.2) := by
  classical
  have hLX : Measurable (fun zx : ContactCode × ℝ => leftValue zx.1 (levelTime zx.1 zx.2)) :=
    measurable_leftValue.comp (measurable_fst.prodMk measurable_levelTime)
  have hRX : Measurable (fun zx : ContactCode × ℝ => rightValue zx.1 (levelTime zx.1 zx.2)) :=
    measurable_rightValue.comp (measurable_fst.prodMk measurable_levelTime)
  have hcond : MeasurableSet {zx : ContactCode × ℝ |
      0 < zx.2 ∧ zx.2 < 1 ∧ rightValue zx.1 (levelTime zx.1 zx.2) < leftValue zx.1 (levelTime zx.1 zx.2)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter (measurableSet_lt hRX hLX))
  have hquot : Measurable (fun zx : ContactCode × ℝ =>
      (zx.2 - rightValue zx.1 (levelTime zx.1 zx.2)) /
        (leftValue zx.1 (levelTime zx.1 zx.2) - rightValue zx.1 (levelTime zx.1 zx.2))) :=
    (measurable_snd.sub hRX).div (hLX.sub hRX)
  have hfun : Measurable (fun zx : ContactCode × ℝ =>
      projIcc (0 : ℝ) 1 zero_le_one
        ((zx.2 - rightValue zx.1 (levelTime zx.1 zx.2)) /
          (leftValue zx.1 (levelTime zx.1 zx.2) - rightValue zx.1 (levelTime zx.1 zx.2)))) :=
    continuous_projIcc.measurable.comp hquot
  exact Measurable.ite hcond hfun measurable_const

/-- The key geometric facts of the level `τ(z,x)` on a regular contact path: `0 < τ < ∞` and
`p(τ) ≤ x ≤ p(τ-)`. -/
lemma levelTime_contactCode_bounds {f : C(I, ℝ)} (hf : IsRegularContact f) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < levelTime (contactCode f) x ∧
      contactProcess f (levelTimeNN (contactCode f) x) ≤ x ∧
      x ≤ Function.leftLim (contactProcess f) (levelTimeNN (contactCode f) x) := by
  classical
  let z := contactCode f
  let tR := levelTime z x
  let τ : ℝ≥0 := levelTimeNN z x
  have hτR : (τ : ℝ) = tR := coe_levelTimeNN z x
  let S : Set ℝ := (fun q : QPos => (q : ℝ)) '' {q : QPos | x < contactTime f (q : ℝ)}
  have htR : tR = sSup S := levelTime_contactCode_eq hf hx0 hx1
  have hRV : rightValue z tR = contactProcess f τ := by
    rw [show tR = (τ : ℝ) from hτR.symm]
    change rightValue (contactCode f) (τ : ℝ) = contactProcess f τ
    exact rightValue_contactCode hf τ.2
  have hSne : S.Nonempty := by
    have hcont : Tendsto (contactProcess f) (𝓝[>] (0 : ℝ≥0)) (𝓝 (contactProcess f 0)) :=
      hf.cadlag.isRightContinuous 0
    have hmem : Ioi x ∈ 𝓝 (contactProcess f 0) := by
      rw [hf.contact_zero]; exact Ioi_mem_nhds hx1
    have hev := hcont.eventually hmem
    obtain ⟨u, hu0, hsub⟩ := (nhdsGT_basis_of_exists_gt (a := (0 : ℝ≥0)) ⟨1, by simp⟩).mem_iff.mp hev
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu0
    obtain ⟨q, h0q, hqu⟩ := exists_rat_btwn huR
    have hqpos : 0 < q := Rat.cast_pos.mp h0q
    let qNN : ℝ≥0 := ratToNNReal ⟨q, hqpos⟩
    have hqNN_coe : (qNN : ℝ) = (q : ℝ) := rfl
    have hmemu : qNN ∈ Ioo (0 : ℝ≥0) u := by
      rw [mem_Ioo]
      constructor
      · rw [← NNReal.coe_lt_coe, hqNN_coe]; exact Rat.cast_pos.mpr hqpos
      · rw [← NNReal.coe_lt_coe, hqNN_coe]; exact hqu
    have hxq : x < contactTime f (q : ℝ) := by
      have h := hsub hmemu
      change x < contactProcess f qNN at h
      have hval : contactProcess f qNN = contactTime f (q : ℝ) := by
        rw [show contactProcess f qNN = contactTime f (qNN : ℝ) from rfl, hqNN_coe]
      rwa [hval] at h
    exact ⟨(q : ℝ), ⟨⟨q, hqpos⟩, hxq, rfl⟩⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hf.tendsto_zero.eventually (Iio_mem_nhds hx0))
  have hbddS : BddAbove S := by
    refine ⟨(T : ℝ), ?_⟩
    rintro y ⟨q', hq', rfl⟩
    by_contra hge
    push Not at hge
    have hqT : contactTime f (T : ℝ) < x := hT T le_rfl
    have hle : contactTime f (q' : ℝ) ≤ contactTime f (T : ℝ) :=
      hf.contactTime_antitone_real (by exact_mod_cast T.2) hge.le
    exact lt_asymm (hq'.trans_le hle) hqT
  have hsup_ub : ∀ q : QPos, x < contactTime f (q : ℝ) → (q : ℝ) ≤ tR := by
    intro q hq
    rw [htR]
    exact le_csSup hbddS ⟨q, hq, rfl⟩
  have htR_pos : 0 < tR := by
    obtain ⟨y, hy⟩ := hSne
    rcases hy with ⟨q, hq, rfl⟩
    exact lt_of_lt_of_le (Rat.cast_pos.mpr q.2) (hsup_ub q hq)
  have hτpos : 0 < τ := by
    rw [← NNReal.coe_pos, hτR]
    exact htR_pos
  refine ⟨htR_pos, ?_, ?_⟩
  · rw [← hRV]
    by_contra hlt
    push Not at hlt
    have hcont : Tendsto (contactProcess f) (𝓝[>] τ) (𝓝 (contactProcess f τ)) :=
      hf.cadlag.isRightContinuous τ
    have hlt' : x < contactProcess f τ := by rwa [hRV] at hlt
    have hev : ∀ᶠ s in 𝓝[>] τ, x < contactProcess f s :=
      hcont.eventually (Ioi_mem_nhds hlt')
    obtain ⟨u, htu, hsub⟩ := (nhdsGT_basis τ).mem_iff.mp hev
    have huR : (τ : ℝ) < (u : ℝ) := by exact_mod_cast htu
    obtain ⟨q, hτq, hqu⟩ := exists_rat_btwn huR
    have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt τ.2 (by simpa [hτR] using hτq))
    let qNN : ℝ≥0 := ratToNNReal ⟨q, hqpos⟩
    have hqNN_coe : (qNN : ℝ) = (q : ℝ) := rfl
    have hmemu : qNN ∈ Ioo τ u := by
      rw [mem_Ioo]
      constructor
      · rw [← NNReal.coe_lt_coe, hqNN_coe]
        simpa [hτR] using hτq
      · rw [← NNReal.coe_lt_coe, hqNN_coe]
        exact hqu
    have hxq : x < contactTime f (q : ℝ) := by
      have h := hsub hmemu
      change x < contactProcess f qNN at h
      have hval : contactProcess f qNN = contactTime f (q : ℝ) := by
        rw [show contactProcess f qNN = contactTime f (qNN : ℝ) from rfl, hqNN_coe]
      rwa [hval] at h
    have hq_le : (q : ℝ) ≤ (τ : ℝ) := by
      have h := hsup_ub ⟨q, hqpos⟩ hxq
      rwa [← hτR] at h
    linarith
  · have hne : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτpos⟩
    have hcont : Tendsto (contactProcess f) (𝓝[<] τ)
        (𝓝 (sInf (contactProcess f '' Iio τ))) := hf.antitone.tendsto_nhdsLT τ
    have hleft : Function.leftLim (contactProcess f) τ = sInf (contactProcess f '' Iio τ) :=
      leftLim_eq_of_tendsto hcont
    rw [hleft]
    refine le_csInf ⟨contactProcess f 0, mem_image_of_mem _ (by
      rw [mem_Iio]; exact hτpos)⟩ ?_
    rintro y ⟨s, hs, rfl⟩
    have hst : (s : ℝ) < (τ : ℝ) := hs
    obtain ⟨q, hsq, hqτ⟩ := exists_rat_btwn hst
    have hqpos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt s.2 hsq)
    have hqtR : (q : ℝ) < tR := by rw [← hτR]; exact hqτ
    by_contra hlt
    push Not at hlt
    have hq_ge : x ≤ contactTime f (q : ℝ) := by
      have hq_lt_sup : (q : ℝ) < sSup S := by rwa [← htR]
      obtain ⟨y, hyS, hqy⟩ := exists_lt_of_lt_csSup hSne hq_lt_sup
      rcases hyS with ⟨q', hq', rfl⟩
      have hqq' : (q : ℝ) ≤ (q' : ℝ) := le_of_lt hqy
      have hle : contactTime f (q' : ℝ) ≤ contactTime f (q : ℝ) :=
        hf.contactTime_antitone_real (le_of_lt (Rat.cast_pos.mpr hqpos)) hqq'
      exact le_of_lt (hq'.trans_le hle)
    have hsq_le : s ≤ ratToNNReal ⟨q, hqpos⟩ := by
      rw [← NNReal.coe_le_coe]
      change (s : ℝ) ≤ (q : ℝ)
      exact hsq.le
    have hps : contactProcess f (ratToNNReal ⟨q, hqpos⟩) ≤ contactProcess f s :=
      hf.antitone hsq_le
    have hqval : contactProcess f (ratToNNReal ⟨q, hqpos⟩) = contactTime f (q : ℝ) := by
      change contactTime f ((ratToNNReal ⟨q, hqpos⟩ : ℝ≥0) : ℝ) = contactTime f (q : ℝ)
      rfl
    rw [hqval] at hps
    linarith

lemma jumpTime_eq_of_jump {f : C(I, ℝ)} (hf : IsRegularContact f) {t : ℝ≥0}
    (htJ : IsJumpTime (contactProcess f) t) :
    jumpTime (contactProcess f) (jumpRank (contactProcess f) t).toNat = t := by
  classical
  have hfin : jumpRank (contactProcess f) t < ⊤ := jumpRank_lt_top hf htJ
  have hne : jumpRank (contactProcess f) t ≠ ⊤ := ne_of_lt hfin
  have hcoe : ((jumpRank (contactProcess f) t).toNat : ℕ∞) = jumpRank (contactProcess f) t :=
    ENat.natCast_toNat hne
  have hex : ∃ s : ℝ≥0, IsJumpTime (contactProcess f) s ∧
      jumpRank (contactProcess f) s = (jumpRank (contactProcess f) t).toNat :=
    ⟨t, htJ, hcoe.symm⟩
  unfold jumpTime
  rw [dite_eq_left hex]
  have hspec := hex.choose_spec
  apply jumpRank_injective_on_jumps hf hspec.1 htJ
  rw [hspec.2]
  exact hcoe

/-- **F7.6 single-point reconstruction.** For a regular contact path, every point `x ∈ [0,1]` is
reconstructed from the rational code as `A + W * e_J(U)`, where `e_J = jumpPiece f J`. -/
theorem singlePoint_reconstruction {f : C(I, ℝ)} (hf : IsRegularContact f) (x : I) :
    f x = reconA (contactCode f) (x : ℝ) +
      reconW (contactCode f) (x : ℝ) *
        (jumpPiece f (reconJ (contactCode f) (x : ℝ))) (reconU (contactCode f) (x : ℝ)) := by
  classical
  let z := contactCode f
  let p := contactProcess f
  by_cases hx0 : (x : ℝ) = 0
  · have hx : x = 0 := Subtype.ext hx0
    subst hx
    rw [hf.zero_at_zero]
    simp [reconA, reconW, reconJ, reconU]
  by_cases hx1 : (x : ℝ) = 1
  · have hx : x = 1 := Subtype.ext hx1
    subst hx
    rw [hf.zero_at_one]
    simp [reconA, reconW, reconJ, reconU]
  have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
  have hxlt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
  have hbounds := levelTime_contactCode_bounds hf hxpos hxlt1
  set tR := levelTime z (x : ℝ) with htRdef
  set τ : ℝ≥0 := levelTimeNN z (x : ℝ) with hτdef
  have hτR : (τ : ℝ) = tR := coe_levelTimeNN z (x : ℝ)
  have htRpos : 0 < tR := hbounds.1
  have hτpos : 0 < τ := by rw [← NNReal.coe_pos, hτR]; exact htRpos
  have hRV : rightValue z tR = p τ := by
    rw [show tR = (τ : ℝ) from hτR.symm]
    change rightValue (contactCode f) (τ : ℝ) = contactProcess f τ
    exact rightValue_contactCode hf τ.2
  have hLV : leftValue z tR = Function.leftLim p τ := by
    rw [show tR = (τ : ℝ) from hτR.symm]
    exact leftValue_contactCode hf (by rw [hτR]; exact htRpos)
  have hle_x : p τ ≤ (x : ℝ) := hbounds.2.1
  have hx_le : (x : ℝ) ≤ Function.leftLim p τ := hbounds.2.2
  have hcond : 0 < (x : ℝ) ∧ (x : ℝ) < 1 := ⟨hxpos, hxlt1⟩
  by_cases hba : p τ = Function.leftLim p τ
  · -- no jump at `τ`: then `p τ = x`
    have hax : p τ = (x : ℝ) := le_antisymm hle_x (by rw [hba]; exact hx_le)
    have hτcontact : contactTime f tR = (x : ℝ) := by
      rw [show tR = (τ : ℝ) from hτR.symm]
      exact hax
    have hct_pos : 0 < contactTime f tR := by rw [hτcontact]; exact hxpos
    have hxsub : (⟨contactTime f tR, le_of_lt hct_pos, contactTime_le_one f tR⟩ : I) = x :=
      Subtype.ext hτcontact
    have hfx : f x = tR * (x : ℝ) := by
      rw [← hxsub]
      have h := contactTime_apply_eq f tR hct_pos
      simpa [hτcontact] using h
    have hA : reconA z (x : ℝ) = tR * (x : ℝ) := by
      simp only [reconA, z, hcond, and_self, ite_true]
      rfl
    have hW : reconW z (x : ℝ) = 0 := by
      simp only [reconW, z, hcond, true_and]
      rw [hRV, hLV, hba]
      simp
    rw [hfx, hA, hW]
    ring
  · -- genuine jump at `τ`
    have hlt : p τ < Function.leftLim p τ := lt_of_le_of_ne (hle_x.trans hx_le) hba
    have hτJ : IsJumpTime p τ := by
      unfold IsJumpTime jumpSize
      have : 0 < Function.leftLim p τ - p τ := sub_pos.mpr hlt
      linarith
    have hcondW : 0 < (x : ℝ) ∧ (x : ℝ) < 1 ∧
        rightValue z (levelTime z (x : ℝ)) < leftValue z (levelTime z (x : ℝ)) := by
      refine ⟨hxpos, hxlt1, ?_⟩
      rw [← htRdef, hRV, hLV]
      exact hlt
    let u : ℝ := ((x : ℝ) - p τ) / (Function.leftLim p τ - p τ)
    have hba_pos : 0 < Function.leftLim p τ - p τ := sub_pos.mpr hlt
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hle_x) hba_pos.le
    have hu1 : u ≤ 1 := by
      rw [div_le_one hba_pos]
      linarith
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu1⟩
    have hb_le1 : Function.leftLim p τ ≤ (1 : ℝ) := by
      have h := leftLim_le_of_lt hf hτpos
      rw [hf.contact_zero] at h
      exact h
    have haff : (affineInto (p τ) (Function.leftLim p τ) ⟨u, huI⟩ : ℝ) = (x : ℝ) := by
      change (affineInto (contactTime f (τ : ℝ)) (Function.leftLim p τ) ⟨u, huI⟩ : ℝ) = (x : ℝ)
      rw [affineInto_coe (contactTime_nonneg f (τ : ℝ)) hlt hb_le1]
      simp only [u]
      have hden : Function.leftLim p τ - p τ ≠ 0 := hba_pos.ne'
      field_simp [hden]
      simp only [p, contactProcess]
      ring
    have haffI : (affineInto (p τ) (Function.leftLim p τ) ⟨u, huI⟩ : I) = x := Subtype.ext haff
    have hscale := sqrt_mul_rescaledPiece (f := f) (t := tR) (a := p τ) (b := Function.leftLim p τ)
      hlt ⟨u, huI⟩
    rw [haffI] at hscale
    have hjumpTime : jumpTime p (reconJ z (x : ℝ)) = τ := by
      have hgap : gapRank z τ = jumpRank p τ := by
        unfold gapRank
        rw [gapPred_contactCode_eq_predSet hf hτJ, ← jumpRank_eq_encard_predSet]
      have hJe : reconJ z (x : ℝ) = (jumpRank p τ).toNat := by
        unfold reconJ
        rw [ite_eq_left hcondW]
        change (gapRank z τ).toNat = (jumpRank p τ).toNat
        rw [hgap]
      rw [hJe]
      exact jumpTime_eq_of_jump hf hτJ
    have hjp : jumpPiece f (reconJ z (x : ℝ)) = rescaledPiece f tR (p τ) (Function.leftLim p τ) := by
      unfold jumpPiece
      simp only [z]
      rw [hjumpTime, show (τ : ℝ) = tR from hτR]
    have hA : reconA z (x : ℝ) = tR * (x : ℝ) := by
      unfold reconA
      rw [ite_eq_left hcond]
    have hW : reconW z (x : ℝ) = Real.sqrt (Function.leftLim p τ - p τ) := by
      unfold reconW
      rw [ite_eq_left hcondW, hRV, hLV]
    have hU : reconU z (x : ℝ) = ⟨u, huI⟩ := by
      unfold reconU
      rw [ite_eq_left hcondW, hRV, hLV]
      exact projIcc_of_mem zero_le_one huI
    have hjpval : (jumpPiece f (reconJ z (x : ℝ))) (reconU z (x : ℝ)) =
        rescaledPiece f tR (p τ) (Function.leftLim p τ) ⟨u, huI⟩ := by
      rw [hU, hjp]
    rw [hA, hW, hjpval]
    linarith [hscale]

lemma reconW_nonneg {f : C(I, ℝ)} (_hf : IsRegularContact f) (x : I) :
    0 ≤ reconW (contactCode f) (x : ℝ) := by
  unfold reconW
  split_ifs with h
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- The weight bound of F7.6: `0 ≤ W ≤ √max(p(1), 1 - p(1))`. -/
theorem reconW_le {f : C(I, ℝ)} (hf : IsRegularContact f) (x : I) :
    reconW (contactCode f) (x : ℝ) ≤
      Real.sqrt (max (contactProcess f 1) (1 - contactProcess f 1)) := by
  classical
  let z := contactCode f
  let p := contactProcess f
  unfold reconW
  split_ifs with hcond
  · have hxpos : 0 < (x : ℝ) := hcond.1
    have hxlt1 : (x : ℝ) < 1 := hcond.2.1
    have hbounds := levelTime_contactCode_bounds hf hxpos hxlt1
    set τ : ℝ≥0 := levelTimeNN z (x : ℝ) with hτdef
    have hτpos : 0 < τ := by
      rw [← NNReal.coe_pos, show (τ : ℝ) = levelTime z (x : ℝ) from coe_levelTimeNN z (x : ℝ)]
      exact hbounds.1
    have hRV : rightValue z (levelTime z (x : ℝ)) = p τ := by
      rw [show levelTime z (x : ℝ) = (τ : ℝ) from (coe_levelTimeNN z (x : ℝ)).symm]
      change rightValue (contactCode f) (τ : ℝ) = contactProcess f τ
      exact rightValue_contactCode hf τ.2
    have hLV : leftValue z (levelTime z (x : ℝ)) = Function.leftLim p τ := by
      rw [show levelTime z (x : ℝ) = (τ : ℝ) from (coe_levelTimeNN z (x : ℝ)).symm]
      exact leftValue_contactCode hf (by
        rw [coe_levelTimeNN z (x : ℝ)]
        exact hbounds.1)
    have hlt : p τ < Function.leftLim p τ := by
      have h := hcond.2.2
      rwa [hRV, hLV] at h
    have hpτ_nonneg : 0 ≤ p τ := contactTime_nonneg f (τ : ℝ)
    have hb_le1 : Function.leftLim p τ ≤ (1 : ℝ) := by
      have h := leftLim_le_of_lt hf hτpos
      rw [hf.contact_zero] at h
      exact h
    have hp1_nonneg : 0 ≤ p 1 := contactTime_nonneg f 1
    have hp1_le1 : p 1 ≤ 1 := contactTime_le_one f 1
    have hdiff_le : Function.leftLim p τ - p τ ≤ max (p 1) (1 - p 1) := by
      by_cases hτ1 : τ ≤ 1
      · have hτnonneg : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτpos.le
        have hle : p 1 ≤ p τ := hf.contactTime_antitone_real hτnonneg hτ1
        have : Function.leftLim p τ - p τ ≤ 1 - p 1 := by linarith
        exact this.trans (le_max_right _ _)
      · push Not at hτ1
        have hle : Function.leftLim p τ ≤ p 1 := leftLim_le_of_lt hf hτ1
        have : Function.leftLim p τ - p τ ≤ p 1 := by linarith
        exact this.trans (le_max_left _ _)
    have harg : leftValue z (levelTime z (x : ℝ)) - rightValue z (levelTime z (x : ℝ)) =
        Function.leftLim p τ - p τ := by rw [hLV, hRV]
    rw [harg]
    exact Real.sqrt_le_sqrt hdiff_le
  · exact Real.sqrt_nonneg _

/-- Joint measurability of the reconstruction data `(A, W, J, U)` in `(z, x)`. -/
theorem measurable_reconTuple :
    Measurable (fun zx : ContactCode × ℝ =>
      (reconA zx.1 zx.2, reconW zx.1 zx.2, reconJ zx.1 zx.2, reconU zx.1 zx.2)) :=
  measurable_reconA.prodMk (measurable_reconW.prodMk (measurable_reconJ.prodMk measurable_reconU))

/-! ### Initial-segment property of the jump rank -/

section RankedInitialSegment

variable {f : C(I, ℝ)} (hf : IsRegularContact f)
include hf

omit hf in
lemma predSet_nonempty_of_rank_pos {t : ℝ≥0} (_htJ : IsJumpTime (contactProcess f) t)
    (hn : 0 < (jumpRank (contactProcess f) t).toNat) :
    (predSet (contactProcess f) t).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have : jumpRank (contactProcess f) t = 0 := by
    rw [jumpRank_eq_encard_predSet, h]
    simp
  rw [this] at hn
  simp at hn

lemma exists_maximal_pred {t : ℝ≥0} (htJ : IsJumpTime (contactProcess f) t)
    (hn : 0 < (jumpRank (contactProcess f) t).toNat) :
    ∃ s : ℝ≥0, s ∈ predSet (contactProcess f) t ∧
      ∀ u ∈ predSet (contactProcess f) t, u ≠ s → u ∈ predSet (contactProcess f) s := by
  classical
  have hfin := finite_predSet hf htJ
  have hne := predSet_nonempty_of_rank_pos htJ hn
  let F := hfin.toFinset
  have hFmem : ∀ u, u ∈ F ↔ u ∈ predSet (contactProcess f) t := fun u => hfin.mem_toFinset
  have hFne : F.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, (hFmem u).mpr hu⟩
  let G := F.image (fun s => jumpSize (contactProcess f) s)
  have hGne : G.Nonempty := Finset.image_nonempty.mpr hFne
  let M := G.min' hGne
  have hMmem : M ∈ G := Finset.min'_mem G hGne
  have hMbound : ∀ u ∈ F, M ≤ jumpSize (contactProcess f) u :=
    fun u hu => Finset.min'_le G _ (Finset.mem_image_of_mem _ hu)
  let F2 := F.filter (fun s => jumpSize (contactProcess f) s = M)
  have hF2ne : F2.Nonempty := by
    obtain ⟨s, hsF, hsM⟩ := Finset.mem_image.mp hMmem
    exact ⟨s, Finset.mem_filter.mpr ⟨hsF, hsM⟩⟩
  let s := F2.max' hF2ne
  have hsF2 : s ∈ F2 := Finset.max'_mem F2 hF2ne
  have hsF : s ∈ F := (Finset.mem_filter.mp hsF2).1
  have hsM : jumpSize (contactProcess f) s = M := (Finset.mem_filter.mp hsF2).2
  refine ⟨s, (hFmem s).mp hsF, ?_⟩
  intro u hu hne_us
  have huF : u ∈ F := (hFmem u).mpr hu
  have huJ : IsJumpTime (contactProcess f) u := hu.1
  have hsJ : IsJumpTime (contactProcess f) s := ((hFmem s).mp hsF).1
  by_contra hus
  rcases predSet_total hsJ huJ hne_us.symm with hsu | hus'
  · rcases hsu.2 with hlt | ⟨heq, hlt_time⟩
    · have hle : M ≤ jumpSize (contactProcess f) u := hMbound u huF
      rw [← hsM] at hle
      linarith
    · have huF2 : u ∈ F2 := Finset.mem_filter.mpr ⟨huF, by rw [← heq, hsM]⟩
      have hsle : u ≤ s := Finset.le_max' F2 u huF2
      exact lt_irrefl _ (lt_of_lt_of_le hlt_time hsle)
  · exact hus hus'

omit hf in
lemma predSet_eq_sdiff_of_maximal {t s : ℝ≥0} (_htJ : IsJumpTime (contactProcess f) t)
    (hs_mem : s ∈ predSet (contactProcess f) t)
    (hmax : ∀ u ∈ predSet (contactProcess f) t, u ≠ s → u ∈ predSet (contactProcess f) s) :
    predSet (contactProcess f) s = predSet (contactProcess f) t \ {s} := by
  ext u
  constructor
  · intro hu
    exact ⟨predSet_trans hu hs_mem, fun h => predSet_irrefl s (h ▸ hu)⟩
  · rintro ⟨hu_t, hu_ne⟩
    exact hmax u hu_t (by simpa using hu_ne)

lemma jumpRank_pred_maximal' {t s : ℝ≥0} (htJ : IsJumpTime (contactProcess f) t)
    (hs_mem : s ∈ predSet (contactProcess f) t)
    (hmax : ∀ u ∈ predSet (contactProcess f) t, u ≠ s → u ∈ predSet (contactProcess f) s)
    (hn : 0 < (jumpRank (contactProcess f) t).toNat) :
    (jumpRank (contactProcess f) s).toNat = (jumpRank (contactProcess f) t).toNat - 1 := by
  have hsJ : IsJumpTime (contactProcess f) s := hs_mem.1
  have hpred := predSet_eq_sdiff_of_maximal htJ hs_mem hmax
  have hpred_eq : predSet (contactProcess f) t = predSet (contactProcess f) s ∪ {s} := by
    ext u
    constructor
    · intro hu
      by_cases hus : u = s
      · exact Or.inr hus
      · exact Or.inl (by
          rw [hpred]
          exact ⟨hu, by simpa using hus⟩)
    · rintro (hu | rfl)
      · exact predSet_trans hu hs_mem
      · exact hs_mem
  have hdisj : Disjoint (predSet (contactProcess f) s) {s} := by
    rw [Set.disjoint_singleton_right]
    exact predSet_irrefl s
  have hsum : jumpRank (contactProcess f) t = jumpRank (contactProcess f) s + 1 := by
    rw [jumpRank_eq_encard_predSet, jumpRank_eq_encard_predSet]
    rw [hpred_eq, Set.encard_union_eq hdisj, Set.encard_singleton]
  have hfin_s_top : jumpRank (contactProcess f) s ≠ ⊤ :=
    ne_of_lt (jumpRank_lt_top hf hsJ)
  have hcoe_s : ((jumpRank (contactProcess f) s).toNat : ℕ∞) = jumpRank (contactProcess f) s :=
    ENat.natCast_toNat hfin_s_top
  have hnat : (jumpRank (contactProcess f) t).toNat = (jumpRank (contactProcess f) s).toNat + 1 := by
    rw [hsum, ← hcoe_s, ← Nat.cast_add_one]
    exact ENat.toNat_natCast _
  omega

lemma jumpRank_initialSegment_aux :
    ∀ n : ℕ, ∀ t : ℝ≥0, IsJumpTime (contactProcess f) t →
      (jumpRank (contactProcess f) t).toNat = n →
      ∀ m < n, ∃ s : ℝ≥0, IsJumpTime (contactProcess f) s ∧
        jumpRank (contactProcess f) s = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t htJ hrank m hm
    have hn : 0 < (jumpRank (contactProcess f) t).toNat := by rw [hrank]; omega
    obtain ⟨s, hs_mem, hmax⟩ := exists_maximal_pred hf htJ hn
    have hsJ : IsJumpTime (contactProcess f) s := hs_mem.1
    have hrank_s : (jumpRank (contactProcess f) s).toNat = n - 1 := by
      have h := jumpRank_pred_maximal' hf htJ hs_mem hmax hn
      rwa [hrank] at h
    by_cases hmn : m = n - 1
    · refine ⟨s, hsJ, ?_⟩
      rw [← ENat.natCast_toNat (ne_of_lt (jumpRank_lt_top hf hsJ))]
      rw [hrank_s, hmn]
    · have hmlt : m < n - 1 := by omega
      exact ih (n - 1) (by omega) s hsJ hrank_s m hmlt

/-- The ranks of genuine jumps form an initial segment of `ℕ`. -/
theorem jumpRank_initialSegment {t : ℝ≥0} (htJ : IsJumpTime (contactProcess f) t) {m : ℕ}
    (hm : m < (jumpRank (contactProcess f) t).toNat) :
    ∃ s : ℝ≥0, IsJumpTime (contactProcess f) s ∧ jumpRank (contactProcess f) s = m :=
  jumpRank_initialSegment_aux hf (jumpRank (contactProcess f) t).toNat t htJ rfl m hm

/-- On an infinite jump set there is exactly one jump of each rank. -/
theorem exists_unique_jump_of_rank
    (hinf : {t : ℝ≥0 | IsJumpTime (contactProcess f) t}.Infinite) (m : ℕ) :
    ∃! s : ℝ≥0, IsJumpTime (contactProcess f) s ∧ jumpRank (contactProcess f) s = m := by
  have hex : ∃ s, IsJumpTime (contactProcess f) s ∧ jumpRank (contactProcess f) s = m := by
    by_contra hno
    push Not at hno
    have hsub : {t : ℝ≥0 | IsJumpTime (contactProcess f) t} ⊆
        ⋃ i : Fin m, {t : ℝ≥0 | IsJumpTime (contactProcess f) t ∧
          jumpRank (contactProcess f) t = (i : ℕ∞)} := by
      intro t ht
      have hlt : (jumpRank (contactProcess f) t).toNat < m := by
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hltm | heqm
        · obtain ⟨s, hsJ, hsrank⟩ := jumpRank_initialSegment hf ht (m := m) hltm
          exact hno s hsJ hsrank
        · apply hno t ht
          have hfin : jumpRank (contactProcess f) t < ⊤ := jumpRank_lt_top hf ht
          have htomeq : (jumpRank (contactProcess f) t).toNat = m := by omega
          rw [← htomeq]
          exact (ENat.natCast_toNat (ne_of_lt hfin)).symm
      have hfin : jumpRank (contactProcess f) t < ⊤ := jumpRank_lt_top hf ht
      have hcoe : ((jumpRank (contactProcess f) t).toNat : ℕ∞) = jumpRank (contactProcess f) t :=
        ENat.natCast_toNat (ne_of_lt hfin)
      refine mem_iUnion.mpr ⟨⟨(jumpRank (contactProcess f) t).toNat, hlt⟩, ht, ?_⟩
      simp [hcoe]
    have hfinite_union : (⋃ i : Fin m, {t : ℝ≥0 | IsJumpTime (contactProcess f) t ∧
        jumpRank (contactProcess f) t = (i : ℕ∞)}).Finite := by
      refine Set.finite_iUnion fun i => ?_
      have hsubi : {t : ℝ≥0 | IsJumpTime (contactProcess f) t ∧
          jumpRank (contactProcess f) t = (i : ℕ∞)} ⊆ {jumpTime (contactProcess f) i} := by
        intro t ht
        have hex_i : ∃ s, IsJumpTime (contactProcess f) s ∧ jumpRank (contactProcess f) s = i :=
          ⟨t, ht.1, by simpa using ht.2⟩
        have hspec : IsJumpTime (contactProcess f) (jumpTime (contactProcess f) i) ∧
            jumpRank (contactProcess f) (jumpTime (contactProcess f) i) = i := by
          unfold jumpTime
          rw [dite_eq_left hex_i]
          exact hex_i.choose_spec
        have hEq : t = jumpTime (contactProcess f) i :=
          jumpRank_injective_on_jumps hf ht.1 hspec.1 (by rw [ht.2]; exact hspec.2.symm)
        simp [hEq]
      exact (Set.finite_singleton _).subset hsubi
    exact hinf (hfinite_union.subset hsub)
  obtain ⟨s, hs⟩ := hex
  exact ⟨s, hs, fun t ht => jumpRank_injective_on_jumps hf ht.1 hs.1 (by rw [ht.2, hs.2])⟩

end RankedInitialSegment

end AdditiveCoalescentCoupling
