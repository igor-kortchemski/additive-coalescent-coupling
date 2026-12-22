module

public import AdditiveCoalescentCoupling.Nodes.ExcursionContacts
public import AdditiveCoalescentCoupling.Nodes.ExcursionMarking
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Lemma 3.16, part L2: identification of the ranked intervals and normalized children

On the common good event under the index-two local stable law `Q`, we identify the jump times
of the contact process of `pitmanExcursion w` with the passage jumps of `w`: the jump time
`t` corresponds to the passage level `x = √2 t`, and the contact jump sizes are the passage
scores `b - a = ab (d - g)`.  The frozen ranking of contact jumps (decreasing size, increasing
time) therefore coincides with the passage-jump ranking.  Using the normalized shape of the
jump excursion, we obtain the deterministic identity (W)
`jumpPiece e i = childTransform a_i b_i (normalizedShape E_i)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal Topology unitInterval

open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees
open AdditiveCoalescentCoupling
open AdditiveCoalescentCoupling.Pitman
open AdditiveCoalescentCoupling.ContactRegularity

namespace AdditiveCoalescentCoupling.ExcursionContacts

/-- The passage scaling factor `c = √2` relating passage levels to contact times. -/
noncomputable def passageScale : ℝ≥0 := NNReal.sqrt 2

theorem passageScale_pos : 0 < passageScale :=
  NNReal.sqrt_pos_of_pos (by norm_num)

theorem passageScale_ne_zero : passageScale ≠ 0 := passageScale_pos.ne'

theorem passageScale_coe : (passageScale : ℝ) = Real.sqrt 2 := by
  simp [passageScale]

@[simp] theorem passageScale_mul_inv (t : ℝ≥0) : passageScale * (passageScale⁻¹ * t) = t := by
  rw [← mul_assoc, mul_inv_cancel₀ passageScale_ne_zero, one_mul]

@[simp] theorem passageScale_inv_mul (t : ℝ≥0) : passageScale⁻¹ * (passageScale * t) = t := by
  rw [← mul_assoc, inv_mul_cancel₀ passageScale_ne_zero, one_mul]

/-- The rational code of the canonical contact process `canonicalZ w`: the ground contact data
from which the ranked interval parameters are reconstructed measurably. -/
noncomputable def groundContactCode (w : DLoc) : ContactCode :=
  pathCode (canonicalZ w)

/-- Measurability of the rational code of `canonicalZ`. -/
theorem measurable_groundContactCode : Measurable groundContactCode := by
  rw [measurable_pi_iff]
  intro q
  let t : ℝ≥0 := ⟨(q : ℝ), le_of_lt (Rat.cast_pos.mpr q.2)⟩
  change Measurable (fun w : DLoc => canonicalZ w t)
  have h : Measurable (fun w : DLoc => (passageTime (passageScale * t) w : ℝ)) :=
    (measurable_passageTime (passageScale * t)).coe_nnreal_real
  have hfun : (fun w : DLoc => canonicalZ w t) =
      fun w => 1 / (1 + (passageTime (passageScale * t) w : ℝ)) := by
    funext w
    simp [canonicalZ, canonicalS, passageScale]
  rw [hfun]
  exact measurable_const.div (measurable_const.add h)

/-- The `i`-th ranked contact time reconstructed measurably from the ground contact data. -/
noncomputable def groundedRankTime (w : DLoc) (i : ℕ) : ℝ≥0 :=
  rankedTime (groundContactCode w) i

/-- The `i`-th ranked passage-jump level `√2 t_i`, where `t_i` is the `i`-th contact jump time. -/
noncomputable def rankedLevel (w : DLoc) (i : ℕ) : ℝ≥0 :=
  passageScale * groundedRankTime w i

/-- The `i`-th ranked jump excursion of `w`. -/
noncomputable def rankedExcursion (w : DLoc) (i : ℕ) : Excursion :=
  jumpExcursion (rankedLevel w i) w

/-- The left endpoint `a_i` of the `i`-th ranked child interval, as a function of a contact
code. -/
noncomputable def childAOfCode (z : ContactCode) (i : ℕ) : ℝ :=
  rightValue z (rankedTime z i : ℝ)

/-- The right endpoint `b_i` of the `i`-th ranked child interval, as a function of a contact
code. -/
noncomputable def childBOfCode (z : ContactCode) (i : ℕ) : ℝ :=
  leftValue z (rankedTime z i : ℝ)

/-- The measurable child parameters `a_i` and `b_i` reconstructed from the ground data. -/
noncomputable def childA (w : DLoc) (i : ℕ) : ℝ :=
  childAOfCode (groundContactCode w) i

noncomputable def childB (w : DLoc) (i : ℕ) : ℝ :=
  childBOfCode (groundContactCode w) i

theorem measurable_groundedRankTime (i : ℕ) :
    Measurable (fun w : DLoc => groundedRankTime w i) :=
  (measurable_rankedTime i).comp measurable_groundContactCode

theorem measurable_rankedLevel (i : ℕ) :
    Measurable (fun w : DLoc => rankedLevel w i) := by
  unfold rankedLevel
  exact measurable_const.mul (measurable_groundedRankTime i)

theorem measurable_childAOfCode (i : ℕ) :
    Measurable (fun z : ContactCode => childAOfCode z i) := by
  unfold childAOfCode
  exact measurable_rightValue.comp
    (measurable_id.prodMk (measurable_subtype_coe.comp (measurable_rankedTime i)))

theorem measurable_childBOfCode (i : ℕ) :
    Measurable (fun z : ContactCode => childBOfCode z i) := by
  unfold childBOfCode
  exact measurable_leftValue.comp
    (measurable_id.prodMk (measurable_subtype_coe.comp (measurable_rankedTime i)))

theorem measurable_childA (i : ℕ) : Measurable (fun w : DLoc => childA w i) :=
  (measurable_childAOfCode i).comp measurable_groundContactCode

theorem measurable_childB (i : ℕ) : Measurable (fun w : DLoc => childB w i) :=
  (measurable_childBOfCode i).comp measurable_groundContactCode


theorem passageScale_mul_strictMono : StrictMono (fun t : ℝ≥0 => passageScale * t) :=
  fun _ _ h => mul_lt_mul_of_pos_left h passageScale_pos

theorem passageScale_mul_injective : Function.Injective (fun t : ℝ≥0 => passageScale * t) :=
  passageScale_mul_strictMono.injective

/-- Evaluation of `canonicalZ` at level `t` in terms of the passage time at `√2 t`. -/
theorem canonicalZ_apply_eq (w : DLoc) (t : ℝ≥0) :
    canonicalZ w t = 1 / (1 + (passageTime (passageScale * t) w : ℝ)) := by
  simp [canonicalZ, canonicalS, passageScale]

/-- Left limit of `canonicalZ` at a positive time. -/
theorem canonicalZ_leftLim_eq {w : DLoc} (hgood : GoodPassagePath w) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (canonicalZ w) t =
      1 / (1 + (passageTimeMinus (passageScale * t) w : ℝ)) := by
  simpa [passageScale] using hgood.z_leftLim t ht

/-- The left passage time is at most the right passage time. -/
theorem passageTimeMinus_le_passageTime {w : DLoc} (hgood : GoodPassagePath w) (x : ℝ≥0) :
    passageTimeMinus x w ≤ passageTime x w := by
  have hb : (⨆ y : Set.Iio x, firstPassageBelow y w) ≤ firstPassageBelow x w :=
    iSup_le fun y => firstPassageBelow_mono w y.2.le
  rw [hgood.passage_finite x] at hb
  unfold passageTimeMinus
  exact WithTop.untopD_le hb

/-- `canonicalZ` does not jump at time `0` on a good path. -/
theorem not_isJumpTime_canonicalZ_zero {w : DLoc} (hgood : GoodPassagePath w) :
    ¬ IsJumpTime (canonicalZ w) 0 := by
  unfold IsJumpTime jumpSize
  simp [leftLim_eq_of_isBot (f := canonicalZ w) isBot_zero, hgood.z_zero]

/-- At a positive time, the jump size of `canonicalZ` is the passage score at level `√2 t`. -/
theorem jumpSize_canonicalZ_eq_passageScore {w : DLoc} (hgood : GoodPassagePath w)
    {t : ℝ≥0} (ht : 0 < t) :
    jumpSize (canonicalZ w) t = passageScore w (passageScale * t) := by
  have hle := passageTimeMinus_le_passageTime hgood (passageScale * t)
  have hg : (passageTimeMinus (passageScale * t) w : ℝ) ≤
      (passageTime (passageScale * t) w : ℝ) := by exact_mod_cast hle
  have hg0 : 0 ≤ (passageTimeMinus (passageScale * t) w : ℝ) :=
    (passageTimeMinus (passageScale * t) w).coe_nonneg
  have hd0 : 0 ≤ (passageTime (passageScale * t) w : ℝ) :=
    (passageTime (passageScale * t) w).coe_nonneg
  unfold jumpSize
  rw [canonicalZ_leftLim_eq hgood ht, canonicalZ_apply_eq, passageScore]
  have h1 : (1 + (passageTimeMinus (passageScale * t) w : ℝ)) ≠ 0 := by linarith
  have h2 : (1 + (passageTime (passageScale * t) w : ℝ)) ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- On a good path, the jump times of `canonicalZ` at positive times correspond exactly to the
passage jumps of `w`, via `t ↦ √2 t`. -/
theorem isJumpTime_canonicalZ_iff_mem_passageJumpSet {w : DLoc} (hgood : GoodPassagePath w)
    {t : ℝ≥0} (ht : 0 < t) :
    IsJumpTime (canonicalZ w) t ↔ passageScale * t ∈ passageJumpSet w := by
  have hx : 0 < passageScale * t := mul_pos passageScale_pos ht
  rw [IsJumpTime, jumpSize_canonicalZ_eq_passageScore hgood ht, passageJumpSet, mem_ofPred_eq]
  constructor
  · intro hne
    refine ⟨hx, ?_⟩
    by_contra hnot
    have hle := passageTimeMinus_le_passageTime hgood (passageScale * t)
    have hge : passageTime (passageScale * t) w ≤ passageTimeMinus (passageScale * t) w :=
      le_of_not_gt hnot
    have heq : passageTime (passageScale * t) w = passageTimeMinus (passageScale * t) w :=
      le_antisymm hge hle
    apply hne
    unfold passageScore
    rw [heq]
    simp
  · rintro ⟨_, hlt⟩
    unfold passageScore
    have hg0 : 0 ≤ (passageTimeMinus (passageScale * t) w : ℝ) :=
      (passageTimeMinus (passageScale * t) w).coe_nonneg
    have hd0 : 0 ≤ (passageTime (passageScale * t) w : ℝ) :=
      (passageTime (passageScale * t) w).coe_nonneg
    have hsub : (passageTime (passageScale * t) w : ℝ) -
        (passageTimeMinus (passageScale * t) w : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (passageTime (passageScale * t) w : ℝ) -
          (passageTimeMinus (passageScale * t) w : ℝ) := by
        exact sub_pos.mpr (by exact_mod_cast hlt)
      exact this.ne'
    exact div_ne_zero hsub (by positivity)

/-- The ranking of passage jumps by decreasing passage score, ties broken by increasing
passage level. -/
noncomputable def passageRank (w : DLoc) (x : ℝ≥0) : ℕ∞ :=
  {y | y ∈ passageJumpSet w ∧
    (passageScore w x < passageScore w y ∨
      (passageScore w y = passageScore w x ∧ y < x))}.encard

/-- **Ranking agreement.** At a positive contact time `t`, the frozen contact-jump rank of
`canonicalZ w` coincides with the passage-jump rank at level `√2 t`.  Multiplication by `√2 > 0`
preserves the order, so ties are broken by increasing passage level, as in E2. -/
theorem jumpRank_canonicalZ_eq_passageRank {w : DLoc} (hgood : GoodPassagePath w)
    {t : ℝ≥0} (ht : 0 < t) :
    jumpRank (canonicalZ w) t = passageRank w (passageScale * t) := by
  classical
  let S1 : Set ℝ≥0 := {s |
    IsJumpTime (canonicalZ w) s ∧
      (jumpSize (canonicalZ w) t < jumpSize (canonicalZ w) s ∨
        (jumpSize (canonicalZ w) s = jumpSize (canonicalZ w) t ∧ s < t))}
  let S2 : Set ℝ≥0 := {y | y ∈ passageJumpSet w ∧
    (passageScore w (passageScale * t) < passageScore w y ∨
      (passageScore w y = passageScore w (passageScale * t) ∧ y < passageScale * t))}
  change S1.encard = S2.encard
  have ht_score := jumpSize_canonicalZ_eq_passageScore hgood ht
  have hscore_lt : ∀ {s : ℝ≥0}, 0 < s →
      (jumpSize (canonicalZ w) t < jumpSize (canonicalZ w) s ↔
        passageScore w (passageScale * t) < passageScore w (passageScale * s)) := by
    intro s hs
    rw [ht_score, jumpSize_canonicalZ_eq_passageScore hgood hs]
  have hscore_eq : ∀ {s : ℝ≥0}, 0 < s →
      (jumpSize (canonicalZ w) s = jumpSize (canonicalZ w) t ↔
        passageScore w (passageScale * s) = passageScore w (passageScale * t)) := by
    intro s hs
    rw [ht_score, jumpSize_canonicalZ_eq_passageScore hgood hs]
  let f : S1 → S2 := fun s =>
    have hsJ : IsJumpTime (canonicalZ w) s.1 := s.2.1
    have hs_pos : 0 < s.1 := by
      by_contra hnot
      have hs0 : s.1 = 0 := le_antisymm (le_of_not_gt hnot) (bot_le)
      exact not_isJumpTime_canonicalZ_zero hgood (hs0 ▸ hsJ)
    have hmem : passageScale * s.1 ∈ passageJumpSet w :=
      (isJumpTime_canonicalZ_iff_mem_passageJumpSet hgood hs_pos).mp hsJ
    ⟨passageScale * s.1, by
      refine ⟨hmem, ?_⟩
      rcases s.2.2 with hlt | ⟨heq, hst⟩
      · exact Or.inl ((hscore_lt hs_pos).mp hlt)
      · exact Or.inr ⟨(hscore_eq hs_pos).mp heq,
          passageScale_mul_strictMono hst⟩⟩
  let g : S2 → S1 := fun y =>
    have hy_pos : 0 < y.1 := y.2.1.1
    have hty_pos : 0 < passageScale⁻¹ * y.1 :=
      mul_pos (inv_pos.mpr passageScale_pos) hy_pos
    have hc : passageScale * (passageScale⁻¹ * y.1) = y.1 := passageScale_mul_inv y.1
    have hJ : IsJumpTime (canonicalZ w) (passageScale⁻¹ * y.1) := by
      rw [isJumpTime_canonicalZ_iff_mem_passageJumpSet hgood hty_pos, hc]
      exact y.2.1
    ⟨passageScale⁻¹ * y.1, by
      refine ⟨hJ, ?_⟩
      rcases y.2.2 with hlt | ⟨heq, hlt⟩
      · left
        rw [hscore_lt hty_pos, hc]
        exact hlt
      · right
        refine ⟨?_, ?_⟩
        · rw [hscore_eq hty_pos, hc]
          exact heq
        · have := passageScale_mul_strictMono.lt_iff_lt (a := passageScale⁻¹ * y.1) (b := t)
          rw [hc] at this
          exact this.mp hlt⟩
  let e : S1 ≃ S2 :=
    { toFun := f
      invFun := g
      left_inv := fun s => by
        apply Subtype.ext
        exact passageScale_inv_mul s.1
      right_inv := fun y => by
        apply Subtype.ext
        exact passageScale_mul_inv y.1 }
  exact Set.encard_congr e

/-- On the common good event, the frozen contact-jump rank of `pitmanExcursion w` coincides with
the passage-jump rank of `w`. -/
theorem jumpRank_contactProcess_eq_passageRank {w : DLoc} (hgood : GoodPassagePath w)
    (hcp : contactProcess (pitmanExcursion w) = canonicalZ w) {t : ℝ≥0} (ht : 0 < t) :
    jumpRank (contactProcess (pitmanExcursion w)) t = passageRank w (passageScale * t) := by
  rw [hcp]
  exact jumpRank_canonicalZ_eq_passageRank hgood ht


/-- The measurable realization of the excursion vanishes at `0` almost surely under `Q`. -/
theorem ae_pitmanExcursion_zero :
    ∀ᵐ w ∂Q, pitmanExcursion w 0 = 0 := by
  have hp : Measurable (fun f : C(I, ℝ) => (f 0 = 0)) := by
    have heval : Measurable (fun f : C(I, ℝ) => f (0 : I)) :=
      ContinuousMap.measurable_eval (0 : I)
    exact heval.eq measurable_const
  exact (hasLaw_pitmanExcursion.ae_iff hp).mpr zero_at_zero_excursionLaw

/-- On the common good event, the contact process of `pitmanExcursion w` is `canonicalZ w`. -/
theorem contactProcess_pitmanExcursion_eq_canonicalZ {w : DLoc}
    (hgood : GoodPassagePath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w) :
    contactProcess (pitmanExcursion w) = canonicalZ w := by
  funext t
  exact contactTime_pitmanExcursion_eq hgood hinv t

/-- The scaled passage time `canonicalS` is the passage time at `√2 t`. -/
theorem canonicalS_apply_eq (w : DLoc) (t : ℝ≥0) :
    canonicalS w t = (passageTime (passageScale * t) w : ℝ) := by
  simp [canonicalS, passageScale]

private theorem tendsto_rat_toNNReal_nhdsGT_zero :
    Tendsto (fun q : ℚ => Real.toNNReal (q : ℝ)) (𝓝[>] (0 : ℚ)) (𝓝[>] (0 : ℝ≥0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun q : ℚ => Real.toNNReal (q : ℝ)) :=
      continuous_real_toNNReal.comp Rat.continuous_coe_real
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact Real.toNNReal_pos.mpr (by exact_mod_cast hq)

/-- On the common good event (including `pitmanExcursion w 0 = 0`), the Pitman realization is a
regular contact path. -/
theorem isRegularContact_pitmanExcursion {w : DLoc} (hgood : GoodPassagePath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) :
    IsRegularContact (pitmanExcursion w) := by
  apply isRegularContact_of_rational_bounds
  · exact hf0
  · intro q hq
    let t : ℝ≥0 := Real.toNNReal (q : ℝ)
    have ht : 0 < t := Real.toNNReal_pos.mpr (by exact_mod_cast hq)
    have htq : (t : ℝ) = (q : ℝ) := by
      simp [t, Real.coe_toNNReal _ (le_of_lt (Rat.cast_pos.mpr hq))]
    have hct : 0 < passageScale * t := mul_pos passageScale_pos ht
    have hTpos : 0 < (passageTime (passageScale * t) w : ℝ) := by
      have h : passageTime 0 w < passageTime (passageScale * t) w := hgood.strictMono hct
      rw [hgood.passage_zero] at h
      exact_mod_cast h
    rw [← htq, contactTime_pitmanExcursion_eq hgood hinv t, canonicalS_apply_eq]
    exact one_div_pos.mpr (by linarith)
  · intro q hq
    let t : ℝ≥0 := Real.toNNReal (q : ℝ)
    have ht : 0 < t := Real.toNNReal_pos.mpr (by exact_mod_cast hq)
    have htq : (t : ℝ) = (q : ℝ) := by
      simp [t, Real.coe_toNNReal _ (le_of_lt (Rat.cast_pos.mpr hq))]
    have hct : 0 < passageScale * t := mul_pos passageScale_pos ht
    have hTpos : 0 < (passageTime (passageScale * t) w : ℝ) := by
      have h : passageTime 0 w < passageTime (passageScale * t) w := hgood.strictMono hct
      rw [hgood.passage_zero] at h
      exact_mod_cast h
    rw [← htq, contactTime_pitmanExcursion_eq hgood hinv t, canonicalS_apply_eq]
    rw [div_lt_one (by linarith)]
    linarith
  · have hlim := hgood.z_tendsto_zero_right.comp tendsto_rat_toNNReal_nhdsGT_zero
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    let t : ℝ≥0 := Real.toNNReal (q : ℝ)
    have htq : (t : ℝ) = (q : ℝ) := by
      simp [t, Real.coe_toNNReal _ (le_of_lt (Rat.cast_pos.mpr hq))]
    rw [← htq, contactTime_pitmanExcursion_eq hgood hinv t]
    simp [canonicalZ, t]


/-- On a good path, `canonicalZ` has infinitely many jump times. -/
theorem jumpSet_canonicalZ_infinite {w : DLoc} (hgood : GoodPassagePath w) :
    {t : ℝ≥0 | IsJumpTime (canonicalZ w) t}.Infinite := by
  let φ : ℝ≥0 → ℝ≥0 := fun x => passageScale⁻¹ * x
  have hsub : φ '' passageJumpSet w ⊆ {t : ℝ≥0 | IsJumpTime (canonicalZ w) t} := by
    rintro t ⟨x, hx, rfl⟩
    have hxpos : 0 < x := hx.1
    have htpos : 0 < passageScale⁻¹ * x :=
      mul_pos (inv_pos.mpr passageScale_pos) hxpos
    change IsJumpTime (canonicalZ w) (passageScale⁻¹ * x)
    rw [isJumpTime_canonicalZ_iff_mem_passageJumpSet hgood htpos]
    simpa using hx
  have hinj : Set.InjOn φ (passageJumpSet w) := fun x _ y _ h => by
    have := congrArg (fun t : ℝ≥0 => passageScale * t) h
    simpa [φ] using this
  exact (hgood.jumpSet_infinite.image hinj).mono hsub

/-- On the common good event, `contactProcess (pitmanExcursion w)` has infinitely many jumps. -/
theorem jumpSet_contactProcess_infinite {w : DLoc} (hgood : GoodPassagePath w)
    (hcp : contactProcess (pitmanExcursion w) = canonicalZ w) :
    {t : ℝ≥0 | IsJumpTime (contactProcess (pitmanExcursion w)) t}.Infinite := by
  rw [hcp]
  exact jumpSet_canonicalZ_infinite hgood

/-- The `i`-th frozen `jumpTime` is a genuine jump of rank `i` when the path is regular and has
infinitely many jumps. -/
theorem isJumpTime_jumpTime_and_jumpRank {f : C(I, ℝ)} (hf : IsRegularContact f)
    (hinf : {t : ℝ≥0 | IsJumpTime (contactProcess f) t}.Infinite) (i : ℕ) :
    IsJumpTime (contactProcess f) (jumpTime (contactProcess f) i) ∧
      jumpRank (contactProcess f) (jumpTime (contactProcess f) i) = i := by
  obtain ⟨s, hs, _⟩ := exists_unique_jump_of_rank hf hinf i
  have hex : ∃ t : ℝ≥0, IsJumpTime (contactProcess f) t ∧
      jumpRank (contactProcess f) t = i := ⟨s, hs⟩
  unfold jumpTime
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- On the common good event, the `i`-th ranked contact jump corresponds to the passage jump at
level `√2` times that time. -/
theorem jumpTime_canonicalZ_spec {w : DLoc} (hgood : GoodPassagePath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    IsJumpTime (canonicalZ w) (jumpTime (canonicalZ w) i) ∧
      passageScale * jumpTime (canonicalZ w) i ∈ passageJumpSet w ∧
      jumpRank (canonicalZ w) (jumpTime (canonicalZ w) i) = i := by
  have hf := isRegularContact_pitmanExcursion hgood hinv hf0
  have hcp : contactProcess (pitmanExcursion w) = canonicalZ w :=
    contactProcess_pitmanExcursion_eq_canonicalZ hgood hinv
  have hinf : {t : ℝ≥0 | IsJumpTime (contactProcess (pitmanExcursion w)) t}.Infinite :=
    jumpSet_contactProcess_infinite hgood hcp
  have hspec := isJumpTime_jumpTime_and_jumpRank hf hinf i
  have hspecZ : IsJumpTime (canonicalZ w) (jumpTime (canonicalZ w) i) ∧
      jumpRank (canonicalZ w) (jumpTime (canonicalZ w) i) = i := by
    simpa [hcp] using hspec
  have htpos : 0 < jumpTime (canonicalZ w) i := by
    have h := jumpTime_pos (f := pitmanExcursion w) hspec.1
    rwa [hcp] at h
  have hmem : passageScale * jumpTime (canonicalZ w) i ∈ passageJumpSet w :=
    (isJumpTime_canonicalZ_iff_mem_passageJumpSet hgood htpos).mp hspecZ.1
  exact ⟨hspecZ.1, hmem, hspecZ.2⟩


/-! ## Algebraic identities for the child parameters -/

/-- The endpoint parameters `a = 1 / (1 + d)` and `b = 1 / (1 + g)` satisfy
`0 < a < b ≤ 1` and `b - a = a b (d - g)` when `0 ≤ g < d`. -/
theorem child_params_bounds_and_diff {g d : ℝ} (hg0 : 0 ≤ g) (hgd : g < d) :
    0 < 1 / (1 + d) ∧ 1 / (1 + d) < 1 / (1 + g) ∧ 1 / (1 + g) ≤ 1 ∧
      1 / (1 + g) - 1 / (1 + d) =
        (1 / (1 + d)) * (1 / (1 + g)) * (d - g) := by
  have h1g : 0 < 1 + g := by linarith
  have h1d : 0 < 1 + d := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · positivity
  · rw [div_lt_div_iff₀ h1d h1g]
    linarith
  · rw [div_le_one h1g]
    linarith
  · field_simp [h1g.ne', h1d.ne']
    ring

/-- The reparametrization identity `1 / v - 1 = g + (d - g) θ(u)` for
`v = a + (b - a) u` and `θ(u) = a (1 - u) / v`. -/
theorem child_reparam_identity {g d : ℝ} (hg0 : 0 ≤ g) (hgd : g < d)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let a := 1 / (1 + d)
    let b := 1 / (1 + g)
    let v := a + (b - a) * u
    let θ := a * (1 - u) / v
    0 < v ∧ v ≤ 1 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ 1 / v - 1 = g + (d - g) * θ := by
  dsimp only
  let a : ℝ := 1 / (1 + d)
  let b : ℝ := 1 / (1 + g)
  let v : ℝ := a + (b - a) * u
  let θ : ℝ := a * (1 - u) / v
  have ha_def : a = 1 / (1 + d) := rfl
  have hb_def : b = 1 / (1 + g) := rfl
  have h1g : 0 < 1 + g := by linarith
  have h1d : 0 < 1 + d := by linarith
  have ha : 0 < a := by rw [ha_def]; positivity
  have hb : 0 < b := by rw [hb_def]; positivity
  have hlt : a < b := by
    rw [ha_def, hb_def]
    exact (child_params_bounds_and_diff hg0 hgd).2.1
  have hb1 : b ≤ 1 := by
    rw [hb_def]
    exact (child_params_bounds_and_diff hg0 hgd).2.2.1
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hv_pos : 0 < v := by
    dsimp only [v]
    nlinarith
  have hv_le_one : v ≤ 1 := by
    dsimp only [v]
    nlinarith
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]
    exact div_nonneg (mul_nonneg ha.le (by linarith)) hv_pos.le
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one hv_pos]
    dsimp only [v]
    nlinarith [mul_nonneg hb.le hu0]
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hdiff : b - a = a * b * (d - g) := by
    rw [ha_def, hb_def]
    exact (child_params_bounds_and_diff hg0 hgd).2.2.2
  have h1 : (1 + g) * b = 1 := by
    rw [hb_def]
    field_simp [h1g.ne']
  have h2 : (1 + g) * (b - a) = a * (d - g) := by
    calc
      (1 + g) * (b - a) = (1 + g) * (a * b * (d - g)) := by rw [hdiff]
      _ = a * ((1 + g) * b) * (d - g) := by ring
      _ = a * (d - g) := by rw [h1, mul_one]
  have h4 : (1 + g) * a = 1 - a * (d - g) := by
    have : (1 + g) * (b - a) = (1 + g) * b - (1 + g) * a := by ring
    rw [h1, h2] at this
    linarith
  have hkey : 1 - (1 + g) * v = a * (d - g) * (1 - u) := by
    dsimp only [v]
    calc
      1 - (1 + g) * (a + (b - a) * u)
          = 1 - (1 + g) * a - ((1 + g) * (b - a)) * u := by ring
      _ = 1 - (1 - a * (d - g)) - (a * (d - g)) * u := by rw [h4, h2]
      _ = a * (d - g) * (1 - u) := by ring
  have hreparam : 1 / v - 1 = g + (d - g) * θ := by
    dsimp only [θ]
    rw [div_eq_mul_inv, one_mul] at *
    field_simp [hv_ne]
    nlinarith [hkey]
  exact ⟨hv_pos, hv_le_one, hθ0, hθ1, hreparam⟩

/-- `localTime` is nondecreasing. -/
theorem localTime_mono (w : DLoc) : Monotone (localTime w) := by
  intro s t hst
  unfold localTime
  have h := runningInfLoc_antitone w hst
  linarith

/-- A square-root cancellation used in the normalized-shape identity. -/
private lemma sqrt_mul_div_sqrt_two_mul {ζ y : ℝ} (hζ : 0 < ζ) :
    Real.sqrt ζ * (y / Real.sqrt (2 * ζ)) = y / Real.sqrt 2 := by
  have h2 : Real.sqrt (2 * ζ) = Real.sqrt 2 * Real.sqrt ζ := by
    rw [Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsζ : Real.sqrt ζ ≠ 0 := (Real.sqrt_pos.mpr hζ).ne'
  rw [h2]
  field_simp [hs2, hsζ]


lemma localTime_eq_passageLevel_of_between {w : DLoc} (hground : GoodGroundPath w)
    {x : ℝ≥0} {s : ℝ≥0}
    (hs1 : passageTimeMinus x w ≤ s) (hs2 : s ≤ passageTime x w) :
    localTime w s = (x : ℝ) := by
  have hmono := localTime_mono w
  have h1 := hmono hs1
  have h2 := hmono hs2
  have hg := (hground.localTime_passageTime x).2
  have hd := (hground.localTime_passageTime x).1
  linarith

/-- **Deterministic identity (W).** For a passage jump `x = √2 t` of a good ground path, the
rescaled drifted piece of `pitmanExcursion w` over `[1 / (1 + d), 1 / (1 + g)]` with drift `t`
equals the child transform applied to the normalized jump excursion. -/
theorem rescaledPiece_eq_childTransform {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    {x : ℝ≥0} (hx : x ∈ passageJumpSet w) {t : ℝ≥0}
    (htx : x = passageScale * t) :
    rescaledPiece (pitmanExcursion w) (t : ℝ)
        (1 / (1 + (passageTime x w : ℝ)))
        (1 / (1 + (passageTimeMinus x w : ℝ))) =
      childTransform (1 / (1 + (passageTime x w : ℝ)))
        (1 / (1 + (passageTimeMinus x w : ℝ)))
        (normalizedShape (jumpExcursion x w)) := by
  classical
  let f : C(I, ℝ) := pitmanExcursion w
  let gNN : ℝ≥0 := passageTimeMinus x w
  let dNN : ℝ≥0 := passageTime x w
  let g : ℝ := (gNN : ℝ)
  let d : ℝ := (dNN : ℝ)
  let a : ℝ := 1 / (1 + d)
  let b : ℝ := 1 / (1 + g)
  change rescaledPiece f (t : ℝ) a b = childTransform a b (normalizedShape (jumpExcursion x w))
  have hgdNN : gNN < dNN := hx.2
  have hg0 : 0 ≤ g := gNN.coe_nonneg
  have hgd : g < d := by exact_mod_cast hgdNN
  have hparams := child_params_bounds_and_diff hg0 hgd
  have ha : 0 < a := hparams.1
  have hab : a < b := hparams.2.1
  have hb : b ≤ 1 := hparams.2.2.1
  have hdiff : b - a = a * b * (d - g) := hparams.2.2.2
  have hζpos : 0 < d - g := by linarith
  apply ContinuousMap.ext
  intro u
  let v : ℝ := a + (b - a) * (u : ℝ)
  let θ : ℝ := a * (1 - (u : ℝ)) / v
  have hrepr := child_reparam_identity hg0 hgd u.2.1 u.2.2
  dsimp only at hrepr
  obtain ⟨hv_pos, hv_le_one, hθ0, hθ1, hs_eq⟩ := hrepr
  let vI : I := ⟨v, hv_pos.le, hv_le_one⟩
  let θI : I := ⟨θ, hθ0, hθ1⟩
  have haff : affineInto a b u = vI := by
    apply Subtype.ext
    rw [affineInto_coe ha.le hab hb u]
  have htheta : childTheta a b u = θI := by
    apply Subtype.ext
    rw [childTheta_coe ha hab hb u]
    change a * (1 - (u : ℝ)) / (a + (b - a) * (u : ℝ)) = θ
    rfl
  let θNN : ℝ≥0 := ⟨θ, hθ0⟩
  let sNN : ℝ≥0 := gNN + (dNN - gNN) * θNN
  have hζNN : ((dNN - gNN : ℝ≥0) : ℝ) = d - g := NNReal.coe_sub hgdNN.le
  have hsNN_coe : (sNN : ℝ) = 1 / v - 1 := by
    dsimp only [sNN, θNN]
    rw [NNReal.coe_add]
    change (gNN : ℝ) + ((dNN - gNN : ℝ≥0) : ℝ) * θ = 1 / v - 1
    rw [hζNN]
    exact hs_eq.symm
  have hsNN_ge : gNN ≤ sNN := by
    dsimp only [sNN]
    exact le_add_of_nonneg_right (mul_nonneg (bot_le : (0 : ℝ≥0) ≤ dNN - gNN) θNN.coe_nonneg)
  have hsNN_le : sNN ≤ dNN := by
    dsimp only [sNN, θNN]
    have hθle : (⟨θ, hθ0⟩ : ℝ≥0) ≤ 1 := hθ1
    calc
      gNN + (dNN - gNN) * ⟨θ, hθ0⟩
          ≤ gNN + (dNN - gNN) * 1 := by
            have hmul : (dNN - gNN) * ⟨θ, hθ0⟩ ≤ (dNN - gNN) * 1 := by
              calc
                (dNN - gNN) * ⟨θ, hθ0⟩ = ⟨θ, hθ0⟩ * (dNN - gNN) := mul_comm _ _
                _ ≤ 1 * (dNN - gNN) := mul_le_mul_left hθle (dNN - gNN)
                _ = (dNN - gNN) * 1 := by rw [one_mul, mul_one]
            exact add_le_add_right hmul gNN
      _ = gNN + (dNN - gNN) := by rw [mul_one]
      _ = dNN := add_tsub_cancel_of_le hgdNN.le
  have hlocal : localTime w sNN = (x : ℝ) :=
    localTime_eq_passageLevel_of_between hground hsNN_ge hsNN_le
  have hsNN_inv : inverseTime sNN = vI := by
    apply Subtype.ext
    rw [inverseTime_coe]
    have h1s : (1 : ℝ) + (sNN : ℝ) = 1 / v := by
      rw [hsNN_coe]
      ring
    rw [h1s, one_div_one_div]
  -- Inversion identity at `sNN`.
  have hfinv : f vI = v * R sNN w := by
    have h := hinv sNN
    rw [hsNN_inv] at h
    change (1 + (sNN : ℝ)) * f vI = R sNN w at h
    have h1s : (1 : ℝ) + (sNN : ℝ) = 1 / v := by
      rw [hsNN_coe]
      ring
    rw [h1s] at h
    have hv1 : v * (1 / v) = 1 := by
      rw [one_div]
      exact mul_inv_cancel₀ hv_pos.ne'
    calc
      f vI = v * (1 / v) * f vI := by rw [hv1, one_mul]
      _ = v * ((1 / v) * f vI) := by ring
      _ = v * R sNN w := by rw [h]
  -- The drifted Pitman value is `√ζ` times the normalized shape.
  have hxR : (x : ℝ) = Real.sqrt 2 * (t : ℝ) := by
    rw [← passageScale_coe, htx]
    simp [NNReal.coe_mul]
  have hRsub : R sNN w - (t : ℝ) = (w.1 sNN + (x : ℝ)) / Real.sqrt 2 := by
    rw [R_eq_add_localTime, hlocal]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsqrt2]
    nlinarith [hxR]
  have hshape : normalizedShape (jumpExcursion x w) θI =
      (w.1 sNN + (x : ℝ)) / Real.sqrt (2 * (d - g)) := by
    have h := normalizedShape_jumpExcursion_eq hground.continuous (hground.jump_cutValid x hx)
      (hground.jump_lifetime x hx) (hground.creeping x) θI
    have hlife := hground.jump_lifetime x hx
    rw [hlife] at h
    have hsarg : gNN + (dNN - gNN) * ⟨(θI : ℝ), θI.2.1⟩ = sNN := rfl
    rw [hsarg] at h
    rw [h]
    congr 2
    rw [NNReal.coe_sub hgdNN.le]
  have hdrift : R sNN w - (t : ℝ) =
      Real.sqrt (d - g) * normalizedShape (jumpExcursion x w) θI := by
    rw [hRsub, hshape]
    exact (sqrt_mul_div_sqrt_two_mul hζpos).symm
  have hsqrt_ba : Real.sqrt (b - a) =
      Real.sqrt (a * b) * Real.sqrt (d - g) := by
    rw [hdiff, Real.sqrt_mul (mul_nonneg ha.le (by linarith [ha, hb]))]
  have hres := sqrt_mul_rescaledPiece (f := f) (t := (t : ℝ)) (a := a) (b := b) hab u
  rw [haff] at hres
  have hζsqrt_ne : Real.sqrt (d - g) ≠ 0 := (Real.sqrt_pos.mpr hζpos).ne'
  have hab_sqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha (by linarith))
  have hv_eq : (affineInto a b u : ℝ) = v := by
    rw [haff]
  have hfv : f vI - (t : ℝ) * v =
      v * (Real.sqrt (d - g) * normalizedShape (jumpExcursion x w) θI) := by
    rw [hfinv]
    calc
      v * R sNN w - (t : ℝ) * v = v * (R sNN w - (t : ℝ)) := by ring
      _ = v * (Real.sqrt (d - g) * normalizedShape (jumpExcursion x w) θI) := by
        rw [hdrift]
  have hcancel : Real.sqrt (a * b) * rescaledPiece f (t : ℝ) a b u =
      v * normalizedShape (jumpExcursion x w) θI := by
    have h1 : (Real.sqrt (a * b) * Real.sqrt (d - g)) *
        rescaledPiece f (t : ℝ) a b u =
        v * (Real.sqrt (d - g) * normalizedShape (jumpExcursion x w) θI) := by
      rw [← hsqrt_ba, hres]
      change f vI - (t : ℝ) * v =
        v * (Real.sqrt (d - g) * normalizedShape (jumpExcursion x w) θI)
      exact hfv
    have h2 : Real.sqrt (d - g) * (Real.sqrt (a * b) *
        rescaledPiece f (t : ℝ) a b u) =
        Real.sqrt (d - g) * (v * normalizedShape (jumpExcursion x w) θI) := by
      calc
        Real.sqrt (d - g) * (Real.sqrt (a * b) *
            rescaledPiece f (t : ℝ) a b u)
            = (Real.sqrt (a * b) * Real.sqrt (d - g)) *
                rescaledPiece f (t : ℝ) a b u := by ring
        _ = v * (Real.sqrt (d - g) * normalizedShape (jumpExcursion x w) θI) := h1
        _ = Real.sqrt (d - g) * (v * normalizedShape (jumpExcursion x w) θI) := by ring
    exact mul_left_cancel₀ hζsqrt_ne h2
  have hres_eq : rescaledPiece f (t : ℝ) a b u =
      v / Real.sqrt (a * b) * normalizedShape (jumpExcursion x w) θI := by
    calc
      rescaledPiece f (t : ℝ) a b u
          = (Real.sqrt (a * b))⁻¹ *
              (Real.sqrt (a * b) * rescaledPiece f (t : ℝ) a b u) := by
            field_simp [hab_sqrt_pos.ne']
      _ = (Real.sqrt (a * b))⁻¹ * (v * normalizedShape (jumpExcursion x w) θI) := by
            rw [hcancel]
      _ = v / Real.sqrt (a * b) * normalizedShape (jumpExcursion x w) θI := by
            rw [div_eq_mul_inv]
            ring
  have hchild := childTransform_apply_of_valid ha hab hb
    (normalizedShape (jumpExcursion x w)) u
  rw [hchild]
  have hscale : childScale a b (u : ℝ) = v / Real.sqrt (a * b) := by
    simp [childScale, childV, v]
  rw [hscale, htheta]
  exact hres_eq

/-! ## Grounded parameters on the common good event -/

/-- On the common good event, the measurably reconstructed ranked contact time is the frozen
contact jump time. -/
theorem groundedRankTime_eq_jumpTime {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    groundedRankTime w i = jumpTime (contactProcess (pitmanExcursion w)) i := by
  have hgood := hground.toGoodPassagePath
  have hf := isRegularContact_pitmanExcursion hgood hinv hf0
  have hcp : contactProcess (pitmanExcursion w) = canonicalZ w :=
    contactProcess_pitmanExcursion_eq_canonicalZ hgood hinv
  have hcode : groundContactCode w = contactCode (pitmanExcursion w) := by
    unfold groundContactCode contactCode
    rw [← hcp]
  unfold groundedRankTime
  rw [hcode, rankedTime_contactCode hf i]

/-- On the common good event, `groundedRankTime` agrees with the frozen `jumpTime` of
`canonicalZ`. -/
theorem groundedRankTime_eq_jumpTime_canonicalZ {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    groundedRankTime w i = jumpTime (canonicalZ w) i := by
  have hcp : contactProcess (pitmanExcursion w) = canonicalZ w :=
    contactProcess_pitmanExcursion_eq_canonicalZ hground.toGoodPassagePath hinv
  rw [groundedRankTime_eq_jumpTime hground hinv hf0 i, hcp]

/-- On the common good event, the `i`-th ranked passage-jump level belongs to the passage jump
set. -/
theorem rankedLevel_mem_passageJumpSet {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    rankedLevel w i ∈ passageJumpSet w := by
  unfold rankedLevel
  rw [groundedRankTime_eq_jumpTime_canonicalZ hground hinv hf0 i]
  exact (jumpTime_canonicalZ_spec hground.toGoodPassagePath hinv hf0 i).2.1

/-- On the common good event, `childA w i = 1 / (1 + T_{x_i})`. -/
theorem childA_eq_one_div_one_add_passageTime {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    childA w i = 1 / (1 + (passageTime (rankedLevel w i) w : ℝ)) := by
  have hgood := hground.toGoodPassagePath
  have hf := isRegularContact_pitmanExcursion hgood hinv hf0
  have hcp : contactProcess (pitmanExcursion w) = canonicalZ w :=
    contactProcess_pitmanExcursion_eq_canonicalZ hgood hinv
  have hcode : groundContactCode w = contactCode (pitmanExcursion w) := by
    unfold groundContactCode contactCode
    rw [← hcp]
  have htEq := groundedRankTime_eq_jumpTime hground hinv hf0 i
  unfold childA childAOfCode
  rw [hcode, rankedTime_contactCode hf i]
  have ht_nonneg : (0 : ℝ) ≤
      (jumpTime (contactProcess (pitmanExcursion w)) i : ℝ) := by positivity
  rw [rightValue_contactCode hf ht_nonneg]
  rw [contactTime_pitmanExcursion_eq hgood hinv]
  rw [canonicalS_apply_eq]
  have hL : passageScale * jumpTime (contactProcess (pitmanExcursion w)) i =
      rankedLevel w i := by
    unfold rankedLevel
    rw [htEq]
  rw [hL]

/-- On the common good event, `childB w i = 1 / (1 + T_{x_i-})`. -/
theorem childB_eq_one_div_one_add_passageTimeMinus {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    childB w i = 1 / (1 + (passageTimeMinus (rankedLevel w i) w : ℝ)) := by
  have hgood := hground.toGoodPassagePath
  have hf := isRegularContact_pitmanExcursion hgood hinv hf0
  have hcp : contactProcess (pitmanExcursion w) = canonicalZ w :=
    contactProcess_pitmanExcursion_eq_canonicalZ hgood hinv
  have hcode : groundContactCode w = contactCode (pitmanExcursion w) := by
    unfold groundContactCode contactCode
    rw [← hcp]
  have htEq := groundedRankTime_eq_jumpTime hground hinv hf0 i
  have hinf : {t : ℝ≥0 | IsJumpTime (contactProcess (pitmanExcursion w)) t}.Infinite :=
    jumpSet_contactProcess_infinite hgood hcp
  have hspec := isJumpTime_jumpTime_and_jumpRank hf hinf i
  have htpos : 0 < jumpTime (contactProcess (pitmanExcursion w)) i :=
    jumpTime_pos (f := pitmanExcursion w) hspec.1
  unfold childB childBOfCode
  rw [hcode, rankedTime_contactCode hf i]
  rw [leftValue_contactCode_at_jumpTime hf i, hcp]
  have htposZ : 0 < jumpTime (canonicalZ w) i := by
    rwa [hcp] at htpos
  rw [canonicalZ_leftLim_eq hgood htposZ]
  have htEqZ := groundedRankTime_eq_jumpTime_canonicalZ hground hinv hf0 i
  have hL : passageScale * jumpTime (canonicalZ w) i = rankedLevel w i := by
    unfold rankedLevel
    rw [htEqZ]
  rw [hL]

/-- **Deterministic identity (W) on a good ground path.** For every `i`, the frozen `i`-th jump
piece of `pitmanExcursion w` equals the child transform with the measurable ground parameters
applied to the normalized `i`-th ranked jump excursion. -/
theorem jumpPiece_eq_childTransform_of_good {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    jumpPiece (pitmanExcursion w) i =
      childTransform (childA w i) (childB w i)
        (normalizedShape (rankedExcursion w i)) := by
  have hgood := hground.toGoodPassagePath
  have hf := isRegularContact_pitmanExcursion hgood hinv hf0
  have hcp : contactProcess (pitmanExcursion w) = canonicalZ w :=
    contactProcess_pitmanExcursion_eq_canonicalZ hgood hinv
  have hinf : {t : ℝ≥0 | IsJumpTime (contactProcess (pitmanExcursion w)) t}.Infinite :=
    jumpSet_contactProcess_infinite hgood hcp
  have hspec := isJumpTime_jumpTime_and_jumpRank hf hinf i
  let t : ℝ≥0 := jumpTime (contactProcess (pitmanExcursion w)) i
  have htpos : 0 < t := jumpTime_pos (f := pitmanExcursion w) hspec.1
  have htEq : groundedRankTime w i = t := groundedRankTime_eq_jumpTime hground hinv hf0 i
  have hxmem : rankedLevel w i ∈ passageJumpSet w :=
    rankedLevel_mem_passageJumpSet hground hinv hf0 i
  have htx : rankedLevel w i = passageScale * t := by
    unfold rankedLevel
    rw [htEq]
  have hA := childA_eq_one_div_one_add_passageTime hground hinv hf0 i
  have hB := childB_eq_one_div_one_add_passageTimeMinus hground hinv hf0 i
  have hA_contact : contactProcess (pitmanExcursion w) t = childA w i := by
    rw [hA, hcp]
    rw [canonicalZ_apply_eq]
    rw [← htx]
  have hB_contact : Function.leftLim (contactProcess (pitmanExcursion w)) t = childB w i := by
    rw [hB, hcp]
    rw [canonicalZ_leftLim_eq hgood htpos]
    rw [← htx]
  unfold jumpPiece
  change rescaledPiece (pitmanExcursion w) (t : ℝ)
      (contactProcess (pitmanExcursion w) t)
      (Function.leftLim (contactProcess (pitmanExcursion w)) t) =
    childTransform (childA w i) (childB w i)
      (normalizedShape (rankedExcursion w i))
  rw [hA_contact, hB_contact]
  have hcore := rescaledPiece_eq_childTransform hground hinv hxmem (t := t) htx
  unfold rankedExcursion
  rw [hA, hB]
  exact hcore


/-! ## Measurability in the ground data and the almost-sure identity -/

/-- The ground hit code determines `canonicalZ` on good paths. -/
theorem canonicalZ_eq_of_groundCode_eq {f g : DLoc} (hf : GoodGroundPath f)
    (hg : GoodGroundPath g) (hcode : groundCode f = groundCode g) :
    canonicalZ f = canonicalZ g := by
  have hH : ∀ a b δ : ℚ≥0, groundHit f a b δ ↔ groundHit g a b δ := by
    intro a b δ
    have h := congrFun hcode (a, b, δ)
    simp only [groundCode] at h
    rw [h]
  have hT := groundCode_determines_passageTime hf hg hH
  exact (rationalPassageSkeleton_determines hf hg hT).2.2.2.2.2.1

/-- The ground hit code determines the ground contact code. -/
theorem groundContactCode_eq_of_groundCode_eq {f g : DLoc} (hf : GoodGroundPath f)
    (hg : GoodGroundPath g) (hcode : groundCode f = groundCode g) :
    groundContactCode f = groundContactCode g := by
  unfold groundContactCode
  rw [canonicalZ_eq_of_groundCode_eq hf hg hcode]

/-- The parameters `a_i, b_i` and the ranked level depend only on the ground hit code. -/
theorem childA_eq_of_groundCode_eq {f g : DLoc} (hf : GoodGroundPath f)
    (hg : GoodGroundPath g) (hcode : groundCode f = groundCode g) (i : ℕ) :
    childA f i = childA g i := by
  unfold childA
  rw [groundContactCode_eq_of_groundCode_eq hf hg hcode]

theorem childB_eq_of_groundCode_eq {f g : DLoc} (hf : GoodGroundPath f)
    (hg : GoodGroundPath g) (hcode : groundCode f = groundCode g) (i : ℕ) :
    childB f i = childB g i := by
  unfold childB
  rw [groundContactCode_eq_of_groundCode_eq hf hg hcode]

theorem rankedLevel_eq_of_groundCode_eq {f g : DLoc} (hf : GoodGroundPath f)
    (hg : GoodGroundPath g) (hcode : groundCode f = groundCode g) (i : ℕ) :
    rankedLevel f i = rankedLevel g i := by
  unfold rankedLevel groundedRankTime
  rw [groundContactCode_eq_of_groundCode_eq hf hg hcode]

/-- Joint measurability of the child parameters in the index and the contact code. -/
theorem measurable_childAOfCode_joint :
    Measurable (fun p : ℕ × ContactCode => childAOfCode p.2 p.1) :=
  measurable_from_prod_countable_right
    (f := fun p : ℕ × ContactCode => childAOfCode p.2 p.1)
    (fun i => measurable_childAOfCode i)

theorem measurable_childBOfCode_joint :
    Measurable (fun p : ℕ × ContactCode => childBOfCode p.2 p.1) :=
  measurable_from_prod_countable_right
    (f := fun p : ℕ × ContactCode => childBOfCode p.2 p.1)
    (fun i => measurable_childBOfCode i)

theorem measurable_childParams_joint :
    Measurable (fun p : ℕ × ContactCode =>
      (childAOfCode p.2 p.1, childBOfCode p.2 p.1)) :=
  measurable_childAOfCode_joint.prodMk measurable_childBOfCode_joint

/-- Joint measurability of the child parameters in the index and the ground path. -/
theorem measurable_childParams_joint_w :
    Measurable (fun p : ℕ × DLoc => (childA p.2 p.1, childB p.2 p.1)) := by
  apply Measurable.prodMk
  · exact measurable_from_prod_countable_right
      (f := fun p : ℕ × DLoc => childA p.2 p.1)
      (fun i => measurable_childA i)
  · exact measurable_from_prod_countable_right
      (f := fun p : ℕ × DLoc => childB p.2 p.1)
      (fun i => measurable_childB i)

/-- Public wrapper recording that `L_s = x_i` on `[T_{x_i-}, T_{x_i}]`. -/
theorem localTime_eq_rankedLevel_of_mem_Icc {w : DLoc} (hground : GoodGroundPath w) {i : ℕ}
    {s : ℝ≥0} (hs1 : passageTimeMinus (rankedLevel w i) w ≤ s)
    (hs2 : s ≤ passageTime (rankedLevel w i) w) :
    localTime w s = (rankedLevel w i : ℝ) :=
  localTime_eq_passageLevel_of_between hground hs1 hs2

/-- On the common good event, the child parameters satisfy `0 < a_i < b_i ≤ 1` and
`b_i - a_i = a_i b_i (T_{x_i} - T_{x_i-})`. -/
theorem childA_bounds_and_diff_of_good {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    (hf0 : pitmanExcursion w 0 = 0) (i : ℕ) :
    0 < childA w i ∧ childA w i < childB w i ∧ childB w i ≤ 1 ∧
      childB w i - childA w i = childA w i * childB w i *
        ((passageTime (rankedLevel w i) w : ℝ) -
          (passageTimeMinus (rankedLevel w i) w : ℝ)) := by
  have hA := childA_eq_one_div_one_add_passageTime hground hinv hf0 i
  have hB := childB_eq_one_div_one_add_passageTimeMinus hground hinv hf0 i
  have hxmem := rankedLevel_mem_passageJumpSet hground hinv hf0 i
  have hg0 : 0 ≤ (passageTimeMinus (rankedLevel w i) w : ℝ) :=
    (passageTimeMinus (rankedLevel w i) w).coe_nonneg
  have hgd : (passageTimeMinus (rankedLevel w i) w : ℝ) <
      (passageTime (rankedLevel w i) w : ℝ) := by exact_mod_cast hxmem.2
  rw [hA, hB]
  exact child_params_bounds_and_diff hg0 hgd

/-- Almost-sure form of `childA_bounds_and_diff_of_good`. -/
theorem ae_childA_bounds_and_diff :
    ∀ᵐ w ∂Q, ∀ i : ℕ,
      0 < childA w i ∧ childA w i < childB w i ∧ childB w i ≤ 1 ∧
        childB w i - childA w i = childA w i * childB w i *
          ((passageTime (rankedLevel w i) w : ℝ) -
            (passageTimeMinus (rankedLevel w i) w : ℝ)) := by
  have hgroundQ : ∀ᵐ w ∂Q, GoodGroundPath w := by
    simpa [Q] using ae_goodGroundPath
  filter_upwards [hgroundQ, ae_goodPassagePath_and_timeInversion, ae_pitmanExcursion_zero]
    with w hground hgoodinv hf0
  intro i
  exact childA_bounds_and_diff_of_good hground hgoodinv.2 hf0 i


/-- On the common good event, the frozen contact-jump rank of `pitmanExcursion w` equals the
passage-jump rank at level `√2 t`.  The inversion `u ↦ 1 / (1 + T)` reverses the interval
orientation, but the contact time parameter is `t = x / √2`, so the time tie-breaker is
preserved: smaller contact time corresponds to smaller passage level. -/
theorem jumpRank_contactProcess_eq_passageRank_of_good {w : DLoc} (hground : GoodGroundPath w)
    (hinv : ∀ s : ℝ≥0, (1 + (s : ℝ)) * pitmanExcursion w (inverseTime s) = R s w)
    {t : ℝ≥0} (ht : 0 < t) :
    jumpRank (contactProcess (pitmanExcursion w)) t = passageRank w (passageScale * t) :=
  jumpRank_contactProcess_eq_passageRank hground.toGoodPassagePath
    (contactProcess_pitmanExcursion_eq_canonicalZ hground.toGoodPassagePath hinv) ht

/-- Almost-sure ranking agreement between the frozen contact jumps of `pitmanExcursion w` and
the passage jumps of `w`. -/
theorem ae_jumpRank_contactProcess_eq_passageRank :
    ∀ᵐ w ∂Q, ∀ t : ℝ≥0, 0 < t →
      jumpRank (contactProcess (pitmanExcursion w)) t = passageRank w (passageScale * t) := by
  have hgroundQ : ∀ᵐ w ∂Q, GoodGroundPath w := by
    simpa [Q] using ae_goodGroundPath
  filter_upwards [hgroundQ, ae_goodPassagePath_and_timeInversion] with w hground hw t ht
  exact jumpRank_contactProcess_eq_passageRank_of_good hground hw.2 ht

/-- Almost surely, the frozen `jumpTime` of `contactProcess (pitmanExcursion w)` is the E2
`jumpTime` of `canonicalZ w`. -/
theorem ae_jumpTime_contactProcess_eq_canonicalZ (i : ℕ) :
    ∀ᵐ w ∂Q,
      jumpTime (contactProcess (pitmanExcursion w)) i = jumpTime (canonicalZ w) i := by
  filter_upwards [ae_goodPassagePath_and_timeInversion] with w hw
  rw [contactProcess_pitmanExcursion_eq_canonicalZ hw.1 hw.2]


/-- **Lemma 3.16, identity (W), almost-sure form.** Under `Q`, for every `i`, the frozen
`i`-th jump piece of `pitmanExcursion w` is the child transform of the normalized shape of the
`i`-th ranked jump excursion, with the measurable ground parameters `a_i` and `b_i`. -/
theorem ae_jumpPiece_eq_childTransform :
    ∀ᵐ w ∂Q, ∀ i : ℕ,
      jumpPiece (pitmanExcursion w) i =
        childTransform (childA w i) (childB w i)
          (normalizedShape (rankedExcursion w i)) := by
  have hgroundQ : ∀ᵐ w ∂Q, GoodGroundPath w := by
    simpa [Q] using ae_goodGroundPath
  filter_upwards [hgroundQ, ae_goodPassagePath_and_timeInversion, ae_pitmanExcursion_zero]
    with w hground hgoodinv hf0
  intro i
  exact jumpPiece_eq_childTransform_of_good hground hgoodinv.2 hf0 i


/-- Measurability of a parameterized child transform with measurable parameters on any
measurable space. -/
theorem measurable_childTransform_comp {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : α × C(I, ℝ) => childTransform (a p.1) (b p.1) p.2) := by
  have hpair : Measurable (fun p : α × C(I, ℝ) => (a p.1, b p.1, p.2)) :=
    (ha.comp measurable_fst).prodMk ((hb.comp measurable_fst).prodMk measurable_snd)
  exact measurable_childTransform.comp hpair

/-- Joint measurability in `(i, z, f)` of the parameterized child transform. -/
theorem measurable_childTransform_param :
    Measurable (fun p : (ℕ × ContactCode) × C(I, ℝ) =>
      childTransform (childAOfCode p.1.2 p.1.1) (childBOfCode p.1.2 p.1.1) p.2) :=
  measurable_childTransform_comp measurable_childAOfCode_joint measurable_childBOfCode_joint


/-- Right-associated version of `measurable_childTransform_param`. -/
theorem measurable_childTransform_param_right :
    Measurable (fun p : ℕ × ContactCode × C(I, ℝ) =>
      childTransform (childAOfCode p.2.1 p.1) (childBOfCode p.2.1 p.1) p.2.2) := by
  let e : (ℕ × ContactCode) × C(I, ℝ) ≃ᵐ ℕ × ContactCode × C(I, ℝ) :=
    MeasurableEquiv.prodAssoc
  have h := measurable_childTransform_param.comp e.symm.measurable
  convert h using 1
  ext p
  rfl

end AdditiveCoalescentCoupling.ExcursionContacts
