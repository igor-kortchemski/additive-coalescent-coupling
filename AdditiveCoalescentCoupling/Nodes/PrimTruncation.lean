/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import AdditiveCoalescentCoupling.Nodes.PrimFrontier
public import AdditiveCoalescentCoupling.Nodes.PrimWalkLimit
public import AdditiveCoalescentCoupling.Nodes.PrimClockCount
public import AdditiveCoalescentCoupling.Nodes.PrimDiscoveryLaw
public import AdditiveCoalescentCoupling.Nodes.PrimDiscovery
public import BGW.Fragmentation.BrownianCutDistanceLawAuxCayleyTail
public import BGW.Fragmentation.CayleyCutComparisonAuxErrorCode
public import BGW.Skorokhod.ContinuousEmbedding
public import BGW.Skorokhod.PolishTightness
public import BGW.Probability.SkorokhodRepresentation
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated preceding-mass error for the finite Prim walk (K4)

This module proves the domination estimates needed for Proposition 3.18 (route B, K4 of the
plan): the modulus-of-continuity bound for the rescaled Prim walk, the uniform width bound
through the exponential clock calculation, and the truncation-error statement obtained by
applying the deterministic frontier inequality J5 on a fixed grid, with the uniform clock
discrepancy J4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology unitInterval symmDiff Classical BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance

namespace AdditiveCoalescentCoupling.PrimTruncation

open AdditiveCoalescentCoupling.Prim
open AdditiveCoalescentCoupling.PrimDiscovery
open AdditiveCoalescentCoupling.PrimDiscoveryLaw
open AdditiveCoalescentCoupling.PrimWalkLimit
open AdditiveCoalescentCoupling.PrimClockCount
open BGW
open BGW.Combinatorics
open BGW.Combinatorics.CayleyPairDistance
open BGW.Skorokhod
open BGW.StableTrees
open BGW.StableTrees.DiscreteBridge
open BGW.Fragmentation
open BGW.Fragmentation.CayleyCutCompensatorAuxClock
open BGW.Fragmentation.CayleyCutComparisonAux
open BGW.Fragmentation.CayleyCutComparisonAux.Error

noncomputable section

/-! ### The finite grid oscillation -/

/-- The grid point `k / N` of `[0,1]`. -/
noncomputable def gridTime (N : ℕ) (k : Fin (N + 1)) : I :=
  ⟨(k.1 : ℝ) / (N : ℝ), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · by_cases hN : N = 0
      · simp [hN]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

/-- The oscillation of a Skorokhod path over increments of at most `a` on the `1 / N` grid. -/
noncomputable def gridOsc (N : ℕ) (a : ℝ) (f : D 1 ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (N + 1) × Fin (N + 1) =>
      if |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (N : ℝ) * a then
        |f (gridTime N p.1) - f (gridTime N p.2)|
      else 0)

theorem measurable_gridOsc (N : ℕ) (a : ℝ) : Measurable (gridOsc N a) := by
  unfold gridOsc
  let F : Fin (N + 1) × Fin (N + 1) → D 1 ℝ → ℝ := fun p g =>
    if |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (N : ℝ) * a then
      |g (gridTime N p.1) - g (gridTime N p.2)| else 0
  have h : Measurable ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).sup'
      Finset.univ_nonempty F) := by
    apply Finset.measurable_sup'
    intro p _
    by_cases hh : |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (N : ℝ) * a
    · have hfun : F p = fun g : D 1 ℝ => |g (gridTime N p.1) - g (gridTime N p.2)| := by
        funext g
        simp only [F, ite_eq_left hh]
      rw [hfun]
      exact continuous_abs.measurable.comp
        ((measurable_eval (gridTime N p.1)).sub (measurable_eval (gridTime N p.2)))
    · have hfun : F p = fun _ : D 1 ℝ => (0 : ℝ) := by
        funext g
        simp only [F, ite_eq_right hh]
      rw [hfun]
      exact measurable_const
  have hfun : ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).sup'
      Finset.univ_nonempty F) =
      fun g : D 1 ℝ => (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).sup'
        Finset.univ_nonempty (fun p => F p g) := by
    funext g
    simp only [Finset.sup'_apply]
  rw [hfun] at h
  exact h

theorem gridTime_val (N : ℕ) (k : Fin (N + 1)) :
    (gridTime N k : ℝ) = (k.1 : ℝ) / (N : ℝ) := rfl

theorem primWalkPath_primCounts_gridTime {n : ℕ} (R : RootedTreeClock (V n))
    (k : Fin (Fintype.card (V n) + 1)) :
    primWalkPath n (primCounts R) (gridTime (Fintype.card (V n)) k) =
      (R.primWalk k.1 : ℝ) / Real.sqrt (Fintype.card (V n) : ℝ) := by
  have hcard : Fintype.card (V n) = n + 1 := Fintype.card_fin (n + 1)
  have hk2 := k.2
  have hk : k.1 < n + 2 := by omega
  let k' : Fin (n + 2) := ⟨k.1, hk⟩
  have hc : (Fintype.card (V n) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  have htime : gridTime (Fintype.card (V n)) k = gridTime (n + 1) k' := by
    apply Subtype.ext
    simp only [gridTime, k']
    rw [hc]
  rw [htime, primWalkPath_primCounts]
  have hden : Real.sqrt (Fintype.card (V n) : ℝ) = Real.sqrt (n + 1 : ℕ) := by rw [hcard]
  rw [hden]
  congr 1
  rw [gridTime_val]
  have hN : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hN, Nat.floor_natCast]

theorem walkOsc_eq_gridOsc {n : ℕ} (R : RootedTreeClock (V n)) (a : ℝ) :
    R.walkOsc a = gridOsc (Fintype.card (V n)) a (primWalkPath n (primCounts R)) := by
  unfold RootedTreeClock.walkOsc gridOsc
  congr 1
  funext p
  rw [primWalkPath_primCounts_gridTime R p.1, primWalkPath_primCounts_gridTime R p.2]
  by_cases h : |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card (V n) : ℝ) * a
  · rw [ite_eq_left h, ite_eq_left h]
    rw [show |(R.primWalk p.1.1 : ℝ) / Real.sqrt (Fintype.card (V n) : ℝ) -
        (R.primWalk p.2.1 : ℝ) / Real.sqrt (Fintype.card (V n) : ℝ)|
        = |(R.primWalk p.1.1 : ℝ) - (R.primWalk p.2.1 : ℝ)| /
            Real.sqrt (Fintype.card (V n) : ℝ) by
      rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]]
  · rw [ite_eq_right h, ite_eq_right h]

theorem walkOsc_nonneg' {n : ℕ} (R : RootedTreeClock (V n)) (a : ℝ) : 0 ≤ R.walkOsc a :=
  R.walkOsc_nonneg a

theorem walkOsc_mono {n : ℕ} (R : RootedTreeClock (V n)) {a b : ℝ} (hab : a ≤ b) :
    R.walkOsc a ≤ R.walkOsc b := by
  unfold RootedTreeClock.walkOsc
  apply Finset.sup'_le
  intro p _
  by_cases h : |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card (V n) : ℝ) * a
  · have hb : |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card (V n) : ℝ) * b := by
      have hpos : (0 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by positivity
      exact h.trans (mul_le_mul_of_nonneg_left hab hpos)
    rw [ite_eq_left h]
    refine le_trans ?_ (Finset.le_sup' (f := fun p : Fin (Fintype.card (V n) + 1) ×
      Fin (Fintype.card (V n) + 1) =>
      if |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card (V n) : ℝ) * b then
        |(R.primWalk p.1.1 : ℝ) - (R.primWalk p.2.1 : ℝ)| /
          Real.sqrt (Fintype.card (V n) : ℝ)
      else 0) (Finset.mem_univ p))
    rw [ite_eq_left hb]
  · rw [ite_eq_right h]
    refine le_trans ?_ (Finset.le_sup' (f := fun p : Fin (Fintype.card (V n) + 1) ×
      Fin (Fintype.card (V n) + 1) =>
      if |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (Fintype.card (V n) : ℝ) * b then
        |(R.primWalk p.1.1 : ℝ) - (R.primWalk p.2.1 : ℝ)| /
          Real.sqrt (Fintype.card (V n) : ℝ)
      else 0) (Finset.mem_univ p))
    split_ifs <;> positivity

/-! ### Rational and full oscillation of a Skorokhod path -/

/-- A rational time seen in `[0,1]`. -/
noncomputable def ratTimeQ (q : ℚ) (h : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1) : I :=
  ⟨(q : ℝ), h.1, h.2⟩

/-- A single rational pair contribution to the oscillation. -/
noncomputable def ratTerm (f : D 1 ℝ) (b : ℝ) (q r : ℚ) : ℝ :=
  if h : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      |(q : ℝ) - (r : ℝ)| ≤ b then
    |f (ratTimeQ q ⟨h.1, h.2.1⟩) - f (ratTimeQ r ⟨h.2.2.1, h.2.2.2.1⟩)|
  else 0

/-- The oscillation of a Skorokhod path over rational pairs at distance at most `b`. -/
noncomputable def ratOsc (f : D 1 ℝ) (b : ℝ) : ℝ :=
  ⨆ (q : ℚ) (r : ℚ), ratTerm f b q r

/-- The full oscillation of a Skorokhod path over pairs at distance at most `b`. -/
noncomputable def oscD (f : D 1 ℝ) (b : ℝ) : ℝ :=
  ⨆ (s : I) (t : I),
    if |(s : ℝ) - (t : ℝ)| ≤ b then |f s - f t| else 0

theorem measurable_ratTerm (b : ℝ) (q r : ℚ) :
    Measurable (fun f : D 1 ℝ => ratTerm f b q r) := by
  unfold ratTerm
  by_cases h : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      |(q : ℝ) - (r : ℝ)| ≤ b
  · simp only [dite_eq_left h]
    exact continuous_abs.measurable.comp
      ((measurable_eval (ratTimeQ q ⟨h.1, h.2.1⟩)).sub
        (measurable_eval (ratTimeQ r ⟨h.2.2.1, h.2.2.2.1⟩)))
  · simp only [dite_eq_right h]
    exact measurable_const

theorem measurable_ratOsc (b : ℝ) : Measurable (fun f : D 1 ℝ => ratOsc f b) := by
  unfold ratOsc
  exact Measurable.iSup fun q => Measurable.iSup fun r => measurable_ratTerm b q r

theorem ratOsc_nonneg (f : D 1 ℝ) (b : ℝ) : 0 ≤ ratOsc f b := by
  unfold ratOsc
  refine Real.iSup_nonneg fun q => Real.iSup_nonneg fun r => ?_
  unfold ratTerm
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem oscD_bddAbove (f : D 1 ℝ) (b : ℝ) :
    BddAbove (Set.range fun p : I × I =>
      if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ b then |f p.1 - f p.2| else 0) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨⟨s, t⟩, rfl⟩
  change (if |(s : ℝ) - (t : ℝ)| ≤ b then |f s - f t| else 0) ≤ max C 0
  split_ifs with h
  · have h' := hC s t
    rw [Real.dist_eq] at h'
    exact le_trans h' (le_max_left _ _)
  · exact le_max_right _ _

theorem ratOsc_bddAbove (f : D 1 ℝ) (b : ℝ) :
    BddAbove (Set.range fun p : ℚ × ℚ => ratTerm f b p.1 p.2) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨⟨q, r⟩, rfl⟩
  change ratTerm f b q r ≤ max C 0
  unfold ratTerm
  split_ifs with h
  · have h' := hC (ratTimeQ q ⟨h.1, h.2.1⟩) (ratTimeQ r ⟨h.2.2.1, h.2.2.2.1⟩)
    rw [Real.dist_eq] at h'
    exact le_trans h' (le_max_left _ _)
  · exact le_max_right _ _

theorem oscD_bddAbove_outer (f : D 1 ℝ) (b : ℝ) :
    BddAbove (Set.range fun s : I => ⨆ t : I,
      if |(s : ℝ) - (t : ℝ)| ≤ b then |f s - f t| else 0) := by
  obtain ⟨C, hC⟩ : BddAbove (Set.range fun p : I × I =>
      if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ b then |f p.1 - f p.2| else 0) := oscD_bddAbove f b
  refine ⟨C, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact ciSup_le fun t => hC ⟨(s, t), rfl⟩

theorem oscD_bddAbove_inner (f : D 1 ℝ) (b : ℝ) (s : I) :
    BddAbove (Set.range fun t : I =>
      if |(s : ℝ) - (t : ℝ)| ≤ b then |f s - f t| else 0) := by
  obtain ⟨C, hC⟩ : BddAbove (Set.range fun p : I × I =>
      if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ b then |f p.1 - f p.2| else 0) := oscD_bddAbove f b
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hC ⟨(s, t), rfl⟩

theorem ratOsc_bddAbove_outer (f : D 1 ℝ) (b : ℝ) :
    BddAbove (Set.range fun q : ℚ => ⨆ r : ℚ, ratTerm f b q r) := by
  obtain ⟨C, hC⟩ : BddAbove (Set.range fun p : ℚ × ℚ => ratTerm f b p.1 p.2) :=
    ratOsc_bddAbove f b
  refine ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact ciSup_le fun r => hC ⟨(q, r), rfl⟩

theorem ratOsc_bddAbove_inner (f : D 1 ℝ) (b : ℝ) (q : ℚ) :
    BddAbove (Set.range fun r : ℚ => ratTerm f b q r) := by
  obtain ⟨C, hC⟩ : BddAbove (Set.range fun p : ℚ × ℚ => ratTerm f b p.1 p.2) :=
    ratOsc_bddAbove f b
  refine ⟨C, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact hC ⟨(q, r), rfl⟩

theorem oscD_nonneg (f : D 1 ℝ) (b : ℝ) : 0 ≤ oscD f b := by
  unfold oscD
  refine le_ciSup_of_le (oscD_bddAbove_outer f b) ⟨0, by norm_num⟩ ?_
  refine le_ciSup_of_le (oscD_bddAbove_inner f b ⟨0, by norm_num⟩) ⟨0, by norm_num⟩ ?_
  by_cases hb : 0 ≤ b
  · have h0 : |(((0 : ℝ) - (0 : ℝ)))| ≤ b := by simpa using hb
    simp only [ite_eq_left h0]
    norm_num
  · have h0 : ¬ |(((0 : ℝ) - (0 : ℝ)))| ≤ b := by
      simp only [sub_self, abs_zero]
      exact not_le.mpr (lt_of_not_ge hb)
    simp only [ite_eq_right h0]
    norm_num

theorem abs_sub_le_oscD {f : D 1 ℝ} {s t : I} {b : ℝ}
    (h : |(s : ℝ) - (t : ℝ)| ≤ b) :
    |f s - f t| ≤ oscD f b := by
  unfold oscD
  refine le_trans ?_ (le_ciSup (oscD_bddAbove_outer f b) s)
  refine le_trans ?_ (le_ciSup (oscD_bddAbove_inner f b s) t)
  simp only [ite_eq_left h]
  exact le_rfl

theorem ratTerm_le_oscD (f : D 1 ℝ) (b : ℝ) (q r : ℚ) :
    ratTerm f b q r ≤ oscD f b := by
  unfold ratTerm
  split_ifs with h
  · exact abs_sub_le_oscD h.2.2.2.2
  · exact oscD_nonneg f b

private theorem ratOsc_mono (f : D 1 ℝ) {b c : ℝ} (hbc : b ≤ c) :
    ratOsc f b ≤ ratOsc f c := by
  unfold ratOsc
  refine ciSup_le fun q => ciSup_le fun r => ?_
  by_cases h : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      |(q : ℝ) - (r : ℝ)| ≤ b
  · have hc : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
        |(q : ℝ) - (r : ℝ)| ≤ c := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hbc⟩
    have hle : ratTerm f b q r ≤ ratTerm f c q r := by
      unfold ratTerm
      rw [dite_eq_left h, dite_eq_left hc]
    refine hle.trans ?_
    refine le_trans ?_ (le_ciSup (ratOsc_bddAbove_outer f c) q)
    exact le_ciSup (ratOsc_bddAbove_inner f c q) r
  · change ratTerm f b q r ≤ ratOsc f c
    unfold ratTerm
    rw [dite_eq_right h]
    exact ratOsc_nonneg f c

theorem ratOsc_le_oscD (f : D 1 ℝ) (b : ℝ) : ratOsc f b ≤ oscD f b := by
  unfold ratOsc
  exact ciSup_le fun q => ciSup_le fun r => ratTerm_le_oscD f b q r

theorem le_ratOsc {f : D 1 ℝ} {b : ℝ} {q r : ℚ}
    (h : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      |(q : ℝ) - (r : ℝ)| ≤ b) :
    |f (ratTimeQ q ⟨h.1, h.2.1⟩) - f (ratTimeQ r ⟨h.2.2.1, h.2.2.2.1⟩)| ≤ ratOsc f b := by
  unfold ratOsc
  refine le_trans ?_ (le_ciSup (ratOsc_bddAbove_outer f b) q)
  refine le_trans ?_ (le_ciSup (ratOsc_bddAbove_inner f b q) r)
  unfold ratTerm
  rw [dite_eq_left h]

theorem tendsto_ratOsc_ofContinuous (e : C(I, ℝ)) :
    Tendsto (fun b : ℝ => ratOsc (ofContinuous (T := 1) (E := ℝ) e) b) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ρ, hρ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) (δ / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hρ] with b hb
  have hb0 : 0 < b := hb.1
  have hbρ : b < ρ := hb.2
  have hle : ratOsc (ofContinuous (T := 1) (E := ℝ) e) b ≤ δ / 2 := by
    unfold ratOsc
    refine ciSup_le fun q => ciSup_le fun r => ?_
    unfold ratTerm
    split_ifs with h
    · have hdist : dist (ratTimeQ q ⟨h.1, h.2.1⟩) (ratTimeQ r ⟨h.2.2.1, h.2.2.2.1⟩) < ρ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact lt_of_le_of_lt h.2.2.2.2 hbρ
      have hres := hcont hdist
      rw [Real.dist_eq] at hres
      change |e (ratTimeQ q ⟨h.1, h.2.1⟩) - e (ratTimeQ r ⟨h.2.2.1, h.2.2.2.1⟩)| ≤ δ / 2
      exact hres.le
    · linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ratOsc_nonneg _ b)]
  linarith


theorem exists_rat_pair_lt {s t : ℝ} (hs0 : 0 ≤ s) (ht1 : t ≤ 1) (hst : s < t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      |(q : ℝ) - (r : ℝ)| ≤ t - s ∧ |(q : ℝ) - s| < δ ∧ |(r : ℝ) - t| < δ := by
  have ht0 : 0 < t := lt_of_le_of_lt hs0 hst
  have hs1 : s < 1 := lt_of_lt_of_le hst ht1
  let ε := min δ ((t - s) / 2)
  have hε : 0 < ε := lt_min hδ (by linarith)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεhalf : ε ≤ (t - s) / 2 := min_le_right _ _
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < min 1 (s + ε) from lt_min hs1 (by linarith))
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (t - ε) < t from max_lt ht0 (by linarith))
  have hq0 : 0 ≤ (q : ℝ) := le_trans hs0 hq1.le
  have hqle1 : (q : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
  have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr1)
  have hrle1 : (r : ℝ) ≤ 1 := le_trans hr2.le ht1
  have hqs : |(q : ℝ) - s| < δ := by
    rw [abs_of_pos (sub_pos.mpr hq1)]
    have : (q : ℝ) < s + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
    linarith [hεδ]
  have hrt : |(r : ℝ) - t| < δ := by
    have hrt' : t - (r : ℝ) < ε := by
      have : t - ε < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr1
      linarith
    rw [abs_of_neg (sub_neg.mpr hr2)]
    linarith
  have hqr_lt : (q : ℝ) < (r : ℝ) := by
    have h1 : (q : ℝ) < s + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
    have h2 : t - ε < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr1
    linarith [hεhalf]
  have hqr : |(q : ℝ) - (r : ℝ)| ≤ t - s := by
    rw [abs_of_neg (sub_neg.mpr hqr_lt)]
    have h1 : s < (q : ℝ) := hq1
    have h2 : (r : ℝ) < t := hr2
    linarith
  exact ⟨q, r, hq0, hqle1, hr0, hrle1, hqr, hqs, hrt⟩

theorem oscD_eq_ratOsc_ofContinuous (e : C(I, ℝ)) (b : ℝ) :
    oscD (ofContinuous (T := 1) (E := ℝ) e) b =
      ratOsc (ofContinuous (T := 1) (E := ℝ) e) b := by
  refine le_antisymm ?_ (ratOsc_le_oscD _ b)
  have hlt_case : ∀ {s t : I}, (s : ℝ) < (t : ℝ) →
      |(s : ℝ) - (t : ℝ)| ≤ b →
      |e s - e t| ≤ ratOsc (ofContinuous (T := 1) (E := ℝ) e) b := by
    intro s t hlt hb
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ρ, hρ, hcont⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous e.continuous) (δ / 2) (by positivity)
    let ε := min ρ δ
    have hε : 0 < ε := lt_min hρ hδ
    obtain ⟨q, r, hq0, hq1, hr0, hr1, hqr, hqs, hrt⟩ :=
      exists_rat_pair_lt s.2.1 t.2.2 hlt hε
    have hqsρ : |(q : ℝ) - (s : ℝ)| < ρ := lt_of_lt_of_le hqs (min_le_left _ _)
    have hrtρ : |(r : ℝ) - (t : ℝ)| < ρ := lt_of_lt_of_le hrt (min_le_left _ _)
    have hdist_qs : dist (⟨(q : ℝ), hq0, hq1⟩ : I) s < ρ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact hqsρ
    have hdist_rt : dist (⟨(r : ℝ), hr0, hr1⟩ : I) t < ρ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact hrtρ
    have heqs := hcont hdist_qs
    have hert := hcont hdist_rt
    rw [Real.dist_eq] at heqs hert
    have hts : t - s = |(s : ℝ) - (t : ℝ)| := by
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    have hqr_b : |(q : ℝ) - (r : ℝ)| ≤ b := by
      have := hqr
      rw [← hts] at hb
      linarith
    have hrat := le_ratOsc (f := ofContinuous (T := 1) (E := ℝ) e) (b := b) (q := q) (r := r)
      ⟨hq0, hq1, hr0, hr1, hqr_b⟩
    have hrat' : |e (ratTimeQ q ⟨hq0, hq1⟩) - e (ratTimeQ r ⟨hr0, hr1⟩)| ≤
        ratOsc (ofContinuous (T := 1) (E := ℝ) e) b := by
      simpa [ratTimeQ, ofContinuous] using hrat
    have hqs' : |e s - e (ratTimeQ q ⟨hq0, hq1⟩)| ≤ δ / 2 := by
      simp only [ratTimeQ]
      rw [abs_sub_comm]
      exact heqs.le
    have hrt' : |e (ratTimeQ r ⟨hr0, hr1⟩) - e t| ≤ δ / 2 := by
      simp only [ratTimeQ]
      exact hert.le
    have htri : |e s - e t| ≤ |e s - e (ratTimeQ q ⟨hq0, hq1⟩)| +
        |e (ratTimeQ q ⟨hq0, hq1⟩) - e (ratTimeQ r ⟨hr0, hr1⟩)| +
        |e (ratTimeQ r ⟨hr0, hr1⟩) - e t| := by
      have h := dist_triangle4 (e s) (e (ratTimeQ q ⟨hq0, hq1⟩))
        (e (ratTimeQ r ⟨hr0, hr1⟩)) (e t)
      simpa [Real.dist_eq] using h
    linarith
  unfold oscD
  refine ciSup_le fun s => ciSup_le fun t => ?_
  by_cases hb : |(s : ℝ) - (t : ℝ)| ≤ b
  · rw [ite_eq_left hb]
    change |e s - e t| ≤ ratOsc (ofContinuous (T := 1) (E := ℝ) e) b
    by_cases hst : (s : ℝ) = (t : ℝ)
    · have hst' : s = t := Subtype.ext hst
      rw [hst', sub_self, abs_zero]
      exact ratOsc_nonneg _ b
    · rcases lt_or_gt_of_ne hst with hlt | hgt
      · exact hlt_case hlt hb
      · have hb' : |(t : ℝ) - (s : ℝ)| ≤ b := by rwa [abs_sub_comm]
        have := hlt_case hgt hb'
        simpa [abs_sub_comm] using this
  · rw [ite_eq_right hb]
    exact ratOsc_nonneg _ b

theorem tendsto_oscD_ofContinuous (e : C(I, ℝ)) :
    Tendsto (fun b : ℝ => oscD (ofContinuous (T := 1) (E := ℝ) e) b) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_ratOsc_ofContinuous e).congr' (Eventually.of_forall fun b => ?_)
  exact (oscD_eq_ratOsc_ofContinuous e b).symm

theorem exists_timeChange_dist_lt {f g : D 1 ℝ} {η : ℝ} (_hη : 0 < η) (h : dist f g < η) :
    ∃ tau : TimeChange 1,
      (∀ t : I, |(tau t : ℝ) - t| ≤ η) ∧ (∀ t : I, dist (f t) (g (tau t)) ≤ η) := by
  rw [dist_eq_j1Dist] at h
  obtain ⟨tau, htau⟩ := exists_lt_of_ciInf_lt h
  have hmax : max (⨆ t : I, |(tau t : ℝ) - t|) (⨆ t : I, dist (f t) (g (tau t))) < η := htau
  refine ⟨tau, fun t => ?_, fun t => ?_⟩
  · have h1 : (⨆ t : I, |(tau t : ℝ) - t|) ≤ η :=
      le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmax)
    have hbdd : BddAbove (Set.range fun t : I => |(tau t : ℝ) - t|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      simpa using TimeChange.abs_sub_le tau zero_le_one t
    exact (le_ciSup hbdd t).trans h1
  · have h2 : (⨆ t : I, dist (f t) (g (tau t))) ≤ η :=
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmax)
    exact (le_ciSup (bddAbove_range_dist f g tau) t).trans h2

theorem gridOsc_le_oscD_add {N : ℕ} (hN : 0 < N) {f g : D 1 ℝ} {a η : ℝ}
    (hη : 0 < η) (hdist : dist f g < η) :
    gridOsc N a f ≤ oscD g (a + 2 * η) + 2 * η := by
  obtain ⟨tau, hdisp, hpath⟩ := exists_timeChange_dist_lt hη hdist
  unfold gridOsc
  refine Finset.sup'_le _ _ ?_
  intro p hp
  by_cases hc : |(p.1.1 : ℝ) - (p.2.1 : ℝ)| ≤ (N : ℝ) * a
  · rw [ite_eq_left hc]
    let s : I := tau (gridTime N p.1)
    let t : I := tau (gridTime N p.2)
    have hgrid : |(gridTime N p.1 : ℝ) - (gridTime N p.2 : ℝ)| ≤ a := by
      rw [gridTime_val, gridTime_val]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [show (p.1.1 : ℝ) / (N : ℝ) - (p.2.1 : ℝ) / (N : ℝ) =
          ((p.1.1 : ℝ) - (p.2.1 : ℝ)) / (N : ℝ) by ring]
      rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
      simpa [mul_comm] using hc
    have hst : |(s : ℝ) - (t : ℝ)| ≤ a + 2 * η := by
      have hd1 : |(s : ℝ) - (gridTime N p.1 : ℝ)| ≤ η := by
        simpa [s] using hdisp (gridTime N p.1)
      have hd2 : |(gridTime N p.2 : ℝ) - (t : ℝ)| ≤ η := by
        have := hdisp (gridTime N p.2)
        rw [abs_sub_comm] at this
        simpa [t] using this
      have htri : |(s : ℝ) - (t : ℝ)| ≤
          |(s : ℝ) - (gridTime N p.1 : ℝ)| +
          |(gridTime N p.1 : ℝ) - (gridTime N p.2 : ℝ)| +
          |(gridTime N p.2 : ℝ) - (t : ℝ)| := by
        have h := dist_triangle4 (s : ℝ) (gridTime N p.1 : ℝ)
          (gridTime N p.2 : ℝ) (t : ℝ)
        simpa [Real.dist_eq] using h
      linarith
    have hgst : |g s - g t| ≤ oscD g (a + 2 * η) := abs_sub_le_oscD hst
    have hf1 : |f (gridTime N p.1) - g s| ≤ η := by
      have := hpath (gridTime N p.1)
      rwa [Real.dist_eq] at this
    have hf2 : |g t - f (gridTime N p.2)| ≤ η := by
      have := hpath (gridTime N p.2)
      rw [Real.dist_eq] at this
      rwa [abs_sub_comm]
    have htri : |f (gridTime N p.1) - f (gridTime N p.2)| ≤
        |f (gridTime N p.1) - g s| + |g s - g t| + |g t - f (gridTime N p.2)| := by
      have h := dist_triangle4 (f (gridTime N p.1)) (g s) (g t) (f (gridTime N p.2))
      simpa [Real.dist_eq] using h
    linarith
  · rw [ite_eq_right hc]
    exact le_trans (by norm_num) (add_nonneg (oscD_nonneg g _) (by linarith))


/-! ### The combinatorial bridge: threshold components and graph distance -/

private noncomputable def defaultRootedClock {n : ℕ} (T : LabelledTree (n + 1)) :
    RootedTreeClock (V n) :=
  rootedTreeClockGood T (defaultClock n) (defaultClock_pos n) (defaultClock_injective n)

private theorem dist_treeParent_add_one {n : ℕ} (T : LabelledTree (n + 1)) {v : V n}
    (hv : v ≠ root n) :
    T.1.dist (root n) (treeParent T v) + 1 = T.1.dist (root n) v := by
  unfold treeParent
  rw [ite_eq_right hv]
  let p := (CayleyCutComparisonAux.treePath T.2 (root n) v).val
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
  have hmem := (CayleyCutComparisonAux.mem_treePathEdges_iff T.2 (a := root n) (b := v)
    (u := p.penultimate) (v := v)).mp (SimpleGraph.Walk.mk_penultimate_end_mem_edges hnil)
  have h1 := hmem.2.1
  have h2 : T.1.dist p.penultimate v = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.Walk.adj_penultimate hnil)
  rw [h2] at h1
  exact h1

private theorem eq_treeParent_of_adj_of_dist {n : ℕ} (T : LabelledTree (n + 1)) {a z : V n}
    (hadj : T.1.Adj z a) (hdist : T.1.dist (root n) z + 1 = T.1.dist (root n) a) :
    treeParent T a = z := by
  have ha : a ≠ root n := by
    intro h
    rw [h, SimpleGraph.dist_self] at hdist
    omega
  let p := (CayleyCutComparisonAux.treePath T.2 (root n) z).val
  have hp_len : p.length = T.1.dist (root n) z :=
    BrownianCutDistanceLaw.path_length_eq_dist T.2 p
      (CayleyCutComparisonAux.treePath T.2 (root n) z).property
  let q := p.concat hadj
  have hq_len : q.length = T.1.dist (root n) a := by
    rw [SimpleGraph.Walk.length_concat, hp_len, hdist]
  have hq_path : q.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist q hq_len
  have heq : q = (CayleyCutComparisonAux.treePath T.2 (root n) a).val :=
    (T.2.existsUnique_path (root n) a).unique hq_path
      (CayleyCutComparisonAux.treePath T.2 (root n) a).property
  have hpen : q.penultimate = (CayleyCutComparisonAux.treePath T.2 (root n) a).val.penultimate :=
    congrArg SimpleGraph.Walk.penultimate heq
  rw [SimpleGraph.Walk.penultimate_concat] at hpen
  unfold treeParent
  rw [ite_eq_right ha]
  exact hpen.symm

private theorem parent_eq_or_eq_parent {n : ℕ} (T : LabelledTree (n + 1)) {a b : V n}
    (hab : T.1.Adj a b) :
    treeParent T a = b ∨ treeParent T b = a := by
  rcases T.2.dist_eq_dist_add_one_of_adj (root n) hab with h | h
  · left
    exact eq_treeParent_of_adj_of_dist T hab.symm h.symm
  · right
    exact eq_treeParent_of_adj_of_dist T hab h.symm

private noncomputable def rootedEdgeOf {n : ℕ} (T : LabelledTree (n + 1)) (v : V n) :
    Sym2 (V n) :=
  if hv : v = root n then s(root n, root n)
  else (CayleyCutComparisonAux.rootedEdgeEquiv T.2 (root n) ⟨v, hv⟩).val

private theorem rootedEdgeOf_injective {n : ℕ} (T : LabelledTree (n + 1)) :
    Function.Injective (rootedEdgeOf T) := by
  intro u v huv
  by_cases hu : u = root n <;> by_cases hv : v = root n
  · exact hu.trans hv.symm
  · exfalso
    unfold rootedEdgeOf at huv
    rw [dite_eq_left hu, dite_eq_right hv, CayleyCutComparisonAux.rootedEdgeEquiv_val] at huv
    rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv h2.symm
    · exact hv h1.symm
  · exfalso
    unfold rootedEdgeOf at huv
    rw [dite_eq_right hu, dite_eq_left hv, CayleyCutComparisonAux.rootedEdgeEquiv_val] at huv
    rcases Sym2.eq_iff.mp huv with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hu h2
    · exact hu h2
  · unfold rootedEdgeOf at huv
    rw [dite_eq_right hu, dite_eq_right hv, CayleyCutComparisonAux.rootedEdgeEquiv_val,
      CayleyCutComparisonAux.rootedEdgeEquiv_val] at huv
    change s((CayleyCutComparisonAux.treePath T.2 (root n) u).val.penultimate, u) =
      s((CayleyCutComparisonAux.treePath T.2 (root n) v).val.penultimate, v) at huv
    have hpu : (CayleyCutComparisonAux.treePath T.2 (root n) u).val.penultimate =
        treeParent T u := by simp [treeParent, hu]
    have hpv : (CayleyCutComparisonAux.treePath T.2 (root n) v).val.penultimate =
        treeParent T v := by simp [treeParent, hv]
    rw [hpu, hpv] at huv
    change s(treeParent T u, u) = s(treeParent T v, v) at huv
    rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exfalso
      let R := defaultRootedClock T
      have hdu : R.depth (R.parent u) + 1 = R.depth u := R.depth_parent_add_one hu
      have hdv : R.depth (R.parent v) + 1 = R.depth v := R.depth_parent_add_one hv
      change R.depth (treeParent T u) + 1 = R.depth u at hdu
      change R.depth (treeParent T v) + 1 = R.depth v at hdv
      rw [h1] at hdu
      rw [← h2] at hdv
      omega

private theorem card_symmDiff_pathEdges {n : ℕ} (T : LabelledTree (n + 1)) (x y : V n) :
    ((defaultRootedClock T).pathEdges x ∆ (defaultRootedClock T).pathEdges y).card =
      T.1.dist x y := by
  let R := defaultRootedClock T
  let eOf := rootedEdgeOf T
  let code : V n → Finset (Sym2 (V n)) := fun a => (R.pathEdges a).image eOf
  have heOf_inj : Function.Injective eOf := rootedEdgeOf_injective T
  have hroot : R.root = root n := rfl
  have hparent : R.parent = treeParent T := rfl
  have hstep : ∀ {a b : V n}, T.1.Adj a b → code a ∆ code b = {s(a, b)} := by
    intro a b hab
    have hpar := parent_eq_or_eq_parent T hab
    rcases hpar with hpa | hpb
    · have ha : a ≠ root n := by
        intro h
        rw [h, treeParent_root] at hpa
        exact hab.ne (h.trans hpa)
      have hpa' : R.parent a = b := hpa
      have hset : R.pathEdges a = insert a (R.pathEdges b) := by
        rw [R.pathEdges_parent (v := a) (by rw [hroot]; exact ha), hpa']
      have hnot : a ∉ R.pathEdges b := by
        have := R.self_notMem_pathEdges_parent (v := a) (by rw [hroot]; exact ha)
        rwa [hpa'] at this
      have hdiff : R.pathEdges a ∆ R.pathEdges b = {a} := by
        ext v
        rw [Finset.mem_symmDiff, Finset.mem_singleton, hset]
        constructor
        · rintro (⟨hv, hnv⟩ | ⟨hvb, hna⟩)
          · rcases Finset.mem_insert.mp hv with rfl | hmem
            · rfl
            · exact absurd hmem hnv
          · exact absurd hvb (fun h => hna (Finset.mem_insert_of_mem h))
        · intro hva
          rw [hva]
          exact Or.inl ⟨Finset.mem_insert_self a _, hnot⟩
      have he : eOf a = s(a, b) := by
        unfold eOf rootedEdgeOf
        rw [dite_eq_right ha, CayleyCutComparisonAux.rootedEdgeEquiv_val]
        simp only [Subtype.coe_mk]
        have hpu : (CayleyCutComparisonAux.treePath T.2 (root n) a).val.penultimate =
            treeParent T a := by simp [treeParent, ha]
        rw [hpu]
        change s(treeParent T a, a) = s(a, b)
        rw [hpa, Sym2.eq_swap]
      calc code a ∆ code b
          = (R.pathEdges a).image eOf ∆ (R.pathEdges b).image eOf := rfl
        _ = (R.pathEdges a ∆ R.pathEdges b).image eOf := by
              rw [Finset.image_symmDiff _ _ heOf_inj]
        _ = {eOf a} := by rw [hdiff, Finset.image_singleton]
        _ = {s(a, b)} := by rw [he]
    · have hb : b ≠ root n := by
        intro h
        rw [h, treeParent_root] at hpb
        exact hab.ne (hpb.symm.trans h.symm)
      have hpb' : R.parent b = a := hpb
      have hset : R.pathEdges b = insert b (R.pathEdges a) := by
        rw [R.pathEdges_parent (v := b) (by rw [hroot]; exact hb), hpb']
      have hnot : b ∉ R.pathEdges a := by
        have := R.self_notMem_pathEdges_parent (v := b) (by rw [hroot]; exact hb)
        rwa [hpb'] at this
      have hdiff : R.pathEdges a ∆ R.pathEdges b = {b} := by
        ext v
        rw [Finset.mem_symmDiff, Finset.mem_singleton, hset]
        constructor
        · rintro (⟨hva, hnb⟩ | ⟨hvb, hna⟩)
          · exact absurd hva (fun h => hnb (Finset.mem_insert_of_mem h))
          · rcases Finset.mem_insert.mp hvb with rfl | hmem
            · rfl
            · exact absurd hmem hna
        · intro hvb
          rw [hvb]
          exact Or.inr ⟨Finset.mem_insert_self b _, hnot⟩
      have he : eOf b = s(a, b) := by
        unfold eOf rootedEdgeOf
        rw [dite_eq_right hb, CayleyCutComparisonAux.rootedEdgeEquiv_val]
        simp only [Subtype.coe_mk]
        have hpu : (CayleyCutComparisonAux.treePath T.2 (root n) b).val.penultimate =
            treeParent T b := by simp [treeParent, hb]
        rw [hpu]
        change s(treeParent T b, b) = s(a, b)
        rw [hpb, Sym2.eq_swap]
      calc code a ∆ code b
          = (R.pathEdges a).image eOf ∆ (R.pathEdges b).image eOf := rfl
        _ = (R.pathEdges a ∆ R.pathEdges b).image eOf := by
              rw [Finset.image_symmDiff _ _ heOf_inj]
        _ = {eOf b} := by rw [hdiff, Finset.image_singleton]
        _ = {s(a, b)} := by rw [he]
  let C : RootCode T.1 T.1 (root n) :=
    { code := code
      root := by
        change (R.pathEdges (root n)).image eOf = ∅
        rw [show root n = R.root from hroot.symm, R.pathEdges_root, Finset.image_empty]
      support := by
        intro a e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
        rw [R.mem_pathEdges_iff] at hv
        have hv' : v ≠ root n := by simpa [hroot] using hv.1
        unfold eOf rootedEdgeOf
        rw [dite_eq_right hv']
        exact (CayleyCutComparisonAux.rootedEdgeEquiv T.2 (root n) ⟨v, hv'⟩).2
      step := fun {a b} hab => ⟨s(a, b), hstep hab⟩
      unique := by
        intro a b c d e hab hcd he hf
        rw [hstep hab] at he
        rw [hstep hcd] at hf
        rw [Finset.mem_singleton] at he hf
        exact he.symm.trans hf }
  have hdist := C.card_eq_dist (T.2.connected x y)
  change (code x ∆ code y).card = T.1.dist x y at hdist
  have hdiff : code x ∆ code y =
      (R.pathEdges x ∆ R.pathEdges y).image eOf := by
    change (R.pathEdges x).image eOf ∆ (R.pathEdges y).image eOf = _
    rw [← Finset.image_symmDiff _ _ heOf_inj]
  rw [hdiff, Finset.card_image_of_injective _ heOf_inj] at hdist
  exact hdist


/-! ### The exponential width bound -/

private theorem clockLaw_Good_eq_one (n : ℕ) :
    clockLaw (E := E n) (clockRate n) (Good n) = 1 := by
  have hae : ∀ᵐ τ ∂(clockLaw (E := E n) (clockRate n)), τ ∈ Good n := by
    filter_upwards [BGW.Fragmentation.CayleyCutCompensatorAuxClock.ae_clock_pos
        (E := E n) (clockRate_pos n),
      BGW.Fragmentation.CayleyCutCompensatorAuxClock.ae_clock_injective
        (E := E n) (clockRate_pos n)] with τ hpos hinj
    exact ⟨hpos, hinj⟩
  have hcompl : clockLaw (E := E n) (clockRate n) (Good n)ᶜ = 0 := ae_iff.mp hae
  have hle : (1 : ℝ≥0∞) ≤ clockLaw (E := E n) (clockRate n) (Good n) := by
    have h := measure_compl (μ := clockLaw (E := E n) (clockRate n)) (s := Good n)
      (measurableSet_Good (n := n)) (measure_ne_top _ _)
    rw [hcompl, measure_univ] at h
    exact tsub_eq_zero_iff_le.mp h.symm
  exact le_antisymm (by
    have h := measure_mono (μ := clockLaw (E := E n) (clockRate n)) (subset_univ (Good n))
    simpa using h) hle

private theorem measure_pi_Ioi_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate H : ℝ} (hrate : 0 < rate) (hH : 0 ≤ H) (S : Finset ι) :
    (Measure.pi (fun _ : ι => expMeasure rate)) {τ : ι → ℝ | ∀ e ∈ S, H < τ e} =
      ENNReal.ofReal (Real.exp (-(rate * H)) ^ S.card) := by
  let _ : ∀ _ : ι, IsProbabilityMeasure (expMeasure rate) :=
    fun _ => isProbabilityMeasure_expMeasure hrate
  have hset : {τ : ι → ℝ | ∀ e ∈ S, H < τ e} = (S : Set ι).pi (fun _ => Ioi H) := by
    ext τ
    simp [Set.mem_pi]
  have hp := @Measure.pi_pi_finset ι (fun _ => ℝ) _ _ (fun _ => expMeasure rate)
    (fun _ => isProbabilityMeasure_expMeasure hrate) (fun _ => Ioi H) S
  rw [hset, hp]
  simp only [BGW.Probability.expMeasure_Ioi_of_nonneg hrate hH, Finset.prod_const]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

private theorem measure_thresholdReach_clockLaw {n : ℕ} (T : LabelledTree (n + 1))
    (ord : ChildOrders T) (x y : V n) {H : ℝ} (hH : 0 ≤ H) :
    (clockLaw (E := E n) (clockRate n)).real
        {τ | (rootedTreeClockAt ⟨T, ord⟩ τ).ThresholdReach H x y} =
      Real.exp (-(H * ((T.1.dist x y : ℝ) * clockRate n))) := by
  let rate := clockRate n
  have hrate : 0 < rate := clockRate_pos n
  let R0 := defaultRootedClock T
  let S : Finset (V n) := R0.pathEdges x ∆ R0.pathEdges y
  have hne_root : ∀ v ∈ S, v ≠ root n := by
    intro v hv
    rw [Finset.mem_symmDiff] at hv
    rcases hv with ⟨hvx, _⟩ | ⟨hvy, _⟩
    · exact (R0.mem_pathEdges_iff.mp hvx).1
    · exact (R0.mem_pathEdges_iff.mp hvy).1
  let Q : Finset (E n) := S.attach.image (fun v => (⟨v.1, hne_root v.1 v.2⟩ : E n))
  have hQcard : Q.card = S.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro v w hvw
      apply Subtype.ext
      simpa using congrArg (fun e : E n => (e : V n)) hvw
  have hae : ∀ᵐ τ ∂(clockLaw (E := E n) rate), τ ∈ Good n := by
    have hG := clockLaw_Good_eq_one n
    have hcompl : clockLaw (E := E n) rate (Good n)ᶜ = 0 := by
      rw [measure_compl (measurableSet_Good (n := n)) (measure_ne_top _ _), hG, measure_univ]
      simp
    rw [ae_iff]
    exact hcompl
  have hev : ∀ τ, τ ∈ Good n →
      ((rootedTreeClockAt ⟨T, ord⟩ τ).ThresholdReach H x y ↔ ∀ e ∈ Q, H < τ e) := by
    intro τ hτ
    have hR : rootedTreeClockAt ⟨T, ord⟩ τ =
        rootedTreeClockGood T τ hτ.1 hτ.2 := by
      unfold rootedTreeClockAt
      rw [dite_eq_left hτ]
    have hpath : (rootedTreeClockGood T τ hτ.1 hτ.2).pathEdges = R0.pathEdges := by
      funext v
      rfl
    rw [hR]
    constructor
    · intro h e he
      rcases Finset.mem_image.mp he with ⟨v, hvQ, rfl⟩
      have hvS : v.1 ∈ S := v.2
      have hne := hne_root v.1 hvS
      have hmem : v.1 ∈ (rootedTreeClockGood T τ hτ.1 hτ.2).pathEdges x ∆
          (rootedTreeClockGood T τ hτ.1 hτ.2).pathEdges y := by
        rw [hpath]
        exact hvS
      have hclk := h v.1 hmem
      simpa [rootedTreeClockGood, treeRootedClock, primClockExtension, hne] using hclk
    · intro h v hv
      have hvS : v ∈ S := by
        simpa [S, hpath] using hv
      have hne := hne_root v hvS
      have hmemQ : (⟨v, hne⟩ : E n) ∈ Q := by
        refine Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_attach _ _, ?_⟩
        apply Subtype.ext
        rfl
      have hclk := h ⟨v, hne⟩ hmemQ
      simpa [rootedTreeClockGood, treeRootedClock, primClockExtension, hne] using hclk
  have hreal : (clockLaw (E := E n) rate).real
        {τ | (rootedTreeClockAt ⟨T, ord⟩ τ).ThresholdReach H x y} =
      (clockLaw (E := E n) rate).real {τ | ∀ e ∈ Q, H < τ e} := by
    apply measureReal_congr
    filter_upwards [hae] with τ hτ
    exact propext (hev τ hτ)
  rw [hreal]
  have hmeas := measure_pi_Ioi_finset (ι := E n) (rate := rate) (H := H) hrate hH Q
  change (Measure.pi (fun _ : E n => expMeasure rate)).real
    {τ : E n → ℝ | ∀ e ∈ Q, H < τ e} = _
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (by positivity)]
  have hQcardR : (Q.card : ℝ) = (T.1.dist x y : ℝ) := by
    rw [hQcard]
    exact_mod_cast card_symmDiff_pathEdges T x y
  rw [← Real.exp_nat_mul, hQcardR]
  congr 1
  ring


/-! ### Laws and width expectations -/

/-- The source law of a uniform Cayley tree with child orders and independent exponential
clocks of rate `1 / √(n + 1)` on the nonroot labels. -/
noncomputable def sourceLaw (n : ℕ) :
    Measure ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) :=
  (treeChildOrderLaw n).prod (clockLaw (E := E n) (clockRate n))

/-- The uniform law on the vertex set `V n`. -/
noncomputable def vertexLaw (n : ℕ) : Measure (V n) :=
  Measure.uniformOfFinset Finset.univ

/-- The source law extended by an independent uniform vertex. -/
noncomputable def jointLaw (n : ℕ) :
    Measure (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) :=
  (sourceLaw n).prod (vertexLaw n)

instance primTruncationSourceIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (sourceLaw n) := by
  unfold sourceLaw
  infer_instance

instance primTruncationVertexIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (vertexLaw n) := by
  refine ⟨?_⟩
  unfold vertexLaw
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)

instance primTruncationJointIsProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (jointLaw n) := by
  unfold jointLaw
  infer_instance

private theorem map_fst_treeChildOrderLaw (n : ℕ) :
    (treeChildOrderLaw n).map (fun x : Σ T : LabelledTree (n + 1), ChildOrders T => x.1) =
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

private theorem rootedTreeClockAt_snd_irrel {n : ℕ} (T : LabelledTree (n + 1))
    (ord₁ ord₂ : ChildOrders T) (τ : E n → ℝ) :
    rootedTreeClockAt ⟨T, ord₁⟩ τ = rootedTreeClockAt ⟨T, ord₂⟩ τ := rfl

private theorem measurableSet_thresholdReach_clockAt {n : ℕ} (T : LabelledTree (n + 1))
    (ord : ChildOrders T) (x y : V n) (H : ℝ) :
    MeasurableSet {τ : E n → ℝ | (rootedTreeClockAt ⟨T, ord⟩ τ).ThresholdReach H x y} := by
  classical
  let R0 := defaultRootedClock T
  let S : Finset (V n) := R0.pathEdges x ∆ R0.pathEdges y
  have hgood_meas : MeasurableSet {τ : E n → ℝ | ∀ e ∈ S, H < primClockExtension τ e} := by
    have hset : {τ : E n → ℝ | ∀ e ∈ S, H < primClockExtension τ e} =
        ⋂ e : S, {τ : E n → ℝ | H < primClockExtension τ e.1} := by
      ext τ; simp
    rw [hset]
    refine MeasurableSet.iInter fun e => ?_
    unfold primClockExtension
    by_cases he : e.1 = root n
    · simp only [dite_eq_left he]
      exact measurableSet_lt measurable_const
        ((Finset.measurable_sum _ fun e' _ => measurable_pi_apply e').add measurable_const)
    · simp only [dite_eq_right he]
      exact measurableSet_lt measurable_const (measurable_pi_apply (⟨e.1, he⟩ : E n))
  have hdef_meas : MeasurableSet {τ : E n → ℝ | (R0).ThresholdReach H x y} := by
    by_cases h : (R0).ThresholdReach H x y
    · have : {τ : E n → ℝ | (R0).ThresholdReach H x y} = Set.univ := by ext τ; simp [h]
      rw [this]
      exact MeasurableSet.univ
    · have : {τ : E n → ℝ | (R0).ThresholdReach H x y} = ∅ := by ext τ; simp [h]
      rw [this]
      exact MeasurableSet.empty
  have hEq : {τ : E n → ℝ | (rootedTreeClockAt ⟨T, ord⟩ τ).ThresholdReach H x y} =
      (Good n ∩ {τ | ∀ e ∈ S, H < primClockExtension τ e}) ∪
        ((Good n)ᶜ ∩ {τ | (R0).ThresholdReach H x y}) := by
    ext τ
    by_cases hτ : τ ∈ Good n
    · have hR : rootedTreeClockAt ⟨T, ord⟩ τ = rootedTreeClockGood T τ hτ.1 hτ.2 := by
        unfold rootedTreeClockAt
        rw [dite_eq_left hτ]
      have hpath : (rootedTreeClockGood T τ hτ.1 hτ.2).pathEdges = R0.pathEdges := by
        funext v; rfl
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hτ,
        true_and, not_true_eq_false, false_and, or_false]
      rw [hR, RootedTreeClock.ThresholdReach, hpath]
      rfl
    · have hR : rootedTreeClockAt ⟨T, ord⟩ τ = R0 := by
        unfold rootedTreeClockAt
        rw [dite_eq_right hτ]
        rfl
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hτ,
        false_and, not_false_eq_true, true_and, false_or]
      rw [hR]
  rw [hEq]
  exact (measurableSet_Good (n := n) |>.inter hgood_meas) |>.union
    ((measurableSet_Good (n := n)).compl.inter hdef_meas)

private theorem integral_thresholdReach_source {n : ℕ} (u v : V n) {H : ℝ} (hH : 0 ≤ H) :
    ∫ z, (if (rootedTreeClockAt z.1 z.2).ThresholdReach H u v then (1:ℝ) else 0)
        ∂(sourceLaw n) =
      ∫ tree, Real.exp (-(H * ((tree.1.dist u v : ℝ) * clockRate n)))
        ∂(uniformCayleyLaw (n + 1)) := by
  classical
  let ord0 : (T : LabelledTree (n + 1)) → ChildOrders T := fun T =>
    Classical.choice (nonempty_childOrders T)
  let G : LabelledTree (n + 1) → ℝ := fun T =>
    ∫ τ, (if (rootedTreeClockAt ⟨T, ord0 T⟩ τ).ThresholdReach H u v then (1:ℝ) else 0)
      ∂(clockLaw (E := E n) (clockRate n))
  have hG : ∀ T, G T = Real.exp (-(H * ((T.1.dist u v : ℝ) * clockRate n))) := by
    intro T
    have hmeas := measurableSet_thresholdReach_clockAt T (ord0 T) u v H
    have hif : (fun τ : E n → ℝ =>
        if (rootedTreeClockAt ⟨T, ord0 T⟩ τ).ThresholdReach H u v then (1:ℝ) else 0) =
        {τ : E n → ℝ | (rootedTreeClockAt ⟨T, ord0 T⟩ τ).ThresholdReach H u v}.indicator
          (fun _ : E n → ℝ => (1 : ℝ)) := by
      ext τ
      simp [Set.indicator]
    dsimp [G]
    rw [hif]
    have h := integral_indicator_one (μ := clockLaw (E := E n) (clockRate n)) hmeas
    calc ∫ x : E n → ℝ,
          {τ : E n → ℝ | (rootedTreeClockAt ⟨T, ord0 T⟩ τ).ThresholdReach H u v}.indicator
            (fun _ => (1 : ℝ)) x ∂(clockLaw (E := E n) (clockRate n))
        = (clockLaw (E := E n) (clockRate n)).real
            {τ : E n → ℝ | (rootedTreeClockAt ⟨T, ord0 T⟩ τ).ThresholdReach H u v} := by
          simpa [Set.indicator] using h
      _ = Real.exp (-(H * ((T.1.dist u v : ℝ) * clockRate n))) :=
          measure_thresholdReach_clockLaw T (ord0 T) u v hH
  have hmeasSet : MeasurableSet {z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) |
      (rootedTreeClockAt z.1 z.2).ThresholdReach H u v} := by
    have hEq : {z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) |
        (rootedTreeClockAt z.1 z.2).ThresholdReach H u v} =
        ⋃ x : Σ T : LabelledTree (n + 1), ChildOrders T, {x} ×ˢ
          {τ : E n → ℝ | (rootedTreeClockAt x τ).ThresholdReach H u v} := by
      ext z
      simp
    rw [hEq]
    refine MeasurableSet.iUnion fun x => ?_
    exact (measurableSet_singleton x).prod
      (measurableSet_thresholdReach_clockAt x.1 x.2 u v H)
  have hInt : Integrable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      if (rootedTreeClockAt z.1 z.2).ThresholdReach H u v then (1:ℝ) else 0) (sourceLaw n) := by
    have hind : (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
        if (rootedTreeClockAt z.1 z.2).ThresholdReach H u v then (1:ℝ) else 0) =
        {z | (rootedTreeClockAt z.1 z.2).ThresholdReach H u v}.indicator (fun _ => (1 : ℝ)) := by
      ext z
      simp [Set.indicator]
    rw [hind]
    exact (integrable_const (μ := sourceLaw n) (1 : ℝ)).indicator hmeasSet
  rw [sourceLaw, integral_prod _ hInt]
  have hinner : ∀ x : Σ T : LabelledTree (n + 1), ChildOrders T,
      ∫ τ, (if (rootedTreeClockAt x τ).ThresholdReach H u v then (1:ℝ) else 0)
        ∂(clockLaw (E := E n) (clockRate n)) = G x.1 := by
    rintro ⟨T, ord⟩
    dsimp [G]
    rfl
  simp_rw [hinner, hG]
  let g : LabelledTree (n + 1) → ℝ := fun T =>
    Real.exp (-(H * ((T.1.dist u v : ℝ) * clockRate n)))
  have hg : Measurable g := measurable_of_countable _
  change ∫ x : Σ T : LabelledTree (n + 1), ChildOrders T, g x.1 ∂(treeChildOrderLaw n) = _
  rw [← integral_map (φ := Sigma.fst) (f := g) Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable]
  rw [map_fst_treeChildOrderLaw]


private theorem card_thresholdComponent_eq_sum {n : ℕ} (R : RootedTreeClock (V n)) (H : ℝ)
    (x : V n) :
    ((R.thresholdComponent H x).card : ℝ) =
      ∑ y : V n, if R.ThresholdReach H x y then (1 : ℝ) else 0 := by
  classical
  unfold RootedTreeClock.thresholdComponent
  have hcard : ((Finset.univ.filter (fun y : V n => R.ThresholdReach H x y)).card : ℝ) =
      ∑ y ∈ Finset.univ.filter (fun y : V n => R.ThresholdReach H x y), (1 : ℝ) := by
    simp
  rw [hcard, Finset.sum_filter]

private theorem integral_vertexLaw {n : ℕ} (f : V n → ℝ) :
    ∫ x, f x ∂(vertexLaw n) = (∑ x : V n, f x) / (n + 1 : ℝ) := by
  classical
  unfold vertexLaw
  rw [Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]
    push_cast
    ring
  · intro x _
    exact (integrable_dirac (f := f) (a := x) (by simp)).smul_measure (by simp)

private theorem measurableSet_joint_thresholdReach {n : ℕ} (H : ℝ) (y : V n) :
    MeasurableSet {p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n |
      (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y} := by
  classical
  let Ω := (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)
  have hproj1 : Measurable (fun p : Ω × V n => p.1.1) := by
    exact measurable_fst.comp measurable_fst
  have hproj2 : Measurable (fun p : Ω × V n => p.1.2) := by
    exact measurable_snd.comp measurable_fst
  have hprojV : Measurable (fun p : Ω × V n => p.2) := measurable_snd
  have hEq : {p : Ω × V n | (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y} =
      ⋃ x : Σ T : LabelledTree (n + 1), ChildOrders T, ⋃ u : V n,
        {p : Ω × V n | p.1.1 = x ∧ p.2 = u ∧
          (rootedTreeClockAt x p.1.2).ThresholdReach H u y} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      exact ⟨p.1.1, p.2, rfl, rfl, hp⟩
    · rintro ⟨x, u, hx, hu, hp⟩
      rw [hx, hu]
      exact hp
  rw [hEq]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun u => ?_
  exact (hproj1 (measurableSet_singleton x)).inter
    ((hprojV (measurableSet_singleton u)).inter
      ((measurableSet_thresholdReach_clockAt x.1 x.2 u y H).preimage hproj2))

private theorem integral_joint_clocks {n : ℕ} {H : ℝ} (hH : 0 ≤ H) (y : V n) :
    ∫ p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n,
        (if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0)
          ∂(jointLaw n) =
      (1 / (n + 1 : ℝ)) * ∑ x : V n,
        ∫ tree, Real.exp (-(H * ((tree.1.dist x y : ℝ) * clockRate n)))
          ∂(uniformCayleyLaw (n + 1)) := by
  classical
  let Ω := (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)
  let f : Ω × V n → ℝ := fun p =>
    if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0
  have hmeas : MeasurableSet {p : Ω × V n |
      (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y} :=
    measurableSet_joint_thresholdReach H y
  have hint : Integrable f (jointLaw n) := by
    have hf : f = {p : Ω × V n |
        (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y}.indicator
        (1 : Ω × V n → ℝ) := by
      ext p
      simp [f, Set.indicator]
    rw [hf]
    exact (integrable_const (μ := jointLaw n) (1 : ℝ)).indicator hmeas
  have hrewrite : ∫ p, f p ∂(jointLaw n) =
      ∫ u : V n, ∫ z : Ω, f (z, u) ∂(sourceLaw n) ∂(vertexLaw n) := by
    rw [jointLaw]
    exact integral_prod_symm f hint
  rw [hrewrite]
  have hpoint : ∀ u : V n,
      ∫ z : Ω, f (z, u) ∂(sourceLaw n) =
        ∫ tree, Real.exp (-(H * ((tree.1.dist u y : ℝ) * clockRate n)))
          ∂(uniformCayleyLaw (n + 1)) := by
    intro u
    exact integral_thresholdReach_source u y hH
  simp_rw [hpoint]
  rw [integral_vertexLaw]
  simp only [Finset.sum_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring


private theorem sepFunctional_eq {n : ℕ} (H : ℝ) (x y : V n) (tree : LabelledTree (n + 1)) :
    cayleySeparationFunctional H x y tree =
      Real.exp (-(H * ((tree.1.dist x y : ℝ) * clockRate n))) := by
  unfold cayleySeparationFunctional scaledCayleyDistance clockRate
  congr 1
  rw [div_eq_mul_inv]
  push_cast
  ring

theorem integral_card_thresholdComponent_le {n : ℕ} {H δ : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ) :
    ∫ p, (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) / (n + 1 : ℝ)
      ∂(jointLaw n) ≤ 1 / (n + 1 : ℝ) + (2 * δ ^ 2 + Real.exp (-(H * δ))) := by
  classical
  let F : V n → V n → ℝ := fun x y =>
    ∫ tree, Real.exp (-(H * ((tree.1.dist x y : ℝ) * clockRate n)))
      ∂(uniformCayleyLaw (n + 1))
  have h1 : ∀ p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n,
      (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) / ((n : ℝ) + 1) =
        ∑ y : V n, (1 / ((n : ℝ) + 1)) * (if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0) := by
    intro p
    rw [card_thresholdComponent_eq_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hI (y : V n) : Integrable (fun p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n =>
      (1 / ((n : ℝ) + 1)) * (if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0)) (jointLaw n) := by
    have hf : (fun p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n =>
        if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0) =
        {p | (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y}.indicator
          (1 : (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) → ℝ) := by
      ext p
      simp [Set.indicator]
    have hI0 : Integrable (fun p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n =>
        if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0) (jointLaw n) := by
      rw [hf]
      exact (integrable_const (μ := jointLaw n) (1 : ℝ)).indicator
        (measurableSet_joint_thresholdReach H y)
    exact hI0.const_mul (1 / ((n : ℝ) + 1))
  simp_rw [h1]
  rw [integral_finsetSum _ (fun y _ => hI y)]
  have hterm (y : V n) :
      ∫ p, (1 / ((n : ℝ) + 1)) * (if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0)
          ∂(jointLaw n) = (1 / ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * ∑ x : V n, F x y) := by
    rw [integral_const_mul, integral_joint_clocks hH y]
  simp_rw [hterm]
  have hdiag : ∀ y : V n, F y y = 1 := by
    intro y
    dsimp [F]
    have hfun : (fun tree : LabelledTree (n + 1) =>
        Real.exp (-(H * ((tree.1.dist y y : ℝ) * clockRate n)))) = fun _ => (1 : ℝ) := by
      funext tree
      simp
    rw [hfun, integral_const]
    have : IsProbabilityMeasure (uniformCayleyLaw (n + 1)) :=
      isProbabilityMeasure_uniformCayleyLaw (Nat.succ_le_succ (Nat.zero_le n))
    simp
  have hboundPair : ∀ x y : V n, x ≠ y →
      F x y ≤ 2 * δ ^ 2 + Real.exp (-(H * δ)) := by
    intro x y hxy
    dsimp [F]
    have h := integral_cayleySeparationFunctional_le x y hxy (⟨H, hH⟩ : ℝ≥0) δ hδ
    simp [neg_mul] at h
    refine le_trans (le_of_eq ?_) h
    apply integral_congr_ae
    filter_upwards with tree
    rw [sepFunctional_eq]
    congr 2
  have hBnn : 0 ≤ 2 * δ ^ 2 + Real.exp (-(H * δ)) := by positivity
  have hsumBound : ∀ y : V n,
      ∑ x : V n, F x y ≤ 1 + ((n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ)))) := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have hrest : ∑ x ∈ Finset.univ.erase y, F x y ≤
        ∑ _x ∈ Finset.univ.erase y, (2 * δ ^ 2 + Real.exp (-(H * δ))) := by
      refine Finset.sum_le_sum fun x hx => ?_
      exact hboundPair x y (Finset.ne_of_mem_erase hx)
    calc F y y + ∑ x ∈ Finset.univ.erase y, F x y
        ≤ 1 + ∑ _x ∈ Finset.univ.erase y, (2 * δ ^ 2 + Real.exp (-(H * δ))) := by
          rw [hdiag y]
          gcongr
      _ = 1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ))) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          norm_cast
  have htotal : ∑ y : V n, (1 / ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * ∑ x : V n, F x y) ≤ 1 / ((n : ℝ) + 1) + (2 * δ ^ 2 + Real.exp (-(H * δ))) := by
    have hcardV : (Fintype.card (V n) : ℝ) = ((n : ℝ) + 1) := by
      rw [Fintype.card_fin]
      norm_cast
    have hsum : ∑ y : V n, (1 / ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * ∑ x : V n, F x y)
        = (1 / ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * ∑ y : V n, ∑ x : V n, F x y) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    have hinner : ∑ y : V n, ∑ x : V n, F x y ≤
        (Fintype.card (V n) : ℝ) * (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ)))) := by
      calc ∑ y : V n, ∑ x : V n, F x y
          ≤ ∑ y : V n, (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ)))) :=
            Finset.sum_le_sum fun y _ => hsumBound y
        _ = (Fintype.card (V n) : ℝ) * (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ)))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hstep : (1 / ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * ∑ y : V n, ∑ x : V n, F x y) ≤
        (1 / ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * ((Fintype.card (V n) : ℝ) * (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ)))))) := by
      gcongr
    have hsimp : (1 / ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * ((Fintype.card (V n) : ℝ) * (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ))))))
        = (1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ)))) := by
      rw [hcardV]
      field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
    rw [hsimp] at hstep
    refine hstep.trans ?_
    have hbound : (1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ))))
        ≤ 1 / ((n : ℝ) + 1) + (2 * δ ^ 2 + Real.exp (-(H * δ))) := by
      have hcoef : (n : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        exact_mod_cast Nat.le_succ n
      have hcalc : (1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (2 * δ ^ 2 + Real.exp (-(H * δ))))
          = 1 / ((n : ℝ) + 1) + ((n : ℝ) * (1 / ((n : ℝ) + 1))) * (2 * δ ^ 2 + Real.exp (-(H * δ))) := by ring
      rw [hcalc]
      have := mul_le_mul_of_nonneg_right hcoef hBnn
      linarith
    exact hbound
  exact htotal


private theorem measureReal_gt_le_integral_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hfn : 0 ≤ᵐ[μ] f) {a : ℝ} (ha : 0 < a) :
    μ.real {x | a < f x} ≤ (∫ x, f x ∂μ) / a := by
  have hf' : Integrable (fun x => f x / a) μ := hf.div_const a
  have hnn : 0 ≤ᵐ[μ] (fun x => f x / a) := hfn.mono fun x hx => div_nonneg hx ha.le
  have hsub : {x | 1 ≤ f x / a} = {x | a ≤ f x} := by
    ext x
    change 1 ≤ f x / a ↔ a ≤ f x
    rw [le_div_iff₀ ha, one_mul]
  have h := hf'.measure_le_integral hnn (s := {x | 1 ≤ f x / a}) (fun x hx => hx)
  rw [hsub, integral_div] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg_of_ae hfn) ha.le)] at h'
  have hsub2 : {x | a < f x} ⊆ {x | a ≤ f x} := by
    intro x hx
    change a ≤ f x
    exact le_of_lt (by simpa using hx)
  have hmono : (μ {x | a < f x}).toReal ≤ (μ {x | a ≤ f x}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub2)
  simpa [measureReal_def] using le_trans hmono h' 

private theorem integrable_card_thresholdComponent {n : ℕ} (H : ℝ) :
    Integrable (fun p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n =>
      (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) / (n + 1 : ℝ))
      (jointLaw n) := by
  classical
  set c : ℝ := 1 / ((n : ℝ) + 1) with hc
  have hfun : (fun p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n =>
      (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) / (n + 1 : ℝ)) =
      fun p => ∑ y : V n, c * (if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y
        then (1:ℝ) else 0) := by
    funext p
    rw [card_thresholdComponent_eq_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hc]
    ring
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun y _ => ?_
  have hf : (fun p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n =>
      c * (if (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y then (1:ℝ) else 0)) =
      fun p => c * ({p | (rootedTreeClockAt p.1.1 p.1.2).ThresholdReach H p.2 y}.indicator
        (1 : (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) → ℝ) p) := by
    funext p; simp [Set.indicator]
  rw [hf]
  exact ((integrable_const (μ := jointLaw n) (1 : ℝ)).indicator
    (measurableSet_joint_thresholdReach H y)).const_mul c

private theorem measure_card_thresholdComponent_gt_le {n : ℕ} {H a δ : ℝ} (hH : 0 ≤ H)
    (ha : 0 < a) (hδ : 0 < δ) :
    (jointLaw n).real {p | a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) /
      (n + 1 : ℝ)} ≤ (1 / (n + 1 : ℝ) + (2 * δ ^ 2 + Real.exp (-(H * δ)))) / a := by
  let f : (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) → ℝ := fun p =>
    (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) / (n + 1 : ℝ)
  have hf : Integrable f (jointLaw n) := integrable_card_thresholdComponent H
  have hfn : 0 ≤ᵐ[jointLaw n] f := Eventually.of_forall fun p => by
    dsimp [f]
    positivity
  have hmarkov : (jointLaw n).real {p | a < f p} ≤
      (∫ p, f p ∂(jointLaw n)) / a := by
    have h := measureReal_gt_le_integral_div hf hfn ha
    simpa [f] using h
  exact hmarkov.trans (div_le_div_of_nonneg_right (integral_card_thresholdComponent_le hH hδ) ha.le)

theorem limsup_card_thresholdComponent_le {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      limsup (fun n : ℕ => (jointLaw n).real
        {p | a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) /
          (n + 1 : ℝ)}) atTop ≤ ε := by
  classical
  let δ : ℝ := min (a * ε / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ2 : δ ≤ a * ε / 8 := min_le_left _ _
  have hδ_sq : 2 * δ ^ 2 ≤ a * ε / 4 := by
    have hsq : δ ^ 2 ≤ δ := by nlinarith [mul_le_of_le_one_right hδ.le hδ1]
    nlinarith
  have htend : Tendsto (fun H : ℝ => Real.exp (-(H * δ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun H : ℝ => H * (-δ)) atTop atBot :=
      tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos hδ)
    simpa [Function.comp_def, mul_comm] using Real.tendsto_exp_atBot.comp h1
  have hsmall : ∀ᶠ H : ℝ in atTop, Real.exp (-(H * δ)) ≤ a * ε / 4 :=
    (htend.eventually (gt_mem_nhds (by positivity : 0 < a * ε / 4))).mono fun H h => h.le
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp hsmall
  refine ⟨max H₁ 0, fun H hH => ?_⟩
  have hH0 : 0 ≤ H := le_trans (le_max_right _ _) hH
  have hexp : Real.exp (-(H * δ)) ≤ a * ε / 4 := hH₁ H (le_trans (le_max_left _ _) hH)
  have hnevent : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1)) ≤ a * ε / 8 := by
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (ht.eventually (gt_mem_nhds (by positivity : 0 < a * ε / 8))).mono fun n hn => hn.le
  have hbound : ∀ᶠ n : ℕ in atTop,
      (jointLaw n).real {p | a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) /
        (n + 1 : ℝ)} ≤ ε := by
    filter_upwards [hnevent] with n hn
    have hmarkov := measure_card_thresholdComponent_gt_le (n := n) (H := H) (a := a) (δ := δ)
      hH0 ha hδ
    have hnum : 1 / ((n : ℝ) + 1) + (2 * δ ^ 2 + Real.exp (-(H * δ))) ≤ a * ε := by
      have : 1 / ((n : ℝ) + 1) + (2 * δ ^ 2 + Real.exp (-(H * δ))) ≤
          a * ε / 8 + a * ε / 4 + a * ε / 4 := by linarith
      nlinarith [hε.le, ha.le]
    have hdiv := div_le_div_of_nonneg_right hnum ha.le
    have hεeq : (a * ε) / a = ε := by field_simp [ha.ne']
    rw [hεeq] at hdiv
    exact hmarkov.trans hdiv
  refine limsup_le_of_le (f := atTop)
    (u := fun n : ℕ => (jointLaw n).real
      {p | a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) /
        (n + 1 : ℝ)}) (a := ε) ?_ hbound
  refine ⟨-1, fun b hb => ?_⟩
  have hb' : ∀ᶠ n : ℕ in atTop, (jointLaw n).real
      {p | a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) /
        (n + 1 : ℝ)} ≤ b := by simpa using hb
  obtain ⟨n, hn⟩ := hb'.exists
  have hnn : 0 ≤ (jointLaw n).real
      {p | a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent H p.2).card : ℝ) /
        (n + 1 : ℝ)} := measureReal_nonneg
  linarith


/-! ### The modulus of continuity of the rescaled Prim walk -/

/-- The rescaled Prim walk read from the rooted tree clock at a source sample. -/
noncomputable def sourceWalkPath (n : ℕ)
    (z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) : D 1 ℝ :=
  primWalkPath n (primCounts (rootedTreeClockAt z.1 z.2))

/-- The law of the rescaled Prim walk under the source law. -/
noncomputable def sourceWalkLaw (n : ℕ) : ProbabilityMeasure (D 1 ℝ) :=
  (sourceLaw n).toProbabilityMeasure.map (sourceWalkPath n)

private theorem measurable_primDiscoveryAt_source (n : ℕ) :
    Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      primDiscoveryAt z.1.1 z.1.2 z.2) := by
  classical
  let enc := fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
    encodingAt z.1.1 z.1.2 z.2
  have henc : Measurable enc := measurable_encoding_pair
  have hfst : Measurable (fun z => (enc z).1) :=
    (measurable_of_countable (fun p : (Fin (n + 1) → ℕ) × (Fin n ≃ E n) => p.1)).comp henc
  have hcoord : ∀ i : Fin n, Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) ×
      (E n → ℝ) => z.2 ((enc z).2 i)) := by
    intro i
    have hsnd_fun : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) ×
        (E n → ℝ) => ((enc z).2 : Fin n → E n)) :=
      (measurable_of_countable (fun p : (Fin (n + 1) → ℕ) × (Fin n ≃ E n) =>
        (p.2 : Fin n → E n))).comp henc
    have hi : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) ×
        (E n → ℝ) => (enc z).2 i) :=
      (measurable_pi_apply (X := fun _ : Fin n => E n) i).comp hsnd_fun
    have heq : (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
          z.2 ((enc z).2 i)) =
        fun z => ∑ e : E n, (if (enc z).2 i = e then z.2 e else 0) := by
      funext z
      rw [Finset.sum_eq_single ((enc z).2 i)]
      · simp
      · intro e _ hne
        have hne' : (enc z).2 i ≠ e := fun h => hne h.symm
        simp [hne']
      · simp
    rw [heq]
    refine Finset.measurable_sum _ fun e _ => ?_
    exact Measurable.ite (measurableSet_eq_fun hi measurable_const)
      ((measurable_pi_apply (X := fun _ : E n => ℝ) e).comp measurable_snd) measurable_const
  have hpair : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      ((enc z).1, fun i : Fin n => z.2 ((enc z).2 i))) := by
    refine Measurable.prodMk hfst (measurable_pi_iff.mpr hcoord)
  change Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
    ((enc z).1, fun i : Fin n => z.2 ((enc z).2 i)))
  exact hpair

private theorem ae_good_sourceLaw (n : ℕ) :
    ∀ᵐ z ∂(sourceLaw n), z.2 ∈ Good n := by
  have hG := clockLaw_Good_eq_one n
  have hprod : (sourceLaw n) {z | z.2 ∉ Good n} = 0 := by
    unfold sourceLaw
    rw [Measure.prod_apply]
    · have hzero : ∀ x : Σ T : LabelledTree (n + 1), ChildOrders T,
          (clockLaw (E := E n) (clockRate n)) (Prod.mk x ⁻¹' {z | z.2 ∉ Good n}) = 0 := by
        intro x
        have hpre : Prod.mk x ⁻¹' {z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) |
            z.2 ∉ Good n} = (Good n)ᶜ := rfl
        rw [hpre]
        have hcompl : clockLaw (E := E n) (clockRate n) (Good n)ᶜ = 0 := by
          rw [measure_compl (measurableSet_Good (n := n)) (measure_ne_top _ _), hG, measure_univ]
          simp
        exact hcompl
      have hfun : (fun x : Σ T : LabelledTree (n + 1), ChildOrders T =>
          (clockLaw (E := E n) (clockRate n)) (Prod.mk x ⁻¹' {z | z.2 ∉ Good n})) = fun _ => 0 := by
        funext x
        exact hzero x
      rw [hfun]
      simp
    · exact (measurableSet_Good (n := n)).compl.preimage measurable_snd
  rw [ae_iff]
  exact hprod

private theorem aemeasurable_sourceWalkPath (n : ℕ) :
    AEMeasurable (sourceWalkPath n) (sourceLaw n) := by
  have hae : ∀ᵐ z ∂(sourceLaw n), z.2 ∈ Good n := ae_good_sourceLaw n
  have hmeas : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      primWalkPath n (primDiscoveryAt z.1.1 z.1.2 z.2).1) :=
    (measurable_of_countable (primWalkPath n)).comp
      (measurable_fst.comp (measurable_primDiscoveryAt_source n))
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hae] with z hz
  have hR : rootedTreeClockAt z.1 z.2 = rootedTreeClockGood z.1.1 z.2 hz.1 hz.2 := by
    unfold rootedTreeClockAt
    rw [dite_eq_left hz]
  have hdisc := primDiscoveryAt_of_mem_Good z.1.1 z.1.2 z.2 hz
  simp only [sourceWalkPath, hR, hdisc]

private theorem sourceWalkLaw_eq_primWalkLaw (n : ℕ) :
    sourceWalkLaw n = primWalkLaw n := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  simp only [sourceWalkLaw, primWalkLaw, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]
  have hae : ∀ᵐ z ∂(sourceLaw n), z.2 ∈ Good n := ae_good_sourceLaw n
  have hmap1 : (sourceLaw n).map (sourceWalkPath n) =
      (sourceLaw n).map (fun z => primWalkPath n (primDiscoveryAt z.1.1 z.1.2 z.2).1) := by
    apply Measure.map_congr
    filter_upwards [hae] with z hz
    have hR : rootedTreeClockAt z.1 z.2 = rootedTreeClockGood z.1.1 z.2 hz.1 hz.2 := by
      unfold rootedTreeClockAt
      rw [dite_eq_left hz]
    have hdisc := primDiscoveryAt_of_mem_Good z.1.1 z.1.2 z.2 hz
    simp only [sourceWalkPath, hR, hdisc]
  rw [hmap1]
  change Measure.map ((fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => primWalkPath n x.1) ∘
    fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      primDiscoveryAt z.1.1 z.1.2 z.2) (sourceLaw n) = _
  rw [← Measure.map_map (g := fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => primWalkPath n x.1)
    (f := fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      primDiscoveryAt z.1.1 z.1.2 z.2)]
  · change (primDiscoveryLaw n).map (fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => primWalkPath n x.1) =
      (poissonExcursionLaw n).map (primWalkPath n)
    exact map_primWalkPath_primDiscoveryLaw n
  · exact (measurable_of_countable (primWalkPath n)).comp measurable_fst
  · exact measurable_primDiscoveryAt_source n


private theorem limsup_measureReal_le_measureReal_limsup {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n)) :
    limsup (fun n => μ.real (A n)) atTop ≤ μ.real (⋂ N : ℕ, ⋃ n ≥ N, A n) := by
  let f : ℕ → α → ℝ≥0∞ := fun n => (A n).indicator 1
  have hf : ∀ n, Measurable (f n) := fun n => measurable_const.indicator (hA n)
  have hbound : ∀ n, f n ≤ᵐ[μ] (fun _ => (1 : ℝ≥0∞)) := fun n => Eventually.of_forall fun x => by
    simp only [f, Set.indicator]
    split_ifs <;> simp
  have hfin : ∫⁻ a, (1 : ℝ≥0∞) ∂μ ≠ ∞ := by simp [measure_ne_top]
  have hlin := limsup_lintegral_le (μ := μ) (f := f) (g := fun _ => (1 : ℝ≥0∞)) hf hbound hfin
  have hInt : ∀ n, ∫⁻ x, f n x ∂μ = μ (A n) := fun n => by
    simp [f, lintegral_indicator (hA n)]
  have hBmeas : MeasurableSet (⋂ N : ℕ, ⋃ n ≥ N, A n) :=
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => hA n
  have hmono : (∫⁻ x, limsup (fun n => f n x) atTop ∂μ) ≤ μ (⋂ N : ℕ, ⋃ n ≥ N, A n) := by
    rw [← lintegral_indicator_one hBmeas]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ ⋂ N : ℕ, ⋃ n ≥ N, A n
    · rw [Set.indicator_of_mem hx]
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards with n
      simp only [f, Set.indicator]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hx]
      have hev : ∀ᶠ n : ℕ in atTop, f n x = 0 := by
        have hnot : ¬ (∀ N : ℕ, ∃ n ≥ N, x ∈ A n) := by
          intro h
          exact hx (Set.mem_iInter.mpr fun N => Set.mem_iUnion.mpr (by
            obtain ⟨n, hn, hmem⟩ := h N
            exact ⟨n, Set.mem_iUnion.mpr ⟨hn, hmem⟩⟩))
        push Not at hnot
        obtain ⟨N, hN⟩ := hnot
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnotmem : x ∉ A n := fun hmem => hN n hn hmem
        simp [f, hnotmem]
      exact limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn => le_of_eq hn)
  have hlimENN : limsup (fun n => μ (A n)) atTop ≤ μ (⋂ N : ℕ, ⋃ n ≥ N, A n) := by
    simpa only [hInt] using hlin.trans hmono
  have hne (n : ℕ) : μ (A n) ≠ ∞ := measure_ne_top _ _
  have htoReal := ENNReal.toReal_mono (measure_ne_top (μ := μ) _) hlimENN
  have hbdd : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) (fun n : ℕ => (μ (A n)).toReal) := by
    refine ⟨(μ univ).toReal, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards with n
    exact ENNReal.toReal_mono (measure_ne_top (μ := μ) univ) (measure_mono (subset_univ (A n)))
  have hleft : (limsup (fun n : ℕ => μ (A n)) atTop).toReal =
      limsup (fun n : ℕ => μ.real (A n)) atTop := by
    rw [ENNReal.toReal_limsup (Eventually.of_forall hne) hbdd]
    simp [measureReal_def]
  simpa [measureReal_def, hleft] using htoReal

theorem tendsto_limsup_walkOsc_le {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a : ℝ => limsup (fun n : ℕ =>
      (sourceLaw n).real {z | ε ≤ (rootedTreeClockAt z.1 z.2).walkOsc a}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let limitLaw : ProbabilityMeasure (D 1 ℝ) :=
    (excursionLaw : ProbabilityMeasure C(I, ℝ)).map (ofContinuous (T := 1) (E := ℝ))
  have hlim : Tendsto primWalkLaw atTop (𝓝 limitLaw) := tendsto_primWalk_law
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hconv⟩ :=
    BGW.Skorokhod.exists_tendsto_ae_of_tendsto_D hlim
  have hXlaw' : ∀ n, Measure.map (X n) (volume : Measure unitInterval) =
      (sourceWalkLaw n : Measure (D 1 ℝ)) := by
    intro n
    rw [hXlaw n, ← sourceWalkLaw_eq_primWalkLaw n]
  have hYrange_meas : MeasurableSet (Set.range (ofContinuous (T := 1) (E := ℝ))) :=
    (isClosedEmbedding_ofContinuous (T := 1) (E := ℝ)).isClosed_range.measurableSet
  have hYrange : ∀ᵐ ω ∂(volume : Measure unitInterval), ∃ e : C(I, ℝ),
      Y ω = ofContinuous (T := 1) (E := ℝ) e := by
    have hmem : ∀ᵐ f ∂(limitLaw : Measure (D 1 ℝ)),
        f ∈ Set.range (ofContinuous (T := 1) (E := ℝ)) := by
      change ∀ᵐ f ∂(((excursionLaw : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)).map (ofContinuous (T := 1) (E := ℝ))),
        f ∈ Set.range (ofContinuous (T := 1) (E := ℝ))
      exact ae_map_mem_range hYrange_meas measurable_ofContinuous.aemeasurable
    rw [← hYlaw] at hmem
    have hmem' := (ae_map_iff hYm.aemeasurable hYrange_meas).mp hmem
    filter_upwards [hmem'] with ω hω
    obtain ⟨e, he⟩ := hω
    exact ⟨e, he.symm⟩
  have hprob : ∀ a : ℝ, 0 < a →
      limsup (fun n : ℕ => (sourceLaw n).real
        {z | ε ≤ (rootedTreeClockAt z.1 z.2).walkOsc a}) atTop ≤
        volume.real {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * a / 2) + a / 2} := by
    intro a ha
    let C : unitInterval → ℝ := fun ω => ratOsc (Y ω) (3 * a / 2) + a / 2
    let A : ℕ → Set unitInterval := fun n =>
      {ω | ε ≤ gridOsc (Fintype.card (V n)) a (X n ω)}
    have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
      measurableSet_le measurable_const ((measurable_gridOsc _ a).comp (hXm n))
    have hbound_ae : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ᶠ n : ℕ in atTop,
        gridOsc (Fintype.card (V n)) a (X n ω) ≤ C ω := by
      filter_upwards [hconv, hYrange] with ω hconvω hrangeω
      obtain ⟨e, he⟩ := hrangeω
      have hconv' : Tendsto (fun n : ℕ => X n ω) atTop (𝓝 (ofContinuous (T := 1) (E := ℝ) e)) := by
        simpa [he] using hconvω
      have hdist := Metric.tendsto_nhds.mp hconv' (a / 4) (by positivity)
      filter_upwards [hdist] with n hn
      have hN : 0 < Fintype.card (V n) := Fintype.card_pos_iff.mpr ⟨root n⟩
      have hle := gridOsc_le_oscD_add hN (a := a) (η := a / 4) (by positivity) hn
      have hrat := oscD_eq_ratOsc_ofContinuous e (3 * a / 2)
      have harg : a + 2 * (a / 4) = 3 * a / 2 := by ring
      have harg2 : 2 * (a / 4) = a / 2 := by ring
      rw [harg, hrat, harg2] at hle
      simpa [C, he] using hle
    have hFatou := limsup_measureReal_le_measureReal_limsup (volume : Measure unitInterval) hAmeas
    let B : Set unitInterval := {ω | ¬ ∀ᶠ n : ℕ in atTop, gridOsc (Fintype.card (V n)) a (X n ω) ≤ C ω}
    have hB0 : volume B = 0 := by
      have := ae_iff.mp hbound_ae
      simpa [B] using this
    have hlimsup_sub : (⋂ N : ℕ, ⋃ n ≥ N, A n) ⊆ {ω : unitInterval | ε ≤ C ω} ∪ B := by
      intro ω hω
      by_cases hωB : ω ∈ B
      · exact Or.inr hωB
      · left
        have hev : ∀ᶠ n : ℕ in atTop, gridOsc (Fintype.card (V n)) a (X n ω) ≤ C ω := by
          by_contra h
          exact hωB h
        rw [Set.mem_iInter] at hω
        by_contra hnot
        have hlt : C ω < ε := lt_of_not_ge hnot
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hω N)
        obtain ⟨hnN, hmem⟩ := Set.mem_iUnion.mp hn
        have h2 : ε ≤ gridOsc (Fintype.card (V n)) a (X n ω) := hmem
        have h1 : gridOsc (Fintype.card (V n)) a (X n ω) ≤ C ω := hN n hnN
        linarith
    have hmeasure_le : volume.real (⋂ N : ℕ, ⋃ n ≥ N, A n) ≤
        volume.real {ω : unitInterval | ε ≤ C ω} := by
      calc volume.real (⋂ N : ℕ, ⋃ n ≥ N, A n)
          ≤ volume.real ({ω : unitInterval | ε ≤ C ω} ∪ B) := measureReal_mono hlimsup_sub
        _ ≤ volume.real {ω : unitInterval | ε ≤ C ω} + volume.real B := measureReal_union_le _ _
        _ = volume.real {ω : unitInterval | ε ≤ C ω} := by
            simp [measureReal_def, hB0]
    have hP_eq : ∀ n : ℕ, (sourceLaw n).real
        {z | ε ≤ (rootedTreeClockAt z.1 z.2).walkOsc a} = volume.real (A n) := by
      intro n
      have hSmeas : MeasurableSet {f : D 1 ℝ | ε ≤ gridOsc (Fintype.card (V n)) a f} :=
        measurableSet_le measurable_const (measurable_gridOsc _ a)
      have hpre : {z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) |
          ε ≤ (rootedTreeClockAt z.1 z.2).walkOsc a} =
          (sourceWalkPath n) ⁻¹' {f : D 1 ℝ | ε ≤ gridOsc (Fintype.card (V n)) a f} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, sourceWalkPath,
          walkOsc_eq_gridOsc (rootedTreeClockAt z.1 z.2) a]
      rw [hpre]
      have hmap1 : (sourceLaw n).real ((sourceWalkPath n) ⁻¹'
            {f : D 1 ℝ | ε ≤ gridOsc (Fintype.card (V n)) a f}) =
          ((sourceLaw n).map (sourceWalkPath n)).real
            {f : D 1 ℝ | ε ≤ gridOsc (Fintype.card (V n)) a f} := by
        rw [measureReal_def, measureReal_def]
        congr 1
        exact (Measure.map_apply_of_aemeasurable (aemeasurable_sourceWalkPath n) hSmeas).symm
      rw [hmap1]
      have hmap2 : (sourceLaw n).map (sourceWalkPath n) =
          (sourceWalkLaw n : Measure (D 1 ℝ)) := by
        simp only [sourceWalkLaw, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      rw [hmap2]
      have hmap3 : (sourceWalkLaw n : Measure (D 1 ℝ)).real
            {f : D 1 ℝ | ε ≤ gridOsc (Fintype.card (V n)) a f} =
          (volume.map (X n)).real {f : D 1 ℝ | ε ≤ gridOsc (Fintype.card (V n)) a f} := by
        rw [hXlaw' n]
      rw [hmap3]
      have hAn : A n = (X n) ⁻¹' {f : D 1 ℝ | ε ≤ gridOsc (Fintype.card (V n)) a f} := rfl
      rw [hAn, measureReal_def, measureReal_def]
      congr 1
      exact Measure.map_apply (μ := (volume : Measure unitInterval)) (hXm n) hSmeas
    simp_rw [hP_eq]
    exact hFatou.trans hmeasure_le
  -- Now let a ↓ 0.
  have hCmeas : ∀ a : ℝ, MeasurableSet {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * a / 2) + a / 2} := by
    intro a
    exact measurableSet_le measurable_const
      (((measurable_ratOsc (3 * a / 2)).comp hYm).add measurable_const)
  have hCmono : ∀ i j : ℝ, 0 < i → i ≤ j →
      {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * i / 2) + i / 2} ⊆
        {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * j / 2) + j / 2} := by
    intro i j hi hij ω hω
    have h1 : ratOsc (Y ω) (3 * i / 2) ≤ ratOsc (Y ω) (3 * j / 2) :=
      ratOsc_mono (Y ω) (by nlinarith [hi, hij])
    have h2 : i / 2 ≤ j / 2 := by linarith
    change ε ≤ ratOsc (Y ω) (3 * j / 2) + j / 2
    change ε ≤ ratOsc (Y ω) (3 * i / 2) + i / 2 at hω
    linarith
  have hInter : volume (⋂ r : ℝ, ⋂ (_ : (0 : ℝ) < r),
      {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2}) = 0 := by
    have hsub_ae : ∀ᵐ ω ∂(volume : Measure unitInterval),
        ω ∉ ⋂ r : ℝ, ⋂ (_ : (0 : ℝ) < r),
          {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2} := by
      filter_upwards [hYrange] with ω hrangeω
      obtain ⟨e, he⟩ := hrangeω
      intro hω
      have hbound : ∀ r > 0, ε ≤ ratOsc (ofContinuous (T := 1) (E := ℝ) e) (3 * r / 2) + r / 2 := by
        intro r hr
        have hmem := (Set.mem_iInter.mp (Set.mem_iInter.mp hω r) hr)
        simpa [he] using hmem
      -- take r small so that oscillation is < ε/2
      have ht : Tendsto (fun r : ℝ => ratOsc (ofContinuous (T := 1) (E := ℝ) e) (3 * r / 2) + r / 2)
          (𝓝[>] 0) (𝓝 0) := by
        have hbase : Tendsto (fun r : ℝ => (3 / 2) * r) (𝓝[>] 0) (𝓝 0) := by
          have hle : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
            (tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds
          have := hle.const_mul (3 / 2 : ℝ)
          simpa using this
        have h1 : Tendsto (fun r : ℝ => 3 * r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbase
          · filter_upwards [self_mem_nhdsWithin] with r hr
            have hr0 : 0 < r := hr
            show 0 < 3 * r / 2
            linarith
        have h2 : Tendsto (fun r : ℝ => ratOsc (ofContinuous (T := 1) (E := ℝ) e) (3 * r / 2))
            (𝓝[>] 0) (𝓝 0) := (tendsto_ratOsc_ofContinuous e).comp h1
        have h3 : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝 0) := by
          have hle : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
            (tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds
          have := hle.div_const (2 : ℝ)
          simpa using this
        simpa using h2.add h3
      have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,
          ratOsc (ofContinuous (T := 1) (E := ℝ) e) (3 * r / 2) + r / 2 < ε :=
        ht.eventually (gt_mem_nhds hε)
      obtain ⟨r, hlt, hr⟩ := (hsmall.and self_mem_nhdsWithin).exists
      exact (not_lt_of_ge (hbound r hr)) hlt
    rw [ae_iff] at hsub_ae
    have hset : {ω : unitInterval | ¬ ω ∉ ⋂ r : ℝ, ⋂ (_ : (0 : ℝ) < r),
        {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2}} =
        ⋂ r : ℝ, ⋂ (_ : (0 : ℝ) < r),
          {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2} := by
      ext ω
      simp
    rw [hset] at hsub_ae
    exact hsub_ae
  have hmeas : ∀ r > (0 : ℝ), NullMeasurableSet
      {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2} (volume : Measure unitInterval) :=
    fun r _ => (hCmeas r).nullMeasurableSet
  have hfin : ∃ r > (0 : ℝ), volume {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2} ≠ ⊤ :=
    ⟨1, by norm_num, measure_ne_top _ _⟩
  have htENN := tendsto_measure_biInter_gt (μ := (volume : Measure unitInterval))
    (s := fun r : ℝ => {ω : unitInterval | ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2})
    (a := (0 : ℝ)) hmeas hCmono hfin
  rw [hInter] at htENN
  have htReal : Tendsto (fun r : ℝ => (volume {ω : unitInterval |
      ε ≤ ratOsc (Y ω) (3 * r / 2) + r / 2}).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ≥0∞ => x.toReal) 0 := ENNReal.continuousAt_toReal (by simp)
    exact hcont.tendsto.comp htENN
  have hU : Tendsto (fun a : ℝ => volume.real {ω : unitInterval |
      ε ≤ ratOsc (Y ω) (3 * a / 2) + a / 2}) (𝓝[>] 0) (𝓝 0) := by
    simpa [measureReal_def] using htReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    refine le_limsup_of_frequently_le (f := (atTop : Filter ℕ))
      (Filter.Eventually.frequently (Eventually.of_forall fun (n : ℕ) => measureReal_nonneg))
      ⟨1, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards with n
    calc (sourceLaw n).real {z | ε ≤ (rootedTreeClockAt z.1 z.2).walkOsc a}
        ≤ (sourceLaw n).real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact hprob a ha

private theorem gridD_rootedTreeClockAt_eq_source {n : ℕ}
    (x : Σ T : LabelledTree (n + 1), ChildOrders T) {τ : E n → ℝ} (hτ : τ ∈ Good n)
    (t : ℕ → ℝ) (q : ℕ) :
    (rootedTreeClockAt x τ).gridD t q =
      gridDFromKD n (primDiscoveryAt x.1 x.2 τ).1 (primDiscoveryAt x.1 x.2 τ).2 t q := by
  unfold rootedTreeClockAt
  rw [dite_eq_left hτ]
  have h1 := gridD_eq_gridDFromKD x.1 x.2 (rootedTreeClockGood x.1 τ hτ.1 hτ.2) rfl rfl t q
  rw [h1]
  have h2 := primDiscoveryAt_of_mem_Good x.1 x.2 τ hτ
  rw [h2]
  congr 1
  funext i
  have hne : (discoveryEquiv x.1 x.2 (rootedTreeClockGood x.1 τ hτ.1 hτ.2) rfl rfl i).val ≠
      root n :=
    (discoveryEquiv x.1 x.2 (rootedTreeClockGood x.1 τ hτ.1 hτ.2) rfl rfl i).2
  show primClockExtension τ
      ((discoveryEquiv x.1 x.2 (rootedTreeClockGood x.1 τ hτ.1 hτ.2) rfl rfl i).val) =
    τ (discoveryEquiv x.1 x.2 (rootedTreeClockGood x.1 τ hτ.1 hτ.2) rfl rfl i)
  unfold primClockExtension
  rw [dite_eq_right hne]

private theorem measurable_prod_countable {α β γ : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun z : α × β => f z.1 z.2) := by
  intro s hs
  have hpre : (fun z : α × β => f z.1 z.2) ⁻¹' s = ⋃ a : α, {a} ×ˢ (f a ⁻¹' s) := by
    ext z
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hf a hs)

private theorem measurable_gridDFromKD_fixed_source (n : ℕ) (K : Fin (n + 1) → ℕ)
    (t : ℕ → ℝ) (q : ℕ) :
    Measurable (fun D : Fin n → ℝ => gridDFromKD n K D t q) := by
  classical
  have hslot : ∀ a b : ℕ, ∀ s : ℝ, Measurable (fun D : Fin n → ℝ =>
      (slotCount (n + 1) D a b s : ℝ)) := by
    intro a b s
    have heq : (fun D : Fin n → ℝ => (slotCount (n + 1) D a b s : ℝ)) =
        fun D => ∑ i : Fin n, (if a ≤ i.1 ∧ i.1 < b ∧ D i ≤ s then (1 : ℝ) else 0) := by
      funext D
      unfold slotCount
      rw [Finset.natCast_card_filter]
      simp
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hm : Measurable (fun D : Fin n → ℝ => D i) := measurable_pi_apply i
    by_cases hab : a ≤ i.1 ∧ i.1 < b
    · simp only [hab, true_and]
      exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const
    · have hfun : (fun D : Fin n → ℝ =>
          (if a ≤ i.1 ∧ i.1 < b ∧ D i ≤ s then (1 : ℝ) else 0)) = fun _ => (0 : ℝ) := by
        funext D
        have hnot : ¬ (a ≤ i.1 ∧ i.1 < b ∧ D i ≤ s) := fun h => hab ⟨h.1, h.2.1⟩
        simp [hnot]
      rw [hfun]
      exact measurable_const
  have hfun : (fun D : Fin n → ℝ => gridDFromKD n K D t q) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun idx : Fin (q + 1) × Fin (Fintype.card (V n) + 1) × Fin (Fintype.card (V n) + 1) =>
          fun D : Fin n → ℝ =>
            |(slotCount (n + 1) D (blockStartK K idx.2.1.1) (blockStartK K idx.2.2.1) (t idx.1.1) : ℝ) /
                Real.sqrt ((n + 1 : ℕ) : ℝ) -
              t idx.1.1 * ((idx.2.2.1 - idx.2.1.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)|) := by
    funext D
    unfold gridDFromKD gridValKD
    exact (Finset.sup'_apply Finset.univ_nonempty
      (fun idx : Fin (q + 1) × Fin (Fintype.card (V n) + 1) × Fin (Fintype.card (V n) + 1) =>
        fun D : Fin n → ℝ =>
          |(slotCount (n + 1) D (blockStartK K idx.2.1.1) (blockStartK K idx.2.2.1) (t idx.1.1) : ℝ) /
              Real.sqrt ((n + 1 : ℕ) : ℝ) -
            t idx.1.1 * ((idx.2.2.1 - idx.2.1.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)|) D).symm
  rw [hfun]
  refine Finset.measurable_sup' Finset.univ_nonempty ?_
  intro idx _
  have h1 := (hslot (blockStartK K idx.2.1.1) (blockStartK K idx.2.2.1) (t idx.1.1)).div_const
    (Real.sqrt ((n + 1 : ℕ) : ℝ))
  have h2 : Measurable (fun _ : Fin n → ℝ =>
      t idx.1.1 * ((idx.2.2.1 - idx.2.1.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    measurable_const
  exact continuous_abs.measurable.comp (h1.sub h2)

private theorem measurable_gridDFromKD_pair_source (n : ℕ) (t : ℕ → ℝ) (q : ℕ) :
    Measurable (fun x : (Fin (n + 1) → ℕ) × (Fin n → ℝ) => gridDFromKD n x.1 x.2 t q) :=
  measurable_prod_countable (fun K => measurable_gridDFromKD_fixed_source n K t q)

private theorem aemeasurable_gridD_source (n : ℕ) (t : ℕ → ℝ) (q : ℕ) :
    AEMeasurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      (rootedTreeClockAt z.1 z.2).gridD t q) (sourceLaw n) := by
  have hae := ae_good_sourceLaw n
  have hmeas : Measurable (fun z : (Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ) =>
      gridDFromKD n (primDiscoveryAt z.1.1 z.1.2 z.2).1 (primDiscoveryAt z.1.1 z.1.2 z.2).2 t q) :=
    (measurable_gridDFromKD_pair_source n t q).comp (measurable_primDiscoveryAt_source n)
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hae] with z hz
  exact (gridD_rootedTreeClockAt_eq_source z.1 hz t q).symm


/-! ### The truncation error statement -/

/-- The Prim rank of a vertex, viewed as a point of `[0,1]`. -/
noncomputable def sampledVertexTime {n : ℕ} (R : RootedTreeClock (V n)) (x : V n) : I :=
  ⟨(R.primPos x : ℝ) / ((n + 1 : ℕ) : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have h := R.primPos_lt_card x
      simp only [V, Fintype.card_fin] at h
      exact_mod_cast Nat.le_of_lt h⟩

private theorem primWalkPath_primCounts_sampledVertexTime {n : ℕ} (R : RootedTreeClock (V n))
    (x : V n) :
    primWalkPath n (primCounts R) (sampledVertexTime R x) =
      (R.primWalk (R.primPos x) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  rw [primWalkPath_primCounts]
  congr 1
  simp only [sampledVertexTime]
  have hN : (((n + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hN, Nat.floor_natCast]

/-- The truncation error `|X_N(k(X^N)/N) - V_N^T(X^N)|`. -/
noncomputable def truncationError (n : ℕ) (T : ℝ)
    (p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) : ℝ :=
  |primWalkPath n (primCounts (rootedTreeClockAt p.1.1 p.1.2))
      (sampledVertexTime (rootedTreeClockAt p.1.1 p.1.2) p.2)
    - (rootedTreeClockAt p.1.1 p.1.2).precedingWeight T p.2|

/-- The number of grid subintervals for the horizon `T` and mesh `δ`. -/
noncomputable def truncQ (T δ : ℝ) : ℕ := Nat.ceil (T / δ) + 1

/-- The uniform grid with mesh at most `δ` and `truncQ T δ` subintervals. -/
noncomputable def truncGrid (T δ : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * (T / (truncQ T δ : ℝ))

private theorem truncQ_pos (T δ : ℝ) : 0 < truncQ T δ := Nat.succ_pos _

private theorem truncGrid_zero (T δ : ℝ) : truncGrid T δ 0 = 0 := by
  simp [truncGrid]

private theorem truncGrid_q (T δ : ℝ) : truncGrid T δ (truncQ T δ) = T := by
  unfold truncGrid
  have hq : (truncQ T δ : ℝ) ≠ 0 := by exact_mod_cast (truncQ_pos T δ).ne'
  rw [mul_div_cancel₀ _ hq]

private theorem truncGrid_mono {T δ : ℝ} (hT : 0 ≤ T) (_hδ : 0 < δ) :
    Monotone (truncGrid T δ) := by
  intro i j hij
  unfold truncGrid
  have hq : 0 < (truncQ T δ : ℝ) := by exact_mod_cast truncQ_pos T δ
  have hcoef : 0 ≤ T / (truncQ T δ : ℝ) := div_nonneg hT hq.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hcoef

private theorem truncGrid_mesh_le {T δ : ℝ} (_hT : 0 ≤ T) (hδ : 0 < δ) (j : ℕ) :
    truncGrid T δ j - truncGrid T δ (j - 1) ≤ δ := by
  by_cases hj : j = 0
  · subst hj
    simpa [truncGrid] using hδ.le
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hq : 0 < (truncQ T δ : ℝ) := by exact_mod_cast truncQ_pos T δ
    unfold truncGrid
    have hsub : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      have h := Nat.sub_add_cancel hj1
      have h' : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast h
      linarith
    rw [← sub_mul, hsub, one_mul]
    rw [div_le_iff₀ hq]
    have hceil : T / δ ≤ (Nat.ceil (T / δ) : ℝ) := Nat.le_ceil _
    have hqge : (Nat.ceil (T / δ) : ℝ) ≤ (truncQ T δ : ℝ) := by
      unfold truncQ
      exact_mod_cast Nat.le_succ _
    have hle : T / δ ≤ (truncQ T δ : ℝ) := hceil.trans hqge
    rw [div_le_iff₀ hδ] at hle
    simpa [mul_comm] using hle

private theorem truncGrid_nonneg {T δ : ℝ} (hT : 0 ≤ T) (_hδ : 0 < δ) (j : ℕ) :
    0 ≤ truncGrid T δ j := by
  unfold truncGrid
  have hq : 0 < (truncQ T δ : ℝ) := by exact_mod_cast truncQ_pos T δ
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hT hq.le)

private theorem truncGrid_le_T {T δ : ℝ} (hT : 0 ≤ T) (_hδ : 0 < δ) {j : ℕ}
    (hj : j ≤ truncQ T δ) : truncGrid T δ j ≤ T := by
  unfold truncGrid
  have hq : 0 < (truncQ T δ : ℝ) := by exact_mod_cast truncQ_pos T δ
  have hle : (j : ℝ) ≤ (truncQ T δ : ℝ) := by exact_mod_cast hj
  calc (j : ℝ) * (T / (truncQ T δ : ℝ))
      ≤ (truncQ T δ : ℝ) * (T / (truncQ T δ : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg hT hq.le)
    _ = T := by rw [mul_div_cancel₀ _ hq.ne']

private theorem measureReal_joint_preimage {n : ℕ}
    (S : Set ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ))) :
    (jointLaw n).real {p | p.1 ∈ S} = (sourceLaw n).real S := by
  have hEq : {p : ((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n |
      p.1 ∈ S} = S ×ˢ (Set.univ : Set (V n)) := by
    ext p
    simp
  rw [hEq, measureReal_def, measureReal_def, jointLaw, Measure.prod_prod, measure_univ, mul_one]

private theorem measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  calc μ.real s ≤ μ.real Set.univ := measureReal_mono (subset_univ s)
    _ = 1 := by simp

private theorem zero_le_limsup_prob (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hb : ∀ n, u n ≤ 1) :
    0 ≤ limsup u (atTop : Filter ℕ) := by
  refine le_limsup_of_frequently_le (f := (atTop : Filter ℕ))
    (Filter.Eventually.frequently (Eventually.of_forall hu)) ⟨1, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards with n
  exact hb n

private theorem primWalk_truncation_error_bound {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      limsup (fun n : ℕ => (jointLaw n).real {p | ε ≤ truncationError n T p})
        (atTop : Filter ℕ) ≤ η := by
  classical
  let δ : ℝ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨a, ha, hmod⟩ : ∃ a : ℝ, 0 < a ∧
      limsup (fun n : ℕ => (sourceLaw n).real
        {z | ε / 4 ≤ (rootedTreeClockAt z.1 z.2).walkOsc a}) (atTop : Filter ℕ) ≤ η / 4 := by
    have h := (tendsto_limsup_walkOsc_le (ε := ε / 4) (by positivity)).eventually
      (gt_mem_nhds (by positivity : 0 < η / 4))
    obtain ⟨a, hlt, ha⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨a, ha, hlt.le⟩
  obtain ⟨Hw, hHw⟩ := limsup_card_thresholdComponent_le (a := a) ha (ε := η / 4) (by positivity)
  refine ⟨max Hw 0, fun T hT => ?_⟩
  have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT
  have hTw : Hw ≤ T := le_trans (le_max_left _ _) hT
  let q : ℕ := truncQ T δ
  let t : ℕ → ℝ := truncGrid T δ
  have hqpos : 0 < q := truncQ_pos T δ
  have hqposR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have ht0 : t 0 = 0 := truncGrid_zero T δ
  have htq : t q = T := truncGrid_q T δ
  have hmono : ∀ j, 1 ≤ j → j ≤ q → t (j - 1) ≤ t j := by
    intro j _ _
    exact truncGrid_mono hT0 hδ (Nat.sub_le j 1)
  have hmesh : ∀ j, 1 ≤ j → j ≤ q → t j - t (j - 1) ≤ δ :=
    fun j _ _ => truncGrid_mesh_le hT0 hδ j
  have ht_nonneg : ∀ j ≤ q, 0 ≤ t j := fun j _ => truncGrid_nonneg hT0 hδ j
  have ht_le : ∀ j ≤ q, t j ≤ T := fun j hj => truncGrid_le_T hT0 hδ hj
  -- J4 for the grid discrepancy
  have hJ4 : Tendsto (fun n : ℕ => (sourceLaw n).real
      {z | ε / (8 * (q : ℝ)) ≤ (rootedTreeClockAt z.1 z.2).gridD t q}) atTop (𝓝 0) := by
    have h := tendsto_gridD_source_inProb (q := q) (t := t) (T := T) ht_nonneg ht_le
      (ε := ε / (8 * (q : ℝ))) (by positivity)
    have hreal : Tendsto (fun n : ℕ => ((sourceLaw n).map (fun z =>
        (rootedTreeClockAt z.1 z.2).gridD t q)) {x : ℝ | ε / (8 * (q : ℝ)) ≤ x}) atTop (𝓝 0) := h
    have hcont : ContinuousAt (fun x : ℝ≥0∞ => x.toReal) 0 := ENNReal.continuousAt_toReal (by simp)
    have hto := hcont.tendsto.comp hreal
    refine hto.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_def]
    rw [measureReal_def]
    congr 1
    exact Measure.map_apply_of_aemeasurable (aemeasurable_gridD_source n t q) measurableSet_Ici
  -- Event inclusion for large n
  have hnevent : ∀ᶠ n : ℕ in atTop, (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ ε / 4 := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
      exact Real.tendsto_sqrt_atTop.comp h1
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    have hlt := hinv.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
    filter_upwards [hlt] with n hn
    simpa [one_div, Nat.cast_add, Nat.cast_one] using hn.le
  let A : ℕ → ℝ := fun n => (sourceLaw n).real
    {z | ε / (8 * (q : ℝ)) ≤ (rootedTreeClockAt z.1 z.2).gridD t q}
  let B : ℕ → ℝ := fun n => (jointLaw n).real {p | a <
    (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent T p.2).card : ℝ) / (n + 1 : ℝ)}
  let C : ℕ → ℝ := fun n => (sourceLaw n).real
    {z | ε / 4 ≤ (rootedTreeClockAt z.1 z.2).walkOsc a}
  have hbound : ∀ᶠ n : ℕ in atTop,
      (jointLaw n).real {p | ε ≤ truncationError n T p} ≤ A n + B n + C n := by
    filter_upwards [hnevent] with n hn
    let S1 : Set (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) :=
      {p | ε / (8 * (q : ℝ)) ≤ (rootedTreeClockAt p.1.1 p.1.2).gridD t q}
    let S2 : Set (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) :=
      {p | a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent T p.2).card : ℝ) / (n + 1 : ℝ)}
    let S3 : Set (((Σ T : LabelledTree (n + 1), ChildOrders T) × (E n → ℝ)) × V n) :=
      {p | ε / 4 ≤ (rootedTreeClockAt p.1.1 p.1.2).walkOsc a}
    have hAeq : (jointLaw n).real S1 = A n :=
      measureReal_joint_preimage {z | ε / (8 * (q : ℝ)) ≤ (rootedTreeClockAt z.1 z.2).gridD t q}
    have hCeq : (jointLaw n).real S3 = C n :=
      measureReal_joint_preimage {z | ε / 4 ≤ (rootedTreeClockAt z.1 z.2).walkOsc a}
    have hsub : {p | ε ≤ truncationError n T p} ⊆ S1 ∪ S2 ∪ S3 := by
      intro p hp
      by_cases hgrid : ε / (8 * (q : ℝ)) ≤ (rootedTreeClockAt p.1.1 p.1.2).gridD t q
      · exact Or.inl (Or.inl hgrid)
      · by_cases hcard : a < (((rootedTreeClockAt p.1.1 p.1.2).thresholdComponent T p.2).card : ℝ) / (n + 1 : ℝ)
        · exact Or.inl (Or.inr hcard)
        · right
          let R := rootedTreeClockAt p.1.1 p.1.2
          have hJ5 := primWalk_preceding_weight_bounds R p.2 q t T δ ht0 htq hmono hδ.le hmesh
          have hpath := primWalkPath_primCounts_sampledVertexTime R p.2
          have herr : ε ≤ |(R.primWalk (R.primPos p.2) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) -
              R.precedingWeight T p.2| := by
            simpa [truncationError, R, hpath] using hp
          have h1 : ¬ (2 * (q : ℝ) * R.gridD t q ≥ ε / 4) := by
            intro hge
            apply hgrid
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (q : ℝ))]
            nlinarith [hge, hqposR]
          by_contra hnot
          have hcard_le : (((R.thresholdComponent T p.2).card : ℝ) / (n + 1 : ℝ)) ≤ a :=
            le_of_not_gt hcard
          have hwlt_a : R.walkOsc a < ε / 4 := by
            simpa [S3, R] using hnot
          have hwlt : R.walkOsc (((R.thresholdComponent T p.2).card : ℝ) / (n + 1 : ℝ)) < ε / 4 :=
            lt_of_le_of_lt (walkOsc_mono R hcard_le) hwlt_a
          have h1' : 2 * (q : ℝ) * R.gridD t q < ε / 4 := lt_of_not_ge h1
          have hn' : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ ε / 4 := hn
          have hδval : δ = ε / 8 := rfl
          have hJ5' : |(R.primWalk (R.primPos p.2) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) -
              R.precedingWeight T p.2| ≤
              δ + 2 * (q : ℝ) * R.gridD t q + (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ +
                R.walkOsc (((R.thresholdComponent T p.2).card : ℝ) / (n + 1 : ℝ)) := by
            simpa [V, Fintype.card_fin] using hJ5
          have hsqrt_eq : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ =
              1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [one_div]
          linarith [hJ5', herr, h1', hwlt, hn', hδval, hsqrt_eq]
    calc (jointLaw n).real {p | ε ≤ truncationError n T p}
        ≤ (jointLaw n).real (S1 ∪ S2 ∪ S3) := measureReal_mono hsub
      _ ≤ (jointLaw n).real (S1 ∪ S2) + (jointLaw n).real S3 := measureReal_union_le _ _
      _ ≤ ((jointLaw n).real S1 + (jointLaw n).real S2) + (jointLaw n).real S3 := by
            have h12 := measureReal_union_le (μ := jointLaw n) S1 S2
            linarith
      _ = A n + B n + C n := by rw [hAeq, hCeq]
  have hBbdd : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) B := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards with n
    calc B n ≤ (jointLaw n).real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  have hCbdd : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) C := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards with n
    calc C n ≤ (sourceLaw n).real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  have hB : limsup B (atTop : Filter ℕ) ≤ η / 4 := hHw T hTw
  have hC : limsup C (atTop : Filter ℕ) ≤ η / 4 := hmod
  have hbound_eta : ∀ᶠ n : ℕ in atTop,
      (jointLaw n).real {p | ε ≤ truncationError n T p} ≤ η := by
    have hAev : ∀ᶠ n : ℕ in atTop, A n < η / 12 := by
      have := hJ4.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 12))
      simpa [A] using this
    have hBev := eventually_lt_add_pos_of_limsup_le hBbdd hB (by positivity : 0 < η / 12)
    have hCev := eventually_lt_add_pos_of_limsup_le hCbdd hC (by positivity : 0 < η / 12)
    filter_upwards [hbound, hAev, hBev, hCev] with n hp hA hB' hC'
    have hB'' : B n < η / 4 + η / 12 := hB'
    have hC'' : C n < η / 4 + η / 12 := hC'
    linarith
  refine limsup_le_of_le ?_ hbound_eta
  refine ⟨-1, fun b hb => ?_⟩
  have hb' : ∀ᶠ n : ℕ in atTop,
      (jointLaw n).real {p | ε ≤ truncationError n T p} ≤ b := by
    simpa using hb
  obtain ⟨n, hn⟩ := hb'.exists
  have hnn : 0 ≤ (jointLaw n).real {p | ε ≤ truncationError n T p} := measureReal_nonneg
  linarith

/-- **Proposition 3.18, truncation error (K4).** For a uniform sampled vertex `X^N`, the
normalized Prim walk at index `k(X^N) / N` approximates the truncated preceding weight
`V_N^T(X^N)` uniformly in `N`, up to a vanishing probability as `T → ∞`. -/
theorem primWalk_truncation_error (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T : ℝ => limsup (fun n : ℕ => (jointLaw n).real
      {p | ε ≤ truncationError n T p}) (atTop : Filter ℕ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  obtain ⟨T₀, hT₀⟩ := primWalk_truncation_error_bound hε (by positivity : 0 < ρ / 2)
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hle := hT₀ T hT
  have hnn := zero_le_limsup_prob
    (fun n : ℕ => (jointLaw n).real {p | ε ≤ truncationError n T p})
    (fun n => measureReal_nonneg)
    (fun n => measureReal_le_one (jointLaw n) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith


end

end AdditiveCoalescentCoupling.PrimTruncation
