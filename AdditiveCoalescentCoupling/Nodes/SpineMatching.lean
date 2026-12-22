module

public import AdditiveCoalescentCoupling.Defs.CutTree
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Abstract accessible spines and crossing-profile equality (Proposition 4.3 route)

An abstract spine structure capturing the deterministic content of §6 (P1) of the 4.3 plan:
a parameterization `pt : ℝ → X` of a spine `[b, L)`, the side-mass function `p` with its right
value and left limit `q` (with the base-point exception `q 0 = d`), the clock `τ` along the spine
(continuous and strictly increasing), the Pac-Man path `F` restricted to the crossing window
`(a, a + d]`, and the clock/distance estimate (6.4).

We prove:

* (i) the crossing-fibre identity `crossParam u = s ↔ p s ≤ u ≤ q s` for `u ∈ (0, d]` and
  `s ∈ [0, 1)`, including the base-point exception `cross u = b ↔ u = d`;
* (ii) recovery of the clock from the running minimum of slopes `D_{F,a}(u) = τ (crossParam u)`
  and the identification of its level sets with the crossing fibres;
* (iii) for two matched spines with equal Pac-Man paths on the crossing window, equality of the
  crossing clocks, side masses, fibres, metric distances (bisection, (6.4)), and the induced
  order- and clock-preserving bijection between the spines' branchpoints.

No probability or CRT is used: every geometric or analytic fact about a real routed tree is an
explicit field of `AccessibleSpine`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Topology

namespace AdditiveCoalescentCoupling.Spine

/-- The first-crossing parameter `sInf {s ∈ [0, 1] : p s ≤ u}`. -/
noncomputable def crossParamOf (p : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p s ≤ u}

/-- An abstract accessible spine in a metric space `X`.

In a routed tree `T` with spine `[b, L)`, `pt` is a parameterization of the segment `⟦b, L⟧`
with `pt 0 = b`, `pt 1 = L`, `p s = ν(𝒯_{pt s}^L)` (the side mass), `q s` is the left limit of `p`
at `s` along the spine, equal to `ν(𝒞_{pt s})` for `s ≠ 0` and to `d = ν(𝒯_b^L)` at `s = 0`
(the base-point exception), and `τ s = τ_{pt s}`. The fields record exactly the facts about the
routed tree used in §6. -/
structure AccessibleSpine (X : Type*) [MetricSpace X] where
  /-- The base point `b` of the spine. -/
  b : X
  /-- The target leaf `L` of the spine. -/
  L : X
  /-- The parameterization of `⟦b, L⟧`, with `0 ↦ b` and `1 ↦ L`. -/
  pt : ℝ → X
  pt_zero : pt 0 = b
  pt_one : pt 1 = L
  pt_inj : Set.InjOn pt (Icc (0 : ℝ) 1)
  pt_continuous : ContinuousOn pt (Icc (0 : ℝ) 1)
  /-- Additivity of distances along the spine. -/
  dist_add : ∀ ⦃s s' s'' : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
    s'' ∈ Icc (0 : ℝ) 1 → s ≤ s' → s' ≤ s'' →
    dist (pt s) (pt s'') = dist (pt s) (pt s') + dist (pt s') (pt s'')
  /-- The offset `a` of the crossing window. -/
  a : ℝ
  /-- The width `d` of the crossing window. -/
  d : ℝ
  ha : 0 ≤ a
  hd : 0 < d
  had : a + d ≤ 1
  /-- The side mass `p(x) = ν(𝒯_x^L)` along the spine. -/
  p : ℝ → ℝ
  /-- The left limit `q(x)` of the side mass along the spine. -/
  q : ℝ → ℝ
  p_zero : p 0 = d
  /-- Base-point exception: at `b`, `q b = d` (the total mass of the spine's side), not `ν(𝒞_b)`. -/
  q_zero : q 0 = d
  p_one : p 1 = 0
  /-- Positive side mass on `[b, L)`. -/
  p_pos : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → 0 < p s
  /-- The left value dominates the right value. -/
  p_le_q : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → p s ≤ q s
  /-- Strict separation of the crossing fibres along the spine. -/
  sep : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s < s' → q s' < p s
  /-- Right continuity of `p` along the spine. -/
  p_right : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → Tendsto p (𝓝[>] s) (𝓝 (p s))
  /-- The left limit of `p` at `s ∈ (0, 1)` is `q s`. -/
  q_left : ∀ ⦃s : ℝ⦄, s ∈ Ioo (0 : ℝ) 1 → Tendsto p (𝓝[<] s) (𝓝 (q s))
  /-- `p` tends to `0` at the target leaf `L`. -/
  p_tendsto_one : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝 0)
  /-- The clock `τ` along the spine. -/
  τ : ℝ → ℝ
  /-- The clock is continuous on `[b, L)`. -/
  τ_continuous : ContinuousOn τ (Ico (0 : ℝ) 1)
  /-- The clock is strictly increasing along the spine. -/
  τ_strictMono : StrictMonoOn τ (Ico (0 : ℝ) 1)
  /-- Away from the base, nondegenerate fibres are exactly the branchpoints. -/
  branch_iff : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s ≠ 0 → (IsBranchpoint (pt s) ↔ p s < q s)
  /-- The Pac-Man path `F` (restricted to `[0, 1]`). -/
  F : ℝ → ℝ
  /-- The slope bound `τ_{c(u)} u ≤ F(a + u) - F(a)`. -/
  slope_ge : ∀ ⦃u : ℝ⦄, u ∈ Ioc (0 : ℝ) d → τ (crossParamOf p u) * u ≤ F (a + u) - F a
  /-- Equality at the lower endpoint `u = p(c(u))`. -/
  slope_at_p : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → F (a + p s) - F a = τ s * p s
  /-- Equality at the upper endpoint `u = q(c(u))`. -/
  slope_at_q : ∀ ⦃s : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → F (a + q s) - F a = τ s * q s
  /-- Lower distance bound (6.4). -/
  dist_lower : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
    p s' * (τ s' - τ s) ≤ dist (pt s) (pt s')
  /-- Upper distance bound (6.4). -/
  dist_upper : ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
    dist (pt s) (pt s') ≤ p s * (τ s' - τ s)

namespace AccessibleSpine

variable {X : Type*} [MetricSpace X] (W : AccessibleSpine X)

/-- The first-crossing parameter for the spine `W`. -/
noncomputable def crossParam (u : ℝ) : ℝ := crossParamOf W.p u

/-- The crossing point `c(u)` of the spine `W`. -/
noncomputable def cross (u : ℝ) : X := W.pt (W.crossParam u)

/-! ### Elementary consequences of the hypotheses -/

theorem p_antitone : AntitoneOn W.p (Icc (0 : ℝ) 1) := by
  intro s hs s' hs' hss'
  rcases lt_or_eq_of_le hss' with hlt | rfl
  · by_cases hs'_one : s' = 1
    · subst hs'_one
      rw [W.p_one]
      by_cases hs_one : s = 1
      · subst hs_one; rw [W.p_one]
      · exact le_of_lt (W.p_pos ⟨hs.1, lt_of_le_of_ne hs.2 hs_one⟩)
    · have hs'_lt : s' < 1 := lt_of_le_of_ne hs'.2 hs'_one
      have hs_mem : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hlt hs'.2⟩
      have hs'_mem : s' ∈ Ico (0 : ℝ) 1 := ⟨hs'.1, hs'_lt⟩
      exact le_trans (W.p_le_q hs'_mem) (le_of_lt (W.sep hs_mem hs'_mem hlt))
  · exact le_rfl

theorem p_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ W.p s := by
  rcases lt_or_eq_of_le hs.2 with hlt | rfl
  · exact le_of_lt (W.p_pos ⟨hs.1, hlt⟩)
  · rw [W.p_one]

theorem p_le_d {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : W.p s ≤ W.d := by
  calc W.p s ≤ W.p 0 := W.p_antitone ⟨le_refl 0, by norm_num⟩ hs hs.1
    _ = W.d := W.p_zero

theorem q_le_d {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : W.q s ≤ W.d := by
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · rw [W.q_zero]
  · have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
    have h := W.sep h0 hs hpos
    rw [W.p_zero] at h
    exact le_of_lt h

/-- If `u > 0`, some `s ∈ (0, 1)` has `p s < u`. -/
theorem exists_p_lt {u : ℝ} (hu : 0 < u) : ∃ s ∈ Ioo (0 : ℝ) 1, W.p s < u := by
  have hmem : ∀ᶠ s in 𝓝[<] (1 : ℝ), W.p s < u :=
    W.p_tendsto_one.eventually (Iio_mem_nhds hu)
  have hpos : ∀ᶠ s in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
  obtain ⟨s, hs⟩ := (hmem.and (hpos.and hlt)).exists
  exact ⟨s, ⟨hs.2.1, hs.2.2⟩, hs.1⟩

theorem crossParam_nonempty {u : ℝ} (hu : 0 < u) :
    {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ W.p s ≤ u}.Nonempty := by
  obtain ⟨s, hs, hps⟩ := W.exists_p_lt hu
  exact ⟨s, ⟨⟨le_of_lt hs.1, le_of_lt hs.2⟩, le_of_lt hps⟩⟩

theorem crossParam_bddBelow {u : ℝ} : BddBelow {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ W.p s ≤ u} :=
  ⟨0, fun _ hs => hs.1.1⟩

theorem crossParam_le_of_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    W.crossParam v ≤ W.crossParam u := by
  unfold crossParam crossParamOf
  apply csInf_le_csInf (W.crossParam_bddBelow (u := v))
  · exact W.crossParam_nonempty hu
  · intro s hs
    exact ⟨hs.1, le_trans hs.2 huv⟩

theorem crossParam_mem {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) : W.crossParam u ∈ Ico (0 : ℝ) 1 := by
  have hu0 : 0 < u := hu.1
  obtain ⟨s0, hs0, hps0⟩ := W.exists_p_lt hu0
  have hle : W.crossParam u ≤ s0 :=
    csInf_le W.crossParam_bddBelow ⟨⟨le_of_lt hs0.1, le_of_lt hs0.2⟩, le_of_lt hps0⟩
  refine ⟨?_, lt_of_le_of_lt hle hs0.2⟩
  exact le_csInf (W.crossParam_nonempty hu0) (fun s hs => hs.1.1)

/-- Right value of the side mass at the crossing: `p(c(u)) ≤ u`. -/
theorem p_crossParam_le {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.p (W.crossParam u) ≤ u := by
  set s := W.crossParam u with hsdef
  have hs_inf : s = sInf {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u} := by
    rw [hsdef]; rfl
  have hs : s ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hAne : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u}.Nonempty := W.crossParam_nonempty hu.1
  have hev : ∀ᶠ s' in 𝓝[>] s, W.p s' ≤ u := by
    filter_upwards [Ioo_mem_nhdsGT hs.2] with s' hs'
    have hex : ∃ t ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u}, t < s' := by
      by_contra h
      have hle : s' ≤ sInf {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u} := by
        apply le_csInf hAne
        intro t ht
        by_contra hlt
        exact h ⟨t, ht, lt_of_not_ge hlt⟩
      linarith [hle, hs'.1, hs_inf]
    obtain ⟨t, ht, hts'⟩ := hex
    exact le_trans (W.p_antitone ht.1 ⟨le_of_lt (lt_of_le_of_lt hs.1 hs'.1),
      le_of_lt hs'.2⟩ (le_of_lt hts')) ht.2
  exact le_of_tendsto (W.p_right hs) hev

/-- Upper value of the fibre at the crossing: `u ≤ q(c(u))`. -/
theorem le_q_crossParam {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    u ≤ W.q (W.crossParam u) := by
  set s := W.crossParam u with hsdef
  have hs : s ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · have hq : W.q (W.crossParam u) = W.d := by
      rw [← hsdef, ← hs0, W.q_zero]
    rw [hq]
    exact hu.2
  · have hev : ∀ᶠ t in 𝓝[<] s, u ≤ W.p t := by
      filter_upwards [Ioo_mem_nhdsLT hs_pos] with t ht
      have htA : t ∉ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u} := by
        intro hmem
        have hle : W.crossParam u ≤ t := csInf_le W.crossParam_bddBelow hmem
        rw [← hsdef] at hle
        linarith [hle, ht.2]
      by_contra hlt
      exact htA ⟨⟨le_of_lt ht.1, le_of_lt (lt_trans ht.2 hs.2)⟩, le_of_lt (lt_of_not_ge hlt)⟩
    exact ge_of_tendsto (W.q_left ⟨hs_pos, hs.2⟩) hev

/-- Crossing-fibre identity (6.2), including the base-point exception `q 0 = d`. -/
theorem crossParam_eq_iff {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    W.crossParam u = s ↔ W.p s ≤ u ∧ u ≤ W.q s := by
  constructor
  · rintro rfl
    exact ⟨W.p_crossParam_le hu, W.le_q_crossParam hu⟩
  · rintro ⟨hps, huq⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · -- Base point: `p 0 = q 0 = d`, so `u = d` and `crossParam d = 0`.
      have hp0 : W.d ≤ u := by simpa [W.p_zero] using hps
      have hud : u = W.d := le_antisymm hu.2 hp0
      subst hud
      unfold crossParam crossParamOf
      have hmem : (0 : ℝ) ∈ {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ W.p s ≤ W.d} := by
        refine ⟨⟨le_refl 0, by norm_num⟩, ?_⟩
        rw [W.p_zero]
      have hle : sInf {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ W.p s ≤ W.d} ≤ 0 :=
        csInf_le W.crossParam_bddBelow hmem
      have hge : 0 ≤ sInf {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ W.p s ≤ W.d} :=
        le_csInf (W.crossParam_nonempty W.hd) (fun t ht => ht.1.1)
      exact le_antisymm hle hge
    · apply le_antisymm
      · by_contra hlt
        have hmem : s ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ W.p t ≤ u} :=
          ⟨⟨le_of_lt hs_pos, le_of_lt hs.2⟩, hps⟩
        exact hlt (csInf_le W.crossParam_bddBelow hmem)
      · apply le_csInf (W.crossParam_nonempty hu.1)
        intro t ht
        by_contra hlt
        have ht_lt : t < s := lt_of_not_ge hlt
        have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.1, lt_trans ht_lt hs.2⟩
        have hsep := W.sep ht_mem hs ht_lt
        linarith [hsep, ht.2, huq]

theorem crossParam_zero_of_eq_zero {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d)
    (h : W.crossParam u = 0) : u = W.d := by
  have hp := W.p_crossParam_le hu
  rw [h, W.p_zero] at hp
  exact le_antisymm hu.2 hp

theorem crossParam_zero_iff {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.crossParam u = 0 ↔ u = W.d := by
  constructor
  · exact W.crossParam_zero_of_eq_zero hu
  · rintro rfl
    exact (W.crossParam_eq_iff hu ⟨le_refl 0, by norm_num⟩).2 ⟨by rw [W.p_zero], by rw [W.q_zero]⟩

/-- Point-level form of the crossing-fibre identity (6.2). -/
theorem cross_eq_iff {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    W.cross u = W.pt s ↔ W.p s ≤ u ∧ u ≤ W.q s := by
  unfold cross
  have hmem : W.crossParam u ∈ Icc (0 : ℝ) 1 :=
    ⟨(W.crossParam_mem hu).1, le_of_lt (W.crossParam_mem hu).2⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_of_lt hs.2⟩
  constructor
  · intro hpt
    exact (W.crossParam_eq_iff hu hs).1 (W.pt_inj hmem hs' hpt)
  · intro h
    rw [(W.crossParam_eq_iff hu hs).2 h]

/-- The base point exception: `c(u) = b` if and only if `u = d`. -/
theorem cross_eq_base_iff {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.cross u = W.b ↔ u = W.d := by
  unfold cross
  constructor
  · intro h
    have hpt : W.pt (W.crossParam u) = W.pt 0 := by
      rw [h, W.pt_zero]
    have hmem : W.crossParam u ∈ Icc (0 : ℝ) 1 :=
      ⟨(W.crossParam_mem hu).1, le_of_lt (W.crossParam_mem hu).2⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
    exact W.crossParam_zero_of_eq_zero hu (W.pt_inj hmem h0 hpt)
  · intro h
    rw [W.crossParam_zero_iff hu |>.2 h]
    exact W.pt_zero

/-! ### (ii) Recovery of clocks by a running minimum of slopes (6.3) -/

/-- The running minimum of slopes `D_{F,a}(u) = inf_{0 < v ≤ u} (F(a+v) - F(a)) / v`. -/
noncomputable def slopeValue (u : ℝ) : ℝ :=
  sInf ((fun v : ℝ => (W.F (W.a + v) - W.F W.a) / v) '' Ioc (0 : ℝ) u)

/-- The running minimum of slopes is attained at `τ (c(u))`. -/
theorem isLeast_slopeValue {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    IsLeast ((fun v : ℝ => (W.F (W.a + v) - W.F W.a) / v) '' Ioc (0 : ℝ) u)
      (W.τ (W.crossParam u)) := by
  set s := W.crossParam u with hsdef
  have hs : s ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hu0 : 0 < u := hu.1
  constructor
  · have hps_pos : 0 < W.p s := W.p_pos hs
    have hps_le : W.p s ≤ u := W.p_crossParam_le hu
    refine ⟨W.p s, ⟨hps_pos, hps_le⟩, ?_⟩
    dsimp only
    rw [W.slope_at_p hs]
    field_simp [ne_of_gt hps_pos]
  · rintro _ ⟨v, hv, rfl⟩
    have hv0 : 0 < v := hv.1
    have hvu : v ≤ u := hv.2
    have hv_mem : v ∈ Ioc (0 : ℝ) W.d := ⟨hv0, le_trans hvu hu.2⟩
    set t := W.crossParam v with htdef
    have ht : t ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hv_mem
    have hts : s ≤ t := W.crossParam_le_of_le hv0 hvu
    have hτ : W.τ s ≤ W.τ t := by
      rcases lt_or_eq_of_le hts with hlt | heq
      · exact le_of_lt (W.τ_strictMono hs ht hlt)
      · rw [heq]
    have hge : W.τ t * v ≤ W.F (W.a + v) - W.F W.a := W.slope_ge hv_mem
    have hmul : W.τ s * v ≤ W.F (W.a + v) - W.F W.a :=
      le_trans (mul_le_mul_of_nonneg_right hτ (le_of_lt hv0)) hge
    exact (le_div_iff₀ hv0).2 hmul

/-- Slope recovery (6.3): `D_{F,a}(u) = τ_{c(u)}`. -/
theorem slopeValue_eq_clock {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.slopeValue u = W.τ (W.crossParam u) := by
  unfold slopeValue
  exact (W.isLeast_slopeValue hu).csInf_eq

/-- The level sets of the running minimum of slopes are exactly the crossing fibres. -/
theorem levelSet_eq_fiber {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) (hv : v ∈ Ioc (0 : ℝ) W.d) :
    W.slopeValue v = W.slopeValue u ↔
      W.p (W.crossParam u) ≤ v ∧ v ≤ W.q (W.crossParam u) := by
  rw [W.slopeValue_eq_clock hv, W.slopeValue_eq_clock hu]
  have hs : W.crossParam u ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have ht : W.crossParam v ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hv
  constructor
  · intro hτ
    have hEq : W.crossParam u = W.crossParam v :=
      W.τ_strictMono.injOn hs ht hτ.symm
    rw [hEq]
    exact ⟨W.p_crossParam_le hv, W.le_q_crossParam hv⟩
  · intro h
    have hEq : W.crossParam v = W.crossParam u := (W.crossParam_eq_iff hv hs).2 h
    rw [hEq]

/-! ### (iii) Matching two spines with equal Pac-Man paths -/

/-- Two accessible spines (possibly in different metric spaces) are matched if they have the same
offset and width and their Pac-Man paths agree on the crossing window. -/
structure MatchedSpines {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (W : AccessibleSpine X) (W' : AccessibleSpine Y) : Prop where
  offset_eq : W'.a = W.a
  width_eq : W'.d = W.d
  base_eq : W.F W.a = W'.F W'.a
  path_eq : ∀ ⦃u : ℝ⦄, u ∈ Ioc (0 : ℝ) W.d → W.F (W.a + u) = W'.F (W'.a + u)

theorem MatchedSpines.symm {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {W : AccessibleSpine X} {W' : AccessibleSpine Y} (h : MatchedSpines W W') :
    MatchedSpines W' W where
  offset_eq := h.offset_eq.symm
  width_eq := h.width_eq.symm
  base_eq := h.base_eq.symm
  path_eq := by
    intro u hu
    have hu' : u ∈ Ioc (0 : ℝ) W.d := by rwa [← h.width_eq]
    exact (h.path_eq hu').symm

/-- Equality of the running minimum of slopes for matched spines. -/
theorem slopeValue_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {W : AccessibleSpine X} {W' : AccessibleSpine Y} (h : MatchedSpines W W')
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.slopeValue u = W'.slopeValue u := by
  unfold slopeValue
  congr 1
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    have hvW : v ∈ Ioc (0 : ℝ) W.d := ⟨hv.1, le_trans hv.2 hu.2⟩
    have hFv : W.F (W.a + v) = W'.F (W.a + v) := by
      have := h.path_eq hvW
      rwa [h.offset_eq] at this
    have hF0 : W.F W.a = W'.F W.a := by
      have := h.base_eq
      rwa [h.offset_eq] at this
    dsimp only
    rw [h.offset_eq, ← hFv, ← hF0]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    have hvW : v ∈ Ioc (0 : ℝ) W.d := ⟨hv.1, le_trans hv.2 hu.2⟩
    have hFv : W.F (W.a + v) = W'.F (W.a + v) := by
      have := h.path_eq hvW
      rwa [h.offset_eq] at this
    have hF0 : W.F W.a = W'.F W.a := by
      have := h.base_eq
      rwa [h.offset_eq] at this
    dsimp only
    rw [h.offset_eq, hFv, hF0]

/-- Matched crossings have the same clock. -/
theorem matched_clock_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {W : AccessibleSpine X} {W' : AccessibleSpine Y} (h : MatchedSpines W W')
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.τ (W.crossParam u) = W'.τ (W'.crossParam u) := by
  have hu' : u ∈ Ioc (0 : ℝ) W'.d := by rwa [h.width_eq]
  rw [← W.slopeValue_eq_clock hu, ← W'.slopeValue_eq_clock hu']
  exact W.slopeValue_eq h hu

/-- The two crossing fibres at the same appetite coincide. -/
theorem fiber_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {W : AccessibleSpine X} {W' : AccessibleSpine Y} (h : MatchedSpines W W')
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) (hv : v ∈ Ioc (0 : ℝ) W.d) :
    (W.p (W.crossParam u) ≤ v ∧ v ≤ W.q (W.crossParam u)) ↔
      (W'.p (W'.crossParam u) ≤ v ∧ v ≤ W'.q (W'.crossParam u)) := by
  have hu' : u ∈ Ioc (0 : ℝ) W'.d := by rwa [h.width_eq]
  have hv' : v ∈ Ioc (0 : ℝ) W'.d := by rwa [h.width_eq]
  rw [← W.levelSet_eq_fiber hu hv, ← W'.levelSet_eq_fiber hu' hv']
  rw [W.slopeValue_eq h hv, W.slopeValue_eq h hu]

/-- Matched crossings have the same side mass `p`. -/
theorem matched_p_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {W : AccessibleSpine X} {W' : AccessibleSpine Y} (h : MatchedSpines W W')
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.p (W.crossParam u) = W'.p (W'.crossParam u) := by
  set s := W.crossParam u with hsdef
  set s' := W'.crossParam u with hs'def
  have hs : s ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hs' : s' ∈ Ico (0 : ℝ) 1 := W'.crossParam_mem (by rwa [h.width_eq])
  have hps_mem : W.p s ∈ Ioc (0 : ℝ) W.d :=
    ⟨W.p_pos hs, W.p_le_d ⟨hs.1, le_of_lt hs.2⟩⟩
  have hp's_mem : W'.p s' ∈ Ioc (0 : ℝ) W.d := by
    rw [← h.width_eq]
    exact ⟨W'.p_pos hs', W'.p_le_d ⟨hs'.1, le_of_lt hs'.2⟩⟩
  have h1 : W'.p s' ≤ W.p s ∧ W.p s ≤ W'.q s' :=
    (W.fiber_iff h hu hps_mem).1 ⟨le_rfl, W.p_le_q hs⟩
  have h2 : W.p s ≤ W'.p s' ∧ W'.p s' ≤ W.q s :=
    (W.fiber_iff h hu hp's_mem).2 ⟨le_rfl, W'.p_le_q hs'⟩
  exact le_antisymm h2.1 h1.1

/-- Matched crossings have the same upper fibre endpoint `q`. -/
theorem matched_q_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {W : AccessibleSpine X} {W' : AccessibleSpine Y} (h : MatchedSpines W W')
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    W.q (W.crossParam u) = W'.q (W'.crossParam u) := by
  set s := W.crossParam u with hsdef
  set s' := W'.crossParam u with hs'def
  have hs : s ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hs' : s' ∈ Ico (0 : ℝ) 1 := W'.crossParam_mem (by rwa [h.width_eq])
  have hqs_mem : W.q s ∈ Ioc (0 : ℝ) W.d :=
    ⟨lt_of_lt_of_le (W.p_pos hs) (W.p_le_q hs), W.q_le_d hs⟩
  have hq's_mem : W'.q s' ∈ Ioc (0 : ℝ) W.d := by
    rw [← h.width_eq]
    exact ⟨lt_of_lt_of_le (W'.p_pos hs') (W'.p_le_q hs'), W'.q_le_d hs'⟩
  have h3 : W'.p s' ≤ W.q s ∧ W.q s ≤ W'.q s' :=
    (W.fiber_iff h hu hqs_mem).1 ⟨W.p_le_q hs, le_rfl⟩
  have h4 : W.p s ≤ W'.q s' ∧ W'.q s' ≤ W.q s :=
    (W.fiber_iff h hu hq's_mem).2 ⟨W'.p_le_q hs', le_rfl⟩
  exact le_antisymm h3.2 h4.2

variable {Y : Type*} [MetricSpace Y]

/-- The parameter on the second spine matched to `s ∈ [0, 1)` on the first spine. -/
noncomputable def matchParam (W : AccessibleSpine X) (W' : AccessibleSpine Y) (s : ℝ) : ℝ :=
  W'.crossParam (W.p s)

theorem matchParam_mem {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    matchParam W W' s ∈ Ico (0 : ℝ) 1 := by
  apply W'.crossParam_mem
  rw [h.width_eq]
  exact ⟨W.p_pos hs, W.p_le_d ⟨hs.1, le_of_lt hs.2⟩⟩

theorem matchParam_clock {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    W'.τ (matchParam W W' s) = W.τ s := by
  have hps : W.p s ∈ Ioc (0 : ℝ) W.d :=
    ⟨W.p_pos hs, W.p_le_d ⟨hs.1, le_of_lt hs.2⟩⟩
  have hps' : W.p s ∈ Ioc (0 : ℝ) W'.d := by rwa [h.width_eq]
  have hcp : W.crossParam (W.p s) = s := (W.crossParam_eq_iff hps hs).2 ⟨le_rfl, W.p_le_q hs⟩
  unfold matchParam
  rw [← W'.slopeValue_eq_clock hps', ← W.slopeValue_eq h hps, W.slopeValue_eq_clock hps, hcp]

theorem matchParam_p {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    W'.p (matchParam W W' s) = W.p s := by
  have hps : W.p s ∈ Ioc (0 : ℝ) W.d :=
    ⟨W.p_pos hs, W.p_le_d ⟨hs.1, le_of_lt hs.2⟩⟩
  have hcp : W.crossParam (W.p s) = s := (W.crossParam_eq_iff hps hs).2 ⟨le_rfl, W.p_le_q hs⟩
  unfold matchParam
  rw [← W.matched_p_eq h hps, hcp]

theorem matchParam_q {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    W'.q (matchParam W W' s) = W.q s := by
  have hps : W.p s ∈ Ioc (0 : ℝ) W.d :=
    ⟨W.p_pos hs, W.p_le_d ⟨hs.1, le_of_lt hs.2⟩⟩
  have hcp : W.crossParam (W.p s) = s := (W.crossParam_eq_iff hps hs).2 ⟨le_rfl, W.p_le_q hs⟩
  unfold matchParam
  rw [← W.matched_q_eq h hps, hcp]

theorem matchParam_crossParam {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) W.d) :
    matchParam W W' (W.crossParam u) = W'.crossParam u := by
  have hs : W.crossParam u ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hm : matchParam W W' (W.crossParam u) ∈ Ico (0 : ℝ) 1 := matchParam_mem h hs
  have hs' : W'.crossParam u ∈ Ico (0 : ℝ) 1 := W'.crossParam_mem (by rwa [h.width_eq])
  apply W'.τ_strictMono.injOn hm hs'
  rw [W.matchParam_clock h hs, W.matched_clock_eq h hu]

theorem tau_le_iff (W : AccessibleSpine X) {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1) :
    W.τ s ≤ W.τ s' ↔ s ≤ s' := by
  constructor
  · intro h
    by_contra hlt
    have hs'_lt : s' < s := lt_of_not_ge hlt
    have := W.τ_strictMono hs' hs hs'_lt
    linarith
  · intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact le_of_lt (W.τ_strictMono hs hs' hlt)
    · exact le_rfl

theorem tau_lt_iff (W : AccessibleSpine X) {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1) :
    W.τ s < W.τ s' ↔ s < s' := by
  constructor
  · intro h
    by_contra hle
    have hle' : s' ≤ s := le_of_not_gt hle
    have := (W.tau_le_iff hs' hs).2 hle'
    linarith
  · intro h
    exact W.τ_strictMono hs hs' h

theorem matchParam_order_iff {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1) :
    matchParam W W' s ≤ matchParam W W' s' ↔ s ≤ s' := by
  rw [← W.tau_le_iff hs hs', ← W'.tau_le_iff (matchParam_mem h hs) (matchParam_mem h hs')]
  rw [W.matchParam_clock h hs, W.matchParam_clock h hs']

theorem matchParam_lt_iff {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1) :
    matchParam W W' s < matchParam W W' s' ↔ s < s' := by
  rw [← W.tau_lt_iff hs hs', ← W'.tau_lt_iff (matchParam_mem h hs) (matchParam_mem h hs')]
  rw [W.matchParam_clock h hs, W.matchParam_clock h hs']

theorem matchParam_zero {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') : matchParam W W' 0 = 0 := by
  unfold matchParam
  rw [W.p_zero, ← h.width_eq]
  exact (W'.crossParam_zero_iff ⟨W'.hd, le_refl _⟩).2 rfl

theorem matchParam_symm {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    matchParam W' W (matchParam W W' s) = s := by
  have hps : W.p s ∈ Ioc (0 : ℝ) W.d :=
    ⟨W.p_pos hs, W.p_le_d ⟨hs.1, le_of_lt hs.2⟩⟩
  change W.crossParam (W'.p (matchParam W W' s)) = s
  rw [W.matchParam_p h hs]
  exact (W.crossParam_eq_iff hps hs).2 ⟨le_rfl, W.p_le_q hs⟩

/-- The branchpoints of the spine, parameterized by `s ∈ (0, 1)` with `p s < q s`. -/
def SpineBranchpoint (W : AccessibleSpine X) (s : ℝ) : Prop :=
  s ∈ Ico (0 : ℝ) 1 ∧ 0 < s ∧ W.p s < W.q s

theorem matchParam_isBranchpoint {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s : ℝ} (hs : W.SpineBranchpoint s) :
    W'.SpineBranchpoint (matchParam W W' s) := by
  have hm : matchParam W W' s ∈ Ico (0 : ℝ) 1 := matchParam_mem h hs.1
  refine ⟨hm, ?_, ?_⟩
  · rw [← W.matchParam_zero h]
    exact (W.matchParam_lt_iff h ⟨le_refl 0, by norm_num⟩ hs.1).2 hs.2.1
  · rw [W.matchParam_p h hs.1, W.matchParam_q h hs.1]
    exact hs.2.2

/-- The order- and clock-preserving bijection between the branchpoints of two matched spines. -/
noncomputable def branchEquiv {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') :
    {s : ℝ // W.SpineBranchpoint s} ≃ {s' : ℝ // W'.SpineBranchpoint s'} where
  toFun s := ⟨matchParam W W' s.1, matchParam_isBranchpoint h s.2⟩
  invFun s' := ⟨matchParam W' W s'.1, matchParam_isBranchpoint h.symm s'.2⟩
  left_inv s := Subtype.ext (matchParam_symm h s.2.1)
  right_inv s' := Subtype.ext (matchParam_symm h.symm s'.2.1)

theorem branchEquiv_clock {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') (s : {s : ℝ // W.SpineBranchpoint s}) :
    W'.τ (branchEquiv h s).1 = W.τ s.1 :=
  matchParam_clock h s.2.1

theorem branchEquiv_p {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') (s : {s : ℝ // W.SpineBranchpoint s}) :
    W'.p (branchEquiv h s).1 = W.p s.1 :=
  matchParam_p h s.2.1

theorem branchEquiv_q {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') (s : {s : ℝ // W.SpineBranchpoint s}) :
    W'.q (branchEquiv h s).1 = W.q s.1 :=
  matchParam_q h s.2.1

theorem branchEquiv_order {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') (s t : {s : ℝ // W.SpineBranchpoint s}) :
    (branchEquiv h s).1 ≤ (branchEquiv h t).1 ↔ s.1 ≤ t.1 :=
  matchParam_order_iff h s.2.1 t.2.1

/-- Packaged form of the branchpoint bijection (6.3). -/
theorem branchpoint_bijection {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') :
    ∃ e : {s : ℝ // W.SpineBranchpoint s} ≃ {s' : ℝ // W'.SpineBranchpoint s'},
      (∀ s, W'.τ (e s).1 = W.τ s.1) ∧
      (∀ s, W'.p (e s).1 = W.p s.1 ∧ W'.q (e s).1 = W.q s.1) ∧
      (∀ s t, (e s).1 ≤ (e t).1 ↔ s.1 ≤ t.1) :=
  ⟨branchEquiv h, branchEquiv_clock h, fun s => ⟨branchEquiv_p h s, branchEquiv_q h s⟩,
    branchEquiv_order h⟩

/-! ### (iii) Distances by bisection (6.4) -/

/-- The bisection bound (6.4): for matched spines, the distance error is at most
`2^{-n} (τ_{s'} - τ_s) (p_s - p_{s'})` for every `n`. -/
theorem dist_error_le_pow {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') (n : ℕ) :
    ∀ ⦃s s' : ℝ⦄, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 → s ≤ s' →
      |dist (W.pt s) (W.pt s') -
          dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' s'))|
        ≤ (1 / 2 : ℝ) ^ n * (W.τ s' - W.τ s) * (W.p s - W.p s') := by
  induction n with
  | zero =>
      intro s s' hs hs' hss'
      have hm : matchParam W W' s ∈ Ico (0 : ℝ) 1 := matchParam_mem h hs
      have hm' : matchParam W W' s' ∈ Ico (0 : ℝ) 1 := matchParam_mem h hs'
      have hmm : matchParam W W' s ≤ matchParam W W' s' :=
        (W.matchParam_order_iff h hs hs').2 hss'
      have hτ_eq : W'.τ (matchParam W W' s') - W'.τ (matchParam W W' s) =
          W.τ s' - W.τ s := by
        rw [W.matchParam_clock h hs', W.matchParam_clock h hs]
      have hp_eq : W'.p (matchParam W W' s) = W.p s := W.matchParam_p h hs
      have hp'_eq : W'.p (matchParam W W' s') = W.p s' := W.matchParam_p h hs'
      have hτ_nonneg : 0 ≤ W.τ s' - W.τ s := by
        rcases lt_or_eq_of_le hss' with hlt | rfl
        · linarith [W.τ_strictMono hs hs' hlt]
        · simp
      have hp_anti : W.p s' ≤ W.p s :=
        W.p_antitone ⟨hs.1, le_of_lt hs.2⟩ ⟨hs'.1, le_of_lt hs'.2⟩ hss'
      have hL_le_U : W.p s' * (W.τ s' - W.τ s) ≤ W.p s * (W.τ s' - W.τ s) :=
        mul_le_mul_of_nonneg_right hp_anti hτ_nonneg
      have hdW : dist (W.pt s) (W.pt s') ∈
          Icc (W.p s' * (W.τ s' - W.τ s)) (W.p s * (W.τ s' - W.τ s)) :=
        ⟨W.dist_lower hs hs' hss', W.dist_upper hs hs' hss'⟩
      have hdW' : dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' s')) ∈
          Icc (W.p s' * (W.τ s' - W.τ s)) (W.p s * (W.τ s' - W.τ s)) := by
        refine ⟨?_, ?_⟩
        · have h := W'.dist_lower hm hm' hmm
          rwa [hτ_eq, hp'_eq] at h
        · have h := W'.dist_upper hm hm' hmm
          rwa [hτ_eq, hp_eq] at h
      rw [show (1 / 2 : ℝ) ^ (0 : ℕ) = 1 by norm_num, one_mul]
      rw [show (W.τ s' - W.τ s) * (W.p s - W.p s') =
          W.p s * (W.τ s' - W.τ s) - W.p s' * (W.τ s' - W.τ s) by ring]
      rw [abs_le]
      constructor <;> linarith [hdW.1, hdW.2, hdW'.1, hdW'.2, hL_le_U]
  | succ n ih =>
      intro s s' hs hs' hss'
      by_cases heq : s = s'
      · subst heq
        simp
      · have hlt : s < s' := lt_of_le_of_ne hss' heq
        set t := (W.τ s + W.τ s') / 2 with htdef
        have hτ_lt : W.τ s < W.τ s' := W.τ_strictMono hs hs' hlt
        have ht_left : W.τ s < t := by rw [htdef]; linarith
        have ht_right : t < W.τ s' := by rw [htdef]; linarith
        have hcont : ContinuousOn W.τ (Icc s s') := by
          apply W.τ_continuous.mono
          intro x hx
          exact ⟨le_trans hs.1 hx.1, lt_of_le_of_lt hx.2 hs'.2⟩
        have ht_mem : t ∈ W.τ '' Icc s s' :=
          intermediate_value_Icc hss' hcont ⟨le_of_lt ht_left, le_of_lt ht_right⟩
        obtain ⟨z, hz_Icc, hzτ⟩ := ht_mem
        have hz : z ∈ Ico (0 : ℝ) 1 :=
          ⟨le_trans hs.1 hz_Icc.1, lt_of_le_of_lt hz_Icc.2 hs'.2⟩
        have hsz : s ≤ z := hz_Icc.1
        have hzz' : z ≤ s' := hz_Icc.2
        have hm : matchParam W W' s ∈ Ico (0 : ℝ) 1 := matchParam_mem h hs
        have hmz : matchParam W W' z ∈ Ico (0 : ℝ) 1 := matchParam_mem h hz
        have hm' : matchParam W W' s' ∈ Ico (0 : ℝ) 1 := matchParam_mem h hs'
        have hmmz : matchParam W W' s ≤ matchParam W W' z :=
          (W.matchParam_order_iff h hs hz).2 hsz
        have hmzm' : matchParam W W' z ≤ matchParam W W' s' :=
          (W.matchParam_order_iff h hz hs').2 hzz'
        have hdistW : dist (W.pt s) (W.pt s') =
            dist (W.pt s) (W.pt z) + dist (W.pt z) (W.pt s') :=
          W.dist_add ⟨hs.1, le_of_lt hs.2⟩ ⟨hz.1, le_of_lt hz.2⟩
            ⟨hs'.1, le_of_lt hs'.2⟩ hsz hzz'
        have hdistW' : dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' s')) =
            dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' z)) +
              dist (W'.pt (matchParam W W' z)) (W'.pt (matchParam W W' s')) :=
          W'.dist_add ⟨hm.1, le_of_lt hm.2⟩ ⟨hmz.1, le_of_lt hmz.2⟩
            ⟨hm'.1, le_of_lt hm'.2⟩ hmmz hmzm'
        have h1 := ih hs hz hsz
        have h2 := ih hz hs' hzz'
        have htri : |dist (W.pt s) (W.pt s') -
              dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' s'))| ≤
            |dist (W.pt s) (W.pt z) -
              dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' z))| +
            |dist (W.pt z) (W.pt s') -
              dist (W'.pt (matchParam W W' z)) (W'.pt (matchParam W W' s'))| := by
          rw [hdistW, hdistW']
          calc |(dist (W.pt s) (W.pt z) + dist (W.pt z) (W.pt s')) -
                (dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' z)) +
                  dist (W'.pt (matchParam W W' z)) (W'.pt (matchParam W W' s')))| 
              = |(dist (W.pt s) (W.pt z) -
                    dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' z))) +
                  (dist (W.pt z) (W.pt s') -
                    dist (W'.pt (matchParam W W' z)) (W'.pt (matchParam W W' s')))| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have hsum : |dist (W.pt s) (W.pt z) -
              dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' z))| +
            |dist (W.pt z) (W.pt s') -
              dist (W'.pt (matchParam W W' z)) (W'.pt (matchParam W W' s'))| ≤
            (1 / 2 : ℝ) ^ (n + 1) * (W.τ s' - W.τ s) * (W.p s - W.p s') := by
          refine le_trans (add_le_add h1 h2) (le_of_eq ?_)
          rw [pow_succ, hzτ, htdef]
          ring
        exact le_trans htri hsum

/-- Exact distance equality on the spine for two matched spines (6.4). -/
theorem dist_eq_of_matched {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) (hss' : s ≤ s') :
    dist (W.pt s) (W.pt s') =
      dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' s')) := by
  have hK_nonneg : 0 ≤ (W.τ s' - W.τ s) * (W.p s - W.p s') := by
    have hτ : 0 ≤ W.τ s' - W.τ s := by
      rcases lt_or_eq_of_le hss' with hlt | rfl
      · linarith [W.τ_strictMono hs hs' hlt]
      · simp
    have hp : 0 ≤ W.p s - W.p s' := by
      have := W.p_antitone ⟨hs.1, le_of_lt hs.2⟩ ⟨hs'.1, le_of_lt hs'.2⟩ hss'
      linarith
    exact mul_nonneg hτ hp
  set K := (W.τ s' - W.τ s) * (W.p s - W.p s') with hKdef
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * K) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    simpa [K] using hpow.mul tendsto_const_nhds
  have hle : |dist (W.pt s) (W.pt s') -
      dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' s'))| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards with n
    simpa [K, mul_assoc] using W.dist_error_le_pow h n hs hs' hss'
  have hzero : |dist (W.pt s) (W.pt s') -
      dist (W'.pt (matchParam W W' s)) (W'.pt (matchParam W W' s'))| = 0 :=
    le_antisymm hle (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Distances between matched crossings agree (6.4). -/
theorem cross_dist_eq {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {u v : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) W.d) (hv : v ∈ Ioc (0 : ℝ) W.d) :
    dist (W.cross u) (W.cross v) = dist (W'.cross u) (W'.cross v) := by
  have hs : W.crossParam u ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hu
  have hs' : W.crossParam v ∈ Ico (0 : ℝ) 1 := W.crossParam_mem hv
  have hms : matchParam W W' (W.crossParam u) = W'.crossParam u :=
    W.matchParam_crossParam h hu
  have hms' : matchParam W W' (W.crossParam v) = W'.crossParam v :=
    W.matchParam_crossParam h hv
  rcases le_total (W.crossParam u) (W.crossParam v) with hle | hle
  · have hd := W.dist_eq_of_matched h hs hs' hle
    rw [hms, hms'] at hd
    simpa [cross] using hd
  · have hd := W.dist_eq_of_matched h hs' hs hle
    rw [hms, hms'] at hd
    unfold cross
    rw [dist_comm (W.pt (W.crossParam u)) (W.pt (W.crossParam v)),
      dist_comm (W'.pt (W'.crossParam u)) (W'.pt (W'.crossParam v))]
    exact hd

/-- Away from the base, the abstract branchpoint predicate agrees with `IsBranchpoint`. -/
theorem isBranchpoint_iff_spineBranchpoint (W : AccessibleSpine X) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hne : s ≠ 0) :
    IsBranchpoint (W.pt s) ↔ W.SpineBranchpoint s := by
  rw [W.branch_iff hs hne]
  constructor
  · intro h
    exact ⟨hs, lt_of_le_of_ne hs.1 (Ne.symm hne), h⟩
  · intro h
    exact h.2.2

/-- Away from the base, the branchpoint predicate is equivalent to `p s < q s` (6.2). -/
theorem p_lt_q_iff_isBranchpoint (W : AccessibleSpine X) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hne : s ≠ 0) :
    W.p s < W.q s ↔ IsBranchpoint (W.pt s) :=
  (W.branch_iff hs hne).symm

/-- Matching preserves the real-tree branchpoint predicate away from the base. -/
theorem matchParam_isBranchpoint_iff {W : AccessibleSpine X} {W' : AccessibleSpine Y}
    (h : MatchedSpines W W') {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hne : s ≠ 0) :
    IsBranchpoint (W'.pt (matchParam W W' s)) ↔ IsBranchpoint (W.pt s) := by
  have hm : matchParam W W' s ∈ Ico (0 : ℝ) 1 := matchParam_mem h hs
  have hmne : matchParam W W' s ≠ 0 := by
    intro h0
    have hsym := W.matchParam_symm h hs
    rw [h0, W'.matchParam_zero h.symm] at hsym
    exact hne hsym.symm
  rw [W'.branch_iff hm hmne, W.branch_iff hs hne, W.matchParam_p h hs, W.matchParam_q h hs]

end AccessibleSpine

end AdditiveCoalescentCoupling.Spine
