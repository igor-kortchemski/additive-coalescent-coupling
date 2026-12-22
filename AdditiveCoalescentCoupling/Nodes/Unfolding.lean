module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Recovery

/-!
# Definitional API for the frozen constructions

This file contains only unfolding equations and the direct specifications of the choice and limit
constructions in `Defs`.  In particular, the stopping and finite-record formulas need no geometric
hypotheses.  The one genealogical input needed for `basePoint_spec` is kept as an explicit
hypothesis.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable (T : RoutedTree X)

/-! ## Elementary equations -/

@[simp] theorem mass_def (S : Set X) : T.mass S = (T.ν : Measure X).real S := rfl

@[simp] theorem τ_def [BorelSpace X] (x : X) : T.τ x = clock T.root (T.ν : Measure X) x := rfl

/-! ## Pac-Man states -/

/-- A stopped state is left unchanged by `pacStep`, except that its meal is reset to zero. -/
@[simp] theorem pacStep_stopped (s : PacState X) (hs : s.stopped = true) :
    T.pacStep s = {s with meal := 0} := by
  simp [pacStep, hs]

@[simp] theorem pacStep_stopped_B (s : PacState X) (hs : s.stopped = true) :
    (T.pacStep s).B = s.B := by simp [hs]

@[simp] theorem pacStep_stopped_L (s : PacState X) (hs : s.stopped = true) :
    (T.pacStep s).L = s.L := by simp [hs]

@[simp] theorem pacStep_stopped_H (s : PacState X) (hs : s.stopped = true) :
    (T.pacStep s).H = s.H := by simp [hs]

@[simp] theorem pacStep_stopped_meal (s : PacState X) (hs : s.stopped = true) :
    (T.pacStep s).meal = 0 := by simp [hs]

@[simp] theorem pacStep_stopped_stopped (s : PacState X) (hs : s.stopped = true) :
    (T.pacStep s).stopped = true := by simp [hs]

/-- The non-stopped branch of one Pac-Man step, before splitting on the new appetite. -/
theorem pacStep_of_not_stopped (s : PacState X) (hs : s.stopped = false) :
    T.pacStep s =
      let B' := T.firstCrossing s.B s.L s.H
      let m := (T.ν : Measure X) (side B' s.L)
      let H' := s.H - m.toReal
      if H' = 0 then ⟨B', s.L, 0, m, true⟩
      else ⟨B', T.Λ (oppSide T.root B' s.L), H', m, false⟩ := by
  simp [pacStep, hs]

/-- The step at which the appetite reaches zero stops and keeps the old target. -/
theorem pacStep_of_not_stopped_of_sub_eq_zero (s : PacState X) (hs : s.stopped = false)
    (hH : s.H - ((T.ν : Measure X)
      (side (T.firstCrossing s.B s.L s.H) s.L)).toReal = 0) :
    T.pacStep s =
      ⟨T.firstCrossing s.B s.L s.H, s.L, 0,
        (T.ν : Measure X) (side (T.firstCrossing s.B s.L s.H) s.L), true⟩ := by
  simp [pacStep, hs, hH]

/-- A non-stopping step chooses the image of the opposite side as its new target. -/
theorem pacStep_of_not_stopped_of_sub_ne_zero (s : PacState X) (hs : s.stopped = false)
    (hH : s.H - ((T.ν : Measure X)
      (side (T.firstCrossing s.B s.L s.H) s.L)).toReal ≠ 0) :
    T.pacStep s =
      ⟨T.firstCrossing s.B s.L s.H,
        T.Λ (oppSide T.root (T.firstCrossing s.B s.L s.H) s.L),
        s.H - ((T.ν : Measure X)
          (side (T.firstCrossing s.B s.L s.H) s.L)).toReal,
        (T.ν : Measure X) (side (T.firstCrossing s.B s.L s.H) s.L), false⟩ := by
  simp [pacStep, hs, hH]

@[simp] theorem pacState_zero (h : ℝ) :
    T.pacState h 0 = ⟨T.root, T.initialTarget, h, 0, false⟩ := rfl

@[simp] theorem pacState_zero_B (h : ℝ) : (T.pacState h 0).B = T.root := rfl
@[simp] theorem pacState_zero_L (h : ℝ) : (T.pacState h 0).L = T.initialTarget := rfl
@[simp] theorem pacState_zero_H (h : ℝ) : (T.pacState h 0).H = h := rfl
@[simp] theorem pacState_zero_meal (h : ℝ) : (T.pacState h 0).meal = 0 := rfl
@[simp] theorem pacState_zero_stopped (h : ℝ) : (T.pacState h 0).stopped = false := rfl

@[simp] theorem pacState_succ (h : ℝ) (n : ℕ) :
    T.pacState h (n + 1) = T.pacStep (T.pacState h n) := rfl

@[simp] theorem pacState_succ_of_stopped (h : ℝ) (n : ℕ)
    (hs : (T.pacState h n).stopped = true) :
    T.pacState h (n + 1) = {T.pacState h n with meal := 0} := by
  rw [pacState_succ, pacStep_stopped _ _ hs]

/-- Once a state is stopped, every later state is the same stopped state with meal zero. -/
theorem pacState_stopped_add_one (h : ℝ) (n : ℕ)
    (hs : (T.pacState h n).stopped = true) (k : ℕ) :
    T.pacState h (n + k + 1) = {T.pacState h n with meal := 0} := by
  induction k with
  | zero => simpa using T.pacState_succ_of_stopped h n hs
  | succ k ih =>
      rw [Nat.add_succ, pacState_succ]
      change T.pacStep (T.pacState h (n + k + 1)) = _
      rw [ih]
      simp [hs]

theorem pacState_stopped_add_one_B (h : ℝ) (n : ℕ)
    (hs : (T.pacState h n).stopped = true) (k : ℕ) :
    (T.pacState h (n + k + 1)).B = (T.pacState h n).B := by
  rw [T.pacState_stopped_add_one h n hs k]

theorem pacState_stopped_add_one_L (h : ℝ) (n : ℕ)
    (hs : (T.pacState h n).stopped = true) (k : ℕ) :
    (T.pacState h (n + k + 1)).L = (T.pacState h n).L := by
  rw [T.pacState_stopped_add_one h n hs k]

theorem pacState_stopped_add_one_H (h : ℝ) (n : ℕ)
    (hs : (T.pacState h n).stopped = true) (k : ℕ) :
    (T.pacState h (n + k + 1)).H = (T.pacState h n).H := by
  rw [T.pacState_stopped_add_one h n hs k]

@[simp] theorem pacState_stopped_add_one_meal (h : ℝ) (n : ℕ)
    (hs : (T.pacState h n).stopped = true) (k : ℕ) :
    (T.pacState h (n + k + 1)).meal = 0 := by
  rw [T.pacState_stopped_add_one h n hs k]

@[simp] theorem pacState_stopped_add_one_stopped (h : ℝ) (n : ℕ)
    (hs : (T.pacState h n).stopped = true) (k : ℕ) :
    (T.pacState h (n + k + 1)).stopped = true := by
  rw [T.pacState_stopped_add_one h n hs k]
  exact hs

/-- A later position is fixed after stopping, with no restriction on the later index. -/
theorem pacState_B_of_stopped_of_le (h : ℝ) {n m : ℕ}
    (hs : (T.pacState h n).stopped = true) (hnm : n ≤ m) :
    (T.pacState h m).B = (T.pacState h n).B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  cases k with
  | zero => rfl
  | succ k => exact T.pacState_stopped_add_one_B h n hs k

@[simp] theorem pacState_meal_eq_zero_of_stopped_of_lt (h : ℝ) {n m : ℕ}
    (hs : (T.pacState h n).stopped = true) (hnm : n < m) :
    (T.pacState h m).meal = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  exact T.pacState_stopped_add_one_meal h n hs k

/-! ## Pac-Man limit and values -/

/-- If the positions are eventually equal to the position at `N`, `pacPoint` is that position. -/
theorem pacPoint_of_eventually_constant (h : I) (N : ℕ)
    (hN : ∀ n ≥ N, (T.pacState h n).B = (T.pacState h N).B) :
    T.pacPoint h = (T.pacState h N).B := by
  exact (tendsto_atTop_of_eventually_const hN).limUnder_eq

/-- The eventually-constant position formula, evaluated at any sufficiently large index. -/
theorem pacPoint_eq_pacState_B (h : I) (N n : ℕ)
    (hN : ∀ m ≥ N, (T.pacState h m).B = (T.pacState h N).B) (hn : N ≤ n) :
    T.pacPoint h = (T.pacState h n).B := by
  rw [T.pacPoint_of_eventually_constant h N hN, hN n hn]

/-- General limit characterization of `pacPoint`. -/
theorem pacPoint_of_tendsto (h : I) (x : X)
    (hx : Tendsto (fun n => (T.pacState h n).B) atTop (𝓝 x)) :
    T.pacPoint h = x := hx.limUnder_eq

/-- After stopping, the Pac-Man point is the position of the stopped state. -/
theorem pacPoint_of_stopped (h : I) (N : ℕ)
    (hN : (T.pacState h N).stopped = true) :
    T.pacPoint h = (T.pacState h N).B := by
  apply T.pacPoint_of_eventually_constant h N
  intro n hn
  exact T.pacState_B_of_stopped_of_le h hN hn

@[simp] theorem pacValueENN_def [BorelSpace X] (h : I) :
    T.pacValueENN h = ∑' n : ℕ,
      T.τ (T.pacState h (n + 1)).B * (T.pacState h (n + 1)).meal := rfl

@[simp] theorem pacValue_def [BorelSpace X] (h : I) : T.pacValue h = (T.pacValueENN h).toReal := rfl

@[simp] theorem driftedPacValue_def [BorelSpace X] (t : ℝ) (h : I) :
    T.driftedPacValue t h = T.pacValue h - t * h := rfl

/-- The `dif_pos` branch of the continuous-function wrapper. -/
@[simp] theorem pacPath_of_continuous [BorelSpace X] (hc : Continuous T.pacValue) :
    T.pacPath = ⟨T.pacValue, hc⟩ := by
  simp [pacPath, hc]

@[simp] theorem pacPath_apply_of_continuous [BorelSpace X] (hc : Continuous T.pacValue) (h : I) :
    T.pacPath h = T.pacValue h := by
  simp [hc]

@[simp] theorem pacPath_of_not_continuous [BorelSpace X] (hc : ¬ Continuous T.pacValue) :
    T.pacPath = 0 := by
  simp [pacPath, hc]

/-! ## Backward record states -/

@[simp] theorem recordStep_stopped (x : X) (s : RecordState X) (hs : s.stopped = true) :
    T.recordStep x s = {s with meal := 0} := by
  simp [recordStep, hs]

@[simp] theorem recordStep_stopped_meal (x : X) (s : RecordState X) (hs : s.stopped = true) :
    (T.recordStep x s).meal = 0 := by simp [hs]

theorem recordStep_of_not_stopped (x : X) (s : RecordState X) (hs : s.stopped = false) :
    T.recordStep x s = by
      classical
      exact ⟨meet s.B x s.L,
        if IsBranchpoint (meet s.B x s.L) then
          T.Λ (oppSide T.root (meet s.B x s.L) s.L)
        else meet s.B x s.L,
        (T.ν : Measure X) (side (meet s.B x s.L) s.L),
        decide (meet s.B x s.L = x)⟩ := by
  classical
  simp [recordStep, hs]

@[simp] theorem recordState_zero (x : X) :
    T.recordState x 0 = ⟨T.root, T.initialTarget, 0, false⟩ := rfl

@[simp] theorem recordState_zero_B (x : X) : (T.recordState x 0).B = T.root := rfl
@[simp] theorem recordState_zero_L (x : X) : (T.recordState x 0).L = T.initialTarget := rfl
@[simp] theorem recordState_zero_meal (x : X) : (T.recordState x 0).meal = 0 := rfl
@[simp] theorem recordState_zero_stopped (x : X) : (T.recordState x 0).stopped = false := rfl

@[simp] theorem recordState_succ (x : X) (n : ℕ) :
    T.recordState x (n + 1) = T.recordStep x (T.recordState x n) := rfl

/-- Once a backward record is stopped, all later states are equal with meal zero. -/
theorem recordState_stopped_add_one (x : X) (n : ℕ)
    (hs : (T.recordState x n).stopped = true) (k : ℕ) :
    T.recordState x (n + k + 1) = {T.recordState x n with meal := 0} := by
  induction k with
  | zero => simp [hs]
  | succ k ih =>
      rw [Nat.add_succ, recordState_succ]
      change T.recordStep x (T.recordState x (n + k + 1)) = _
      rw [ih]
      simp [hs]

@[simp] theorem recordState_stopped_add_one_meal (x : X) (n : ℕ)
    (hs : (T.recordState x n).stopped = true) (k : ℕ) :
    (T.recordState x (n + k + 1)).meal = 0 := by
  rw [T.recordState_stopped_add_one x n hs k]

@[simp] theorem recordState_meal_eq_zero_of_stopped_of_lt (x : X) {n m : ℕ}
    (hs : (T.recordState x n).stopped = true) (hnm : n < m) :
    (T.recordState x m).meal = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  exact T.recordState_stopped_add_one_meal x n hs k

/-- Every record meal is finite, since it is either zero or the mass of a probability measure. -/
theorem recordState_meal_ne_top (x : X) (n : ℕ) : (T.recordState x n).meal ≠ ⊤ := by
  cases n with
  | zero => simp
  | succ n =>
      by_cases hs : (T.recordState x n).stopped = true
      · simp [hs]
      · have hs' : (T.recordState x n).stopped = false := Bool.eq_false_of_not_eq_true hs
        simp [recordState_succ, recordStep, hs', measure_ne_top]

/-! ## `Nat.find` specifications -/

theorem recordLength_eq_natFind (x : X) (h : ∃ n, (T.recordState x n).stopped = true) :
    T.recordLength x = (Nat.find h : ℕ∞) := by
  simp [recordLength, h]

@[simp] theorem recordLength_eq_top (x : X) (h : ¬ ∃ n, (T.recordState x n).stopped = true) :
    T.recordLength x = ⊤ := by
  simp [recordLength, h]

/-- The index selected by `recordLength` is stopped. -/
theorem recordLength_spec (x : X) (h : ∃ n, (T.recordState x n).stopped = true) :
    (T.recordState x (Nat.find h)).stopped = true := Nat.find_spec h

/-- No earlier index is stopped. -/
theorem recordLength_min (x : X) (h : ∃ n, (T.recordState x n).stopped = true)
    {n : ℕ} (hn : n < Nat.find h) : (T.recordState x n).stopped = false := by
  exact Bool.eq_false_of_not_eq_true (Nat.find_min h hn)

/-- The selected stopping index is below every stopping index. -/
theorem recordLength_le_of_stopped (x : X) (h : ∃ n, (T.recordState x n).stopped = true)
    {n : ℕ} (hn : (T.recordState x n).stopped = true) : Nat.find h ≤ n :=
  Nat.find_min' h hn

@[simp] theorem incomingTarget_of_exists (x : X)
    (h : ∃ n, (T.recordState x n).stopped = true) :
    T.incomingTarget x = (T.recordState x (Nat.find h - 1)).L := by
  simp [incomingTarget, h]

@[simp] theorem incomingTarget_of_not_exists (x : X)
    (h : ¬ ∃ n, (T.recordState x n).stopped = true) : T.incomingTarget x = x := by
  simp [incomingTarget, h]

@[simp] theorem outgoingTarget_of_exists (x : X)
    (h : ∃ n, (T.recordState x n).stopped = true) :
    T.outgoingTarget x = (T.recordState x (Nat.find h)).L := by
  simp [outgoingTarget, h]

@[simp] theorem outgoingTarget_of_not_exists (x : X)
    (h : ¬ ∃ n, (T.recordState x n).stopped = true) : T.outgoingTarget x = x := by
  simp [outgoingTarget, h]

/-- Alias emphasizing that `incomingTarget` is the target just before the first stop. -/
theorem incomingTarget_spec (x : X) (h : ∃ n, (T.recordState x n).stopped = true) :
    T.incomingTarget x = (T.recordState x (Nat.find h - 1)).L :=
  T.incomingTarget_of_exists x h

/-- Alias emphasizing that `outgoingTarget` is the target at the first stop. -/
theorem outgoingTarget_spec (x : X) (h : ∃ n, (T.recordState x n).stopped = true) :
    T.outgoingTarget x = (T.recordState x (Nat.find h)).L :=
  T.outgoingTarget_of_exists x h

/-! ## The backward masses -/

/-- `h₁` is the real-valued infinite sum of the record meals. -/
theorem h₁_eq_tsum_toReal (x : X) :
    T.h₁ x = ∑' n : ℕ, (T.recordState x (n + 1)).meal.toReal := by
  exact ENNReal.tsum_toReal_eq (fun n => T.recordState_meal_ne_top x (n + 1))

/-- If the record has stopped at `N`, its `ℝ≥0∞` meal sum is the sum of the first `N` terms. -/
theorem record_meal_tsum_eq_sum_range_of_stopped (x : X) {N : ℕ}
    (hN : (T.recordState x N).stopped = true) :
    (∑' n : ℕ, (T.recordState x (n + 1)).meal) =
      ∑ n ∈ Finset.range N, (T.recordState x (n + 1)).meal := by
  apply tsum_eq_sum
  intro n hn
  have hNn : N ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNn
  simpa only [Nat.add_assoc] using T.recordState_stopped_add_one_meal x N hN k

/-- For a finite record, `h₁` is exactly the finite sum of the meals before the stop. -/
theorem h₁_eq_sum_range_of_stopped (x : X) {N : ℕ}
    (hN : (T.recordState x N).stopped = true) :
    T.h₁ x = ∑ n ∈ Finset.range N, (T.recordState x (n + 1)).meal.toReal := by
  rw [h₁, T.record_meal_tsum_eq_sum_range_of_stopped x hN,
    ENNReal.toReal_sum (fun n _ => T.recordState_meal_ne_top x (n + 1))]

/-- `h₁` is zero if the record is stopped at index zero. -/
@[simp] theorem h₁_of_stopped_zero (x : X) (h0 : (T.recordState x 0).stopped = true) :
    T.h₁ x = 0 := by
  simpa using T.h₁_eq_sum_range_of_stopped x h0

@[simp] theorem h₂_def (x : X) :
    T.h₂ x = T.h₁ x + T.mass (side x (T.outgoingTarget x)) := rfl

@[simp] theorem h₀_of_isBranchpoint (x : X) (hx : IsBranchpoint x) :
    T.h₀ x = T.h₁ x - T.mass (side x (T.incomingTarget x)) := by
  simp [h₀, hx]

@[simp] theorem h₀_of_not_isBranchpoint (x : X) (hx : ¬ IsBranchpoint x) :
    T.h₀ x = T.h₁ x - T.mass (descendants T.root x) := by
  simp [h₀, hx]

end RoutedTree

/-! ## Cut-tree choices and fallbacks -/

section CutTree

variable (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)

/-- On a valid cut-distance array, `cutArray` is exactly that array with its validity proof. -/
@[simp] theorem cutArray_of_isRootedFourPointArray
    (hD : IsRootedFourPointArray (brownianCutDistanceArray e v points)) :
    cutArray e v points = ⟨brownianCutDistanceArray e v points, hD⟩ := by
  simp [cutArray, hD]

@[simp] theorem cutArray_distance_of_isRootedFourPointArray
    (hD : IsRootedFourPointArray (brownianCutDistanceArray e v points)) :
    (cutArray e v points).distance = brownianCutDistanceArray e v points := by
  simp [hD]

@[simp] theorem cutArray_of_not_isRootedFourPointArray
    (hD : ¬ IsRootedFourPointArray (brownianCutDistanceArray e v points)) :
    cutArray e v points = ⟨fun _ _ => 0, isRootedFourPointArray_zero⟩ := by
  simp [cutArray, hD]

/-- The chosen measure has the prescribed limit property whenever such a limit exists. -/
theorem tendsto_rootedEmpiricalPrefix_cutTreeMeasure
    (h : ∃ ν : ProbabilityMeasure (CutTreeCarrier e v points),
      Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop (𝓝 ν)) :
    Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop
      (𝓝 (cutTreeMeasure e v points)) := by
  simp only [cutTreeMeasure, h, dite_true]
  exact h.choose_spec

/-- Uniqueness of the weak limit identifies the choice in `cutTreeMeasure`. -/
theorem cutTreeMeasure_eq_of_tendsto (ν : ProbabilityMeasure (CutTreeCarrier e v points))
    (hν : Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop (𝓝 ν)) :
    cutTreeMeasure e v points = ν := by
  let h : ∃ μ : ProbabilityMeasure (CutTreeCarrier e v points),
      Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop (𝓝 μ) := ⟨ν, hν⟩
  exact tendsto_nhds_unique (tendsto_rootedEmpiricalPrefix_cutTreeMeasure e v points h) hν

@[simp] theorem cutTreeMeasure_of_not_tendsto
    (h : ¬ ∃ ν : ProbabilityMeasure (CutTreeCarrier e v points),
      Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop (𝓝 ν)) :
    cutTreeMeasure e v points = diracProba (cutTreeRoot e v points) := by
  simp [cutTreeMeasure, h]

/-- The chosen side image satisfies the survival-time specification when one exists. -/
theorem isSideImage_cutSideImage (𝒜 : Set (CutTreeCarrier e v points))
    (h : ∃ ℓ, IsSideImage e v points 𝒜 ℓ) :
    IsSideImage e v points 𝒜 (cutSideImage e v points 𝒜) := by
  simp only [cutSideImage, h, dite_true]
  exact h.choose_spec

/-- A unique side image is the value selected by `cutSideImage`. -/
theorem cutSideImage_eq_of_unique (𝒜 : Set (CutTreeCarrier e v points))
    (h : ∃! ℓ, IsSideImage e v points 𝒜 ℓ) :
    cutSideImage e v points 𝒜 = h.choose := by
  let hex : ∃ ℓ, IsSideImage e v points 𝒜 ℓ := ⟨h.choose, h.choose_spec.1⟩
  simp only [cutSideImage, hex, dite_true]
  exact h.unique hex.choose_spec h.choose_spec.1

/-- A specified side image together with uniqueness determines `cutSideImage`. -/
theorem cutSideImage_eq (𝒜 : Set (CutTreeCarrier e v points))
    (ℓ : CutTreeCarrier e v points) (hℓ : IsSideImage e v points 𝒜 ℓ)
    (hu : ∀ ℓ', IsSideImage e v points 𝒜 ℓ' → ℓ' = ℓ) :
    cutSideImage e v points 𝒜 = ℓ := by
  let hex : ∃ ℓ', IsSideImage e v points 𝒜 ℓ' := ⟨ℓ, hℓ⟩
  simp only [cutSideImage, hex, dite_true]
  exact hu _ hex.choose_spec

@[simp] theorem cutSideImage_of_not_exists (𝒜 : Set (CutTreeCarrier e v points))
    (h : ¬ ∃ ℓ, IsSideImage e v points 𝒜 ℓ) :
    cutSideImage e v points 𝒜 = cutTreeRoot e v points := by
  simp [cutSideImage, h]

@[simp] theorem routedCutTree_root :
    (routedCutTree e v points).root = cutTreeRoot e v points := rfl

@[simp] theorem routedCutTree_ν :
    (routedCutTree e v points).ν = cutTreeMeasure e v points := rfl

@[simp] theorem routedCutTree_initialTarget :
    (routedCutTree e v points).initialTarget = cutLabel e v points 0 := rfl

@[simp] theorem routedCutTree_Λ :
    (routedCutTree e v points).Λ = cutSideImage e v points := rfl

end CutTree

/-! ## Base points and half-routed trees -/

/-- If a set has a point ancestral to all its points, the chosen base point has that property. -/
theorem basePoint_mem_and_isAncestor {X : Type*} [MetricSpace X] (r : X) (𝒜 : Set X)
    (h : ∃ x ∈ 𝒜, ∀ y ∈ 𝒜, IsAncestor r x y) :
    basePoint r 𝒜 ∈ 𝒜 ∧ ∀ y ∈ 𝒜, IsAncestor r (basePoint r 𝒜) y := by
  simp only [basePoint, h, dite_true]
  exact ⟨h.choose_spec.1, h.choose_spec.2⟩

@[simp] theorem basePoint_of_not_exists {X : Type*} [MetricSpace X] (r : X) (𝒜 : Set X)
    (h : ¬ ∃ x ∈ 𝒜, ∀ y ∈ 𝒜, IsAncestor r x y) : basePoint r 𝒜 = r := by
  simp [basePoint, h]

/--
Specification of the base point of an opposite side.  The two hypotheses are precisely the
genealogy facts not supplied by the frozen definition: `b` is an ancestor of every point of the
opposite side, and the ancestor relation is antisymmetric.  No such facts are assumed globally in
a bare metric space.
-/
theorem basePoint_spec {X : Type*} [MetricSpace X] (ρ b L : X)
    (hanti : ∀ {x y : X}, IsAncestor ρ x y → IsAncestor ρ y x → x = y)
    (hbase : ∀ y ∈ oppSide ρ b L, IsAncestor ρ b y) :
    basePoint ρ (oppSide ρ b L) = b := by
  have hb : b ∈ oppSide ρ b L := by simp [oppSide]
  let h : ∃ x ∈ oppSide ρ b L, ∀ y ∈ oppSide ρ b L, IsAncestor ρ x y := ⟨b, hb, hbase⟩
  simp only [basePoint, h, dite_true]
  exact hanti (h.choose_spec.2 b hb) (hbase _ h.choose_spec.1)

namespace HalfRoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable (T : HalfRoutedTree X)

@[simp] theorem routing_of_isBranchpoint (b : X) (hb : IsBranchpoint b) :
    T.routing b = T.H b := by simp [routing, hb]

@[simp] theorem routing_of_not_isBranchpoint (b : X) (hb : ¬ IsBranchpoint b) :
    T.routing b = b := by simp [routing, hb]

@[simp] theorem target_root : T.target T.root = T.H₀ := by simp [target]

@[simp] theorem target_of_ne_root (b : X) (hb : b ≠ T.root) :
    T.target b = T.routing b := by simp [target, hb]

theorem target_of_isBranchpoint (b : X) (hb : IsBranchpoint b) (hroot : b ≠ T.root) :
    T.target b = T.H b := by simp [hb, hroot]

theorem target_of_not_isBranchpoint (b : X) (hb : ¬ IsBranchpoint b) (hroot : b ≠ T.root) :
    T.target b = b := by simp [hb, hroot]

@[simp] theorem recordPoint_zero (b : X) : T.recordPoint b 0 = T.root := rfl

@[simp] theorem recordPoint_succ (b : X) (n : ℕ) :
    T.recordPoint b (n + 1) = meet T.root (T.target (T.recordPoint b n)) b := rfl

@[simp] theorem toRoutedTree_root : T.toRoutedTree.root = T.root := rfl
@[simp] theorem toRoutedTree_ν : T.toRoutedTree.ν = T.M := rfl
@[simp] theorem toRoutedTree_initialTarget : T.toRoutedTree.initialTarget = T.H₀ := rfl

@[simp] theorem toRoutedTree_Λ (𝒜 : Set X) :
    T.toRoutedTree.Λ 𝒜 = T.routing (basePoint T.root 𝒜) := rfl

@[simp] theorem toRoutedTree_Λ_fun :
    T.toRoutedTree.Λ = fun 𝒜 => T.routing (basePoint T.root 𝒜) := rfl

@[simp] theorem pacPath_def [BorelSpace X] :
    T.pacPath = T.toRoutedTree.pacPath := rfl

@[simp] theorem cutHalfRoutedTree_root (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) :
    (cutHalfRoutedTree e v points).root = cutTreeRoot e v points := rfl

@[simp] theorem cutHalfRoutedTree_M (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) :
    (cutHalfRoutedTree e v points).M = cutTreeMeasure e v points := rfl

@[simp] theorem cutHalfRoutedTree_H₀ (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) :
    (cutHalfRoutedTree e v points).H₀ = cutLabel e v points 0 := rfl

@[simp] theorem cutHalfRoutedTree_H (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) :
    (cutHalfRoutedTree e v points).H = (routedCutTree e v points).outgoingTarget := rfl

end HalfRoutedTree

end AdditiveCoalescentCoupling
