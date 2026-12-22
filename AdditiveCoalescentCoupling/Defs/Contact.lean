module

public import AdditiveCoalescentCoupling.Defs.Ranking
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The contact process `P_t(f)` and its jumps (Section 3.4, Proposition 3.15)

For a continuous `f : [0,1] → ℝ`, `P_t(f) = inf {u > 0 : f(u) - t u = 0}`. The paper defines it
for `t > 0`; we use the same formula for every `t ≥ 0` (for the excursion, `P_0 = 1`). An empty
set gives Lean's `sInf ∅ = 0`.

The jumps of `t ↦ P_t(f)` are the times `t` with `P_{t-}(f) ≠ P_t(f)`. They are sorted in
nonincreasing order of their sizes `P_{t-}(f) - P_t(f)`, ties broken by increasing time; the
`i`-th jump (zero-based) is the jump with exactly `i` jumps before it in this order. The
`i`-th piece is `u ↦ (b - a)^{-1/2} (f(a + (b - a) u) - t (a + (b - a) u))` with `t` the jump
time, `a = P_t(f)` and `b = P_{t-}(f)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

/-- `P_t(f) = inf {u ∈ (0,1] : f(u) - t u = 0}`. -/
noncomputable def contactTime (f : C(I, ℝ)) (t : ℝ) : ℝ :=
  sInf ((fun u : I => (u : ℝ)) '' {u : I | 0 < (u : ℝ) ∧ f u - t * (u : ℝ) = 0})

/-- The contact process `(P_t(f))_{t ≥ 0}`. -/
noncomputable def contactProcess (f : C(I, ℝ)) : ℝ≥0 → ℝ := fun t => contactTime f t

/-- The contact process at positive times `(P_t(f))_{t > 0}`, where the paper defines it. -/
noncomputable def positiveContactProcess (f : C(I, ℝ)) : {t : ℝ≥0 // 0 < t} → ℝ :=
  fun t => contactTime f t

/-- The size `p(t-) - p(t)` of the jump of `p` at `t` (zero at `t = 0`). -/
noncomputable def jumpSize (p : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Function.leftLim p t - p t

/-- `t` is a jump time of `p`: `p(t-) ≠ p(t)`. -/
def IsJumpTime (p : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := jumpSize p t ≠ 0

/-- The number of jump times of `p` that come before `t` in the order: larger jump first,
ties broken by smaller time. -/
noncomputable def jumpRank (p : ℝ≥0 → ℝ) (t : ℝ≥0) : ℕ∞ :=
  {s | IsJumpTime p s ∧
    (jumpSize p t < jumpSize p s ∨ (jumpSize p s = jumpSize p t ∧ s < t))}.encard

/-- The `i`-th jump time of `p` (zero-based), in nonincreasing order of jump sizes, ties broken
by increasing time; `0` when there is no such jump. -/
noncomputable def jumpTime (p : ℝ≥0 → ℝ) (i : ℕ) : ℝ≥0 := by
  classical
  exact if h : ∃ t, IsJumpTime p t ∧ jumpRank p t = i then h.choose else 0

/-- The affine reparametrization `u ↦ a + (b - a) u` of `[0,1]`, clamped to `[0,1]`. -/
noncomputable def affineInto (a b : ℝ) : C(I, I) where
  toFun u := Set.projIcc (0 : ℝ) 1 zero_le_one (a + (b - a) * (u : ℝ))
  continuous_toFun := by fun_prop

/-- The rescaled drifted piece of `f` over `[a, b]` with drift `t`:
`u ↦ (b - a)^{-1/2} (f(a + (b - a) u) - t (a + (b - a) u))`. -/
noncomputable def rescaledPiece (f : C(I, ℝ)) (t a b : ℝ) : C(I, ℝ) where
  toFun u := (b - a) ^ (-(1 / 2 : ℝ)) *
    (f (affineInto a b u) - t * ((affineInto a b u : I) : ℝ))
  continuous_toFun := by fun_prop

/-- The `i`-th jump piece of `f` (zero-based): the rescaled drifted piece of `f` over
`[P_{t_i}(f), P_{t_i-}(f)]` with drift `t_i`, the `i`-th jump time of the contact process. -/
noncomputable def jumpPiece (f : C(I, ℝ)) (i : ℕ) : C(I, ℝ) :=
  let p := contactProcess f
  let t := jumpTime p i
  rescaledPiece f t (p t) (Function.leftLim p t)

/-- `S` is a `1/2`-stable subordinator with Laplace exponent `Φ(λ) = (2λ)^{1/2}` under `Q`:
measurable coordinates, `S_0 = 0` a.s., nonnegative independent increments, and
`E[exp(-λ (S_t - S_s))] = exp(-(t - s) (2λ)^{1/2})` for `s ≤ t` and `λ ≥ 0`. These conditions
determine the finite-dimensional laws of `S`. -/
structure IsHalfStableSubordinator {Ω : Type*} [MeasurableSpace Ω] (S : Ω → ℝ≥0 → ℝ)
    (Q : Measure Ω) : Prop where
  measurable : ∀ t, Measurable fun ω => S ω t
  zero : ∀ᵐ ω ∂Q, S ω 0 = 0
  increment_nonneg : ∀ s t : ℝ≥0, s ≤ t → ∀ᵐ ω ∂Q, S ω s ≤ S ω t
  indep_increments : ∀ (n : ℕ) (τ : Fin (n + 2) → ℝ≥0), Monotone τ →
    iIndepFun (fun (k : Fin (n + 1)) ω => S ω (τ k.succ) - S ω (τ k.castSucc)) Q
  laplace : ∀ s t : ℝ≥0, s ≤ t → ∀ r : ℝ, 0 ≤ r →
    ∫ ω, Real.exp (-r * (S ω t - S ω s)) ∂Q = Real.exp (-((t : ℝ) - s) * Real.sqrt (2 * r))

/-- The hypotheses (i)–(iii) of Proposition 3.15 (`prop:charaterization`) for a random
continuous function `f` under `P`:
(i) `f(0) = 0` a.s.;
(ii) `(P_t(f))_{t > 0}` has the law of `(1 / (1 + S_t))_{t > 0}` for a `1/2`-stable
subordinator `S` with Laplace exponent `(2λ)^{1/2}` (the paper defines `P_t(f)` for `t > 0`);
(iii) conditionally given `(P_t(f))_{t > 0}`, the jump pieces are i.i.d. with the law of `f`,
expressed as the joint-law identity
`law(P(f), (jumpPiece f i)_i) = law(P(f)) ⊗ law(f)^{⊗ℕ}`, `P(f)` indexed by positive times. -/
structure CharacterizationHypotheses {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → C(I, ℝ)) : Prop where
  zero_at_zero : ∀ᵐ ω ∂P, f ω 0 = 0
  contact_law : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω')
      (_ : IsProbabilityMeasure Q) (S : Ω' → ℝ≥0 → ℝ),
    IsHalfStableSubordinator S Q ∧
      HasLaw (fun ω => positiveContactProcess (f ω))
        (Q.map fun ω' (t : {t : ℝ≥0 // 0 < t}) => 1 / (1 + S ω' t)) P
  pieces_law : HasLaw (fun ω => (positiveContactProcess (f ω), fun i => jumpPiece (f ω) i))
      ((P.map fun ω => positiveContactProcess (f ω)).prod
        (Measure.infinitePi fun _ : ℕ => P.map f)) P

end AdditiveCoalescentCoupling
