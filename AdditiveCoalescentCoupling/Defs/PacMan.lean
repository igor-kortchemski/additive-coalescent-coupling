module

public import AdditiveCoalescentCoupling.Defs.CutTree

/-!
# The Pac-Man algorithm and the backward construction (Sections 3.1–3.2)

All definitions are deterministic and act on a routed tree `T` (root `ρ`, mass `ν`, initial
target `L₀`, side images `Λ`), written for compact binary real trees.

**Pac-Man** (Section 3.1). `B(T, ℓ, h) = inf {x ∈ ⟦r, ℓ⟧ : ν(T_x^ℓ) ≤ h}`, taken in the subtree
`𝒞_b^ℓ` grafted on the current position `b` (for `x ∈ ⟦b, ℓ⟧`, the subtree of `𝒞_b^ℓ` above `x`
containing `ℓ` is `𝒞_x^ℓ`). Given `h ∈ [0,1]`: `B₀ = ρ`, `L₀ = T.initialTarget`, `H₀ = h`, and

  `B_{k+1} = B(𝒞_{B_k}^{L_k}, L_k, H_k)`, `H_{k+1} = H_k - ν(𝒞_{B_{k+1}}^{L_k})`

with the repaired recursion (reading decision R3; the paper prints `h - ν(⋯)`). If
`H_{k+1} = 0` the algorithm stops (`N = k + 1`); otherwise `L_{k+1} = Λ(𝒞̄_{B_{k+1}}^{L_k})`.
`π_h` is `B_N`, or the limit of `(B_k)` if `N = ∞`, and
`F(h) = ∑_{1 ≤ k < N+1} τ_{B_k} ν(𝒞_{B_k}^{L_{k-1}})` (`eq:defF`), computed in `ℝ≥0∞` with
`0 · ∞ = 0`.

The algorithm is encoded by a state sequence indexed by `ℕ`; once stopped, the state keeps its
position and target and eats nothing (meal `0`).

**Backward construction** (Section 3.2). Given `x`: `B₀ = ρ`, `L₀ = T.initialTarget`, and
`⟦B_k, x⟧ ∩ ⟦B_k, L_k⟧ = ⟦B_k, B_{k+1}⟧` (`B_{k+1}` is the meet of `x` and `L_k` seen from `B_k`),
`L_{k+1} = Λ(𝒞̄_{B_{k+1}}^{L_k})` if `B_{k+1}` is a branchpoint and `B_{k+1}` otherwise; stop
(`N = k + 1`) when `B_{k+1} = x`. Then `ℓ(x) = L_{N-1}`, `ℓ̄(x) = L_N` (`eq:ellellebar`),
`h₁(x) = ∑_{1 ≤ k < N+1} ν(𝒞_{B_k}^{L_{k-1}})` (`eq:defh1`),
`h₂(x) = h₁(x) + ν(𝒞_x^{ℓ̄(x)})` (`eq:defh2`, in the explicit form stated after it), and
`h₀(x)` as in `eq:defh0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees
open scoped NNReal ENNReal Topology

namespace AdditiveCoalescentCoupling

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The real mass `ν(S)` (finite, since `ν` is a probability measure). -/
noncomputable def mass (T : RoutedTree X) (S : Set X) : ℝ := (T.ν : Measure X).real S

/-! ### Pac-Man -/

/-- The distance from `b` of `B(𝒞_b^ℓ, ℓ, h)`: the infimum of `d(b, x)` over the points
`x ∈ ⟦b, ℓ⟧` with `ν(𝒞_x^ℓ) ≤ h`. Fallback: `sInf ∅ = 0` when no such point exists (impossible
when `ν` has no atom). -/
noncomputable def crossingDistance (T : RoutedTree X) (b ℓ : X) (h : ℝ) : ℝ :=
  sInf ((fun x => dist b x) '' {x | x ∈ RealTree.segment b ℓ ∧ T.mass (side x ℓ) ≤ h})

/-- `B(𝒞_b^ℓ, ℓ, h) = inf {x ∈ ⟦b, ℓ⟧ : ν(𝒞_x^ℓ) ≤ h}`, the infimum in the genealogical order
along `⟦b, ℓ⟧`: the point of `⟦b, ℓ⟧` at distance `crossingDistance T b ℓ h` from `b`. Fallback
(no such point, impossible in a real tree): `ℓ`. -/
noncomputable def firstCrossing (T : RoutedTree X) (b ℓ : X) (h : ℝ) : X := by
  classical
  exact if hx : ∃ x ∈ RealTree.segment b ℓ, dist b x = T.crossingDistance b ℓ h then
    hx.choose else ℓ

/-- A state of the Pac-Man algorithm: position `B_k`, target `L_k`, remaining appetite `H_k`, the
meal `ν(𝒞_{B_k}^{L_{k-1}})` eaten on arriving at `B_k` (`0` at step `0` and after the stop), and
whether the algorithm has stopped. -/
structure PacState (X : Type*) where
  /-- The position `B_k`. -/
  B : X
  /-- The target `L_k`. -/
  L : X
  /-- The remaining appetite `H_k`. -/
  H : ℝ
  /-- The meal eaten on arriving at `B_k`. -/
  meal : ℝ≥0∞
  /-- Whether the algorithm has stopped (`k ≥ N`). -/
  stopped : Bool

/-- One step of Pac-Man (repaired recursion, reading decision R3). -/
noncomputable def pacStep (T : RoutedTree X) (s : PacState X) : PacState X := by
  classical
  exact if s.stopped then { s with meal := 0 } else
    let B' := T.firstCrossing s.B s.L s.H
    let m := (T.ν : Measure X) (side B' s.L)
    let H' := s.H - m.toReal
    if H' = 0 then ⟨B', s.L, 0, m, true⟩
    else ⟨B', T.Λ (oppSide T.root B' s.L), H', m, false⟩

/-- The Pac-Man states `(B_k, L_k, H_k)` for the appetite `h`. -/
noncomputable def pacState (T : RoutedTree X) (h : ℝ) : ℕ → PacState X
  | 0 => ⟨T.root, T.initialTarget, h, 0, false⟩
  | n + 1 => T.pacStep (pacState T h n)

/-- The final target point `π_h`: the limit of the positions `B_k` (equal to `B_N` when the
algorithm stops, since the positions are then eventually constant). Fallback (no limit): an
arbitrary point (`limUnder`). -/
noncomputable def pacPoint (T : RoutedTree X) (h : I) : X :=
  haveI : Nonempty X := ⟨T.root⟩
  limUnder atTop fun n => (T.pacState h n).B

/-- `F(h) = ∑_{1 ≤ k < N+1} τ_{B_k} ν(𝒞_{B_k}^{L_{k-1}})` (`eq:defF`) in `ℝ≥0∞`, with
`0 · ∞ = 0` (a meal of mass zero at a leaf of infinite clock contributes nothing). -/
noncomputable def pacValueENN (T : RoutedTree X) (h : I) : ℝ≥0∞ :=
  ∑' n : ℕ, T.τ (T.pacState h (n + 1)).B * (T.pacState h (n + 1)).meal

/-- The real value `F(h)`. Fallback: `0` when `pacValueENN T h = ∞` (excluded by Lemma 3.2). -/
noncomputable def pacValue (T : RoutedTree X) (h : I) : ℝ := (T.pacValueENN h).toReal

/-- The drifted function `F_t(h) = F(h) - t h`. -/
noncomputable def driftedPacValue (T : RoutedTree X) (t : ℝ) (h : I) : ℝ :=
  T.pacValue h - t * h

/-- `F` as a continuous function on `[0,1]`. Fallback: the zero function when `F` is not
continuous (a null event for the cut-tree, by Proposition 3.4). -/
noncomputable def pacPath (T : RoutedTree X) : C(I, ℝ) := by
  classical
  exact if hc : Continuous T.pacValue then ⟨T.pacValue, hc⟩ else 0

/-! ### The backward construction -/

/-- A state of the backward construction: `B_k`, `L_k`, the mass `ν(𝒞_{B_k}^{L_{k-1}})` added on
arriving at `B_k` (`0` at step `0` and after the stop), and whether it has stopped. -/
structure RecordState (X : Type*) where
  /-- The point `B_k`. -/
  B : X
  /-- The target `L_k`. -/
  L : X
  /-- The mass `ν(𝒞_{B_k}^{L_{k-1}})`. -/
  meal : ℝ≥0∞
  /-- Whether the construction has stopped (`k ≥ N`). -/
  stopped : Bool

/-- One step of the backward construction for the point `x`. -/
noncomputable def recordStep (T : RoutedTree X) (x : X) (s : RecordState X) : RecordState X := by
  classical
  exact if s.stopped then { s with meal := 0 } else
    let B' := meet s.B x s.L
    let L' := if IsBranchpoint B' then T.Λ (oppSide T.root B' s.L) else B'
    ⟨B', L', (T.ν : Measure X) (side B' s.L), decide (B' = x)⟩

/-- The record sequence `(B_k, L_k)` associated with `x`. -/
noncomputable def recordState (T : RoutedTree X) (x : X) : ℕ → RecordState X
  | 0 => ⟨T.root, T.initialTarget, 0, false⟩
  | n + 1 => T.recordStep x (recordState T x n)

/-- The length `N ∈ ℤ₊ ∪ {∞}` of the record sequence of `x`: the first `k ≥ 1` with
`B_k = x`, or `∞`. -/
noncomputable def recordLength (T : RoutedTree X) (x : X) : ℕ∞ := by
  classical
  exact if h : ∃ n, (T.recordState x n).stopped then (Nat.find h : ℕ∞) else ⊤

/-- `ℓ(x) = L_{N-1}` (`eq:ellellebar`). Fallback: `x` when `N = ∞`. -/
noncomputable def incomingTarget (T : RoutedTree X) (x : X) : X := by
  classical
  exact if h : ∃ n, (T.recordState x n).stopped then (T.recordState x (Nat.find h - 1)).L
    else x

/-- `ℓ̄(x) = L_N` (`eq:ellellebar`). Fallback: `x` when `N = ∞`. -/
noncomputable def outgoingTarget (T : RoutedTree X) (x : X) : X := by
  classical
  exact if h : ∃ n, (T.recordState x n).stopped then (T.recordState x (Nat.find h)).L else x

/-- `h₁(x) = ∑_{1 ≤ k < N+1} ν(𝒞_{B_k}^{L_{k-1}})` (`eq:defh1`). Fallback: `0` if the sum is
infinite (impossible for disjoint subtrees). -/
noncomputable def h₁ (T : RoutedTree X) (x : X) : ℝ :=
  (∑' n : ℕ, (T.recordState x (n + 1)).meal).toReal

/-- `h₂(x) = h₁(x) + ν(𝒞_x^{ℓ̄(x)})` (`eq:defh2`, in its explicit form), for a branchpoint `x`. -/
noncomputable def h₂ (T : RoutedTree X) (x : X) : ℝ :=
  T.h₁ x + T.mass (side x (T.outgoingTarget x))

/-- `h₀(x)` (`eq:defh0`): `h₁(x) - ν(𝒞_x)` for `x ∈ Sk(𝒞)`, and `h₁(x) - ν(𝒞_x^{ℓ(x)})` for a
branchpoint `x`. Junk value at a leaf: `h₁(x) - ν(𝒞_x)`. -/
noncomputable def h₀ (T : RoutedTree X) (x : X) : ℝ := by
  classical
  exact if IsBranchpoint x then T.h₁ x - T.mass (side x (T.incomingTarget x))
    else T.h₁ x - T.mass (descendants T.root x)

/-- The target leaves `{L₀} ∪ {ℓ̄(b) : b ∈ ℬ(𝒞)}`: the initial target and the new targets chosen
at the branchpoints (reading decision R4). -/
def targetLeaves (T : RoutedTree X) : Set X :=
  insert T.initialTarget (T.outgoingTarget '' {b | IsBranchpoint b})

end RoutedTree

end AdditiveCoalescentCoupling
