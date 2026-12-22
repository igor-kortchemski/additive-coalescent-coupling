module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Recovery of the tree from the cut-tree (Section 4)

**The routed cut-tree code** (Theorem 4.2). The input `(𝒞, (i)_{i ≥ 0}, Z)` of the decoder is
coded by the distance array of countably many marked points of the cut-tree, indexed by
`RoutedCutIndex = Option ℕ ⊕ (ℕ × ℕ)`:

* `inl none` is the root `ρ` of `𝒞`;
* `inl (some i)` is the label `i` (`0` the image of the CRT root, `i + 1` the image of the
  `i`-th mass sample): label `0` is part of the input (reading decision R7);
* `inr (i, j)` is the routing variable `Z_{𝒞_b^{i+1}} = Λ(𝒞_b^{i+1})` at `b = (i+1) ∧ (j+1)`,
  the distinguished leaf of the side containing `i + 1` of the branchpoint `(i+1) ∧ (j+1)`.
  Every side `𝒞_b^{ℓ(b)}`, `𝒞_b^{ℓ̄(b)}` of a branchpoint is of this form, since branchpoints
  are meets of positive labels and the cut-tree is binary. For `i = j` (no branchpoint) the
  value is the fallback of `cutSideImage`, the root `ρ`, which carries no information.

Since the labels are dense in `𝒞`, this array determines `(𝒞, ρ, (i)_{i ≥ 0}, Z)` up to
marked isometry, and `ν` (the empirical limit of the positive labels): a measurable function
of the array is a measurable function of `(𝒞, (i)_{i ≥ 0}, Z)`.

**The output** `(𝒯, U, 𝒫)` is coded by `observe` (`Defs/Source.lean`): the distance array of
`(U_i)_{i ≥ 0}` (with `U_0` the root) and the rain counts on the segments `⟦U_i, U_j⟧` at rational
times. It determines the rooted tree, the marks, `μ` (the empirical limit of the samples) and the
rain, up to rooted marked isometry.

**Half-routed trees** (Section 4.1). A `HalfRoutedTree X` is a root `ρ`, a probability measure
`M`, the initial routing `H_ρ` and a map `H` whose values at branchpoints are the half-routings
`H_b`. Reading: `𝕋_HR` includes `H_ρ` (the paper's collection `H` is indexed by branchpoints
only, but its record sequence uses `ℓ_ρ`, and the paper sets `ℓ̄(ρ) = 0` for the cut-tree); the
`ℓ_{b_k}` of the record sequence are read as `H_{b_k}`. Values of `H` off the branchpoints are
ignored (`routing`). Pac-Man on `(T, H, M)` ("mutatis mutandis") is Pac-Man on the routed tree
whose new target at a branchpoint `b` is `H_b` (`toRoutedTree`), and `𝖷(T, H, M)` is its
`pacPath`. Elements of `𝕋_HR` are bundled trees (`HalfRoutedSpace`) satisfying
`IsHalfRoutedTree`; equality in `𝕋_HR` is isomorphism (`IsIsomorphic`: an isometry preserving the
root, `H_ρ`, the half-routings and the measure).

**The semi-enriched cut-tree** `(𝒞, 𝓗, ν)` has `H_ρ = 0` and `H_b = ℓ̄(b)` (`eq:ellellebar`).
-/

@[expose] public section

open MeasureTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

/-! ### The routed cut-tree and the source triple, as codes -/

/-- The index type of the marked points of the routed cut-tree: `inl none` the root, `inl (some
i)` the label `i ≥ 0`, `inr (i, j)` the routing variable of the side containing `i + 1` at the
branchpoint `(i+1) ∧ (j+1)`. -/
abbrev RoutedCutIndex : Type := Option ℕ ⊕ (ℕ × ℕ)

/-- The routing variable `Z_{𝒞_b^{i+1}} = Λ(𝒞_b^{i+1})` at `b = (i+1) ∧ (j+1)`. For `i = j` it is
the fallback of `cutSideImage` (the root). -/
noncomputable def cutRouting (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (i j : ℕ) : CutTreeCarrier e v points :=
  cutSideImage e v points
    (side (meet (cutTreeRoot e v points) (cutLabel e v points (i + 1))
      (cutLabel e v points (j + 1))) (cutLabel e v points (i + 1)))

/-- The marked points of the routed cut-tree: root, labels `i ≥ 0`, routing variables. -/
noncomputable def routedCutPoint (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    RoutedCutIndex → CutTreeCarrier e v points
  | Sum.inl none => cutTreeRoot e v points
  | Sum.inl (some i) => cutLabel e v points i
  | Sum.inr (i, j) => cutRouting e v points i j

/-- The code of `(𝒞, (i)_{i ≥ 0}, Z)`: the distance array of the root, the labels `i ≥ 0` and the
routing variables. -/
noncomputable def routedCutCode (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    RoutedCutIndex → RoutedCutIndex → ℝ :=
  fun a b => dist (routedCutPoint e v points a) (routedCutPoint e v points b)

/-- The code of `(𝒯, U, 𝒫)`: the distances between the marks `U_i` (`U_0` the root, `U_{i+1}` the
`i`-th mass sample) and the rain counts on the segments `⟦U_i, U_j⟧` at rational times. -/
noncomputable def sourceTripleCode (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    Observation :=
  observe (rainMeasure e v points) (crtMark e v)

/-! ### Half-routed trees -/

/-- A half-routed tree: root `ρ`, probability measure `M`, initial routing `H_ρ` and
half-routings `H_b` (the values of `H` at branchpoints; other values are ignored). No property is
imposed by the structure (see `IsHalfRoutedTree`). -/
structure HalfRoutedTree (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  /-- The root `ρ`. -/
  root : X
  /-- The mass measure `M`. -/
  M : ProbabilityMeasure X
  /-- The initial routing `H_ρ`. -/
  H₀ : X
  /-- The half-routings: `H b` is `H_b` for a branchpoint `b`. -/
  H : X → X

/-- The point of a set `𝒜` that is an ancestor (for the root `r`) of every point of `𝒜`.
Fallback (no such point): `r`. -/
noncomputable def basePoint {X : Type*} [MetricSpace X] (r : X) (𝒜 : Set X) : X := by
  classical
  exact if h : ∃ x ∈ 𝒜, ∀ y ∈ 𝒜, IsAncestor r x y then h.choose else r

namespace HalfRoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The half-routing at `b`: `H_b` if `b` is a branchpoint, and `b` itself otherwise (so that the
values of `H` off the branchpoints never matter). -/
noncomputable def routing (T : HalfRoutedTree X) (b : X) : X := by
  classical
  exact if IsBranchpoint b then T.H b else b

/-- The target `ℓ_b` used by the record sequence: `H_ρ` at the root, `H_b` at a branchpoint. -/
noncomputable def target (T : HalfRoutedTree X) (b : X) : X := by
  classical
  exact if b = T.root then T.H₀ else T.routing b

/-- The record sequence of `b`: `b_0 = ρ`, `b_{k+1} = ℓ_{b_k} ∧ b`. -/
noncomputable def recordPoint (T : HalfRoutedTree X) (b : X) : ℕ → X
  | 0 => T.root
  | n + 1 => meet T.root (T.target (recordPoint T b n)) b

/-- The half-routings are consistent: every `b ∈ ℬ(T) ∪ {ρ}` is reached by its record sequence. -/
def IsConsistent (T : HalfRoutedTree X) : Prop :=
  ∀ b : X, (IsBranchpoint b ∨ b = T.root) → ∃ n, T.recordPoint b n = b

/-- Membership in `𝕋_HR`: `X` is a compact real tree, binary for the root `ρ` (at most three
components after deleting a point, at most two after deleting `ρ`), `M` is carried by the leaves,
`H_ρ` and the `H_b` are leaves with `H_b ∈ T_b`, and the half-routings are consistent. -/
def IsHalfRoutedTree (T : HalfRoutedTree X) : Prop :=
  RealTree.IsRealTree X ∧ IsCompact (univ : Set X) ∧
    (∀ x : X, RealTree.degree x ≤ 3) ∧ RealTree.degree T.root ≤ 2 ∧
    (T.M : Measure X) {x | ¬ RealTree.IsLeaf x} = 0 ∧
    RealTree.IsLeaf T.H₀ ∧
    (∀ b : X, IsBranchpoint b → RealTree.IsLeaf (T.H b) ∧ T.H b ∈ descendants T.root b) ∧
    T.IsConsistent

/-- The routed tree on which Pac-Man runs "mutatis mutandis": initial target `H_ρ`, and new
target `H_b` at a branchpoint `b` (the image `Λ(𝒜)` of a subtree `𝒜` is the half-routing at its
base point). -/
noncomputable def toRoutedTree (T : HalfRoutedTree X) : RoutedTree X where
  root := T.root
  ν := T.M
  initialTarget := T.H₀
  Λ 𝒜 := T.routing (basePoint T.root 𝒜)

/-- `𝖷(T, H, M)`: the Pac-Man function of the half-routed tree, as a continuous function
(`RoutedTree.pacPath`, with its fallback `0` when `F` is not continuous). -/
noncomputable def pacPath [BorelSpace X] (T : HalfRoutedTree X) : C(I, ℝ) :=
  T.toRoutedTree.pacPath

/-- Isomorphism of half-routed trees (equality in `𝕋_HR`): an isometry onto, preserving the root,
`H_ρ`, the half-routings at branchpoints and the measure. -/
def IsIsomorphic {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (T : HalfRoutedTree X) (T' : HalfRoutedTree Y) : Prop :=
  ∃ f : X ≃ᵢ Y, f T.root = T'.root ∧ f T.H₀ = T'.H₀ ∧
    (∀ b : X, IsBranchpoint b → f (T.H b) = T'.H (f b)) ∧
    (T.M : Measure X).map f = (T'.M : Measure Y)

end HalfRoutedTree

/-- A bundled half-routed tree: a point of the space in which `𝕋_HR` lives. -/
structure HalfRoutedSpace where
  /-- The carrier. -/
  carrier : Type
  /-- Its metric. -/
  [metric : MetricSpace carrier]
  /-- Its σ-algebra. -/
  [measurable : MeasurableSpace carrier]
  /-- The σ-algebra is Borel. -/
  [borel : BorelSpace carrier]
  /-- The half-routed tree. -/
  tree : HalfRoutedTree carrier

attribute [instance] HalfRoutedSpace.metric HalfRoutedSpace.measurable HalfRoutedSpace.borel

/-- The semi-enriched cut-tree `(𝒞, 𝓗, ν)`: root `ρ`, mass `ν`, `H_ρ = 0` (the image of the CRT
root) and `H_b = ℓ̄(b)` (`eq:ellellebar`, `outgoingTarget` of the routed cut-tree). -/
noncomputable def cutHalfRoutedTree (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    HalfRoutedTree (CutTreeCarrier e v points) where
  root := cutTreeRoot e v points
  M := cutTreeMeasure e v points
  H₀ := cutLabel e v points 0
  H := (routedCutTree e v points).outgoingTarget

end AdditiveCoalescentCoupling
