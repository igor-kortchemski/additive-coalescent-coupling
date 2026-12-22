module

public import AdditiveCoalescentCoupling.Defs.Source
public import BGW.ContinuumTrees.Skeleton
public import BGW.ContinuumTrees.RootedSampledReconstruction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Rooted trees, the clock `τ`, routed trees and the routed cut-tree (Sections 2.1–2.2)

**Deterministic vocabulary** (Section 2.1, "Tree structure"). In a metric space `X` with a root
`r`, written for real trees:

* `IsAncestor r x y` is `x ⪯ y`: `x` lies on the segment `⟦r, y⟧`; `IsStrictAncestor` is `x ≺ y`;
* `descendants r x` is the subtree `𝒯_x` of weak descendants of `x`;
* `side x y` is `𝒯_x^y`: `x` together with the connected component of `𝒯 \ {x}` containing `y`
  (for `x ≺ y`, the subtree above `x` containing `y`, rooted at `x`);
* `oppSide r x y` is `𝒯̄_x^y`: `x` together with the descendants of `x` outside `𝒯_x^y` (in a binary
  tree and for a branchpoint `x`, the subtree above `x` not containing `y`, rooted at `x`);
* `meet r x y` is `x ∧ y`, the point `z` with `⟦r, x⟧ ∩ ⟦r, y⟧ = ⟦r, z⟧`;
* leaves are `BGW.ContinuumTrees.RealTree.IsLeaf` (interior to no segment; in a real tree with at
  least two points, equivalently `𝒯 \ {x}` is connected), branchpoints have at least three
  complementary components, and `paperSkeleton X` is the paper's `Sk(𝒯)`: points that are neither
  leaves nor branchpoints (this differs from the library's `RealTree.skeleton`, the non-leaves);
* `clock r ν x` is `τ_x = ∫_{⟦r, x⟧} ν(𝒯_z)⁻¹ λ(dz)` (`eq:deft`), in `ℝ≥0∞`, where `λ` is the
  length measure (`RealTree.lengthMeasure`: one-dimensional Hausdorff measure on the
  non-leaves; branchpoints are countable in the trees considered, so this is the paper's `λ`).
  A vanishing mass gives `0⁻¹ = ∞` in `ℝ≥0∞`; in particular `τ = ∞` is allowed at leaves.

**Routed trees.** A `RoutedTree X` is a root, a probability measure `ν`, an initial target leaf
`L₀` and a map `Λ` assigning to each subtree grafted on a branchpoint (`𝒞_x^y` or `𝒞̄_x^y`) its
distinguished leaf. No property is imposed: they are proved for the cut-tree on a good event.

**The routed cut-tree** of a cut-rain source `(e, v, points)` is built on the carrier of
`BGW.Fragmentation.brownianCutTree e v points`: the completed rooted arcs of the cut-distance
array (`RootedArcCompletion`), with labels `none` = the cut-tree root `ρ`, `some 0` = the image of
the CRT root and `some (i+1)` = the image of the `i`-th mass sample; `ν` is the weak limit of the
empirical measures of the positive labels (`eq:defnu`), `L₀` is label `some 0`, and `Λ` is given by
the survival-time characterization (reading decision R2, see `cutSideImage`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

section Vocabulary

variable {X : Type*} [MetricSpace X]

/-- The genealogical order `x ⪯ y` for the root `r`: `x` lies on the segment `⟦r, y⟧`. -/
def IsAncestor (r x y : X) : Prop := x ∈ RealTree.segment r y

/-- The strict genealogical order `x ≺ y`: `x ⪯ y` and `x ≠ y`. -/
def IsStrictAncestor (r x y : X) : Prop := IsAncestor r x y ∧ x ≠ y

/-- The subtree `𝒯_x` of the weak descendants of `x` for the root `r`. -/
def descendants (r x : X) : Set X := {y | IsAncestor r x y}

/-- The subtree `𝒯_x^y`: `x` together with the connected component of `𝒯 \ {x}` containing `y`.
For `x ≺ y` it is the subtree above `x` containing `y`, rooted at `x`. For `y = x` it is `{x}`
(the convention used by Pac-Man at a target leaf). -/
def side (x y : X) : Set X := insert x (connectedComponentIn ({x}ᶜ) y)

/-- The subtree `𝒯̄_x^y`: `x` together with the descendants of `x` that are not in `𝒯_x^y`. In a
binary tree and for a branchpoint `x ≺ y`, it is the subtree above `x` not containing `y`, rooted
at `x`; otherwise it may reduce to `{x}`. -/
def oppSide (r x y : X) : Set X := insert x (descendants r x \ side x y)

/-- The closest common ancestor `x ∧ y` for the root `r`: the point `z` with
`⟦r, x⟧ ∩ ⟦r, y⟧ = ⟦r, z⟧`. Fallback (no such point, impossible in a real tree): `r`. -/
noncomputable def meet (r x y : X) : X := by
  classical
  exact if h : ∃ z, RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r z then
    h.choose else r

/-- `x` is a branchpoint: `𝒯 \ {x}` has at least three connected components. -/
def IsBranchpoint (x : X) : Prop := 3 ≤ RealTree.degree x

/-- The paper's skeleton `Sk(𝒯)`: the points that are neither leaves nor branchpoints. -/
def paperSkeleton (X : Type*) [MetricSpace X] : Set X :=
  {x | ¬ RealTree.IsLeaf x ∧ ¬ IsBranchpoint x}

/-- The height `sup_x d(r, x)` of a rooted tree, in `ℝ≥0∞`. -/
noncomputable def treeHeight (r : X) : ℝ≥0∞ := ⨆ x : X, edist r x

variable [MeasurableSpace X] [BorelSpace X]

/-- The clock `τ_x = ∫_{⟦r, x⟧} ν(𝒯_z)⁻¹ λ(dz)` (`eq:deft`), in `ℝ≥0∞`, with `λ` the length
measure. A null subtree mass contributes `0⁻¹ = ∞`. -/
noncomputable def clock (r : X) (ν : Measure X) (x : X) : ℝ≥0∞ :=
  ∫⁻ z in RealTree.segment r x, (ν (descendants r z))⁻¹ ∂(RealTree.lengthMeasure X)

end Vocabulary

/-- A routed tree: a root `ρ`, a probability measure `ν`, an initial target leaf `L₀` and, for
each subtree `𝒜` grafted on a branchpoint (`𝒜 = 𝒞_x^y` or `𝒞̄_x^y`, given as a set containing
its base point `x`), a distinguished leaf `Λ(𝒜)`. No property is imposed by the structure. -/
structure RoutedTree (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  /-- The root `ρ`. -/
  root : X
  /-- The mass measure `ν`. -/
  ν : ProbabilityMeasure X
  /-- The initial target leaf (for the cut-tree, the image `0` of the CRT root). -/
  initialTarget : X
  /-- The distinguished leaf `Λ(𝒜)` of a subtree `𝒜` grafted on a branchpoint. -/
  Λ : Set X → X

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The clock `τ` of a routed tree (`eq:deft`). -/
noncomputable def τ (T : RoutedTree X) (x : X) : ℝ≥0∞ := clock T.root (T.ν : Measure X) x

end RoutedTree

/-! ## The routed cut-tree of a cut-rain source -/

section CutTree

/-- The all-zero array is a rooted four-point array. -/
theorem isRootedFourPointArray_zero : IsRootedFourPointArray (fun _ _ => 0) where
  dist_self _ := rfl
  dist_comm _ _ := rfl
  fourPoint _ _ _ _ := by simp

/-- The cut-distance array of `(e, v, points)` as a four-point array. Fallback: when the array is
not a four-point array (a null event for a cut-rain source), the all-zero array. -/
noncomputable def cutArray (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    RootedFourPointArray := by
  classical
  exact if hD : IsRootedFourPointArray (brownianCutDistanceArray e v points) then
    ⟨brownianCutDistanceArray e v points, hD⟩
  else ⟨fun _ _ => 0, isRootedFourPointArray_zero⟩

/-- The carrier of the cut-tree: the completed rooted arcs of the cut-distance array, the carrier
of `brownianCutTree e v points` on the good event. -/
abbrev CutTreeCarrier (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) : Type :=
  RootedArcCompletion (cutArray e v points)

/-- The point of the cut-tree labelled `i : ℕ`: `0` is the image of the CRT root, `i + 1` the
image of the `i`-th mass sample. -/
noncomputable def cutLabel (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (i : ℕ) :
    CutTreeCarrier e v points :=
  rootedLabelPoint (cutArray e v points) (some i)

/-- The root `ρ` of the cut-tree (label `none`). -/
noncomputable def cutTreeRoot (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    CutTreeCarrier e v points :=
  rootedArcRoot (cutArray e v points)

/-- The mass measure `ν` of the cut-tree (`eq:defnu`): the weak limit of the empirical measures
of the positive labels. Fallback (no limit, a null event for a cut-rain source): the Dirac mass at
the root. -/
noncomputable def cutTreeMeasure (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    ProbabilityMeasure (CutTreeCarrier e v points) := by
  classical
  exact if h : ∃ ν : ProbabilityMeasure (CutTreeCarrier e v points),
      Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop (𝓝 ν) then h.choose
    else diracProba (cutTreeRoot e v points)

/-- The point `U_i` of the CRT: `U_0` is the root, `U_{i+1}` the `i`-th mass sample. -/
noncomputable abbrev crtMark (e : C(I, ℝ)) (v : ℕ → I) (i : ℕ) : CRT e := codedMarks e v i

/-- `c` is the first cutpoint falling on `⟦a, b⟧`: `c ∈ ⟦a, b⟧`, and `c` is already a cutpoint at
every time `s` at which some point of `⟦a, b⟧` is a cutpoint. -/
def IsFirstCut (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (a b c : CRT e) :
    Prop :=
  c ∈ RealTree.segment a b ∧
    ∀ s : ℝ, (RealTree.segment a b ∩ cutSet e v points s).Nonempty → c ∈ cutSet e v points s

/-- `u` survives near `c` until time `s`: no cutpoint of `𝒫_s` falls on `⟦u, c⟧ \ {c}`. -/
def SurvivesNear (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (c u : CRT e)
    (s : ℝ) : Prop :=
  Disjoint (RealTree.segment u c \ {c}) (cutSet e v points s)

/-- The survival-time characterization of `Λ(𝒜)` (reading decision R2). Let `𝒜` be a subtree of
the cut-tree with base point `x` (`x ∈ 𝒜 ⊆ 𝒞_x`). Take positive labels `i` with `i ∈ 𝒜 \ {x}` and
`j ∈ 𝒞_x \ 𝒜`, and let `c` be the first cutpoint on `⟦U_i, U_j⟧` (the cutpoint encoded by
`x = i ∧ j`). Then `ℓ` is the image of `𝒜`: for every horizon `n` there is a positive label of
`𝒜 \ {x}` whose sample survives near `c` until time `n`, and the positive labels of `𝒜 \ {x}`
whose samples survive near `c` until time `n` converge to `ℓ` as `n → ∞`. -/
def IsSideImage (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (𝒜 : Set (CutTreeCarrier e v points)) (ℓ : CutTreeCarrier e v points) : Prop :=
  ∃ x ∈ 𝒜, 𝒜 ⊆ descendants (cutTreeRoot e v points) x ∧
    ∃ (i j : ℕ) (c : CRT e),
      cutLabel e v points (i + 1) ∈ 𝒜 \ {x} ∧
      cutLabel e v points (j + 1) ∈ descendants (cutTreeRoot e v points) x \ 𝒜 ∧
      IsFirstCut e v points (crtMark e v (i + 1)) (crtMark e v (j + 1)) c ∧
      (∀ n : ℕ, ∃ k : ℕ, cutLabel e v points (k + 1) ∈ 𝒜 \ {x} ∧
        SurvivesNear e v points c (crtMark e v (k + 1)) n) ∧
      ∀ ε > 0, ∃ n : ℕ, ∀ k : ℕ, cutLabel e v points (k + 1) ∈ 𝒜 \ {x} →
        SurvivesNear e v points c (crtMark e v (k + 1)) n →
          dist (cutLabel e v points (k + 1)) ℓ < ε

/-- The distinguished leaf `Λ(𝒜)` of a subtree `𝒜` of the cut-tree grafted on a branchpoint,
given by the survival-time characterization `IsSideImage` (reading decision R2). Fallback (no
image, which happens off the branchpoint sides or on a null event): the root `ρ`. -/
noncomputable def cutSideImage (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (𝒜 : Set (CutTreeCarrier e v points)) : CutTreeCarrier e v points := by
  classical
  exact if h : ∃ ℓ, IsSideImage e v points 𝒜 ℓ then h.choose else cutTreeRoot e v points

/-- The routed cut-tree of a cut-rain source: the carrier of `brownianCutTree e v points`, its
root `ρ` (label `none`), the empirical limit `ν`, the initial target `L₀ = 0` (label `some 0`, the
image of the CRT root) and the survival-time images `Λ`. -/
noncomputable def routedCutTree (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    RoutedTree (CutTreeCarrier e v points) where
  root := cutTreeRoot e v points
  ν := cutTreeMeasure e v points
  initialTarget := cutLabel e v points 0
  Λ := cutSideImage e v points

end CutTree

end AdditiveCoalescentCoupling
