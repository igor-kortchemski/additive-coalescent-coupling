module

public import AdditiveCoalescentCoupling.Defs.Ranking
public import BGW.Fragmentation.BrownianCutTree
public import BGW.Fragmentation.BrownianMarkedCuts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The Brownian CRT with its Poissonian rain, as realized in random-trees-lean

A *Brownian cut-rain source* (`BGW.Fragmentation.IsBrownianCutRainSource P e v points ξ`) is a
probability space carrying a standard Brownian excursion `e`, i.i.d. uniform times `v`
(independent of `e`) and an independent Poissonian rain, coded on countably many slabs. The
Brownian CRT is the tree `T` coded by `2e` (`Coding.Space (codedExcursion e)`), rooted at the
image of `0` and carrying the mass measure (Lebesgue pushforward), and the rain is a Poisson
point measure on `ℝ≥0 × T` of intensity `dt ⊗ λ` (length measure on the skeleton).

`cutSet e v points t` is the set `P_t` of points of `T` hit by the rain at or before time `t`.

To express "measurable with respect to `(T, P)`" (Theorem 1.1(i)), `observationCode` encodes a
rooted measured tree with a rain by the joint law of the distances and the rain counts between
the root and i.i.d. mass samples. It depends only on `(T, root, μ, rain)` (and is invariant
under measure- and rain-preserving rooted isometries), so a measurable function of this code is
a measurable function of `(T, P)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

/-- The law of the standard Brownian excursion on `[0,1]`. -/
noncomputable abbrev excursionLaw : ProbabilityMeasure C(I, ℝ) := StandardBrownianExcursion.law

/-- The law of the Brownian CRT (the rooted measured tree coded by `2e`) on rooted measured
Gromov–Hausdorff–Prokhorov space. -/
noncomputable abbrev crtLaw : ProbabilityMeasure RootedMeasuredGHSpace.{0} :=
  StandardBrownianExcursion.treeLaw

/-- The carrier of the CRT coded by `2e`. -/
abbrev CRT (e : C(I, ℝ)) : Type := Coding.Space (codedExcursion e)

/-- The mass measure of the CRT coded by `2e`. -/
noncomputable abbrev crtMass (e : C(I, ℝ)) : Measure (CRT e) :=
  (Coding.mass (codedExcursion e) : Measure (CRT e))

/-- The root of the CRT coded by `2e`. -/
noncomputable abbrev crtRoot (e : C(I, ℝ)) : CRT e := Coding.root (codedExcursion e)

/-- The rooted measured isometry class of the CRT coded by `2e`. -/
noncomputable abbrev crtClass (e : C(I, ℝ)) : RootedMeasuredGHSpace.{0} :=
  Coding.rootedMeasuredGHSpace (codedExcursion e)

/-- The rain as a point measure on `ℝ≥0 × T` (time, location). -/
noncomputable abbrev rainMeasure (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    Measure (ℝ≥0 × CRT e) :=
  geometricRainMeasure (Coding.fourPoint (codedExcursion e))
    (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) (codedMarks e v) points

/-- `P_t` consists of the points of the CRT hit by the rain at or before time `t`. -/
noncomputable abbrev cutSet (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (t : ℝ) : Set (CRT e) :=
  brownianCutLocations e v points t

/-- The slab point measures of a coded rain. -/
noncomputable abbrev slabMeasures (points : RainSlab → FiniteSlab) :
    RainSlab → Measure (ℝ≥0 × ℝ) :=
  fun q => ((List.ofFn (points q).2).map Measure.dirac).sum

/-- The observation space of `observationCode`: the distance array and the rain counts
`R([0, q] × [x_i, x_j])` for rational times `q ≥ 0` (a dense set of times, so that the counts at
every real time are recovered by right-continuity). -/
abbrev Observation : Type := (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℚ≥0 → ℝ≥0∞)

/-- The observations of a rain `R` on a sequence of points `x`. -/
noncomputable def observe {X : Type*} [MetricSpace X] [MeasurableSpace X] (R : Measure (ℝ≥0 × X)) (x : ℕ → X) :
    Observation :=
  (fun i j => dist (x i) (x j),
    fun i j q => R (Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ RealTree.segment (x i) (x j)))

/-- The law of `(root, x_1, x_2, …)` with `x_1, x_2, …` i.i.d. with law `μ`. -/
noncomputable def rootedSampleLaw {X : Type*} [MeasurableSpace X] (root : X)
    (μ : Measure X) [IsProbabilityMeasure μ] : Measure (ℕ → X) :=
  (Measure.infinitePi fun _ : ℕ => μ).map fun y i => Nat.casesOn i root fun j => y j

/-- The code of a rooted measured tree with a rain: the law of the observations of the rain on
the root followed by i.i.d. mass samples. -/
noncomputable def observationCode {X : Type*} [MetricSpace X] [MeasurableSpace X] (root : X)
    (μ : Measure X) [IsProbabilityMeasure μ] (R : Measure (ℝ≥0 × X)) : Measure Observation :=
  (rootedSampleLaw root μ).map (observe R)

/-- The code of the pair `(T, P)` of a cut-rain source. -/
noncomputable def sourceCode (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    Measure Observation :=
  observationCode (crtRoot e) (crtMass e) (rainMeasure e v points)

end AdditiveCoalescentCoupling
