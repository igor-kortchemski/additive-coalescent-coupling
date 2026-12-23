module

public import Mathlib

/-!
# Theorem 1.1, Propositions 3.11, 3.18 and 4.3 of *Coupling Bertoin's and Aldous–Pitman's representations of the additive coalescent*

Statement-only restatement, importing only Mathlib, of the main results of the formalization of I. Kortchemski and P. Thévenin (arXiv:2301.01153, Random Structures Algorithms
65, 2024), with every definition they reach, from the formalization (`AdditiveCoalescentCoupling`) and from random-trees-lean (`BGW`, with its vendored Brownian motion and
Kolmogorov extension). A checker compares this text mechanically with the formalization.

Conventions. `I = [0,1]`. The standard Brownian excursion `e` codes the Brownian CRT `T`, the quotient of `[0,1]` by the pseudodistance of `2e` (`Coding.Space (codedExcursion
e)`), rooted at the image of `0`, with mass measure the image of Lebesgue measure. A cut-rain source (`IsBrownianCutRainSource P e v points ξ`) carries `e` (law of the Vervaat
transform of the Brownian bridge), i.i.d. uniform times `v` (marks `U_0 = root`, `U_{i+1} = ` image of `v i`) and, independently, a Poisson rain on unit slabs `(stick, time,
offset)`, each a finite list of atoms of a Poisson measure of intensity `dt ⊗ du` on `(0,1] × (0,1)`. The hypothesis states the law of `e` with `VervaatBridge.law`, the
conclusions use `excursionLaw` (`StandardBrownianExcursion.law`, the norm of three Brownian bridges). The library proves these laws equal. For stick `k` of length `ℓ k`
in the construction from `U_0, U_1, …`, an atom `(t, u)` on slab `(k, a, b)` gives a cut at time `a + t`, at distance `b + u` from `U_{k+1}`, exactly when `0 < b + u < ℓ k`.
`rainMeasure e v points` (the project abbrev `AdditiveCoalescentCoupling.rainMeasure` over the hole `BGW.Fragmentation.rainMeasure`) is the resulting point measure on `ℝ≥0 × T` (intensity
`dt ⊗` length measure); `cutSet e v points t` (the paper's `𝒫_t`) is the set of its locations up to time `t`. The cut-tree is the completed rooted-arc tree of the cut-distance
array of the root and the marks (`cutArray`), with root `ρ`, the empirical limit `ν` of the marks, and its routing; `pacPath` is the Pac-Man function `F` of a routed tree.
Outside the range where an object makes sense its definition gives a junk value (`0`, a Dirac mass, a chosen point), named in its docstring; the statements hold almost surely,
where these cases do not occur. Laws of functions on `[0,1]` are measures on `C([0,1], ℝ)` with the Borel σ-algebra of the uniform topology.

Holes. A `sorry` stands for an omitted proof: of the four results and their companion `brownianCutLocations_eq_rainCuts`; of well-definedness facts used in definitions or
statements, among them the substantive existence of Brownian motion (`isPreBrownianReal_preBrownian`), the Kolmogorov extension (`isSigmaSubadditive_projectiveFamilyContent`,
`isProjectiveMeasureFamily_gaussianProjectiveFamily`), `codingDist_comm`, `codingDist_triangle`, and `..._proof_N`, `codingDist_self`, `rootedEmpiricalMeasure_isProbability`,
`isRootedFourPointArray_zero`, `RootedArcCompletion.instBorelSpace`; all are compared theorems, as are the pinning theorems below); of the existence theorems
`exists_firstMinimum` and `exists_continuous_modification`, from which definitions choose values. Four definitions are holes: the checker compares their names and types only
(their values in the formalization go through private auxiliaries or matchers that a second file cannot reproduce), and each is pinned by compared theorems that determine its
value at every input:
* `BGW.Fragmentation.codedMarks` (the marks `U_i`), by `codedMarks_zero` and `codedMarks_succ`;
* `BGW.Fragmentation.rainMeasure` (the coordinate rain), by `rainMeasure_apply`, its value on every measurable set;
* `BGW.Fragmentation.brownianCutLocations` (the cut sets `𝒫_t`), by `AdditiveCoalescentCoupling.brownianCutLocations_eq_rainCuts`: for every `t`, the locations of the atoms up
  to time `t` of the explicit `AdditiveCoalescentCoupling.rainMeasure`, an image of the pinned coordinate rain;
* `BGW.MetricMeasure.rootedArcPseudoMetric` (the glued-arc pseudometric), by `RootedArc.dist_eq`, its distance (a pseudometric structure is determined by its distance,
  `PseudoMetricSpace.ext`). The values written below for these definitions are the intended ones, for the reader.

Spelling. Explicit instance arguments, explicit `..._proof_N` arguments, local notations (`twoReal[...]`, `≤ᵣ`) and `set_option bootstrap.genMatcherCode false in` only fix
which of several equal instance paths, or which auxiliary name, is used; they change no value.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
macro "natInf[" n:num ", " h:term "]" : term =>
  `(@OfNat.ofNat ℕ∞ (nat_lit $n) (@instOfNatAtLeastTwo ℕ∞ (nat_lit $n) ENat.instNatCast $h))

/-! ## Brownian motion, the Brownian bridge, its Vervaat transform and the Brownian excursion -/
namespace MeasureTheory
theorem projectiveLimit._proof_1.{u_1, u_2} : ∀ {ι : Type u_2} {α : ι → Type u_1} [inst : ∀ i, MeasurableSpace (α i)],
    @LE.le (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) (@Preorder.toLE (MeasurableSpace.{max u_2 u_1} (∀ i, α i))
      (@PartialOrder.toPreorder (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) MeasurableSpace.instPartialOrder))
      MeasurableSpace.pi (MeasurableSpace.generateFrom.{max u_2 u_1} (measurableCylinders α)) := by sorry
variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {P : ∀ J : Finset ι, Measure (Π j : J, α j)}
variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)] [∀ I, IsFiniteMeasure (P I)]
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) : (projectiveFamilyContent hP).IsSigmaSubadditive := by sorry
/-- The projective limit (Kolmogorov extension) of a projective family of finite measures. -/
noncomputable def projectiveLimit (P : ∀ J : Finset ι, Measure (Π j : J, α j)) [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) :
    Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders projectiveLimit._proof_1 (isSigmaSubadditive_projectiveFamilyContent hP)
end MeasureTheory
namespace ProbabilityTheory
/-- A process with the finite-dimensional laws of Brownian motion has a modification that is locally
Hölder continuous with every exponent less than `1/2`. -/
theorem IsPreBrownianReal.exists_continuous_modification.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsPreBrownianReal X P) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by sorry
theorem IsPreBrownianReal.mk._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- A continuous modification of a process with the finite-dimensional laws of Brownian motion. -/
protected noncomputable def IsPreBrownianReal.mk.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ)
    (h : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  @Exists.choose (ℝ≥0 → Ω → ℝ) (fun Y => (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β)
      (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (twoReal[IsPreBrownianReal.mk._proof_1] * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U)
    h.exists_continuous_modification
/-- The covariance matrix `(s ∧ t)` of Brownian motion at finitely many times. -/
def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1
theorem gaussianProjectiveFamily._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The finite-dimensional laws of Brownian motion. -/
noncomputable def gaussianProjectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ) := multivariateGaussian 0 (brownianCovMatrix I) |>.map
  (MeasurableEquiv.toLp (@OfNat.ofNat ℝ≥0∞ (nat_lit 2) (@instOfNatAtLeastTwo ℝ≥0∞ (nat_lit 2) _ gaussianProjectiveFamily._proof_1)) (I → ℝ)).symm
theorem isProjectiveMeasureFamily_gaussianProjectiveFamily : IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by sorry
theorem gaussianLimit._proof_1 : ∀ (i : ℝ≥0), TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ := by sorry
theorem gaussianLimit._proof_2 : ∀ (i : Finset ℝ≥0), IsFiniteMeasure (gaussianProjectiveFamily i) := by sorry
/-- The law on the functions from `[0,∞)` to `ℝ` with the finite-dimensional laws of Brownian motion. -/
noncomputable def gaussianLimit : Measure (ℝ≥0 → ℝ) := @projectiveLimit ℝ≥0 (fun _ => ℝ) _ _ _ gaussianLimit._proof_1 _ gaussianProjectiveFamily
  gaussianLimit._proof_2 isProjectiveMeasureFamily_gaussianProjectiveFamily
def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
theorem isPreBrownianReal_preBrownian : IsPreBrownianReal preBrownian gaussianLimit := by sorry
/-- Brownian motion, with continuous paths, on the probability space `(ℝ≥0 → ℝ, gaussianLimit)`. -/
noncomputable def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk
end ProbabilityTheory
namespace BGW.ContinuumTrees
noncomputable def BrownianBridge.time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
theorem BrownianBridge.path._proof_1 : ∀ (ω : ℝ≥0 → ℝ), Continuous fun t : unitInterval =>
    brownian (BrownianBridge.time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω) := by sorry
/-- The Brownian bridge `B_t - B_0 - t (B_1 - B_0)`, `0 ≤ t ≤ 1`. -/
noncomputable def BrownianBridge.path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (BrownianBridge.time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := BrownianBridge.path._proof_1 ω
theorem BrownianBridge.law._proof_1 : IsProbabilityMeasure (Measure.map BrownianBridge.path gaussianLimit) := by sorry
/-- The law of the standard Brownian bridge on `C([0,1], ℝ)`. -/
noncomputable def BrownianBridge.law : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨Measure.map BrownianBridge.path gaussianLimit, BrownianBridge.law._proof_1⟩
/-- The minimum of `g` between the times `s` and `t`. -/
noncomputable def Coding.intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)
theorem Coding.circularShift._proof_1 : ∀ (r t : unitInterval), Int.fract ((r : ℝ) + t) ∈ unitInterval := by sorry
/-- The time `r + t` modulo `1`. -/
noncomputable def Coding.circularShift (r t : unitInterval) : unitInterval :=
  ⟨Int.fract ((r : ℝ) + t), Coding.circularShift._proof_1 r t⟩
namespace Vervaat
/-- A continuous function on `[0,1]` has a first time of minimum. -/
theorem exists_firstMinimum (g : C(unitInterval, ℝ)) : ∃ r, IsLeast {t : unitInterval | g t = Coding.intervalMin g 0 1} r := by sorry
/-- The first time at which `g` attains its minimum. -/
noncomputable def firstMinimum (g : C(unitInterval, ℝ)) : unitInterval := (exists_firstMinimum g).choose
theorem rotate._proof_1 : ∀ (g : C(unitInterval, ℝ)), g 0 = g 1 →
    ∀ (r : unitInterval), Continuous fun t : unitInterval => g (Coding.circularShift r t) := by sorry
/-- The path `t ↦ g(r + t)`, for a loop `g`, times being taken modulo `1`. -/
noncomputable def rotate (g : C(unitInterval, ℝ)) (hloop : g 0 = g 1) (r : unitInterval) : C(unitInterval, ℝ) where
  toFun t := g (Coding.circularShift r t)
  continuous_toFun := rotate._proof_1 g hloop r
theorem vervaat._proof_1 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}), g.1 0 = g.1 1 := by sorry
theorem vervaat._proof_2 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}),
    Continuous (⇑(rotate g.1 (vervaat._proof_1 g) (firstMinimum g.1)) -
      fun _ : unitInterval => Coding.intervalMin g.1 0 1) := by sorry
/-- The Vervaat transform of a loop `g`: time is shifted to the first time of minimum of `g`, and the
minimum is subtracted. -/
noncomputable def vervaat (g : {g : C(unitInterval, ℝ) // g 0 = g 1}) : C(unitInterval, ℝ) where
  toFun t := rotate g.1 (vervaat._proof_1 g) (firstMinimum g.1) t - Coding.intervalMin g.1 0 1
  continuous_toFun := vervaat._proof_2 g
end Vervaat
theorem VervaatBridge.path._proof_1 : ∀ (ω : ℝ≥0 → ℝ), BrownianBridge.path ω 0 = BrownianBridge.path ω 1 := by sorry
/-- The Vervaat transform of the Brownian bridge: a normalized Brownian excursion. -/
noncomputable def VervaatBridge.path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) :=
  Vervaat.vervaat ⟨BrownianBridge.path ω, VervaatBridge.path._proof_1 ω⟩
end BGW.ContinuumTrees
namespace BGW.ContinuumTrees
theorem VervaatBridge.law._proof_1 : IsProbabilityMeasure (Measure.map VervaatBridge.path gaussianLimit) := by sorry
/-- The law of the normalized Brownian excursion, as the Vervaat transform of the Brownian bridge. -/
noncomputable def VervaatBridge.law : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨Measure.map VervaatBridge.path gaussianLimit, VervaatBridge.law._proof_1⟩
theorem StandardBrownianExcursion.radialPath._proof_2 : @NeZero ℕ Zero.ofOfNat0 (2 + 1) := by sorry
theorem StandardBrownianExcursion.radialPath._proof_1 : ∀ (b : Fin 3 → C(unitInterval, ℝ)),
    Continuous fun t : unitInterval => Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2) := by sorry
/-- The Euclidean norm `t ↦ (b₀(t)² + b₁(t)² + b₂(t)²)^{1/2}` of three paths. -/
noncomputable def StandardBrownianExcursion.radialPath (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 StandardBrownianExcursion.radialPath._proof_2 (nat_lit 0))) t) ^ 2
    + (b (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 StandardBrownianExcursion.radialPath._proof_2 (nat_lit 1))) t) ^ 2
    + (b (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 StandardBrownianExcursion.radialPath._proof_2 (nat_lit 2))) t) ^ 2)
  continuous_toFun := StandardBrownianExcursion.radialPath._proof_1 b
theorem StandardBrownianExcursion.law._proof_1 :
    IsProbabilityMeasure (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))) := by sorry
/-- The law of the standard Brownian excursion: the three-dimensional Bessel bridge from `0` to `0`
of duration `1`, the norm of three independent standard Brownian bridges. -/
noncomputable def StandardBrownianExcursion.law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      StandardBrownianExcursion.law._proof_1⟩
  bridges.map StandardBrownianExcursion.radialPath
end BGW.ContinuumTrees

/-! ## Trees coded by continuous functions -/
namespace BGW.ContinuumTrees.Coding
theorem codingDist._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The pseudodistance `d_g(s,t) = g(s) + g(t) - 2 min_{[s ∧ t, s ∨ t]} g` coded by `g`. -/
noncomputable def codingDist (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  g s + g t - twoReal[codingDist._proof_1] * intervalMin g s t
theorem codingDist_self (g : C(unitInterval, ℝ)) (s : unitInterval) : codingDist g s s = 0 := by sorry
theorem codingDist_comm (g : C(unitInterval, ℝ)) (s t : unitInterval) :
    codingDist g s t = codingDist g t s := by sorry
theorem codingDist_triangle (g : C(unitInterval, ℝ)) (s t u : unitInterval) :
    codingDist g s u ≤ codingDist g s t + codingDist g t u := by sorry
/-- The times of `[0,1]`, to be equipped with the coding pseudodistance. -/
structure Point (g : C(unitInterval, ℝ)) where
  time : unitInterval
theorem instPseudoMetricSpacePoint._proof_4 : ∀ (g : C(unitInterval, ℝ)) (s : Point g),
    codingDist g s.time s.time = 0 := by sorry
theorem instPseudoMetricSpacePoint._proof_5 : ∀ (g : C(unitInterval, ℝ)) (s t : Point g),
    codingDist g s.time t.time = codingDist g t.time s.time := by sorry
theorem instPseudoMetricSpacePoint._proof_6 : ∀ (g : C(unitInterval, ℝ)) (s t u : Point g),
    codingDist g s.time u.time ≤ codingDist g s.time t.time + codingDist g t.time u.time := by sorry
theorem instPseudoMetricSpacePoint._proof_7 : ∀ (g : C(unitInterval, ℝ)) (x y : Point g),
    0 ≤ codingDist g x.time y.time := by sorry
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem instPseudoMetricSpacePoint._proof_1 : ∀ (g : C(unitInterval, ℝ)) (x y : Point g),
    ENNReal.ofNNReal (NNReal.mk ((fun s t : Point g => codingDist g s.time t.time) x y)
        (dist_nonneg' (fun s t : Point g => codingDist g s.time t.time) (fun s => codingDist_self g s.time)
          (fun s t => codingDist_comm g s.time t.time) (fun s t u => codingDist_triangle g s.time t.time u.time))) =
      ENNReal.ofReal (codingDist g x.time y.time) := by sorry
theorem instPseudoMetricSpacePoint._proof_2 : ∀ (g : C(unitInterval, ℝ)),
    @uniformity (Point g) (UniformSpace.ofDist (fun s t : Point g => codingDist g s.time t.time)
        (fun s => codingDist_self g s.time) (fun s t => codingDist_comm g s.time t.time)
        (fun s t u => codingDist_triangle g s.time t.time u.time)) =
      ⨅ ε > 0, 𝓟 {p : Point g × Point g | codingDist g p.1.time p.2.time < ε} := by sorry
theorem instPseudoMetricSpacePoint._proof_3 : ∀ (g : C(unitInterval, ℝ)),
    (@Bornology.cobounded (Point g) (Bornology.ofDist (fun s t : Point g => codingDist g s.time t.time)
        (fun s t => codingDist_comm g s.time t.time)
        (fun s t u => codingDist_triangle g s.time t.time u.time))).sets =
      {s | ∃ C : ℝ, ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, codingDist g x.time y.time ≤ C} := by sorry
/-- The coding pseudodistance on `Point g`, with all its fields written out. -/
noncomputable instance instPseudoMetricSpacePoint (g : C(unitInterval, ℝ)) : PseudoMetricSpace (Point g) where
  dist s t := codingDist g s.time t.time
  dist_self := instPseudoMetricSpacePoint._proof_4 g
  dist_comm := instPseudoMetricSpacePoint._proof_5 g
  dist_triangle := instPseudoMetricSpacePoint._proof_6 g
  edist x y := ENNReal.ofNNReal (NNReal.mk ((fun s t : Point g => codingDist g s.time t.time) x y)
    (instPseudoMetricSpacePoint._proof_7 g x y))
  edist_dist := instPseudoMetricSpacePoint._proof_1 g
  toUniformSpace := UniformSpace.ofDist (fun s t : Point g => codingDist g s.time t.time)
    (instPseudoMetricSpacePoint._proof_4 g) (instPseudoMetricSpacePoint._proof_5 g)
    (instPseudoMetricSpacePoint._proof_6 g)
  uniformity_dist := instPseudoMetricSpacePoint._proof_2 g
  toBornology := Bornology.ofDist (fun s t : Point g => codingDist g s.time t.time)
    (instPseudoMetricSpacePoint._proof_5 g) (instPseudoMetricSpacePoint._proof_6 g)
  cobounded_sets := instPseudoMetricSpacePoint._proof_3 g
/-- The tree coded by `g`: the metric quotient of `([0,1], d_g)`. -/
abbrev Space (g : C(unitInterval, ℝ)) : Type := SeparationQuotient (Point g)
/-- The projection of a time to the coded tree. -/
noncomputable def projection (g : C(unitInterval, ℝ)) (t : unitInterval) : Space g :=
  SeparationQuotient.mk (⟨t⟩ : Point g)
/-- The Borel σ-algebra of the coded tree. -/
noncomputable instance instMeasurableSpaceSpace (g : C(unitInterval, ℝ)) : MeasurableSpace (Space g) := borel (Space g)
/-- The root: the image of the time `0`. -/
noncomputable def root (g : C(unitInterval, ℝ)) : Space g := projection g 0
theorem mass._proof_1 : ∀ (g : C(unitInterval, ℝ)),
    IsProbabilityMeasure (Measure.map (projection g) (volume : Measure unitInterval)) := by sorry
/-- The mass measure: the image of Lebesgue measure on `[0,1]`. -/
noncomputable def mass (g : C(unitInterval, ℝ)) : ProbabilityMeasure (Space g) :=
  ⟨Measure.map (projection g) (volume : Measure unitInterval), mass._proof_1 g⟩
end BGW.ContinuumTrees.Coding

/-! ## Metric trees -/
namespace BGW.ContinuumTrees.RealTree
/-- The metric interval `⟦x, y⟧ = {c | d(x,c) + d(c,y) = d(x,y)}` (in a real tree, the geodesic segment). -/
def segment {X : Type*} [MetricSpace X] (x y : X) : Set X := {c | dist x c + dist c y = dist x y}
/-- `γ` parametrizes a geodesic segment from `s` to `t` on `[0, d(s, t)]`. -/
def IsSegment {X : Type*} [MetricSpace X] (s t : X) (γ : ℝ → X) : Prop := γ 0 = s ∧ γ (dist s t) = t ∧
    ∀ a ∈ Icc 0 (dist s t), ∀ b ∈ Icc 0 (dist s t), dist (γ a) (γ b) = |a - b|
/-- The four-point condition (`0`-hyperbolicity). -/
def FourPoint.{u_2} (X : Type u_2) [MetricSpace X] : Prop :=
  ∀ x y z w : X, dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)
/-- Real tree: any two points are joined by a unique geodesic segment, and every injective
continuous path between them has the image of that segment. -/
def IsRealTree.{u_2} (X : Type u_2) [MetricSpace X] : Prop := ∀ s t : X, (∃ γ, IsSegment s t γ) ∧
    (∀ γ γ', IsSegment s t γ → IsSegment s t γ' → EqOn γ γ' (Icc 0 (dist s t))) ∧
    ∀ γ q : ℝ → X, IsSegment s t γ → ContinuousOn q (Icc 0 1) → InjOn q (Icc 0 1) →
      q 0 = s → q 1 = t → q '' Icc 0 1 = γ '' Icc 0 (dist s t)
/-- A leaf: a point interior to no metric interval. -/
def IsLeaf {X : Type*} [MetricSpace X] (x : X) : Prop := ∀ a b : X, x ∈ segment a b → x = a ∨ x = b
/-- The non-leaves. -/
def skeleton.{u_2} (X : Type u_2) [MetricSpace X] : Set X := {x | ¬ IsLeaf x}
/-- The degree of `x`: the number of connected components of `X \ {x}` (`⊤` if infinite). -/
noncomputable def degree {X : Type*} [MetricSpace X] (x : X) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥((({x} : Set X)ᶜ)))
/-- The length measure: one-dimensional Hausdorff measure on the non-leaves. -/
noncomputable def lengthMeasure.{u_2} (X : Type u_2) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : Measure X := (μH[1] : Measure X).restrict (skeleton X)
/-- The union of the metric intervals between finitely many points. -/
def span {X : Type*} [MetricSpace X] {n : ℕ} (x : Fin n → X) : Set X := ⋃ i, ⋃ j, segment (x i) (x j)
theorem prefixSample._proof_1 : ∀ {n : ℕ} (i : Fin n), (i.val).succ ≤ n.succ := by sorry
/-- The points `x 0, …, x i`. -/
def prefixSample {X : Type*} {n : ℕ} (x : Fin (n + 1) → X) (i : Fin n) : Fin (i.val + 1) → X :=
  Fin.take (i.val + 1) (prefixSample._proof_1 i) x
theorem spanProjection._proof_1 : ∀ {X : Type*} [MetricSpace X] {n : ℕ}, FourPoint X →
    (∀ a b : X, ∃ γ, IsSegment a b γ) → ∀ (x : Fin (n + 1) → X) (z : X),
      ∃ y, y ∈ span x ∧ ∀ q, q ∈ span x → dist z y ≤ dist z q := by sorry
/-- The nearest point of `span x` to `z`. -/
noncomputable def spanProjection {X : Type*} [MetricSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (z : X) : X :=
  Classical.choose (spanProjection._proof_1 h4 hseg x z)
theorem stickLength._proof_1 : ∀ {n : ℕ} (i : Fin n),
    (Finset.univ : Finset (Fin (i.val + 1) × Fin (i.val + 1))).Nonempty := by sorry
theorem stickLength._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The `i`-th stick length: the distance from the point `i + 1` to the span of the points
`0, …, i`, computed from the distance matrix `D` as `min_{j,k ≤ i} (D (i+1) j + D (i+1) k - D j k)/2`. -/
noncomputable def stickLength {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.inf' (stickLength._proof_1 i) fun p : Fin (i.val + 1) × Fin (i.val + 1) =>
    (D i.succ (Fin.castLE (prefixSample._proof_1 i) p.1) +
      D i.succ (Fin.castLE (prefixSample._proof_1 i) p.2) -
      D (Fin.castLE (prefixSample._proof_1 i) p.1)
        (Fin.castLE (prefixSample._proof_1 i) p.2)) / twoReal[stickLength._proof_2]
end BGW.ContinuumTrees.RealTree
namespace BGW.MetricMeasure
/-- The matrix of distances between `k` points. -/
def distanceMatrix {X : Type*} [PseudoMetricSpace X] (k : ℕ) (v : Fin k → X) :
    Fin k → Fin k → ℝ := fun i j ↦ dist (v i) (v j)
end BGW.MetricMeasure

/-! ## The Poissonian rain on the Brownian CRT -/
namespace BGW.Probability
/-- Lebesgue measure on `ℝ≥0`. -/
noncomputable def lebNN : Measure ℝ≥0 := Measure.comap ((↑) : ℝ≥0 → ℝ) volume
/-- `ξ` is a Poisson random measure of intensity `η` under `P`: measurable, and on every measurable
set `A` of finite intensity, almost surely a finite sum of unit atoms, with a Poisson count of
parameter `η A`, the counts on disjoint sets being independent. -/
structure IsPoissonRandomMeasure {Ω : Type*} {M : Type u} [MeasurableSpace Ω] [MeasurableSpace M]
    (P : Measure Ω) (ξ : Ω → Measure M) (η : Measure M) : Prop where
  measurable : Measurable ξ
  counting : ∀ A : Set M, MeasurableSet A → η A < ⊤ → ∀ᵐ ω ∂P,
    ∃ points : List M, (ξ ω).restrict A = (points.map Measure.dirac).sum
  poisson : ∀ A : Set M, MeasurableSet A → η A < ⊤ →
    P.map (fun ω => ⌊ENNReal.toNNReal (ξ ω A)⌋₊) = poissonMeasure (η A).toNNReal
  indep : ∀ (k : ℕ) (A : Fin k → Set M),
    (∀ i, MeasurableSet (A i)) → (∀ i, η (A i) < ⊤) →
    (∀ i j, i ≠ j → @Disjoint (Set M)
      (@ChainCompletePartialOrder.toPartialOrder (Set M) (@ChainCompletePartialOrder.instOfCompleteLattice (Set M)
        (@CompleteBooleanAlgebra.toCompleteLattice (Set M) (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set M)
          (@Set.instCompleteAtomicBooleanAlgebra M)))))
      (@HeytingAlgebra.toOrderBot (Set M) (@Order.Frame.toHeytingAlgebra (Set M)
        (@CompleteDistribLattice.toFrame (Set M) (@CompleteBooleanAlgebra.toCompleteDistribLattice (Set M)
          (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set M) (@Set.instCompleteAtomicBooleanAlgebra M))))))
      (A i) (A j)) →
    iIndepFun (fun i ω => ⌊ENNReal.toNNReal (ξ ω (A i))⌋₊) P
/-- The masses of the family `m` that exceed `r`, counted. -/
noncomputable def exceedance {ι : Type*} (m : ι → ℝ≥0) (r : ℝ≥0) : ℕ∞ := {i | r < m i}.encard
/-- The nonincreasing rearrangement (zero-based) of a family of masses: the `k`-th value is the
least `r` such that at most `k` masses exceed `r`. -/
noncomputable def rankedMasses {ι : Type*} (m : ι → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  sInf {r | exceedance m r < (k : ℕ∞) + 1}
end BGW.Probability
namespace BGW.Fragmentation
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
/-- A rain slab: a stick index `k`, a unit time slab `[a, a+1]` and a unit offset slab `[b, b+1]`. -/
abbrev RainSlab := ℕ × ℕ × ℕ
/-- A finite list of atoms `(t, u)` (time and offset within the slab); repetitions are kept. -/
abbrev FiniteSlab := Σ n : ℕ, Fin n → (ℝ≥0 × ℝ)
/-- The intensity `dt ⊗ du` on the slab `(0,1] × (0,1)`. -/
noncomputable def slabIntensity : Measure (ℝ≥0 × ℝ) :=
  (lebNN.restrict (Ioc 0 1)).prod (volume.restrict (Ioo 0 1))
/-- A cut-rain source on `(Ω, P)`: the excursion `e` with the law of the normalized Brownian
excursion, i.i.d. uniform times `v`, and slabs `points` that are independent Poisson point
configurations of intensity `slabIntensity` (with `ξ` their counting measures), `e`, `v` and the
slabs being independent. -/
structure IsBrownianCutRainSource {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (points : Ω → RainSlab → FiniteSlab)
    (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)) : Prop where
  measurable_excursion : Measurable e
  excursion_law : (P : Measure Ω).map e = (VervaatBridge.law : Measure C(unitInterval, ℝ))
  measurable_times : Measurable v
  time_law : (P : Measure Ω).map v =
    Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  measurable_points : ∀ q, Measurable (fun ω => points ω q)
  poisson_slabs : ∀ q, IsPoissonRandomMeasure (P : Measure Ω) (fun ω => ξ ω q) slabIntensity
  representation : ∀ q, ∀ᵐ ω ∂(P : Measure Ω),
    ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum
  independent_slabs : iIndepFun (fun q ω => points ω q) (P : Measure Ω)
  independent_excursion_times : IndepFun e v (P : Measure Ω)
  independent_marks_slabs :
    IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) (P : Measure Ω)
theorem codedExcursion._proof_1 : ContinuousConstSMul ℝ ℝ := by sorry
theorem codedExcursion._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The coding function `2e` of the Brownian CRT. -/
def codedExcursion (e : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  @HSMul.hSMul ℝ C(unitInterval, ℝ) C(unitInterval, ℝ)
    (@instHSMul _ _ (@ContinuousMap.instSMul _ _ ℝ ℝ _ _ codedExcursion._proof_1))
    twoReal[codedExcursion._proof_2] e
/-- **Definition hole**, pinned by `codedMarks_zero` and `codedMarks_succ`. The marks
`U_0 = root`, `U_{i+1} = ` image of the time `v i`. -/
noncomputable def codedMarks (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    ℕ → Coding.Space (codedExcursion e) :=
  fun i => Nat.casesOn (motive := fun _ => Coding.Space (codedExcursion e)) i
    (Coding.root (codedExcursion e)) fun j => Coding.projection (codedExcursion e) (v j)
/-- Pins the definition hole `codedMarks` at `0`. -/
theorem codedMarks_zero (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    codedMarks e v 0 = Coding.root (codedExcursion e) := by sorry
/-- Pins the definition hole `codedMarks` at `i + 1`. -/
theorem codedMarks_succ (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (i : ℕ) :
    codedMarks e v (i + 1) = Coding.projection (codedExcursion e) (v i) := by sorry
/-- The stick lengths of the stick-breaking construction from the points `x 0, x 1, …`: entry `n`
is the distance from `x (n+1)` to the span of `x 0, …, x n`. -/
noncomputable def sampledStickSequence {X : Type*} [MetricSpace X] (x : ℕ → X) : ℕ → ℝ := fun n =>
  stickLength (distanceMatrix (n + 2) (fun i : Fin (n + 2) => x i)) (Fin.last n)
/-- A cut strictly inside stick `i`, at distance `offset` from the point `i + 1`. -/
structure FiniteCuts.StickCut {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin n) where
  offset : ℝ
  offset_pos : 0 < offset
  offset_lt_length : offset < stickLength D i
theorem FiniteCuts.cutPoint._proof_1 : ∀ {X : Type*} [MetricSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) {i : Fin n},
    ∃ γ, IsSegment (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ) γ := by sorry
/-- The point at distance `c.offset` from `x (i+1)` on the geodesic from `x (i+1)` to its projection
on the span of `x 0, …, x i` (along a chosen geodesic parametrization). -/
noncomputable def FiniteCuts.cutPoint {X : Type*} [MetricSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : FiniteCuts.StickCut (distanceMatrix (n + 1) x) i) : X :=
  Classical.choose (FiniteCuts.cutPoint._proof_1 h4 hseg x (i := i))
    (dist (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ) - c.offset)
theorem realizedCutPoint._proof_1 : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (k : ℕ) (u : ℝ),
    0 < u ∧ u < sampledStickSequence x k → 0 < u := by sorry
theorem realizedCutPoint._proof_2 : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (k : ℕ) (u : ℝ),
    0 < u ∧ u < sampledStickSequence x k → u < sampledStickSequence x k := by sorry
/-- The point at distance `u` from `x (k+1)` on stick `k`; junk value `x 0` if `u` is not strictly
between `0` and the stick length. -/
noncomputable def realizedCutPoint {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (k : ℕ) (u : ℝ) : X := if hu : 0 < u ∧ u < sampledStickSequence x k then
    FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
      (⟨u, realizedCutPoint._proof_1 x k u hu, realizedCutPoint._proof_2 x k u hu⟩ : FiniteCuts.StickCut
        (distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i)) (Fin.last k))
  else x 0
/-- **Definition hole**, pinned by `rainMeasure_apply`. The coordinate rain on
`ℝ≥0 × (stick × offset)`: each atom `(t, u)` of slab `q = (k, a, b)` with `0 < t ≤ 1`, `0 < u < 1`
and `0 < b + u < ℓ k` is a unit atom at `(a + t, k, b + u)`. -/
@[no_expose] noncomputable def rainMeasure (ℓ : ℕ → ℝ) (points : RainSlab → FiniteSlab) :
    Measure (ℝ≥0 × (ℕ × ℝ)) := by
  classical
  exact Measure.sum fun q => ∑ i : Fin (points q).1,
    let p := (points q).2 i
    if 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ 0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < ℓ q.1 then
      Measure.dirac ((⟨(q.2.1 : ℝ) + p.1, add_nonneg (Nat.cast_nonneg _) p.1.2⟩,
        q.1, (q.2.2 : ℝ) + p.2) : ℝ≥0 × (ℕ × ℝ)) else 0
/-- Pins the definition hole `rainMeasure`: its value on every measurable set. -/
theorem rainMeasure_apply (ℓ : ℕ → ℝ) (points : RainSlab → FiniteSlab)
    (A : Set (ℝ≥0 × (ℕ × ℝ))) (hA : MeasurableSet A) : rainMeasure ℓ points A = ∑' q, ∑ i : Fin (points q).1,
        let p := (points q).2 i
        if 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
            0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < ℓ q.1 then A.indicator (fun _ => (1 : ℝ≥0∞))
            ((⟨(q.2.1 : ℝ) + p.1, add_nonneg (Nat.cast_nonneg _) p.1.2⟩,
              q.1, (q.2.2 : ℝ) + p.2) : ℝ≥0 × (ℕ × ℝ)) else 0 := by sorry
/-- The rain as a point measure on `ℝ≥0 × X` (time, location): the image of the coordinate rain of
the stick lengths of `x` by `realizedCutPoint`. -/
@[no_expose] noncomputable def geometricRainMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) : Measure (ℝ≥0 × X) := (rainMeasure (sampledStickSequence x) points).map
    (fun p => (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2))
/-- The locations of the atoms with time at most `s` of a point measure `ξ` on `ℝ≥0 × X`. -/
def rainCuts {X : Type*} [MeasurableSpace X]
    (ξ : Measure (ℝ≥0 × X)) (s : ℝ) : Set X :=
  {x | MeasurableSet ({x} : Set X) ∧ ∃ t : ℝ≥0, (t : ℝ) ≤ s ∧ ξ {(t, x)} ≠ 0}
end BGW.Fragmentation

/-! ## The CRT and its rain (formalization) -/
namespace AdditiveCoalescentCoupling
open unitInterval BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
/-- The carrier of the CRT coded by `2e`. -/
abbrev CRT (e : C(I, ℝ)) : Type := Coding.Space (codedExcursion e)
/-- The mass measure of the CRT coded by `2e`. -/
noncomputable abbrev crtMass (e : C(I, ℝ)) : Measure (CRT e) :=
  (Coding.mass (codedExcursion e) : Measure (CRT e))
/-- The root of the CRT coded by `2e`. -/
noncomputable abbrev crtRoot (e : C(I, ℝ)) : CRT e := Coding.root (codedExcursion e)
theorem rainMeasure._proof_1 : ∀ (e : C(I, ℝ)), RealTree.FourPoint (Coding.Space (codedExcursion e)) := by sorry
theorem rainMeasure._proof_2 : ∀ (e : C(I, ℝ)) (a b : CRT e),
    ∃ γ : ℝ → Coding.Space (codedExcursion e), @RealTree.IsSegment (Coding.Space (codedExcursion e)) _ a b γ := by sorry
/-- The rain as a point measure on `ℝ≥0 × T` (time, location). -/
noncomputable abbrev rainMeasure (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    Measure (ℝ≥0 × CRT e) :=
  geometricRainMeasure (rainMeasure._proof_1 e) (rainMeasure._proof_2 e) (codedMarks e v) points
end AdditiveCoalescentCoupling
namespace BGW.Fragmentation
open BGW.ContinuumTrees
/-- **Definition hole**, pinned by `AdditiveCoalescentCoupling.brownianCutLocations_eq_rainCuts`.
The cut set `𝒫_t`: the locations of the atoms of the rain up to time `t`. -/
noncomputable def brownianCutLocations (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) : ℝ → Set (Coding.Space (codedExcursion e)) :=
  rainCuts (AdditiveCoalescentCoupling.rainMeasure e v points)
/-- The connected component of `x` in the complement of the cut set at time `s`. -/
def fullComponent {X : Type*} [TopologicalSpace X] (P : ℝ → Set X) (s : ℝ) (x : X) : Set X :=
  connectedComponentIn (P s)ᶜ x
/-- The mass of that component. -/
noncomputable def fullComponentMass {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : FiniteMeasure X)
    (P : ℝ → Set X) (s : ℝ) (x : X) : ℝ := (μ : Measure X).real (fullComponent P s x)
/-- The cut distance from the root of the cut-tree to `x`: `∫_0^∞ μ(component of x at time s) ds`. -/
noncomputable def rootCutDistance {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : FiniteMeasure X) (P : ℝ → Set X) (x : X) : ℝ := ∫ s in Set.Ici 0, fullComponentMass μ P s x
/-- The nonnegative times at which `x` and `y` are in different components. -/
def separationTimes {X : Type*} [TopologicalSpace X] (P : ℝ → Set X) (x y : X) : Set ℝ :=
  {s | 0 ≤ s ∧ fullComponent P s x ≠ fullComponent P s y}
/-- The first separation time of `x` and `y` (`⊤` if they are never separated). -/
noncomputable def firstSeparation {X : Type*} [TopologicalSpace X] (P : ℝ → Set X) (x y : X) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' separationTimes P x y)
/-- The cut distance between `x` and `y`: the integral, from their separation time on, of the
masses of their two components. -/
noncomputable def pairCutDistance {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : FiniteMeasure X) (P : ℝ → Set X) (x y : X) : ℝ :=
  ∫ s in {s : ℝ | 0 ≤ s ∧ firstSeparation P x y ≤ ENNReal.ofReal s},
    fullComponentMass μ P s x + fullComponentMass μ P s y
/-- The cut distances between the cut-tree root (`none`) and the marks `U i` (`some i`). -/
noncomputable def sampledCutDistance {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {ι : Type*}
    (μ : FiniteMeasure X) (P : ℝ → Set X) (U : ι → X) : Option ι → Option ι → ℝ
  | none, none => 0
  | none, some i => rootCutDistance μ P (U i)
  | some i, none => rootCutDistance μ P (U i)
  | some i, some j => pairCutDistance μ P (U i) (U j)
/-- The cut-distance array of the Brownian CRT with its rain. -/
noncomputable def brownianCutDistanceArray (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) : Option ℕ → Option ℕ → ℝ :=
  sampledCutDistance (Coding.mass (codedExcursion e)).toFiniteMeasure
    (brownianCutLocations e v points) (codedMarks e v)
end BGW.Fragmentation

/-! ## Rooted arc trees and empirical measures -/
namespace BGW.MetricMeasure
/-- The labels: `none` is the root of the cut-tree, `some i` the mark `i`. -/
abbrev RootedSampleLabel : Type := Option ℕ
/-- A distance array indexed by the labels. -/
abbrev RootedDistanceArray : Type := RootedSampleLabel → RootedSampleLabel → ℝ
/-- A symmetric array with zero diagonal and the four-point inequality. -/
structure IsRootedFourPointArray (D : RootedDistanceArray) : Prop where
  dist_self : ∀ i, D i i = 0
  dist_comm : ∀ i j, D i j = D j i
  fourPoint : ∀ i j k l, D i j + D k l ≤ max (D i k + D j l) (D i l + D j k)
/-- A rooted four-point array. -/
structure RootedFourPointArray where
  distance : RootedDistanceArray
  isFourPoint : IsRootedFourPointArray distance
/-- The height of label `i` above the root `none`. -/
def RootedFourPointArray.height (A : RootedFourPointArray) (i : RootedSampleLabel) : ℝ := A.distance none i
theorem RootedFourPointArray.branchHeight._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The height of the branchpoint of the arcs of `i` and `j`: `(H_i + H_j - D i j) / 2`. -/
noncomputable def RootedFourPointArray.branchHeight (A : RootedFourPointArray)
    (i j : RootedSampleLabel) : ℝ :=
  (A.height i + A.height j - A.distance i j) / twoReal[RootedFourPointArray.branchHeight._proof_1]
/-- A point `(i, s)` of the arc of label `i`, at height `s ∈ [0, H_i]`. -/
def RootedArc (A : RootedFourPointArray) : Type := {p : RootedSampleLabel × ℝ // p.2 ∈ Icc 0 (A.height p.1)}
/-- The glued-arc distance `s + t - 2 min(s, t, b_ij)` between `(i, s)` and `(j, t)`. -/
noncomputable def rootedArcDist {A : RootedFourPointArray} (x y : RootedArc A) : ℝ :=
  x.1.2 + y.1.2 - twoReal[RootedFourPointArray.branchHeight._proof_1] * min x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1))
/-- **Definition hole**, pinned by `RootedArc.dist_eq`. The glued-arc pseudometric, of distance `rootedArcDist`. -/
@[no_expose] noncomputable instance rootedArcPseudoMetric (A : RootedFourPointArray) :
    PseudoMetricSpace (RootedArc A) where
  dist := rootedArcDist
  dist_self := by sorry
  dist_comm := by sorry
  dist_triangle := by sorry
/-- Pins the definition hole `rootedArcPseudoMetric`: its distance is `rootedArcDist`. -/
theorem RootedArc.dist_eq {A : RootedFourPointArray} (x y : RootedArc A) : dist x y = rootedArcDist x y := by sorry
/-- The metric quotient of the glued arcs. -/
abbrev RootedArcQuotient (A : RootedFourPointArray) : Type := SeparationQuotient (RootedArc A)
/-- Its completion: the tree realized by the array. -/
abbrev RootedArcCompletion (A : RootedFourPointArray) : Type := UniformSpace.Completion (RootedArcQuotient A)
/-- The image of an arc point in the completion. -/
noncomputable def rootedArcToCompletion {A : RootedFourPointArray} :
    RootedArc A → RootedArcCompletion A :=
  fun x ↦ (↑(SeparationQuotient.mk x) : UniformSpace.Completion (RootedArcQuotient A))
/-- The point at height `s` on the arc of `i`. -/
noncomputable def rootedArcPoint (A : RootedFourPointArray)
    (i : RootedSampleLabel) {s : ℝ} (hs : s ∈ Icc 0 (A.height i)) :
    RootedArcCompletion A := rootedArcToCompletion ⟨(i, s), hs⟩
theorem rootedLabelPoint._proof_1 : ∀ (A : RootedFourPointArray) (i : RootedSampleLabel),
    0 ≤ᵣ A.height i ∧ A.height i ≤ᵣ A.height i := by sorry
/-- The point labelled `i`: the top of its arc. -/
noncomputable def rootedLabelPoint (A : RootedFourPointArray)
    (i : RootedSampleLabel) : RootedArcCompletion A := rootedArcPoint A i (rootedLabelPoint._proof_1 A i)
/-- The root: the point labelled `none`. -/
noncomputable def rootedArcRoot (A : RootedFourPointArray) : RootedArcCompletion A := rootedLabelPoint A none
namespace RootedArcCompletion
/-- The Borel σ-algebra of the completion. -/
noncomputable scoped instance instMeasurableSpace (A : RootedFourPointArray) :
    MeasurableSpace (RootedArcCompletion A) := borel _
/-- The σ-algebra of the completion is the Borel σ-algebra. -/
scoped instance instBorelSpace (A : RootedFourPointArray) :
    BorelSpace (RootedArcCompletion A) := by sorry
end RootedArcCompletion
open scoped RootedArcCompletion
theorem rootedEmpiricalMeasure._proof_1 :
    @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ _ _ (Algebra.id ℝ≥0∞)) (@instSMulOfMul ℝ≥0∞ _)
      (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ _ _ (Algebra.id ℝ≥0∞)) := by sorry
/-- The empirical measure `n⁻¹ ∑_{i < n} δ_{v (i+1)}` of the positions `1, …, n`. -/
noncomputable def rootedEmpiricalMeasure {X : Type*} [MeasurableSpace X]
    (n : ℕ) (v : ℕ → X) : Measure X := @HSMul.hSMul ℝ≥0∞ (Measure X) (Measure X)
    (@instHSMul _ _ (@Measure.instSMul X ℝ≥0∞ _ _ rootedEmpiricalMeasure._proof_1))
    (n : ℝ≥0∞)⁻¹ (∑ i : Fin n, Measure.dirac (v (i.1 + 1)))
theorem rootedEmpiricalMeasure_isProbability {X : Type*} [MeasurableSpace X] (n : ℕ) [NeZero n] (v : ℕ → X) :
    IsProbabilityMeasure (rootedEmpiricalMeasure n v) := by sorry
/-- The empirical measure, as a probability measure. -/
noncomputable def rootedEmpiricalLaw {X : Type*} [MeasurableSpace X]
    (n : ℕ) [NeZero n] (v : ℕ → X) : ProbabilityMeasure X :=
  ⟨rootedEmpiricalMeasure n v, rootedEmpiricalMeasure_isProbability n v⟩
theorem rootedEmpiricalPrefix._proof_1 : ∀ (n : ℕ), @NeZero ℕ Zero.ofOfNat0 (n + 1) := by sorry
/-- The empirical law of the labels `1, …, n + 1`. -/
noncomputable def rootedEmpiricalPrefix (A : RootedFourPointArray) (n : ℕ) :
    ProbabilityMeasure (RootedArcCompletion A) :=
  @rootedEmpiricalLaw _ _ (n + 1) (rootedEmpiricalPrefix._proof_1 n) (fun k ↦ rootedLabelPoint A (some k))
end BGW.MetricMeasure

/-! ## Ranked masses of components and ranked excursion lengths (formalization) -/
namespace AdditiveCoalescentCoupling
open unitInterval BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
/-- The connected components of a set `S`, as a set of subsets. -/
def componentsOf {X : Type*} [TopologicalSpace X] (S : Set X) : Set (Set X) :=
  {C | ∃ x ∈ S, C = connectedComponentIn S x}
/-- The nonincreasing rearrangement (zero-based) of the `μ`-masses of the connected components of `S`. -/
noncomputable def rankedComponentMassesOf {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (S : Set X) : ℕ → ℝ≥0 :=
  BGW.Probability.rankedMasses (fun C : componentsOf S => (μ C).toNNReal)
/-- The drifted path `s ↦ f s - t s` on `[0,1]`. -/
def drift (f : C(I, ℝ)) (t : ℝ) : I → ℝ := fun s => f s - t * (s : ℝ)
/-- The running infimum `inf_{r ≤ s} g r` on `[0,1]`. -/
noncomputable def runningInf (g : I → ℝ) (s : I) : ℝ := ⨅ r : Iic s, g r
/-- The times at which `g` is strictly above its running infimum: the union of the excursion
intervals of `g` above its running infimum. -/
def aboveRunningInf (g : I → ℝ) : Set I := {s | runningInf g s < g s}
/-- The nonincreasing rearrangement (zero-based) of the lengths of the excursions of
`s ↦ f s - t s` above its running infimum. -/
noncomputable def excursionLengths (f : C(I, ℝ)) (t : ℝ) : ℕ → ℝ≥0 :=
  rankedComponentMassesOf (volume : Measure I) (aboveRunningInf (drift f t))
/-- The nonincreasing rearrangement (zero-based) of the `μ`-masses of the connected components of `X \ cuts`. -/
noncomputable def componentMasses {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (cuts : Set X) : ℕ → ℝ≥0 := rankedComponentMassesOf μ cutsᶜ

/-! ## The source, its rain and its code (formalization) -/
/-- The law of the standard Brownian excursion on `[0,1]`. -/
noncomputable abbrev excursionLaw : ProbabilityMeasure C(I, ℝ) := StandardBrownianExcursion.law
/-- `P_t` consists of the points of the CRT hit by the rain at or before time `t`. -/
noncomputable abbrev cutSet (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (t : ℝ) : Set (CRT e) := brownianCutLocations e v points t
/-- The slab point measures of a coded rain. -/
noncomputable abbrev slabMeasures (points : RainSlab → FiniteSlab) :
    RainSlab → Measure (ℝ≥0 × ℝ) := fun q => ((List.ofFn (points q).2).map Measure.dirac).sum
/-- The observation space of `observationCode`: the distance array and the rain counts
`R([0, q] × [x_i, x_j])` for rational times `q ≥ 0`. -/
abbrev Observation : Type := (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℚ≥0 → ℝ≥0∞)
/-- The observations of a rain `R` on a sequence of points `x`: their distances, and the rain
counts on the segments `⟦x_i, x_j⟧` up to rational times. -/
noncomputable def observe {X : Type*} [MetricSpace X] [MeasurableSpace X] (R : Measure (ℝ≥0 × X)) (x : ℕ → X) :
    Observation := (fun i j => dist (x i) (x j),
    fun i j q => R (Iic ((q : ℚ≥0) : ℝ≥0) ×ˢ RealTree.segment (x i) (x j)))
/-- The law of `(root, x_1, x_2, …)` with `x_1, x_2, …` i.i.d. with law `μ`. -/
noncomputable def rootedSampleLaw {X : Type*} [MeasurableSpace X] (root : X)
    (μ : Measure X) [IsProbabilityMeasure μ] : Measure (ℕ → X) :=
  (Measure.infinitePi fun _ : ℕ => μ).map fun y i => Nat.casesOn i root fun j => y j
/-- The code of a rooted measured tree with a rain: the law of the observations of the rain on
the root followed by i.i.d. mass samples. (Intended to be invariant under
measure- and rain-preserving rooted isometries; not proved here.) -/
noncomputable def observationCode {X : Type*} [MetricSpace X] [MeasurableSpace X] (root : X)
    (μ : Measure X) [IsProbabilityMeasure μ] (R : Measure (ℝ≥0 × X)) : Measure Observation :=
  (rootedSampleLaw root μ).map (observe R)
theorem sourceCode._proof_1 : ∀ (e : C(I, ℝ)),
    @IsProbabilityMeasure (CRT e) _ (@ProbabilityMeasure.toMeasure (CRT e) _ (Coding.mass (codedExcursion e))) := by sorry
/-- The code of the pair `(T, P)` of a cut-rain source. -/
noncomputable def sourceCode (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    Measure Observation :=
  @observationCode _ _ _ (crtRoot e) (crtMass e) (sourceCode._proof_1 e) (rainMeasure e v points)
/-- Pins the definition hole `brownianCutLocations`: the cut set `P_t` is the set of locations of
the atoms of the rain `rainMeasure e v points` with time at most `t`, for every `t ∈ ℝ`. -/
theorem brownianCutLocations_eq_rainCuts (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    brownianCutLocations e v points = rainCuts (rainMeasure e v points) := by sorry
/-- **Theorem 1.1** (`thm:couplage`). There is a measurable map `Φ` from codes of trees with a
rain to continuous paths such that:
(i) for every Brownian CRT `T` with its Poissonian rain `𝒫` (a cut-rain source), the function
`F = Φ(code(T, 𝒫))`, measurable with respect to `(T, 𝒫)`, has the law of the Brownian
excursion, and almost surely, for every `t ≥ 0`, the nonincreasing rearrangement of the masses
of the connected components of `T \ 𝒫_t` equals that of the lengths of the excursions of
`(F(s) - t s)_{0 ≤ s ≤ 1}` above its running infimum;
(ii) conversely, given a Brownian excursion `e` and an independent i.i.d. sequence of uniform
variables `u` on `[0,1]`, there is on the same probability space a Brownian CRT with a
Poissonian rain (a cut-rain source), measurable with respect to `(e, u)`, whose function `F` is
`e` almost surely. -/
theorem theorem_1_1 : ∃ Φ : Measure Observation → C(I, ℝ), Measurable Φ ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
          (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
          (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)), IsBrownianCutRainSource P e v points ξ →
          HasLaw (fun ω => Φ (sourceCode (e ω) (v ω) (points ω))) (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) ∧
            ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
              componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) =
                excursionLengths (Φ (sourceCode (e ω) (v ω) (points ω))) t) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (b : Ω → C(I, ℝ)) (u : Ω → ℕ → I),
          Measurable b → Measurable u → HasLaw b (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) →
          HasLaw u (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) (P : Measure Ω) →
          IndepFun b u (P : Measure Ω) → ∃ Ψ : C(I, ℝ) × (ℕ → I) → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab),
            Measurable Ψ ∧ IsBrownianCutRainSource P (fun ω => (Ψ (b ω, u ω)).1)
              (fun ω => (Ψ (b ω, u ω)).2.1) (fun ω => (Ψ (b ω, u ω)).2.2) (fun ω => slabMeasures (Ψ (b ω, u ω)).2.2) ∧
            ∀ᵐ ω ∂(P : Measure Ω), Φ (sourceCode (Ψ (b ω, u ω)).1 (Ψ (b ω, u ω)).2.1 (Ψ (b ω, u ω)).2.2) = b ω) := by
  sorry
end AdditiveCoalescentCoupling

/-! ## Rooted trees, routed trees and the routed cut-tree (formalization) -/
namespace AdditiveCoalescentCoupling
open unitInterval BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped BGW.MetricMeasure.RootedArcCompletion
section Vocabulary
variable {X : Type*} [MetricSpace X]
/-- The genealogical order `x ⪯ y` for the root `r`: `x` lies on the segment `⟦r, y⟧`. -/
def IsAncestor (r x y : X) : Prop := x ∈ RealTree.segment r y
/-- The subtree `𝒯_x` of the weak descendants of `x` for the root `r`. -/
def descendants (r x : X) : Set X := {y | IsAncestor r x y}
/-- The subtree `𝒯_x^y`: `x` together with the connected component of `𝒯 \ {x}` containing `y`. -/
def side (x y : X) : Set X := insert x (connectedComponentIn ({x}ᶜ) y)
/-- The subtree `𝒯̄_x^y`: `x` together with the descendants of `x` that are not in `𝒯_x^y`. -/
def oppSide (r x y : X) : Set X := insert x (descendants r x \ side x y)
/-- The closest common ancestor `x ∧ y` for the root `r`: the point `z` with
`⟦r, x⟧ ∩ ⟦r, y⟧ = ⟦r, z⟧`. Junk value (no such point, impossible in a real tree): `r`. -/
noncomputable def meet (r x y : X) : X := by
  classical
  exact if h : ∃ z, RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r z then
    h.choose else r
theorem IsBranchpoint._proof_1 : ((2 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `x` is a branchpoint: `𝒯 \ {x}` has at least three connected components. -/
def IsBranchpoint (x : X) : Prop := natInf[3, IsBranchpoint._proof_1] ≤ RealTree.degree x
variable [MeasurableSpace X] [BorelSpace X]
/-- The clock `τ_x = ∫_{⟦r, x⟧} ν(𝒯_z)⁻¹ λ(dz)` (`eq:deft`), in `ℝ≥0∞`, with `λ` the length
measure. A null subtree mass contributes `0⁻¹ = ∞`. -/
noncomputable def clock (r : X) (ν : Measure X) (x : X) : ℝ≥0∞ :=
  ∫⁻ z in RealTree.segment r x, (ν (descendants r z))⁻¹ ∂(RealTree.lengthMeasure X)
end Vocabulary
/-- A routed tree: a root `ρ`, a probability measure `ν`, an initial target leaf `L₀` and, for
each subtree `𝒜` grafted on a branchpoint (given as a set containing its base point), a
distinguished leaf `Λ(𝒜)`. No property is imposed by the structure. -/
structure RoutedTree (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  root : X
  ν : ProbabilityMeasure X
  initialTarget : X
  Λ : Set X → X
namespace RoutedTree
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
/-- The clock `τ` of a routed tree (`eq:deft`). -/
noncomputable def τ (T : RoutedTree X) (x : X) : ℝ≥0∞ := clock T.root (T.ν : Measure X) x
end RoutedTree
section CutTree
theorem isRootedFourPointArray_zero : IsRootedFourPointArray (fun _ _ => 0) := by sorry
/-- The cut-distance array of `(e, v, points)` as a four-point array. Junk value: when the array
is not a four-point array (a null event for a cut-rain source), the all-zero array. -/
noncomputable def cutArray (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    RootedFourPointArray := by
  classical
  exact if hD : IsRootedFourPointArray (brownianCutDistanceArray e v points) then
    ⟨brownianCutDistanceArray e v points, hD⟩
  else ⟨fun _ _ => 0, isRootedFourPointArray_zero⟩
/-- The carrier of the cut-tree: the completed rooted arcs of the cut-distance array. -/
abbrev CutTreeCarrier (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) : Type :=
  RootedArcCompletion (cutArray e v points)
/-- The point of the cut-tree labelled `i : ℕ`: `0` is the image of the CRT root, `i + 1` the
image of the `i`-th mass sample. -/
noncomputable def cutLabel (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (i : ℕ) :
    CutTreeCarrier e v points := rootedLabelPoint (cutArray e v points) (some i)
/-- The root `ρ` of the cut-tree (label `none`). -/
noncomputable def cutTreeRoot (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    CutTreeCarrier e v points := rootedArcRoot (cutArray e v points)
theorem cutTreeMeasure._proof_1 : ∀ (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab),
    OpensMeasurableSpace (RootedArcCompletion (cutArray e v points)) := by sorry
/-- The mass measure `ν` of the cut-tree (`eq:defnu`): the weak limit of the empirical measures
of the positive labels. Junk value (no limit, a null event for a cut-rain source): the Dirac mass
at the root. -/
noncomputable def cutTreeMeasure (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    ProbabilityMeasure (CutTreeCarrier e v points) := by
  classical
  exact if h : ∃ ν : ProbabilityMeasure (CutTreeCarrier e v points),
      Tendsto (rootedEmpiricalPrefix (cutArray e v points)) atTop
        (@nhds _ (@ProbabilityMeasure.instTopologicalSpace _ _ _ (cutTreeMeasure._proof_1 e v points)) ν)
      then h.choose
    else diracProba (cutTreeRoot e v points)
/-- The point `U_i` of the CRT: `U_0` is the root, `U_{i+1}` the `i`-th mass sample. -/
noncomputable abbrev crtMark (e : C(I, ℝ)) (v : ℕ → I) (i : ℕ) : CRT e := codedMarks e v i
/-- `c` is the first cutpoint falling on `⟦a, b⟧`: `c ∈ ⟦a, b⟧`, and `c` is already a cutpoint at
every time `s` at which some point of `⟦a, b⟧` is a cutpoint. -/
def IsFirstCut (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (a b c : CRT e) :
    Prop := c ∈ RealTree.segment a b ∧
    ∀ s : ℝ, (RealTree.segment a b ∩ cutSet e v points s).Nonempty → c ∈ cutSet e v points s
/-- `u` survives near `c` until time `s`: no cutpoint of `𝒫_s` falls on `⟦u, c⟧ \ {c}`. -/
def SurvivesNear (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) (c u : CRT e)
    (s : ℝ) : Prop := Disjoint (RealTree.segment u c \ {c}) (cutSet e v points s)
/-- The survival-time characterization of `Λ(𝒜)` (reading decision R2). Let `𝒜` be a subtree of
the cut-tree with base point `x` (`x ∈ 𝒜 ⊆ 𝒞_x`). Take positive labels `i` with `i ∈ 𝒜 \ {x}` and
`j ∈ 𝒞_x \ 𝒜`, and let `c` be the first cutpoint on `⟦U_i, U_j⟧`. Then `ℓ` is the image of `𝒜`:
for every horizon `n` there is a positive label of `𝒜 \ {x}` whose sample survives near `c` until
time `n`, and the positive labels of `𝒜 \ {x}` whose samples survive near `c` until time `n`
converge to `ℓ` as `n → ∞`. -/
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
given by `IsSideImage` (reading decision R2). Junk value (no image): the root `ρ`. -/
noncomputable def cutSideImage (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab)
    (𝒜 : Set (CutTreeCarrier e v points)) : CutTreeCarrier e v points := by
  classical
  exact if h : ∃ ℓ, IsSideImage e v points 𝒜 ℓ then h.choose else cutTreeRoot e v points
/-- The routed cut-tree of a cut-rain source: root `ρ` (label `none`), the empirical limit `ν`,
the initial target `L₀ = 0` (label `some 0`, the image of the CRT root) and the images `Λ`. -/
noncomputable def routedCutTree (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    RoutedTree (CutTreeCarrier e v points) where
  root := cutTreeRoot e v points
  ν := cutTreeMeasure e v points
  initialTarget := cutLabel e v points 0
  Λ := cutSideImage e v points
end CutTree
end AdditiveCoalescentCoupling

/-! ## The Pac-Man algorithm and the backward construction (formalization) -/
namespace AdditiveCoalescentCoupling
namespace RoutedTree
open unitInterval BGW.ContinuumTrees
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
/-- The real mass `ν(S)`. -/
noncomputable def mass (T : RoutedTree X) (S : Set X) : ℝ := (T.ν : Measure X).real S
/-- The distance from `b` of `B(𝒞_b^ℓ, ℓ, h)`: the infimum of `d(b, x)` over the points
`x ∈ ⟦b, ℓ⟧` with `ν(𝒞_x^ℓ) ≤ h` (junk value `sInf ∅ = 0`). -/
noncomputable def crossingDistance (T : RoutedTree X) (b ℓ : X) (h : ℝ) : ℝ :=
  sInf ((fun x => dist b x) '' {x | x ∈ RealTree.segment b ℓ ∧ T.mass (side x ℓ) ≤ h})
/-- `B(𝒞_b^ℓ, ℓ, h) = inf {x ∈ ⟦b, ℓ⟧ : ν(𝒞_x^ℓ) ≤ h}`: the point of `⟦b, ℓ⟧` at distance
`crossingDistance T b ℓ h` from `b` (junk value `ℓ`). -/
noncomputable def firstCrossing (T : RoutedTree X) (b ℓ : X) (h : ℝ) : X := by
  classical
  exact if hx : ∃ x ∈ RealTree.segment b ℓ, dist b x = T.crossingDistance b ℓ h then
    hx.choose else ℓ
/-- A state of the Pac-Man algorithm: position `B_k`, target `L_k`, remaining appetite `H_k`, the
meal `ν(𝒞_{B_k}^{L_{k-1}})` eaten on arriving at `B_k`, and whether the algorithm has stopped. -/
structure PacState (X : Type*) where
  B : X
  L : X
  H : ℝ
  meal : ℝ≥0∞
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
-- `bootstrap.genMatcherCode false` only gives this definition its own auxiliary matcher, as in
-- the formalization; it changes no value.
set_option bootstrap.genMatcherCode false in
/-- The Pac-Man states `(B_k, L_k, H_k)` for the appetite `h`. -/
noncomputable def pacState (T : RoutedTree X) (h : ℝ) : ℕ → PacState X
  | 0 => ⟨T.root, T.initialTarget, h, 0, false⟩
  | n + 1 => T.pacStep (pacState T h n)
/-- `F(h) = ∑_{1 ≤ k < N+1} τ_{B_k} ν(𝒞_{B_k}^{L_{k-1}})` (`eq:defF`) in `ℝ≥0∞`. -/
noncomputable def pacValueENN (T : RoutedTree X) (h : I) : ℝ≥0∞ :=
  ∑' n : ℕ, T.τ (T.pacState h (n + 1)).B * (T.pacState h (n + 1)).meal
/-- The real value `F(h)` (junk value `0` when `F(h) = ∞`). -/
noncomputable def pacValue (T : RoutedTree X) (h : I) : ℝ := (T.pacValueENN h).toReal
/-- `F` as a continuous function on `[0,1]` (junk value: the zero function when `F` is not continuous). -/
noncomputable def pacPath (T : RoutedTree X) : C(I, ℝ) := by
  classical
  exact if hc : Continuous T.pacValue then ⟨T.pacValue, hc⟩ else 0
/-- A state of the backward construction: `B_k`, `L_k`, the mass `ν(𝒞_{B_k}^{L_{k-1}})` added on
arriving at `B_k`, and whether it has stopped. -/
structure RecordState (X : Type*) where
  B : X
  L : X
  meal : ℝ≥0∞
  stopped : Bool
/-- One step of the backward construction for the point `x`. -/
noncomputable def recordStep (T : RoutedTree X) (x : X) (s : RecordState X) : RecordState X := by
  classical
  exact if s.stopped then { s with meal := 0 } else
    let B' := meet s.B x s.L
    let L' := if IsBranchpoint B' then T.Λ (oppSide T.root B' s.L) else B'
    ⟨B', L', (T.ν : Measure X) (side B' s.L), decide (B' = x)⟩
-- As for `pacState`: this definition shares the auxiliary matcher of `pacState`, as in the
-- formalization.
set_option bootstrap.genMatcherCode false in
/-- The record sequence `(B_k, L_k)` associated with `x`. -/
noncomputable def recordState (T : RoutedTree X) (x : X) : ℕ → RecordState X
  | 0 => ⟨T.root, T.initialTarget, 0, false⟩
  | n + 1 => T.recordStep x (recordState T x n)
/-- `ℓ̄(x) = L_N` (`eq:ellellebar`), `N` the stopping step (junk value `x` when `N = ∞`). -/
noncomputable def outgoingTarget (T : RoutedTree X) (x : X) : X := by
  classical
  exact if h : ∃ n, (T.recordState x n).stopped then (T.recordState x (Nat.find h)).L else x
end RoutedTree
open unitInterval BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped BGW.MetricMeasure.RootedArcCompletion
/-- **Proposition 3.11** (`prop:tailles`). Almost surely, for every `t ≥ 0`, the nonincreasing
rearrangement of the masses of the connected components of `𝒯 \ 𝒫_t` is the same as the
nonincreasing rearrangement of the lengths of the excursions of `(F(h) - t h)_{0 ≤ h ≤ 1}` above
its running infimum. Proposition 3.4 separately proves that `F` is almost surely finite and
continuous, so the path `pacPath` used here agrees with `F` almost surely. -/
theorem proposition_3_11 {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)} (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t → componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) =
        excursionLengths (routedCutTree (e ω) (v ω) (points ω)).pacPath t := by
  sorry
/-- **Proposition 3.18** (`prop:loie`). The cut-tree's `pacPath` has the law of the standard
Brownian excursion. Proposition 3.4 separately proves that the Pac-Man function `F` is almost
surely finite and continuous, so `pacPath` agrees with `F` almost surely. -/
theorem proposition_3_18 {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
    {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
    {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)} (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath)
      (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) := by
  sorry
end AdditiveCoalescentCoupling

/-! ## Half-routed trees (formalization) -/
namespace AdditiveCoalescentCoupling
open unitInterval BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped BGW.MetricMeasure.RootedArcCompletion
/-- A half-routed tree: root `ρ`, probability measure `M`, initial routing `H_ρ` and
half-routings `H_b` (the values of `H` at branchpoints; other values are ignored). -/
structure HalfRoutedTree (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  root : X
  M : ProbabilityMeasure X
  H₀ : X
  H : X → X
/-- The point of a set `𝒜` that is an ancestor (for the root `r`) of every point of `𝒜`.
Junk value (no such point): `r`. -/
noncomputable def basePoint {X : Type*} [MetricSpace X] (r : X) (𝒜 : Set X) : X := by
  classical
  exact if h : ∃ x ∈ 𝒜, ∀ y ∈ 𝒜, IsAncestor r x y then h.choose else r
namespace HalfRoutedTree
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
/-- The half-routing at `b`: `H_b` if `b` is a branchpoint, and `b` itself otherwise. -/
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
theorem IsHalfRoutedTree._proof_1 : ((2 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem IsHalfRoutedTree._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- Membership in `𝕋_HR`: `X` is a compact real tree, binary for the root `ρ` (at most three
components after deleting a point, at most two after deleting `ρ`), `M` is carried by the leaves,
`H_ρ` and the `H_b` are leaves with `H_b ∈ T_b`, and the half-routings are consistent. -/
def IsHalfRoutedTree (T : HalfRoutedTree X) : Prop := RealTree.IsRealTree X ∧ IsCompact (univ : Set X) ∧
    (∀ x : X, RealTree.degree x ≤ natInf[3, IsHalfRoutedTree._proof_1]) ∧
    RealTree.degree T.root ≤ natInf[2, IsHalfRoutedTree._proof_2] ∧
    (T.M : Measure X) {x | ¬ RealTree.IsLeaf x} = 0 ∧
    RealTree.IsLeaf T.H₀ ∧
    (∀ b : X, IsBranchpoint b → RealTree.IsLeaf (T.H b) ∧ T.H b ∈ descendants T.root b) ∧
    T.IsConsistent
/-- The routed tree on which Pac-Man runs: initial target `H_ρ`, and new target `H_b` at a branchpoint `b`. -/
noncomputable def toRoutedTree (T : HalfRoutedTree X) : RoutedTree X where
  root := T.root
  ν := T.M
  initialTarget := T.H₀
  Λ 𝒜 := T.routing (basePoint T.root 𝒜)
/-- `𝖷(T, H, M)`: the Pac-Man function of the half-routed tree, as a continuous function. -/
noncomputable def pacPath [BorelSpace X] (T : HalfRoutedTree X) : C(I, ℝ) := T.toRoutedTree.pacPath
/-- Isomorphism of half-routed trees: an isometry onto, preserving the root, `H_ρ`, the
half-routings at branchpoints and the measure. -/
def IsIsomorphic {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (T : HalfRoutedTree X) (T' : HalfRoutedTree Y) : Prop :=
  ∃ f : X ≃ᵢ Y, f T.root = T'.root ∧ f T.H₀ = T'.H₀ ∧
    (∀ b : X, IsBranchpoint b → f (T.H b) = T'.H (f b)) ∧
    (T.M : Measure X).map f = (T'.M : Measure Y)
end HalfRoutedTree
/-- A bundled half-routed tree: a point of the space in which `𝕋_HR` lives. -/
structure HalfRoutedSpace where
  carrier : Type
  [metric : MetricSpace carrier]
  [measurable : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  tree : HalfRoutedTree carrier
attribute [instance] HalfRoutedSpace.metric HalfRoutedSpace.measurable HalfRoutedSpace.borel
/-- The semi-enriched cut-tree `(𝒞, 𝓗, ν)`: root `ρ`, mass `ν`, `H_ρ = 0` (the image of the CRT
root) and `H_b = ℓ̄(b)`. -/
noncomputable def cutHalfRoutedTree (e : C(I, ℝ)) (v : ℕ → I) (points : RainSlab → FiniteSlab) :
    HalfRoutedTree (CutTreeCarrier e v points) where
  root := cutTreeRoot e v points
  M := cutTreeMeasure e v points
  H₀ := cutLabel e v points 0
  H := (routedCutTree e v points).outgoingTarget
/-- **Proposition 4.3** (`prop:excequalcuttree`). There is a deterministic map
`Ξ : C([0,1],ℝ) → 𝕋_HR` (defined on all of `C([0,1],ℝ)`: the paper's domain `C([0,1],[0,∞])` has extended
values that do not occur; every value is a compact rooted binary real tree, in `Type`, with a consistent
collection of half-routings, including `H_ρ`, and a probability measure carried by its leaves)
satisfying (i) and (ii). An isomorphism preserves distances, the root, `H_ρ`, `H` at branchpoints
and the measure, and is onto. Proposition 3.4 proves that `F` is almost surely finite and continuous.
`HalfAgreement.ae_half_pacPath_eq` proves that the half-routed and full paths agree almost surely.
(i) for every cut-rain source, almost surely the semi-enriched cut-tree `(𝒞, 𝓗, ν)` (with
`H_ρ = 0`, `H_b = ℓ̄(b)`) belongs to `𝕋_HR` and `Ξ(𝖷(𝒞, 𝓗, ν))` is isomorphic to `(𝒞, 𝓗, ν)`;
(ii) for a standard Brownian excursion `𝕖`, almost surely `𝖷(Ξ(𝕖)) = 𝕖`. -/
theorem proposition_4_3 : ∃ Ξ : C(I, ℝ) → HalfRoutedSpace, (∀ f, (Ξ f).tree.IsHalfRoutedTree) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ → ∀ᵐ ω ∂(P : Measure Ω),
          (cutHalfRoutedTree (e ω) (v ω) (points ω)).IsHalfRoutedTree ∧
          (Ξ (cutHalfRoutedTree (e ω) (v ω) (points ω)).pacPath).tree.IsIsomorphic
            (cutHalfRoutedTree (e ω) (v ω) (points ω))) ∧
      ∀ᵐ f ∂(excursionLaw : Measure C(I, ℝ)), (Ξ f).tree.pacPath = f := by
  sorry
end AdditiveCoalescentCoupling