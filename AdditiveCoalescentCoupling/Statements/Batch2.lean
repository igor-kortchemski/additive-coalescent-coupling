module

public import AdditiveCoalescentCoupling.Defs.PacMan
public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Proofs.Lemma_2_2
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_2
public import AdditiveCoalescentCoupling.Proofs.Proposition_3_4
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_5
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_6
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_7
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_8
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_9
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_10
public import AdditiveCoalescentCoupling.Proofs.Proposition_3_11
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_12
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_13
public import AdditiveCoalescentCoupling.Proofs.Proposition_3_18

/-!
# Key statements, second batch: Section 2.2 and Section 3 up to Proposition 3.18

Results are cited by their numbers and labels in arXiv:2301.01153v3.

Every statement about the Brownian cut-tree has the form: for every cut-rain source
`IsBrownianCutRainSource P e v points ξ` on a standard Borel space, for `P`-almost every `ω`,
a deterministic property of the routed cut-tree `routedCutTree (e ω) (v ω) (points ω)` holds,
with all the quantifiers of the lemma (points `x, y`, parameters `h, h'`, times `t`) inside the
almost-sure event. Lemma 2.2 is stated for each fixed time `t > 0`, as in the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

open RoutedTree

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
  {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I} {points : Ω → RainSlab → FiniteSlab}
  {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- **Lemma 2.2** (`lem:bijectionsubtreescomponents`), with reading decision R1. Fix `t > 0`.
Almost surely, the connected components of `𝒯 \ 𝒫_t` of positive mass are in bijection with the
subtrees of the cut-tree `𝒞` of the form `𝒞_x^y` with `τ_x = t` and `x ≺ y`, and this bijection
conserves the masses (`μ` on `𝒯`, `ν` on `𝒞`). -/
theorem lemma_2_2 (hP : IsBrownianCutRainSource P e v points ξ) (t : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∃ Φ : {C : Set (CRT (e ω)) //
          C ∈ componentsOf (cutSet (e ω) (v ω) (points ω) t)ᶜ ∧ 0 < crtMass (e ω) C} ≃
        {S : Set (CutTreeCarrier (e ω) (v ω) (points ω)) //
          ∃ x y, T.τ x = ENNReal.ofReal t ∧ IsStrictAncestor T.root x y ∧ S = side x y},
        ∀ C, (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))) (Φ C : Set _) =
          crtMass (e ω) (C : Set (CRT (e ω))) := by
  exact Proofs.lemma_2_2_aux hP t ht

/-- **Lemma 3.2** (`lem:bounded`). Almost surely, `sup_{h ∈ [0,1]} F(h) ≤ Height(𝒞)`, with `F`
computed in `ℝ≥0∞` (so the bound also gives the finiteness of `F`). -/
theorem lemma_3_2 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ⨆ h : I, T.pacValueENN h ≤ treeHeight T.root := by
  exact Proofs.lemma_3_2_aux hP

/-- **Proposition 3.4** (`prop:continuity`). Almost surely, `F` is (finite and) continuous on
`[0,1]`. -/
theorem proposition_3_4 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      (∀ h : I, T.pacValueENN h ≠ ⊤) ∧ Continuous T.pacValue := by
  exact Proofs.proposition_3_4_aux hP

/-- **Lemma 3.5** (`lem:cvx`). Almost surely, for every `x ∈ 𝒞`: when the record sequence of `x`
is infinite (`N = ∞`), `x` is a leaf and `(B_i)_{i ≥ 0}` converges to `x`. -/
theorem lemma_3_5 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x, T.recordLength x = ⊤ →
        RealTree.IsLeaf x ∧ Tendsto (fun n => (T.recordState x n).B) atTop (𝓝 x) := by
  exact Proofs.lemma_3_5_aux hP

/-- **Lemma 3.6** (`lem:decreasing`). Almost surely, for every branchpoint `B`, `h₁` is
decreasing on `⟦B, ℓ(B)⟧`: for `x ≺ y` in `⟦B, ℓ(B)⟧`, `h₁(y) < h₁(x)` (strictly, as used in the
proof of Proposition 3.4). -/
theorem lemma_3_6 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ b, IsBranchpoint b →
        ∀ x ∈ RealTree.segment b (T.incomingTarget b),
          ∀ y ∈ RealTree.segment b (T.incomingTarget b),
            IsStrictAncestor T.root x y → T.h₁ y < T.h₁ x := by
  exact Proofs.lemma_3_6_aux hP

/-- **Lemma 3.7** (`lem:target`), with reading decision R4. Almost surely, for every `x ∈ 𝒞`:

* if `x ∈ Sk(𝒞)`, then `π_h ∈ 𝒞_x` for every `h ∈ (h₀(x), h₁(x)]`; conversely, each element of
  `𝒞_x` that is not a target leaf is the final target point of some `h ∈ (h₀(x), h₁(x)]`;
* if `x` is a branchpoint, then `π_h ∈ 𝒞_x^{ℓ(x)}` for every `h ∈ (h₀(x), h₁(x)]` and
  `π_h ∈ 𝒞_x^{ℓ̄(x)}` for every `h ∈ [h₁(x), h₂(x)]`; conversely, every point of `𝒞_x^{ℓ(x)}`
  (resp. `𝒞_x^{ℓ̄(x)}`) that is not a target leaf is the final target point of some
  `h ∈ (h₀(x), h₁(x)]` (resp. `h ∈ [h₁(x), h₂(x)]`).

The target leaves `{0} ∪ {ℓ̄(b) : b ∈ ℬ(𝒞)}` are excluded from the converses (R4). -/
theorem lemma_3_7 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x, (x ∈ paperSkeleton _ →
          (∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) → T.pacPoint h ∈ descendants T.root x) ∧
          ∀ y ∈ descendants T.root x \ T.targetLeaves,
            ∃ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) ∧ T.pacPoint h = y) ∧
        (IsBranchpoint x →
          (∀ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) →
            T.pacPoint h ∈ side x (T.incomingTarget x)) ∧
          (∀ h : I, (h : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x) →
            T.pacPoint h ∈ side x (T.outgoingTarget x)) ∧
          (∀ y ∈ side x (T.incomingTarget x) \ T.targetLeaves,
            ∃ h : I, (h : ℝ) ∈ Ioc (T.h₀ x) (T.h₁ x) ∧ T.pacPoint h = y) ∧
          ∀ y ∈ side x (T.outgoingTarget x) \ T.targetLeaves,
            ∃ h : I, (h : ℝ) ∈ Icc (T.h₁ x) (T.h₂ x) ∧ T.pacPoint h = y) := by
  exact Proofs.lemma_3_7_aux hP

/-- **Lemma 3.8** (`lem:leaf`). Almost surely, for every leaf `ℓ ∈ 𝒞`,
`ν(𝒞_x) · τ_x → 0` as `x → ℓ`, the product being computed in `ℝ≥0∞` with `0 · ∞ = 0`. -/
theorem lemma_3_8 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ ℓ, RealTree.IsLeaf ℓ →
        Tendsto (fun x => (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω)))
          (descendants T.root x) * T.τ x) (𝓝 ℓ) (𝓝 0) := by
  exact Proofs.lemma_3_8_aux hP

/-- **Lemma 3.9** (`lem:h1nux`). Almost surely, for `x ≺ y` in `𝒞` with `x ∈ Sk(𝒞)` and
`π_{h'} = y`: (i) when `y ∈ Sk(𝒞)`, `|h₁(x) - h'| ≤ ν(𝒞_x \ 𝒞_y)`; (ii) `|h₁(x) - h'| ≤ ν(𝒞_x)`. -/
theorem lemma_3_9 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x y, IsStrictAncestor T.root x y → x ∈ paperSkeleton _ →
        ∀ h' : I, T.pacPoint h' = y →
          (y ∈ paperSkeleton _ →
            |T.h₁ x - h'| ≤ T.mass (descendants T.root x \ descendants T.root y)) ∧
          |T.h₁ x - h'| ≤ T.mass (descendants T.root x) := by
  exact Proofs.lemma_3_9_aux hP

/-- **Lemma 3.10** (`lem:F`). Almost surely, for `x ≺ y` in `𝒞` and `h, h' ∈ [0,1]` with
`π_h = x` and `π_{h'} = y`, `|F(h) - F(h')| ≤ τ_x |h - h'| + d(x, y)`. -/
theorem lemma_3_10 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x y, IsStrictAncestor T.root x y → ∀ h h' : I, T.pacPoint h = x → T.pacPoint h' = y →
        |T.pacValue h - T.pacValue h'| ≤ (T.τ x).toReal * |(h : ℝ) - h'| + dist x y := by
  exact Proofs.lemma_3_10_aux hP

/-- **Proposition 3.11** (`prop:tailles`). Almost surely, for every `t ≥ 0`, the nonincreasing
rearrangement of the masses of the connected components of `𝒯 \ 𝒫_t` is the same as the
nonincreasing rearrangement of the lengths of the excursions of `(F(h) - t h)_{0 ≤ h ≤ 1}` above
its running infimum. Here `F` is the Pac-Man function as an element of `C([0,1], ℝ)`
(`pacPath`, equal to `F` almost surely by Proposition 3.4). -/
theorem proposition_3_11 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
      componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) =
        excursionLengths (routedCutTree (e ω) (v ω) (points ω)).pacPath t := by
  exact Proofs.proposition_3_11_aux hP

/-- **Lemma 3.12** (`lem:Ft`), with reading decision R5. Almost surely, for `x ≺ y` in `𝒞` and
`h, h' ∈ [0,1]` with `π_h = x`, `π_{h'} = y` and `h' > 0`, `F_{τ_x}(h') > F_{τ_x}(h)`, where
`F_t(h) = F(h) - t h`. -/
theorem lemma_3_12 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      ∀ x y, IsStrictAncestor T.root x y → ∀ h h' : I, T.pacPoint h = x → T.pacPoint h' = y →
        0 < (h' : ℝ) →
          T.driftedPacValue (T.τ x).toReal h < T.driftedPacValue (T.τ x).toReal h' := by
  exact Proofs.lemma_3_12_aux hP

/-- **Lemma 3.13** (`lem:measure`). Almost surely, the probability measure `ν` on `𝒞` is the
push-forward of the Lebesgue measure on `[0,1]` by `h ↦ π_h`. -/
theorem lemma_3_13 (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      let T := routedCutTree (e ω) (v ω) (points ω)
      AEMeasurable T.pacPoint (volume : Measure I) ∧
        (volume : Measure I).map T.pacPoint =
          (T.ν : Measure (CutTreeCarrier (e ω) (v ω) (points ω))) := by
  exact Proofs.lemma_3_13_aux hP

/-- **Proposition 3.18** (`prop:loie`). The Pac-Man function `F` of the cut-tree has the law of
the standard Brownian excursion: `(F(t), 0 ≤ t ≤ 1) =(d) (𝕖_t, 0 ≤ t ≤ 1)`. -/
theorem proposition_3_18 (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => (routedCutTree (e ω) (v ω) (points ω)).pacPath)
      (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) := by
  exact Proofs.proposition_3_18_aux hP

end AdditiveCoalescentCoupling
