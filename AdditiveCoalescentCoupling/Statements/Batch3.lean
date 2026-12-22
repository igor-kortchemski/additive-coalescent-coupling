module

public import AdditiveCoalescentCoupling.Defs.Recovery
public import AdditiveCoalescentCoupling.Proofs.Theorem_4_2
public import AdditiveCoalescentCoupling.Proofs.Proposition_4_3

/-!
# Key statements, third batch: Section 4 (Theorem 4.2, Proposition 4.3)

Results are cited by their numbers and labels in arXiv:2301.01153v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

/-- **Theorem 4.2** (`thm:ADG`, Addario-Berry–Dieuleveut–Goldschmidt, Proposition 12 and
Corollary 17), with reading decision R7 (rooted recovery). There is a deterministic measurable map
`Φ` such that, for every Brownian CRT `𝒯` with i.i.d. mass samples `U` and an independent
Poissonian rain `𝒫` (a cut-rain source), almost surely `(𝒯, U, 𝒫) = Φ(𝒞, (i)_{i ≥ 0}, Z)`.

Repair (R7): the printed input `(𝒞, ℕ, Z)` uses the positive labels only, which do not determine
the root of `𝒯`; the input here also contains the label `0`, the image in `𝒞` of the root of `𝒯`.
The input is coded by `routedCutCode` (distances between the root `ρ`, the labels `i ≥ 0` and the
routing variables `Z_𝒜 = Λ(𝒜)` of the sides `𝒜` of the branchpoints of `𝒞`), the output by
`sourceTripleCode` (distances between the marks `U_i`, `U_0` the root, and the rain counts on
the segments `⟦U_i, U_j⟧`), so that the equality is equality of `(𝒯, U, 𝒫)` up to rooted marked
isometry. -/
theorem theorem_4_2 :
    ∃ Φ : (RoutedCutIndex → RoutedCutIndex → ℝ) → Observation, Measurable Φ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        ∀ᵐ ω ∂(P : Measure Ω),
          Φ (routedCutCode (e ω) (v ω) (points ω)) = sourceTripleCode (e ω) (v ω) (points ω) := by
  exact Proofs.theorem_4_2_aux

/-- **Proposition 4.3** (`prop:excequalcuttree`). There is a deterministic map
`Ξ : C([0,1]) → 𝕋_HR` (every value is a compact rooted binary real tree with a consistent
collection of half-routings, including `H_ρ`, and a probability measure carried by its leaves)
such that:

(i) for every cut-rain source, almost surely the semi-enriched cut-tree `(𝒞, 𝓗, ν)` (with
`H_ρ = 0`, `H_b = ℓ̄(b)`) belongs to `𝕋_HR` and `Ξ(𝖷(𝒞, 𝓗, ν))` is isomorphic to `(𝒞, 𝓗, ν)`
(equality in `𝕋_HR`);

(ii) for a standard Brownian excursion `𝕖`, almost surely `𝖷(Ξ(𝕖)) = 𝕖`.

`Ξ` is defined on all of `C([0,1], ℝ)` (the paper's domain is `C([0,1], [0,∞])`; the
extended values do not occur for `𝖷` of the trees considered, whose `F` is finite). -/
theorem proposition_4_3 :
    ∃ Ξ : C(I, ℝ) → HalfRoutedSpace,
      (∀ f, (Ξ f).tree.IsHalfRoutedTree) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        ∀ᵐ ω ∂(P : Measure Ω),
          (cutHalfRoutedTree (e ω) (v ω) (points ω)).IsHalfRoutedTree ∧
          (Ξ (cutHalfRoutedTree (e ω) (v ω) (points ω)).pacPath).tree.IsIsomorphic
            (cutHalfRoutedTree (e ω) (v ω) (points ω))) ∧
      ∀ᵐ f ∂(excursionLaw : Measure C(I, ℝ)), (Ξ f).tree.pacPath = f := by
  exact Proofs.proposition_4_3_aux

end AdditiveCoalescentCoupling
