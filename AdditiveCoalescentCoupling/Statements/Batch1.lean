module

public import AdditiveCoalescentCoupling.Defs.Contact
public import AdditiveCoalescentCoupling.Defs.Source
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import AdditiveCoalescentCoupling.Proofs.Theorem_1_1
public import AdditiveCoalescentCoupling.Proofs.Theorem_4_1
public import AdditiveCoalescentCoupling.Proofs.Proposition_3_15
public import AdditiveCoalescentCoupling.Proofs.Lemma_3_16

/-!
# Key statements, first batch: Theorems 1.1, 2.1, 4.1, Proposition 3.15, Lemma 3.16

Results are cited by their numbers and labels in arXiv:2301.01153v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

/-- **Theorem 2.1** (`thm:cuttreecrtiscrt`, Bertoin–Miermont). The cut-tree of the Brownian
CRT has the law of a Brownian CRT. The cut-tree is built from the source's tree and rain by the
cut distances of the root and of i.i.d. mass samples and their empirical measure. -/
theorem theorem_2_1 {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : ProbabilityMeasure Ω} {e : Ω → C(I, ℝ)} {v : Ω → ℕ → I}
    {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}
    (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => brownianCutTree (e ω) (v ω) (points ω))
      (crtLaw : Measure RootedMeasuredGHSpace.{0}) (P : Measure Ω) :=
  brownianCutTree_hasLaw_standard hP

/-- **Theorem 1.1** (`thm:couplage`). There is a measurable map `Φ` from codes of trees with a
rain to continuous paths such that:

(i) for every Brownian CRT `T` with its Poissonian rain `P` (a cut-rain source), the function
`F = Φ(code(T, P))`, measurable with respect to `(T, P)`, has the law of the Brownian
excursion, and almost surely, for every `t ≥ 0`, the nonincreasing rearrangement of the masses
of the connected components of `T \ P_t` equals that of the lengths of the excursions of
`(F(s) - t s)_{0 ≤ s ≤ 1}` above its running infimum;

(ii) conversely, given a Brownian excursion `e` and an independent i.i.d. sequence of uniform
variables `u` on `[0,1]`, there is on the same probability space a Brownian CRT with a
Poissonian rain (a cut-rain source), measurable with respect to `(e, u)`, whose function `F` is
`e` almost surely. -/
theorem theorem_1_1 :
    ∃ Φ : Measure Observation → C(I, ℝ), Measurable Φ ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
          (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
          (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
          IsBrownianCutRainSource P e v points ξ →
          HasLaw (fun ω => Φ (sourceCode (e ω) (v ω) (points ω)))
              (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) ∧
            ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 ≤ t →
              componentMasses (crtMass (e ω)) (cutSet (e ω) (v ω) (points ω) t) =
                excursionLengths (Φ (sourceCode (e ω) (v ω) (points ω))) t) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
          (b : Ω → C(I, ℝ)) (u : Ω → ℕ → I),
          Measurable b → Measurable u →
          HasLaw b (excursionLaw : Measure C(I, ℝ)) (P : Measure Ω) →
          HasLaw u (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) (P : Measure Ω) →
          IndepFun b u (P : Measure Ω) →
          ∃ Ψ : C(I, ℝ) × (ℕ → I) → C(I, ℝ) × (ℕ → I) × (RainSlab → FiniteSlab),
            Measurable Ψ ∧
            IsBrownianCutRainSource P (fun ω => (Ψ (b ω, u ω)).1)
              (fun ω => (Ψ (b ω, u ω)).2.1) (fun ω => (Ψ (b ω, u ω)).2.2)
              (fun ω => slabMeasures (Ψ (b ω, u ω)).2.2) ∧
            ∀ᵐ ω ∂(P : Measure Ω),
              Φ (sourceCode (Ψ (b ω, u ω)).1 (Ψ (b ω, u ω)).2.1 (Ψ (b ω, u ω)).2.2) = b ω) := by
  exact Proofs.theorem_1_1_aux

/-- **Theorem 4.1** (Broutin–Wang, Theorem 3.2(c)), as printed. Let `T` be a Brownian CRT.
There exists a random tree `shuff(T)`, given by a Markov kernel from `T`, such that
`(T, shuff(T))` has the law of `(Cut(T), T)`. -/
theorem theorem_4_1 :
    ∃ K : ProbabilityTheory.Kernel RootedMeasuredGHSpace.{0} RootedMeasuredGHSpace.{0},
      IsMarkovKernel K ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : ProbabilityMeasure Ω)
        (e : Ω → C(I, ℝ)) (v : Ω → ℕ → I) (points : Ω → RainSlab → FiniteSlab)
        (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
        IsBrownianCutRainSource P e v points ξ →
        (crtLaw : Measure RootedMeasuredGHSpace.{0}) ⊗ₘ K =
          (P : Measure Ω).map fun ω => (brownianCutTree (e ω) (v ω) (points ω), crtClass (e ω)) := by
  exact Proofs.theorem_4_1_aux

/-- **Proposition 3.15** (`prop:charaterization`). Let `f` be a random continuous function on
`[0,1]` with nonnegative values satisfying (i) `f(0) = 0` a.s., (ii) `(P_t(f))_{t > 0}` has the
law of `(1/(1 + S_t))_{t > 0}` for a `1/2`-stable subordinator `S` with Laplace exponent
`(2λ)^{1/2}`, and (iii) conditionally given `(P_t(f))_{t > 0}`, the rescaled drifted pieces of
`f` over its jump intervals, sorted by nonincreasing jump sizes, are i.i.d. with the law of `f`.
Then `f` has the law of the standard Brownian excursion. -/
theorem proposition_3_15 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → C(I, ℝ)) (hf : Measurable f)
    (hnonneg : ∀ᵐ ω ∂P, ∀ s, 0 ≤ f ω s) (hchar : CharacterizationHypotheses P f) :
    HasLaw f (excursionLaw : Measure C(I, ℝ)) P := by
  exact proposition_3_15_proof P f hf hnonneg hchar

/-- **Lemma 3.16** (`lem:excbrowprop`). The standard Brownian excursion satisfies (i), (ii),
(iii) of Proposition 3.15. -/
theorem lemma_3_16 :
    CharacterizationHypotheses (excursionLaw : Measure C(I, ℝ)) id := by
  exact lemma_3_16_proof

end AdditiveCoalescentCoupling
