# Coupling Bertoin's and Aldous-Pitman's representations of the additive coalescent

[![CI](https://github.com/igor-kortchemski/additive-coalescent-coupling/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/additive-coalescent-coupling/actions/workflows/lean_action_ci.yml?query=branch%3Amain)
[![Comparator](https://github.com/igor-kortchemski/additive-coalescent-coupling/actions/workflows/palomar.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/additive-coalescent-coupling/actions/workflows/palomar.yml?query=branch%3Amain)

This is a Lean 4 and Mathlib formalization of *Coupling Bertoin's and Aldous-Pitman's representations
of the additive coalescent* by Igor Kortchemski and Paul Thévenin, *Random Structures & Algorithms* 65
(2024), 17–45, [doi:10.1002/rsa.21206](https://doi.org/10.1002/rsa.21206)
([arXiv:2301.01153v3](https://arxiv.org/abs/2301.01153v3)).
**Twenty of the 21 numbered theorems, propositions and lemmas of the paper are stated in Lean and proved,
including the cited Theorems 2.1, 4.1 and 4.2; the other one, the cited Theorem 3.17, is not formalized
and not used. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry` outside the Challenge.**
Links: [statements](AdditiveCoalescentCouplingChallenge.lean) · [correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

<!-- BEGIN VERIFICATION STATUS -->
**Verification status.** On 22 December 2026, a local version of the check of Lean's Comparator passed on
the Lean sources of this repository (the Lean files of the first commit of this repository, identical to those checked): the Challenge and the Solution agree on every compared declaration and on every
constant it reaches, they use only the permitted axioms, and the Solution replays in the kernel checkers
`leanchecker` and NanoDa. In December 2026, the [CI workflow](.github/workflows/lean_action_ci.yml) of this repository passed on its first
commit: the library and the Solution build with warnings as errors, the Challenge elaborates, and the 20
numbered statements depend only on `propext`, `Classical.choice` and `Quot.sound`.
In December 2026, the submitter's full mechanical preflight of [Palomar](https://github.com/PalomarRegistry)
(pipeline `44e9b92`, profile `palomar-standard-v1`) passed on commit `b513be5`: build, Comparator, and replay
in the kernels con-ron and NanoDa. Later commits change documentation only. This preflight is distinct from
Palomar's own verification of a submitted commit.
<!-- END VERIFICATION STATUS -->

## Main results

Let $\mathcal T$ be the Brownian CRT coded by $2e$, where $e$ is the standard Brownian excursion, with mass
measure $\mu$. Cut it by a Poissonian rain on its skeleton, and let $\mathcal P_t$ be the set of cutpoints
up to time $t$. Aldous and Pitman's fragmentation is given by the masses of the components of
$\mathcal T\setminus\mathcal P_t$; Bertoin's, by the lengths of the excursions of $(e_s-ts)_{0\le s\le1}$
above its running infimum. The paper couples them: it constructs from $(\mathcal T,\mathcal P)$ a Brownian
excursion $F$ such that almost surely, for all $t\ge0$ at once,

$$
\big(\text{ranked masses of the components of }\mathcal T\setminus\mathcal P_t\big)=\big(\text{ranked lengths of the excursions of }(F(s)-ts)_{0\le s\le1}\text{ above its running infimum}\big)
$$

The function $F$ is read on the cut-tree $\mathcal C$ of $(\mathcal T,\mathcal P)$ by the Pac-Man algorithm.
Names are in the namespace `AdditiveCoalescentCoupling`; the first four rows are the results compared by
Comparator (`comparator.json`), those intended for the Palomar entry.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L49) | (i) a measurable function $F$ of $(\mathcal T,\mathcal P)$ is a Brownian excursion and satisfies the identity above; (ii) conversely, a Brownian excursion and independent uniform variables give a pair $(\mathcal T,\mathcal P)$ whose $F$ is that excursion |
| Proposition 3.11 | [`proposition_3_11`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L161) | the identity above holds for the Pac-Man function $F$ of the cut-tree |
| Proposition 3.18 | [`proposition_3_18`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L190) | the Pac-Man function $F$ has the law of the Brownian excursion |
| Proposition 4.3 | [`proposition_4_3`](AdditiveCoalescentCoupling/Statements/Batch3.lean#L56) | a deterministic map $\Xi$ recovers from $F$ the cut-tree with half of its routings, and is a right inverse of Pac-Man at a Brownian excursion |
| Theorem 2.1 | [`theorem_2_1`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L28) | the cut-tree has the law of the Brownian CRT (Bertoin–Miermont) |
| Proposition 3.4 | [`proposition_3_4`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L70) | almost surely, $F$ is finite and continuous |
| Proposition 3.15, Lemma 3.16 | [`proposition_3_15`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L95), [`lemma_3_16`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L103) | a recursive decomposition at the first contacts with the lines of slope $t$ characterizes the law of the Brownian excursion |
| Theorem 4.1 | [`theorem_4_1`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L78) | there is a random tree $\mathsf{shuff}(\mathcal T)$ with $(\mathcal T,\mathsf{shuff}(\mathcal T))=(\mathcal C,\mathcal T)$ in law (Broutin–Wang) |
| Theorem 4.2 | [`theorem_4_2`](AdditiveCoalescentCoupling/Statements/Batch3.lean#L33) | the cut-tree with its labels and routings determines $\mathcal T$, the samples and $\mathcal P$ (Addario-Berry–Dieuleveut–Goldschmidt; corrected) |

**Assumptions.** The results on the cut-tree hold for every source made of a Brownian excursion, i.i.d.
uniform variables and an independent Poissonian rain, on a standard Borel probability space. Part (ii) of
Theorem 1.1 holds on any probability space carrying the excursion and the uniform variables.

**Corrections.** Seven are recorded: errors in Lemmas 2.2, 3.7 and 3.12 and Theorem 4.2, an error in the
definition of the image of a cutpoint in the cut-tree, a misprint in the recursion of the Pac-Man algorithm,
and an error in the quoted Theorem 3.17 at $a=0$. The statements of the four compared results are unaffected,
apart from two choices of form: $\Xi$ is defined on $C([0,1],\mathbb R)$ rather than $C([0,1],[0,\infty])$,
and $F$ is the zero function on the null event where it is not continuous. Propositions 3.11, 3.18 and
4.3 use the two corrected definitions. See
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper).

**Not formalized.** Theorem 3.17, quoted from Chassaing and Janson, which the paper uses only to prove Lemma
3.16 (proved here by another route); the explicit construction of $\mathsf{shuff}(\mathcal T)$ by Broutin and
Wang; the remarks.

## Where to start

- [AdditiveCoalescentCouplingChallenge.lean](AdditiveCoalescentCouplingChallenge.lean): the four compared
  results with all their definitions, importing only Mathlib (its `sorry`s are deliberate).
- [Statements/](AdditiveCoalescentCoupling/Statements): the 20 theorems;
  [Defs/](AdditiveCoalescentCoupling/Defs): the definitions, with the Pac-Man algorithm in
  [PacMan.lean](AdditiveCoalescentCoupling/Defs/PacMan.lean).
- [Proofs/](AdditiveCoalescentCoupling/Proofs): one file for each result except Theorem 2.1, proved in the
  dependency; [Nodes/](AdditiveCoalescentCoupling/Nodes): the intermediate results.
- [FORMALIZATION_REPORT.md](FORMALIZATION_REPORT.md): every numbered result, the corrections, and how the
  proofs differ from those of the paper.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`) and
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.1` (commit
`36f785f75a74ebbe35231a7976e0c8d97f70fdc8`), locked in [lake-manifest.json](lake-manifest.json). Install Lean
with the [official guide](https://leanprover-community.github.io/install/project.html), then:

```bash
git clone https://github.com/igor-kortchemski/additive-coalescent-coupling.git
cd additive-coalescent-coupling
lake exe cache get
lake build --wfail AdditiveCoalescentCoupling AdditiveCoalescentCouplingSolution
lake build AdditiveCoalescentCouplingChallenge
```

Do not run `lake update`. In VS Code, open the project folder itself, not a single file. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs these builds and checks the axioms of the 20
theorems. The [Comparator workflow](.github/workflows/palomar.yml), started by hand, runs Palomar's verifier,
which compares the Challenge with the Solution; its badge shows the latest such run. A local comparison
script is described in the [report](FORMALIZATION_REPORT.md#verification). The checks done so far are listed at the
[top of this page](#coupling-bertoins-and-aldous-pitmans-representations-of-the-additive-coalescent).

## How it was made

The formalization was produced with AI models under the direction of Igor Kortchemski, a coauthor of the paper.
Claude Opus and Sonnet drafted the statements, wrote the Challenge and audited the proofs; GPT-6.3 Astra did
the research and the proof plans; DeepSeek V4.1 Flash and Kimi K3.1 Pro wrote the proofs, with contributions
from GPT-6.2 Sol. Before any proof work, two independent blind reviewers, GPT-6.3 Astra and Gemini Carbon High,
provisionally approved each of the 20 statements, which were then frozen; Igor Kortchemski ratified them on
22 December 2026, after the proofs were complete. The Lean kernel checked every proof. No human line-by-line
review of the proofs is claimed. Details are in the [report](FORMALIZATION_REPORT.md#review).

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE), which does not cover the paper; the
paper is not redistributed here. Author and maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used. Report problems
through the [issue tracker](https://github.com/igor-kortchemski/additive-coalescent-coupling/issues).
