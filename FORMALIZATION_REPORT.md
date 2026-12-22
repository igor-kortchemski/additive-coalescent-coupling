# Formalization report

Lean 4 formalization of *Coupling Bertoin's and Aldous-Pitman's representations of the additive
coalescent* by Igor Kortchemski and Paul Thévenin. Names are in the namespace
`AdditiveCoalescentCoupling` unless another one is given. Notation is that of the paper.

## Scope and versions

- **Paper formalized:** [arXiv:2301.01153v3](https://arxiv.org/abs/2301.01153v3). The published
  version, *Random Structures & Algorithms* 65 (2024), 17–45,
  [doi:10.1002/rsa.21206](https://doi.org/10.1002/rsa.21206), has the same numbering.
- **In scope:** the 21 numbered theorems, propositions and lemmas. Twenty are stated and proved:
  Theorem 1.1; Theorem 2.1, Lemma 2.2; Lemma 3.2, Proposition 3.4, Lemmas 3.5–3.10, Proposition 3.11,
  Lemmas 3.12 and 3.13, Proposition 3.15, Lemma 3.16, Proposition 3.18; Theorems 4.1 and 4.2,
  Proposition 4.3. Theorems 2.1, 4.1 and 4.2, which the paper cites from the literature, are proved
  too, not assumed.
- **Not formalized:** Theorem 3.17, which is Theorem 2.6 of Chassaing and Janson (*Ann. Probab.* 29
  (2001)). The paper quotes it and uses it only in its proof of Lemma 3.16; the Lean proof of that
  lemma takes another route and does not use it. The remarks (3.1, 3.3, 3.14, 3.19 and 4.4) are out
  of scope.
- **Versions:** Lean v4.35.0, Mathlib v4.35.0 (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`),
  [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) v1.1.1 (Lake package
  `bgw`, commit `36f785f75a74ebbe35231a7976e0c8d97f70fdc8`).

## Setting

A Brownian CRT with its Poissonian rain is given by a *cut-rain source*,
`BGW.Fragmentation.IsBrownianCutRainSource P e v points ξ`, restated in full in the
[Challenge](AdditiveCoalescentCouplingChallenge.lean#L346). On a probability space it consists of

- a measurable random path $e$ with the law of the standard Brownian excursion, which codes the CRT
  $\mathcal T$ as the quotient of $[0,1]$ by the pseudodistance of $2e$, with root $\varnothing$ the
  image of $0$ and mass measure $\mu$ the image of Lebesgue measure;
- a measurable sequence $v$ of i.i.d. uniform times, whose images are the mass samples
  $U_1,U_2,\dots$, with $U_0=\varnothing$;
- a Poissonian rain, given by independent Poisson measures of intensity $dt\otimes du$ on unit slabs
  (time, position along a stick), placed on $\mathcal T$ through its stick-breaking construction from
  $U_0,U_1,\dots$; its image $\mathcal P$ has intensity $dt$ times the length measure;
- $e$, $v$ and the slabs being independent.

$\mathcal P_t$ is the set of cutpoints up to time $t$. The cut-tree $\mathcal C$ is the completed tree
built from the cut distances of $U_0,U_1,\dots$, with root $\rho$, labels $i\ge0$, mass measure $\nu$
(the limit of the empirical measures of the labels $i\ge1$), clock $\tau$ and images $\Lambda$. In the
table, "a.s." means: for every cut-rain source on a standard Borel probability space, almost surely.
Points of $\mathcal C$, values $h,h'\in[0,1]$ and times $t$ are quantified inside the almost sure event,
except in Lemma 2.2, which is for each fixed $t>0$, as printed.

## Result correspondence

The 20 theorems are stated in `AdditiveCoalescentCoupling/Statements/`, in the files `Batch1.lean`,
`Batch2.lean` and `Batch3.lean`, and proved there from `AdditiveCoalescentCoupling/Proofs/`. "Entry"
marks the four compared by Comparator (`comparator.json`), the results intended for the Palomar entry. Codes such as (R1) refer to the
[corrections](#corrections-to-the-paper) and are the ones used in the Lean docstrings; codes such as
(F2) refer to the [form of the statements](#form-of-the-statements).

| Paper | Lean, file and line | Entry | Statement and notes |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem_1_1`, [`Batch1.lean:49`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L49) | yes | There is one measurable map $\Phi$ such that: (i) a.s. for every $t\ge0$, the ranked masses of the components of $\mathcal T\setminus\mathcal P_t$ are the ranked lengths of the excursions of $(F(s)-ts)_{0\le s\le1}$ above its running infimum, where $F=\Phi(\text{code of }(\mathcal T,\mathcal P))$, and $F$ has the law of the Brownian excursion; (ii) on any probability space, given a Brownian excursion $b$ and an independent sequence $u$ of i.i.d. uniform variables, both measurable, there is a measurable map $\Psi$ such that $\Psi(b,u)$ is a cut-rain source on the same space whose function $F$ is $b$ a.s. (F2, F3, R9) |
| Theorem 2.1 | `theorem_2_1`, [`Batch1.lean:28`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L28) | — | The cut-tree of a cut-rain source has the law of the Brownian CRT, as a random rooted measured tree (R10) |
| Lemma 2.2 | `lemma_2_2`, [`Batch2.lean:49`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L49) | — | For each fixed $t>0$, a.s. there is a mass-preserving bijection between the components of $\mathcal T\setminus\mathcal P_t$ of positive mass and the subtrees $\mathcal C_x^y$ with $\tau_x=t$ and $x\prec y$ (R1) |
| Lemma 3.2 | `lemma_3_2`, [`Batch2.lean:62`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L62) | — | A.s. $\sup_h F(h)\le\mathsf{Height}(\mathcal C)$, with $F$ computed in $[0,\infty]$ |
| Proposition 3.4 | `proposition_3_4`, [`Batch2.lean:70`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L70) | — | A.s. $F$ is finite and continuous on $[0,1]$ |
| Lemma 3.5 | `lemma_3_5`, [`Batch2.lean:78`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L78) | — | A.s. for every $x\in\mathcal C$, if the record sequence of $x$ is infinite, then $x$ is a leaf and $B_i\to x$ |
| Lemma 3.6 | `lemma_3_6`, [`Batch2.lean:88`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L88) | — | A.s. for every branchpoint $B$, $h_1$ is strictly decreasing on the segment from $B$ to $\ell(B)$ |
| Lemma 3.7 | `lemma_3_7`, [`Batch2.lean:107`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L107) | — | A.s. for every $x$: if $x$ is in the skeleton, $\pi_h\in\mathcal C_x$ for $h\in(h_0(x),h_1(x)]$; if $x$ is a branchpoint, $\pi_h\in\mathcal C_x^{\ell(x)}$ for $h\in(h_0(x),h_1(x)]$ and $\pi_h\in\mathcal C_x^{\bar\ell(x)}$ for $h\in[h_1(x),h_2(x)]$; conversely, every point of these subtrees that is not a target leaf is $\pi_h$ for some $h$ in the same interval (R4) |
| Lemma 3.8 | `lemma_3_8`, [`Batch2.lean:127`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L127) | — | A.s. for every leaf $\ell$, $\nu(\mathcal C_x)\tau_x\to0$ as $x\to\ell$ (F5) |
| Lemma 3.9 | `lemma_3_9`, [`Batch2.lean:137`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L137) | — | A.s. if $x\prec y$, $x$ is in the skeleton and $\pi_{h'}=y$, then $\lvert h_1(x)-h'\rvert\le\nu(\mathcal C_x)$, and $\lvert h_1(x)-h'\rvert\le\nu(\mathcal C_x\setminus\mathcal C_y)$ if $y$ is in the skeleton |
| Lemma 3.10 | `lemma_3_10`, [`Batch2.lean:149`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L149) | — | A.s. if $x\prec y$, $\pi_h=x$ and $\pi_{h'}=y$, then $\lvert F(h)-F(h')\rvert\le\tau_x\lvert h-h'\rvert+d(x,y)$ |
| Proposition 3.11 | `proposition_3_11`, [`Batch2.lean:161`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L161) | yes | A.s. for every $t\ge0$, the ranked masses of the components of $\mathcal T\setminus\mathcal P_t$ are the ranked lengths of the excursions of $(F(h)-th)_{0\le h\le1}$ above its running infimum, with $F$ the Pac-Man function of the cut-tree (R2, R3, F5) |
| Lemma 3.12 | `lemma_3_12`, [`Batch2.lean:170`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L170) | — | A.s. if $x\prec y$, $\pi_h=x$, $\pi_{h'}=y$ and $h'>0$, then $F_{\tau_x}(h')>F_{\tau_x}(h)$, where $F_t(h)=F(h)-th$ (R5) |
| Lemma 3.13 | `lemma_3_13`, [`Batch2.lean:180`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L180) | — | A.s. $h\mapsto\pi_h$ is almost everywhere measurable and $\nu$ is the image of Lebesgue measure on $[0,1]$ by it |
| Proposition 3.15 | `proposition_3_15`, [`Batch1.lean:95`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L95) | — | A measurable random continuous $f:[0,1]\to\mathbb R$, a.s. nonnegative, satisfying (i), (ii) and (iii), has the law of the Brownian excursion (F6) |
| Lemma 3.16 | `lemma_3_16`, [`Batch1.lean:103`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L103) | — | The Brownian excursion satisfies (i), (ii) and (iii) of Proposition 3.15 (F6) |
| Theorem 3.17 | — | — | **Not formalized.** Theorem 2.6 of Chassaing and Janson (2001), not used by any Lean proof (R6) |
| Proposition 3.18 | `proposition_3_18`, [`Batch2.lean:190`](AdditiveCoalescentCoupling/Statements/Batch2.lean#L190) | yes | The Pac-Man function $F$ of the cut-tree of a cut-rain source has the law of the Brownian excursion (R2, R3, F5) |
| Theorem 4.1 | `theorem_4_1`, [`Batch1.lean:78`](AdditiveCoalescentCoupling/Statements/Batch1.lean#L78) | — | There is one Markov kernel $K$ on rooted measured trees such that, for every cut-rain source, if $\mathsf{shuff}(\mathcal T)$ is drawn from $K(\mathcal T,\cdot)$, then $(\mathcal T,\mathsf{shuff}(\mathcal T))$ has the law of $(\mathcal C,\mathcal T)$ (R8, F8) |
| Theorem 4.2 | `theorem_4_2`, [`Batch3.lean:33`](AdditiveCoalescentCoupling/Statements/Batch3.lean#L33) | — | There is one measurable map $\Phi$ such that a.s. $(\mathcal T,U,\mathcal P)=\Phi(\mathcal C,(i)_{i\ge0},Z)$, up to rooted marked isometry (R7, F2) |
| Proposition 4.3 | `proposition_4_3`, [`Batch3.lean:56`](AdditiveCoalescentCoupling/Statements/Batch3.lean#L56) | yes | There is a map $\Xi$ from $C([0,1],\mathbb R)$ to $\mathbb T_{HR}$ such that $\Xi(f)\in\mathbb T_{HR}$ for every $f$, and: (i) for every cut-rain source on a standard Borel probability space, a.s. $(\mathcal C,\mathcal H,\nu)\in\mathbb T_{HR}$ and $\Xi(\mathsf X(\mathcal C,\mathcal H,\nu))=(\mathcal C,\mathcal H,\nu)$; (ii) if $b$ is a Brownian excursion, a.s. $\mathsf X(\Xi(b))=b$ (R2, R3, F7) |

The definitions are in `AdditiveCoalescentCoupling/Defs/`:
[`Ranking.lean`](AdditiveCoalescentCoupling/Defs/Ranking.lean) (ranked masses and excursion lengths),
[`Source.lean`](AdditiveCoalescentCoupling/Defs/Source.lean) (CRT, rain and their code),
[`CutTree.lean`](AdditiveCoalescentCoupling/Defs/CutTree.lean) (cut-tree, $\nu$, $\tau$, $\Lambda$),
[`PacMan.lean`](AdditiveCoalescentCoupling/Defs/PacMan.lean) (Pac-Man algorithm, $F$, record
sequences, $h_0$, $h_1$, $h_2$),
[`Contact.lean`](AdditiveCoalescentCoupling/Defs/Contact.lean) (Section 3.4) and
[`Recovery.lean`](AdditiveCoalescentCoupling/Defs/Recovery.lean) (Section 4).

## Corrections to the paper

### Corrected statements and definitions

Where a printed statement or definition is false or imprecise, the Lean text uses the corrected form. Each
item says whether it is an error or a misprint; each was checked against the paper by an independent review.
None of the four results compared by Comparator, those intended for the Palomar entry, has a corrected
statement. Propositions 3.11, 3.18
and 4.3 use the corrected definitions (R2) and (R3); the statement of Theorem 1.1 uses neither.

- **(R1) Lemma 2.2** (error; not compared). As printed, all the components of
  $\mathcal T\setminus\mathcal P_t$ correspond to the subtrees $\mathcal C_x^y$ with $\tau_x=t$ and
  $x\prec y$, with the same masses. For fixed $t>0$ there are almost surely uncountably many components
  of mass zero, reduced to a leaf at which cutpoints accumulate, while every $\mathcal C_x^y$ has
  positive mass. The bijection is with the components of positive mass. Components of mass zero do not
  affect the ranked masses, so Proposition 3.11 and Theorem 1.1 are unchanged. The paper also applies the
  lemma, stated for a fixed $t$, to all $t\ge0$ at once in the proof of Proposition 3.11; here it is proved
  on one almost sure event for all $t$.
- **(R2) The images $\Lambda$** (error in a definition; used by the compared Propositions 3.11, 3.18 and 4.3, by
  Theorem 4.2 and by the lemmas of Section 3 on Pac-Man). Let $c$ be the cutpoint that separates the
  two sides of a branchpoint. The paper defines the image of a side as the limit in $\mathcal C$ of the
  labels $i_n$, for samples $U_{i_n}$ in the component $\mathcal T_{t_{i,j}}(U_i)$ converging to $c$.
  The limit can still depend on the sequence: such samples can lie beyond cutpoints that fall after
  $t_{i,j}$, arbitrarily near $c$, and their labels then stay away from the image. Convergence of the labels also
  needs the times at which the samples are separated from $c$ to tend to infinity. The Lean definition
  says this: the image is the leaf to which converge, as $n\to\infty$, the labels of the side
  whose segment to $c$, with $c$ excluded, carries no cutpoint up to time $n$ (`SurvivesNear`,
  `IsSideImage` and `cutSideImage` in [`CutTree.lean`](AdditiveCoalescentCoupling/Defs/CutTree.lean#L177)).
  That such a leaf almost surely exists and is unique is proved in
  [`CutSideImage.lean`](AdditiveCoalescentCoupling/Nodes/CutSideImage.lean).
- **(R3) The Pac-Man recursion** (misprint in a definition; used by the compared Propositions 3.11, 3.18 and 4.3 and
  by every statement on $F$). The printed $H_{k+1}=h-\nu(\mathcal C_{B_{k+1}}^{L_k})$ forgets the masses
  eaten in the previous steps and contradicts the identity $h=\sum_k\nu(\mathcal C_{B_k}^{L_{k-1}})$
  stated just after it. The recursion is $H_{k+1}=H_k-\nu(\mathcal C_{B_{k+1}}^{L_k})$.
- **(R4) Lemma 3.7** (error at the target leaves; not compared). The two converses fail at the target leaves, that is, at $0$ and at
  the leaves $\bar\ell(b)$ for $b$ a branchpoint. The leaves $\bar\ell(b)$ are never final target
  points, and $0$ is one only for $h=0$, which is in none of the intervals of the converses. The
  converses are stated for the points that are not target leaves.
- **(R5) Lemma 3.12** (error in the boundary case; not compared) fails for $h'=0$. Take $x=\rho$, $h=1$, $y=0$ and $h'=0$: then
  $\tau_\rho=0$ and $F(0)=F(1)=0$, so there is equality. The hypothesis $h'>0$ is added.
- **(R7) Theorem 4.2** (error; not compared). Read as a statement about the rooted measured tree
  $\mathcal C$ with the labels $i\ge1$ and the routings, the input does not determine the root of
  $\mathcal T$: by invariance under uniform re-rooting, the root plays the role of one more mass sample.
  The input contains also the label $0$, the image of the root. The paper writes $\mathbb N$ for the
  labels, which some readers may take to include $0$; the Lean statement makes this explicit.
- **(R6) Theorem 3.17** (error in the case $a=0$; not formalized, so no Lean statement is affected). It is printed for all
  $a\ge0$, with $V$ the unique point at which $L_t(X_a)-at$ is maximal. For $a=0$ the local time
  vanishes and every point is a maximum. The statement should be read for $a>0$.

### Choices of form, not corrections

- **(R8) Theorem 4.1** is stated as printed, as an existence result. The explicit construction of
  $\mathsf{shuff}(\mathcal T)$ by Broutin and Wang is not formalized.
- **(R9) Theorem 1.1(ii)** is stated as printed, but its proof does not follow the paper; see
  [below](#proofs-and-their-relation-to-the-paper).
- **(R10) Theorem 2.1** is the theorem of random-trees-lean on cut-rain sources, restated for the
  definitions used here.

## Form of the statements

- **(F1) Sources.** Results about the cut-tree hold for every cut-rain source on a standard Borel
  probability space. Theorem 1.1(ii) is on an arbitrary probability space.
- **(F2) Codes.** "Measurable with respect to $(\mathcal T,\mathcal P)$" in Theorem 1.1(i) means a
  measurable function of the law, for fixed $(\mathcal T,\mathcal P)$, of the distances between the root
  and fresh i.i.d. mass samples and of the numbers of cutpoints on the segments between them up to each
  rational time (`sourceCode`). In Theorem 4.2, $(\mathcal T,U,\mathcal P)$ is given by the same
  observations for $U$ itself, and $(\mathcal C,(i)_{i\ge0},Z)$ by the distances between $\rho$, the
  labels and the routing variables. The map $\Phi$ of Theorem 1.1 constructed in the proof gives the
  Pac-Man function almost surely (`ae_Φ_sourceCode_eq` in
  [`UniversalDecoder.lean`](AdditiveCoalescentCoupling/Nodes/UniversalDecoder.lean#L461)); the
  statement of Theorem 1.1 does not say so.
- **(F3) Excursion.** The law of the Brownian excursion is that of the norm of three independent Brownian
  bridges (`excursionLaw`); the hypothesis on $e$ in a cut-rain source uses the Vervaat transform of
  the Brownian bridge. random-trees-lean proves that the two laws are equal
  (`StandardBrownianExcursion.law_eq_vervaatBridge`).
- **(F4) Ranked sequences.** The nonincreasing rearrangement of a family of masses is the sequence whose
  term of index $k\ge0$ is the least $r$ such that at most $k$ masses exceed $r$; zero masses play no
  role.
- **(F5) Values of $F$.** $\tau$ takes values in $[0,\infty]$, with $0\cdot\infty=0$, and $F$ is first
  defined in $[0,\infty]$. In Propositions 3.11, 3.18 and 4.3, $F$ is an element of
  $C([0,1],\mathbb R)$, equal to the zero function if $F$ is not continuous, which has
  probability zero by Proposition 3.4.
- **(F6) Section 3.4.** The process $(P_t(f))$ is indexed by $t>0$, where the paper defines it. Condition
  (iii) is the identity between the joint law of $(P_t(f))_{t>0}$ and the rescaled pieces, and the
  product of the law of $(P_t(f))_{t>0}$ with infinitely many copies of the law of $f$. Jumps of equal
  size are ordered by increasing time.
- **(F7) Half-routed trees.** An element of $\mathbb T_{HR}$ includes the initial target $H_\rho$, which
  is $0$ for the cut-tree, and the $\ell_{b_k}$ of the record sequence is read as $H_{b_k}$. Equality in
  $\mathbb T_{HR}$ is an onto isometry preserving the root, $H_\rho$, the half-routings and the measure.
  $\Xi$ is defined on $C([0,1],\mathbb R)$ rather than $C([0,1],[0,\infty])$, since $F$ is finite. As in
  the paper, no measurability of $\Xi$ is claimed. The values of $\Xi$ are half-routed trees whose
  underlying space is a type of the lowest universe, `Type`.
- **(F8) Universe.** In Theorem 4.1 the probability space is a type of the lowest universe, `Type`.
- **(F9) Quantities of Section 3.** "Decreasing" in Lemma 3.6 is strict, as used in the paper, and
  $h_2(x)$ is $h_1(x)+\nu(\mathcal C_x^{\bar\ell(x)})$, the form given after its definition.
- **(F10) Default values.** Outside the range where an object makes sense, its definition returns a
  default value named in its docstring. For cut-rain sources these cases have probability zero, or, for
  the values of $\Lambda$ and $H$ off the subtrees and points where the paper defines them, play no role.

## Proofs and their relation to the paper

- **Theorem 1.1(i)** follows the paper: it combines Propositions 3.11 and 3.18 with the fact that $F$ is
  a function of $(\mathcal T,\mathcal P)$ alone. The paper obtains this fact by defining $F$ directly on
  $\mathcal T$; here $F$ is recovered from fresh samples, on which it does not depend by a
  Hewitt–Savage zero–one law.
- **Theorem 1.1(ii)** is proved by disintegration (R9). A cut-rain source exists; conditionally on its
  function $F$, its law is a kernel, which is realized by a measurable function of $b$ and of a uniform
  variable. The paper instead builds the cut-tree from the excursion by Proposition 4.3, completes the
  routings and applies Theorem 4.2. Neither result is used in the Lean proof of Theorem 1.1; both are
  proved on their own. The Lean proof uses only the first variable of the sequence $u$.
- **Theorem 2.1** is proved in random-trees-lean.
- **Lemma 2.2 and Proposition 3.11** follow the paper, with the bijection established for all $t$ on one
  almost sure event.
- **Proposition 3.4** rests on the bound of Lemma 3.10, as in the paper, but organizes the cases by the
  side of $h$ and the run of Pac-Man rather than by the nature of $\pi_h$, and does not use Lemma 3.9.
- **Proposition 3.15** is proved by a contraction argument on the distance between the laws of $f$ and of
  the excursion, instead of the paper's coupling on refining meshes. The proof does not use the
  hypothesis that $f$ is nonnegative; the hypothesis is kept as printed.
- **Lemma 3.16** is proved by time inversion and Pitman's transform, without Theorem 3.17.
- **Proposition 3.18** does not go through Proposition 3.15. The paper checks conditions (i)–(iii) for
  $F$ with results of Bertoin and of Broutin and Wang. The Lean proof goes through finite trees: uniform
  Cayley trees with random clocks on the edges are explored in a Prim order, the exploration walk
  converges to the Brownian excursion, and its limit is identified with $F$ on samples of the CRT.
  Proposition 3.15 and Lemma 3.16 are proved but not used by the main results.
- **Theorem 4.1** is proved as an existence result (R8): $K$ is the conditional law of the CRT given its
  cut-tree, for one source; it serves for all, since the joint law does not depend on the source, and
  the cut-tree has the law of the CRT by Theorem 2.1.
- **Theorem 4.2** is proved by an explicit decoder, which reads the cutpoints from the labels and the
  routings, and the distances from a conditional law of large numbers for Poisson counts.
- **Proposition 4.3.** The paper builds $\Xi$ by a stick-breaking construction. In Lean, $\Xi(f)$ is
  chosen among the half-routed trees that arise from cut-trees and have Pac-Man function $f$, if there
  are any, and is a one-point tree otherwise; two such trees are isomorphic, which gives (i), and (ii)
  follows from Proposition 3.18.

The dependency random-trees-lean supplies the Brownian excursion, the CRT, the Gromov–Hausdorff–Prokhorov
space, Poisson measures, the rain and the Bertoin–Miermont theorem. The Challenge does not import it: it
restates every definition it reaches.

## Verification

[AdditiveCoalescentCouplingChallenge.lean](AdditiveCoalescentCouplingChallenge.lean) (under 1,000 lines)
restates Theorem 1.1 and Propositions 3.11, 3.18 and 4.3 with every definition they use, importing only
Mathlib. Its `sorry`s are deliberate, since a Challenge only states. The declarations compared with
[AdditiveCoalescentCouplingSolution.lean](AdditiveCoalescentCouplingSolution.lean) are listed in
[comparator.json](comparator.json). Besides the proofs of the four results, the holes are of two kinds.

**Definition holes.** For four definitions, Comparator compares only the name and the type, because their
values in the library go through auxiliary declarations that a second file cannot reproduce. Each is
determined at every input by a compared theorem, proved in the library or in its dependency:

- `BGW.Fragmentation.codedMarks`, the marks $U_i$: `codedMarks_zero` gives its value at $0$ (the root)
  and `codedMarks_succ` its value at $i+1$ (the image of the uniform time $v_i$), hence every value;
- `BGW.Fragmentation.rainMeasure`, the rain in stick coordinates: `rainMeasure_apply` gives its value on
  every measurable set, and two measures that agree on measurable sets are equal (`Measure.ext`);
- `BGW.Fragmentation.brownianCutLocations`, the sets $\mathcal P_t$:
  `AdditiveCoalescentCoupling.brownianCutLocations_eq_rainCuts` says that it is, for every $t$, the set
  of locations of the atoms up to time $t$ of an explicit image of the previous measure;
- `BGW.MetricMeasure.rootedArcPseudoMetric`, the pseudometric on glued arcs: `RootedArc.dist_eq` gives
  its distance, and a pseudometric structure is determined by its distance (`PseudoMetricSpace.ext`).

The Challenge also writes the intended values of these definitions, for the reader.

**Construction holes.** The definitions rest on facts whose proofs are omitted in the Challenge: the
existence of Brownian motion (`isPreBrownianReal_preBrownian`), the Kolmogorov extension
(`isSigmaSubadditive_projectiveFamilyContent`, `isProjectiveMeasureFamily_gaussianProjectiveFamily`),
`exists_continuous_modification`, `exists_firstMinimum`, the axioms of the coding pseudodistance
(`codingDist_self`, `codingDist_comm`, `codingDist_triangle`), some well-definedness facts and the
lemmas `..._proof_N` that Lean generates inside definitions. All are compared theorems, proved in the
library or in its dependency.

<!-- BEGIN VERIFICATION STATUS -->
**Verification status.** On 22 December 2026, a local version of the check of Lean's Comparator passed on
the Lean sources of this repository (the Lean files of the first commit of this repository, identical to those checked): the Challenge and the Solution agree on every compared declaration and on every
constant it reaches, they use only the permitted axioms, and the Solution replays in the kernel checkers
`leanchecker` and NanoDa. This is not an official Palomar report. In December 2026, the [CI workflow](.github/workflows/lean_action_ci.yml) of this repository passed on its first
commit: the library and the Solution build with warnings as errors, the Challenge elaborates, and the 20
numbered statements depend only on `propext`, `Classical.choice` and `Quot.sound`.
In December 2026, the submitter's full mechanical preflight of [Palomar](https://github.com/PalomarRegistry)
(pipeline `44e9b92`, profile `palomar-standard-v1`) passed on commit `b513be5`: build, Comparator, and replay
in the kernels con-ron and NanoDa. Later commits change documentation only. This preflight is distinct from
Palomar's own verification of a submitted commit.
<!-- END VERIFICATION STATUS -->

The 20 theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and there is no
`sorry` outside the Challenge. The [CI workflow](.github/workflows/lean_action_ci.yml) builds the library
and the Solution with warnings as errors, elaborates the Challenge, and prints and checks the axioms of the
20 theorems; it does not run the comparison. The [preflight workflow](.github/workflows/palomar.yml), started
by hand, runs Palomar's verifier on the entry; it does not submit it.

## Review

The 20 statements were drafted on 21 December 2026 and reviewed by blind read-back. Before any proof work,
each was provisionally approved by two independent blind reviewers, the models GPT-6.3 Astra and Gemini
Carbon High. The statements were frozen on
the same day, before proof work, and the proofs did not change them. The maintainer, Igor Kortchemski, a
coauthor of the paper, ratified the 20 statements and the decisions (R1)–(R10) on 22 December 2026, after the
proofs were complete.

The proofs were written by DeepSeek V4.1 Flash and Kimi K3.1 Pro, with contributions from GPT-6.2 Sol. GPT-6.3
Astra did the mathematical research, the proof plans and statement reviews. Claude Opus and Sonnet drafted the
statements, wrote the Challenge, orchestrated the other models and audited the proofs. The Lean kernel checked every proof. Every
proof was also reviewed, before integration, by a model that had not written it, and the proofs of the four
compared results were audited along their whole chain of lemmas. Audits by AI models are not human peer review,
and no human line-by-line review of the proofs is claimed.
