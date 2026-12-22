module

public import AdditiveCoalescentCoupling.Nodes.Genealogy
public import AdditiveCoalescentCoupling.Nodes.Unfolding
public import BGW.ContinuumTrees.LengthMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Bridge data and the good routed tree (Node F3)

This file introduces the deterministic bridge hypotheses `BridgeData` of Section 2.2 and
Section 3 for the routed cut-tree, and the goodness predicate `RoutedTree.IsGood` for a general
routed tree. It also proves their first deterministic consequences: countability of branchpoints,
positivity of descendant masses at non-leaves, finiteness and regularity of the clock, the
vanishing of descendant masses towards non-root leaves, and the specification of the base point of
an opposite side.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open BGW.ContinuumTrees BGW.Fragmentation BGW.MetricMeasure
open scoped NNReal ENNReal Topology BGW.MetricMeasure.RootedArcCompletion

namespace AdditiveCoalescentCoupling

/-! ## The deterministic cut-tree packet -/

section BridgeDataSection

variable (f : C(I, ℝ)) (u : ℕ → I) (p : RainSlab → FiniteSlab)

local notation "X" => CRT f
local notation "Y" => CutTreeCarrier f u p
local notation "T" => routedCutTree f u p
local notation "r" => cutTreeRoot f u p
local notation "U" => crtMark f u
local notation "L" => cutLabel f u p
local notation "K" => cutSet f u p
local notation "μ" => crtMass f
local notation "M" => brownianCutMass f u p
local notation "S" => RealTree.segment

/-- The first separation time `t_{i,j}` of the CRT marks `U_i` and `U_j`
(Section 2.2, `eq:deft`). -/
noncomputable def separation (i j : ℕ) : ℝ≥0∞ :=
  firstSeparation K (U i) (U j)

/-- The deterministic hypotheses on the routed cut-tree of a cut-rain source `(f, u, p)`
(Sections 2.1–2.2 and Section 3). It collects the geometric, clock, distance and separation facts
needed upstream of the bridge construction, and contains no routing or consistency conclusion. -/
structure BridgeData : Prop where
  /-- **Section 2.1 (`Tree structure`).** The cut-tree carrier is a real tree. -/
  tree : RealTree.IsRealTree Y
  /-- **Section 2.2.** The cut-tree carrier is compact. -/
  compact : IsCompact (univ : Set Y)
  /-- **Section 2.1 (`Tree structure`).** The cut-tree is binary: every point has at most three
  complementary components. -/
  binary : RealTree.IsBinary Y
  /-- **Section 2.2.** The cut-tree root has degree `1`. -/
  root_degree : RealTree.degree r = 1
  /-- **Section 2.2 (`eq:defnu`).** The initial target `L 0` is a leaf distinct from the
  root. -/
  root_label : RealTree.IsLeaf (L 0) ∧ L 0 ≠ r
  /-- **Section 2.2.** The positive labels `L (i + 1)` are dense in the cut-tree. -/
  dense : DenseRange (fun i : ℕ => L (i+1))
  /-- **Section 2.2 (`eq:defnu`).** The mass `ν` is carried by the leaves. -/
  leaf_mass : ((T).ν : Measure Y) {x | ¬ RealTree.IsLeaf x} = 0
  /-- **Section 2.2 (`eq:deft`).** The clock is finite at every non-leaf. -/
  finite_clock : ∀ x, ¬ RealTree.IsLeaf x → (T).τ x ≠ ⊤
  /-- **Section 2.2 (`eq:deft`).** The clock is monotone along the genealogical order. -/
  clock_mono : ∀ x y, IsAncestor r x y → (T).τ x ≤ (T).τ y
  /-- **Section 2.2 (`eq:deft`).** The clock is strictly increasing below non-leaves. -/
  clock_strict : ∀ x y, IsStrictAncestor r x y →
    ¬ RealTree.IsLeaf y → (T).τ x < (T).τ y
  /-- **Section 2.2.** The clock at the meet of two distinct positive labels is their first
  separation time. -/
  pair_clock : ∀ i j : ℕ, i ≠ j →
    (T).τ (meet r (L (i+1)) (L (j+1))) =
      separation f u p (i+1) (j+1)
  /-- **Section 2.2.** The Brownian cut-distance array is a rooted four-point array. -/
  valid : IsRootedFourPointArray (brownianCutDistanceArray f u p)
  /-- **Section 2.2.** Every component mass `M i` is integrable on `[0, ∞)`. -/
  integrable : ∀ i, IntegrableOn (M i) (Ici 0)
  /-- **Section 2.2.** The first separation time is characterized by the closed cut horizons. -/
  first_sep : ∀ (i j : ℕ) (s : ℝ≥0),
    separation f u p i j ≤ (s : ℝ≥0∞) ↔
      ¬ Disjoint (S (U i) (U j)) (K s)

end BridgeDataSection

/-! ## The good routed tree -/

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The goodness predicate on a general routed tree `T = (ρ, ν, L₀, Λ)`: the carrier is a compact
binary real tree, the root `ρ` has degree `1` (Section 2.2), the initial target `L₀` is a leaf
distinct from `ρ` (Section 2.2, `eq:defnu`), `ν` is carried by the leaves, the clock `τ` is finite
at non-leaves and strictly increasing below them (Section 2.2, `eq:deft`), the side images `Λ` are
leaves of the corresponding sides (Section 2.2 and Section 4.1), and every branchpoint has a
finite record sequence (Section 3.2, `eq:ellellebar`, and Section 4.1). -/
structure IsGood (T : RoutedTree X) : Prop where
  /-- **Section 2.1 (`Tree structure`).** `X` is a real tree. -/
  tree : RealTree.IsRealTree X
  /-- **Section 2.2.** `X` is compact. -/
  compact : IsCompact (univ : Set X)
  /-- **Section 2.1 (`Tree structure`).** `X` is binary: every point has at most three
  complementary components. -/
  binary : RealTree.IsBinary X
  /-- **Section 2.2.** The root `ρ` has degree `1`. -/
  root_degree : RealTree.degree T.root = 1
  /-- **Section 2.2 (`eq:defnu`).** The initial target `L₀` is a leaf distinct from `ρ`. -/
  initialTarget_leaf : RealTree.IsLeaf T.initialTarget ∧ T.initialTarget ≠ T.root
  /-- **Section 2.2 (`eq:defnu`).** The mass `ν` is carried by the leaves. -/
  leaf_mass : (T.ν : Measure X) {x | ¬ RealTree.IsLeaf x} = 0
  /-- **Section 2.2 (`eq:deft`).** The clock `τ` is finite at every non-leaf. -/
  finite_clock : ∀ x, ¬ RealTree.IsLeaf x → (T).τ x ≠ ⊤
  /-- **Section 2.2 (`eq:deft`).** The clock `τ` is monotone along the genealogical order. -/
  clock_mono : ∀ x y, IsAncestor T.root x y → (T).τ x ≤ (T).τ y
  /-- **Section 2.2 (`eq:deft`).** The clock `τ` is strictly increasing below non-leaves. -/
  clock_strict : ∀ x y, IsStrictAncestor T.root x y → ¬ RealTree.IsLeaf y → (T).τ x < (T).τ y
  /-- **Section 2.2 and Section 4.1 (side images `Λ`).** For every branchpoint `b` and every
  strict descendant `y` of `b`, `Λ(𝒞_b^y)` lies in `𝒞_b^y \ {b}` and is a leaf, and
  `Λ(𝒞̄_b^y)` lies in `𝒞̄_b^y \ {b}` and is a leaf. -/
  side_image : ∀ (b y : X), IsBranchpoint b → IsStrictAncestor T.root b y →
    T.Λ (side b y) ∈ side b y \ {b} ∧ RealTree.IsLeaf (T.Λ (side b y)) ∧
    T.Λ (oppSide T.root b y) ∈ oppSide T.root b y \ {b} ∧
      RealTree.IsLeaf (T.Λ (oppSide T.root b y))
  /-- **Section 3.2 (`eq:ellellebar`) and Section 4.1.** Every branchpoint has a finite record
  sequence. -/
  record_finite : ∀ b : X, IsBranchpoint b → T.recordLength b ≠ ⊤
  /-- **Section 2.2.** `ν` has full support: every nonempty open set has positive mass. -/
  full_support : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < (T.ν : Measure X) U
  /-- **Section 2.2.** `ν` has no atoms. -/
  no_atoms : ∀ x : X, (T.ν : Measure X) {x} = 0

end RoutedTree

/-! ## The base point of an opposite side -/

/-- Under the real-tree axioms, the base point of an opposite side is its base
(Section 2.2 and Section 4.1). -/
theorem basePoint_oppSide {X : Type*} [MetricSpace X] (ht : RealTree.IsRealTree X) (ρ b L : X) :
    basePoint ρ (oppSide ρ b L) = b :=
  basePoint_spec ρ b L (fun hxy hyx => isAncestor_antisymm ht hxy hyx)
    (fun _ hy => oppSide_subset_descendants ρ b L hy)

/-! ## Countability of branchpoints -/

section Branchpoints

variable {Z : Type*} [MetricSpace Z]

/-- If `z` lies on the segment from `b` to `x` and differs from `b`, then `x` is in the
connected component of `z` in `Z \ {b}`. -/
private theorem mem_component_of_mem_segment_of_ne (ht : RealTree.IsRealTree Z) {b x z : Z}
    (hz : z ∈ RealTree.segment b x) (hzb : z ≠ b) :
    x ∈ connectedComponentIn ({b}ᶜ) z := by
  rw [mem_component_iff ht z x b]
  intro hbzx
  rw [RealTree.mem_segment_iff] at hz hbzx
  have h1 : dist z b = dist b z := dist_comm z b
  have : dist b z = 0 := by linarith
  exact hzb (dist_eq_zero.mp this).symm

/-- If `x` and `y` lie in two different components of `Z \ {b}` neither of which contains the
root `r`, then their meet with respect to `r` is `b`. -/
private theorem meet_eq_of_separated (ht : RealTree.IsRealTree Z) (r b x y : Z)
    (_hx : x ≠ b) (_hy : y ≠ b)
    (hxr : x ∉ connectedComponentIn ({b}ᶜ) r)
    (hyr : y ∉ connectedComponentIn ({b}ᶜ) r)
    (hxy : x ∉ connectedComponentIn ({b}ᶜ) y) :
    meet r x y = b := by
  have hb_x : b ∈ RealTree.segment r x := by
    by_contra h
    exact hxr ((mem_component_iff ht r x b).mpr h)
  have hb_y : b ∈ RealTree.segment r y := by
    by_contra h
    exact hyr ((mem_component_iff ht r y b).mpr h)
  have hspec : RealTree.segment r x ∩ RealTree.segment r y = RealTree.segment r b := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzrb : z ∈ RealTree.segment r b
      · exact hzrb
      · have hzx : z ∈ RealTree.segment b x := by
          have hsplit := segment_split ht hb_x
          rw [hsplit] at hz
          exact hz.1.resolve_left hzrb
        have hzy : z ∈ RealTree.segment b y := by
          have hsplit := segment_split ht hb_y
          rw [hsplit] at hz
          exact hz.2.resolve_left hzrb
        have hzb : z ≠ b := by
          intro h
          apply hzrb
          rw [h]
          exact RealTree.right_mem_segment r b
        have hxcomp : x ∈ connectedComponentIn ({b}ᶜ) z :=
          mem_component_of_mem_segment_of_ne ht hzx hzb
        have hycomp : y ∈ connectedComponentIn ({b}ᶜ) z :=
          mem_component_of_mem_segment_of_ne ht hzy hzb
        exfalso
        apply hxy
        rw [← connectedComponentIn_eq hycomp]
        exact hxcomp
    · intro z hz
      exact ⟨segment_prefix ht hb_x hz, segment_prefix ht hb_y hz⟩
  exact (meet_unique ht hspec).symm

/-- Equality of components in a subspace is detected by membership in `connectedComponentIn`. -/
private theorem mk_eq_mk_of_connectedComponentIn_eq {α : Type*} [TopologicalSpace α] {F : Set α}
    {x y : α} (hx : x ∈ F) (hy : y ∈ F)
    (h : connectedComponentIn F x = connectedComponentIn F y) :
    ConnectedComponents.mk (⟨x, hx⟩ : F) = ConnectedComponents.mk (⟨y, hy⟩ : F) := by
  rw [ConnectedComponents.coe_eq_coe']
  have hx_mem : x ∈ connectedComponentIn F x := mem_connectedComponentIn hx
  rw [h] at hx_mem
  rw [connectedComponentIn_eq_image hy] at hx_mem
  obtain ⟨q, hq, hqx⟩ := hx_mem
  have hqeq : q = ⟨x, hx⟩ := Subtype.ext hqx
  rwa [hqeq] at hq

/-- Membership in `connectedComponentIn` gives equality of components in the subtype. -/
private theorem mk_eq_mk_of_mem_connectedComponentIn {α : Type*} [TopologicalSpace α] {F : Set α}
    {x y : α} (hx : x ∈ F) (hy : y ∈ F) (h : x ∈ connectedComponentIn F y) :
    ConnectedComponents.mk (⟨x, hx⟩ : F) = ConnectedComponents.mk (⟨y, hy⟩ : F) :=
  mk_eq_mk_of_connectedComponentIn_eq hx hy (connectedComponentIn_eq h).symm

/-- In a separable binary real tree, the set of branchpoints is countable. -/
theorem countable_branchpoints_of_denseRange (ht : RealTree.IsRealTree Z)
    (r : Z) {d : ℕ → Z} (hd : DenseRange d) :
    Countable {b : Z | IsBranchpoint b} := by
  classical
  -- Every component of `Z \ {b}` contains a point of the dense sequence.
  have hmem_component : ∀ (b x : Z) (hx : x ≠ b), ∃ i : ℕ, d i ∈ connectedComponentIn ({b}ᶜ) x := by
    intro b x hx
    have hpos : 0 < dist x b := dist_pos.mpr hx
    obtain ⟨i, hi⟩ := hd.exists_dist_lt x hpos
    refine ⟨i, ?_⟩
    rw [mem_component_iff ht x (d i) b]
    intro hbseg
    rw [RealTree.mem_segment_iff] at hbseg
    have hcomm : dist (d i) x = dist x (d i) := dist_comm _ _
    linarith [dist_nonneg (x := b) (y := d i)]
  have hsub : {b : Z | IsBranchpoint b} ⊆
      Set.range (fun q : ℕ × ℕ => meet r (d q.1) (d q.2)) := by
    intro b hb
    have hdeg : 3 ≤ ENat.card (ConnectedComponents ↥(({b}ᶜ : Set Z))) := hb
    have hcomponents : ∃ c1 c2 : ConnectedComponents ↥(({b}ᶜ : Set Z)),
        c1 ≠ c2 ∧ (b = r ∨ ∃ hrF : r ∈ ({b}ᶜ : Set Z),
          c1 ≠ ConnectedComponents.mk ⟨r, hrF⟩ ∧
            c2 ≠ ConnectedComponents.mk ⟨r, hrF⟩) := by
      by_cases hbr : b = r
      · have hne : Nonempty (ConnectedComponents ↥(({b}ᶜ : Set Z))) :=
          (ENat.card_pos_iff_nonempty (ConnectedComponents ↥(({b}ᶜ : Set Z)))).mp
            (lt_of_lt_of_le (by norm_num) hdeg)
        obtain ⟨c0⟩ := hne
        obtain ⟨c1, _, _⟩ := ENat.exists_ne_ne_of_three_le hdeg c0 c0
        obtain ⟨c2, _, hc21⟩ := ENat.exists_ne_ne_of_three_le hdeg c0 c1
        exact ⟨c1, c2, Ne.symm hc21, Or.inl hbr⟩
      · have hrF : r ∈ ({b}ᶜ : Set Z) := by simpa using (Ne.symm hbr : r ≠ b)
        let cr : ConnectedComponents ↥(({b}ᶜ : Set Z)) := ConnectedComponents.mk ⟨r, hrF⟩
        obtain ⟨c1, hc1r, _⟩ := ENat.exists_ne_ne_of_three_le hdeg cr cr
        obtain ⟨c2, hc2r, hc21⟩ := ENat.exists_ne_ne_of_three_le hdeg cr c1
        exact ⟨c1, c2, Ne.symm hc21, Or.inr ⟨hrF, hc1r, hc2r⟩⟩
    obtain ⟨c1, c2, hc12, hcr⟩ := hcomponents
    obtain ⟨p1, hp1⟩ := ConnectedComponents.surjective_coe c1
    obtain ⟨p2, hp2⟩ := ConnectedComponents.surjective_coe c2
    obtain ⟨i, hi⟩ := hmem_component b p1.1 p1.2
    obtain ⟨j, hj⟩ := hmem_component b p2.1 p2.2
    have hdi_ne : d i ≠ b := by
      have : d i ∈ ({b}ᶜ : Set Z) := connectedComponentIn_subset _ _ hi
      simpa using this
    have hdj_ne : d j ≠ b := by
      have : d j ∈ ({b}ᶜ : Set Z) := connectedComponentIn_subset _ _ hj
      simpa using this
    have hdi_r : d i ∉ connectedComponentIn ({b}ᶜ) r := by
      intro hmem
      by_cases hbr : b = r
      · rw [hbr] at hmem
        have hempty : connectedComponentIn (({r}ᶜ : Set Z)) r = ∅ :=
          connectedComponentIn_eq_empty (by simp)
        rw [hempty] at hmem
        exact hmem
      · rcases hcr with hbr' | ⟨hrF, hc1r, _⟩
        · exact hbr hbr'
        · have hCeq : connectedComponentIn ({b}ᶜ) p1.1 = connectedComponentIn ({b}ᶜ) r :=
            (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hmem).symm
          have hp1_mem : p1.1 ∈ connectedComponentIn ({b}ᶜ) r := by
            rw [← hCeq]
            exact mem_connectedComponentIn p1.2
          have hc : ConnectedComponents.mk p1 = ConnectedComponents.mk ⟨r, hrF⟩ :=
            mk_eq_mk_of_mem_connectedComponentIn p1.2 hrF hp1_mem
          exact hc1r (hp1.symm.trans hc)
    have hdj_r : d j ∉ connectedComponentIn ({b}ᶜ) r := by
      intro hmem
      by_cases hbr : b = r
      · rw [hbr] at hmem
        have hempty : connectedComponentIn (({r}ᶜ : Set Z)) r = ∅ :=
          connectedComponentIn_eq_empty (by simp)
        rw [hempty] at hmem
        exact hmem
      · rcases hcr with hbr' | ⟨hrF, _, hc2r⟩
        · exact hbr hbr'
        · have hCeq : connectedComponentIn ({b}ᶜ) p2.1 = connectedComponentIn ({b}ᶜ) r :=
            (connectedComponentIn_eq hj).trans (connectedComponentIn_eq hmem).symm
          have hp2_mem : p2.1 ∈ connectedComponentIn ({b}ᶜ) r := by
            rw [← hCeq]
            exact mem_connectedComponentIn p2.2
          have hc : ConnectedComponents.mk p2 = ConnectedComponents.mk ⟨r, hrF⟩ :=
            mk_eq_mk_of_mem_connectedComponentIn p2.2 hrF hp2_mem
          exact hc2r (hp2.symm.trans hc)
    have hdi_dj : d i ∉ connectedComponentIn ({b}ᶜ) (d j) := by
      intro hmem
      have hC : connectedComponentIn ({b}ᶜ) (d i) = connectedComponentIn ({b}ᶜ) (d j) :=
        (connectedComponentIn_eq hmem).symm
      have hC1 : connectedComponentIn ({b}ᶜ) (d i) = connectedComponentIn ({b}ᶜ) p1.1 :=
        (connectedComponentIn_eq hi).symm
      have hC2 : connectedComponentIn ({b}ᶜ) (d j) = connectedComponentIn ({b}ᶜ) p2.1 :=
        (connectedComponentIn_eq hj).symm
      have hcomp : ConnectedComponents.mk p1 = ConnectedComponents.mk p2 :=
        mk_eq_mk_of_connectedComponentIn_eq p1.2 p2.2 (hC1.symm.trans (hC.trans hC2))
      exact hc12 (hp1.symm.trans (hcomp.trans hp2))
    have hmeet : meet r (d i) (d j) = b :=
      meet_eq_of_separated ht r b (d i) (d j) hdi_ne hdj_ne hdi_r hdj_r hdi_dj
    exact ⟨(i, j), hmeet⟩
  exact (Set.countable_range _).mono hsub

/-- In a compact binary real tree, the set of branchpoints is countable. -/
theorem countable_branchpoints_of_compact (ht : RealTree.IsRealTree Z)
    (hcompact : IsCompact (univ : Set Z)) (r : Z) :
    Countable {b : Z | IsBranchpoint b} := by
  have : CompactSpace Z := isCompact_univ_iff.mp hcompact
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense Z
  have hDne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hmem : r ∈ closure D := by rw [hDdense.closure_eq]; exact mem_univ r
    rw [h, closure_empty] at hmem
    exact hmem
  obtain ⟨d, hd_range⟩ := hDcount.exists_eq_range hDne
  have hd : DenseRange d := by
    rw [DenseRange, ← hd_range]
    exact hDdense
  exact countable_branchpoints_of_denseRange ht r hd

/-- On a segment from the root, the genealogical order is the order by distance from the root. -/
private theorem isAncestor_of_mem_segment_of_mem_segment_of_dist_le (ht : RealTree.IsRealTree Z)
    {r ℓ u v : Z} (hu : u ∈ RealTree.segment r ℓ) (hv : v ∈ RealTree.segment r ℓ)
    (hdist : dist r u ≤ dist r v) : IsAncestor r u v := by
  rcases isAncestor_total_of_ancestor ht hu hv with huv | hvu
  · exact huv
  · have hvu' : dist r v + dist v u = dist r u := by
      simpa [IsAncestor, RealTree.mem_segment_iff] using hvu
    have : dist v u = 0 := by linarith [dist_nonneg (x := v) (y := u)]
    have hvu_eq : v = u := dist_eq_zero.mp this
    rw [hvu_eq]
    exact isAncestor_refl r u

end Branchpoints

/-! ## The clock integral -/

section Clock

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The integrand `z ↦ ν(𝒞_z)⁻¹` of the clock. -/
private noncomputable def clockIntegrand (r : Z) (ν : Measure Z) (z : Z) : ℝ≥0∞ :=
  (ν (descendants r z))⁻¹

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- In a metric space, the metric interval from a point to itself is a singleton. -/
private theorem segment_self (z : Z) : RealTree.segment z z = {z} := by
  ext w
  rw [RealTree.mem_segment_iff]
  constructor
  · intro h
    rw [dist_self] at h
    have hcomm : dist w z = dist z w := dist_comm w z
    have h1 : dist w z = 0 := by linarith [dist_nonneg (x := z) (y := w)]
    exact dist_eq_zero.mp h1
  · intro h
    rw [mem_singleton_iff] at h
    rw [h]
    simp

/-- The length measure of a singleton vanishes. -/
private theorem lengthMeasure_singleton (ht : RealTree.IsRealTree Z) (z : Z) :
    RealTree.lengthMeasure Z ({z} : Set Z) = 0 := by
  have h4 : RealTree.FourPoint Z := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  rw [← segment_self z]
  rw [RealTree.lengthMeasure_segment h4 (ht z z).1]
  simp


/-- On a segment, the length measure is the image of one-dimensional Lebesgue measure under a
geodesic parametrization. -/
theorem lengthMeasure_segment_apply (ht : RealTree.IsRealTree Z) {a b : Z}
    {γ : ℝ → Z} (hγ : RealTree.IsSegment a b γ) {S : Set Z} (hS : MeasurableSet S) :
    RealTree.lengthMeasure Z (S ∩ RealTree.segment a b) =
      volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) (dist a b) ∧ γ t ∈ S} := by
  classical
  have h4 : RealTree.FourPoint Z := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  let L : ℝ := dist a b
  let f : ↥(Set.Icc (0 : ℝ) L) → Z := fun t => γ t.1
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro s t
    simpa only [f, Subtype.dist_eq, Real.dist_eq, L] using
      hγ.2.2 s.1 s.2 t.1 t.2
  have hf_image : ∀ A : Set ↥(Set.Icc (0 : ℝ) L),
      μH[1] (f '' A) = volume (((↑) : ↥(Set.Icc (0 : ℝ) L) → ℝ) '' A) := by
    intro A
    rw [hf.hausdorffMeasure_image (Or.inl zero_le_one) A, ← hausdorffMeasure_real]
    exact (isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) A).symm
  let A : Set ↥(Set.Icc (0 : ℝ) L) := {t | γ t.1 ∈ S ∧ 0 < t.1 ∧ t.1 < L}
  have hA_image : f '' A = S ∩ RealTree.openSegment a b := by
    ext z
    constructor
    · rintro ⟨t, ⟨htS, ht0, htL⟩, rfl⟩
      refine ⟨htS, ?_⟩
      have htIcc : t.1 ∈ Set.Icc (0 : ℝ) L := t.2
      rw [RealTree.mem_openSegment_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [RealTree.segment_eq_image h4 hγ]
        exact ⟨t.1, htIcc, rfl⟩
      · intro h
        change γ t.1 = a at h
        have hdist : dist a (γ t.1) = t.1 := hγ.dist_left htIcc
        rw [h] at hdist
        simp at hdist
        linarith
      · intro h
        change γ t.1 = b at h
        have hdist : dist (γ t.1) b = dist a b - t.1 := hγ.dist_right htIcc
        rw [h] at hdist
        simp at hdist
        dsimp [L] at htL
        linarith
    · rintro ⟨hzS, hzopen⟩
      rw [RealTree.mem_openSegment_iff] at hzopen
      have hz_seg : z ∈ RealTree.segment a b := hzopen.1
      have hza : z ≠ a := hzopen.2.1
      have hzb : z ≠ b := hzopen.2.2
      have hdist_mem : dist a z ∈ Set.Icc (0 : ℝ) L := by
        rw [RealTree.mem_segment_iff] at hz_seg
        exact ⟨dist_nonneg, by dsimp [L]; linarith [dist_nonneg (x := z) (y := b)]⟩
      have hz_eq : γ (dist a z) = z := by
        have hsum : dist a z + dist z b = dist a b := by
          rw [RealTree.mem_segment_iff] at hz_seg; exact hz_seg
        exact RealTree.eq_of_dist_add_dist h4 hγ hsum
      refine ⟨⟨dist a z, hdist_mem⟩, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [hz_eq]; exact hzS
        · exact dist_pos.mpr (Ne.symm hza)
        · have hsum : dist a z + dist z b = L := by
            rw [RealTree.mem_segment_iff] at hz_seg; exact hz_seg
          have hpos : 0 < dist z b := dist_pos.mpr hzb
          dsimp [L] at hsum ⊢
          linarith
      · exact hz_eq
  have hA_val : (((↑) : ↥(Set.Icc (0 : ℝ) L) → ℝ) '' A) =
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ 0 < t ∧ t < L ∧ γ t ∈ S} := by
    ext t
    constructor
    · rintro ⟨s, ⟨hsS, hs0, hsL⟩, rfl⟩
      exact ⟨s.2, hs0, hsL, hsS⟩
    · rintro ⟨htIcc, ht0, htL, htS⟩
      exact ⟨⟨t, htIcc⟩, ⟨htS, ht0, htL⟩, rfl⟩
  have hvol_eq : volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ 0 < t ∧ t < L ∧ γ t ∈ S} =
      volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ γ t ∈ S} := by
    have hsub : {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ 0 < t ∧ t < L ∧ γ t ∈ S} ⊆
        {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ γ t ∈ S} := by
      intro t ht; exact ⟨ht.1, ht.2.2.2⟩
    have hnull : volume ({t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ γ t ∈ S} \
        {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ 0 < t ∧ t < L ∧ γ t ∈ S}) = 0 := by
      have hdiff : ({t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ γ t ∈ S} \
          {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ 0 < t ∧ t < L ∧ γ t ∈ S}) ⊆ {0, L} := by
        intro t ht
        rcases ht with ⟨⟨htIcc, htS⟩, hnot⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra h
        push Not at h
        exact hnot ⟨htIcc, lt_of_le_of_ne htIcc.1 (Ne.symm h.1),
          lt_of_le_of_ne htIcc.2 h.2, htS⟩
      exact measure_mono_null hdiff (by
        rw [Set.insert_eq]
        exact measure_union_null (measure_singleton 0) (measure_singleton L))
    exact measure_eq_measure_of_null_sdiff hsub hnull
  have hlen : RealTree.lengthMeasure Z (S ∩ RealTree.segment a b) =
      μH[1] (S ∩ RealTree.openSegment a b) := by
    rw [RealTree.lengthMeasure_apply (hS.inter (RealTree.measurableSet_segment a b))]
    have hsub : S ∩ RealTree.openSegment a b ⊆
        (S ∩ RealTree.segment a b) ∩ RealTree.skeleton Z := by
      intro z ⟨hzS, hzopen⟩
      rw [RealTree.mem_openSegment_iff] at hzopen
      refine ⟨⟨hzS, hzopen.1⟩, ?_⟩
      rw [RealTree.mem_skeleton_iff]
      intro hleaf
      rcases hleaf a b hzopen.1 with h | h
      · exact hzopen.2.1 h
      · exact hzopen.2.2 h
    have hdiff : ((S ∩ RealTree.segment a b) ∩ RealTree.skeleton Z) \
        (S ∩ RealTree.openSegment a b) ⊆ {a, b} := by
      intro z hz
      rcases hz with ⟨⟨⟨hzS, hzseg⟩, _⟩, hnot⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra h
      push Not at h
      exact hnot ⟨hzS, (RealTree.mem_openSegment_iff).mpr ⟨hzseg, h.1, h.2⟩⟩
    have hpair : μH[1] ({a, b} : Set Z) = 0 := by
      let : NullSingletonClass (μH[1] : Measure Z) :=
        MeasureTheory.Measure.nullSingletonClass_hausdorff Z zero_lt_one
      rw [Set.insert_eq]
      exact measure_union_null (measure_singleton a) (measure_singleton b)
    exact (measure_eq_measure_of_null_sdiff hsub (measure_mono_null hdiff hpair)).symm
  calc
    RealTree.lengthMeasure Z (S ∩ RealTree.segment a b)
        = μH[1] (S ∩ RealTree.openSegment a b) := hlen
    _ = μH[1] (f '' A) := by rw [hA_image]
    _ = volume (((↑) : ↥(Set.Icc (0 : ℝ) L) → ℝ) '' A) := hf_image A
    _ = volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ 0 < t ∧ t < L ∧ γ t ∈ S} := by rw [hA_val]
    _ = volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) L ∧ γ t ∈ S} := hvol_eq

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- The intersection of `⟦r, y⟧` and `⟦y, x⟧`, for `y ∈ ⟦r, x⟧`, is `{y}`. -/
private theorem inter_segment_left_segment_eq_singleton (ht : RealTree.IsRealTree Z) {r x y : Z}
    (hyx : y ∈ RealTree.segment r x) :
    RealTree.segment r y ∩ RealTree.segment y x = {y} := by
  apply Subset.antisymm
  · intro w hw
    rw [mem_singleton_iff]
    have hwy : w ∈ RealTree.segment r y := hw.1
    have hwx : w ∈ RealTree.segment y x := hw.2
    have hw_rx : w ∈ RealTree.segment r x := segment_prefix ht hyx hwy
    rw [RealTree.mem_segment_iff] at hwy hwx hw_rx hyx
    have hcomm : dist w y = dist y w := dist_comm w y
    have : dist w y = 0 := by linarith
    exact dist_eq_zero.mp this
  · intro w hw
    rw [mem_singleton_iff] at hw
    rw [hw]
    exact ⟨RealTree.right_mem_segment r y, RealTree.left_mem_segment y x⟩

/-- The clock is bounded above on a segment by the reciprocal of the cone mass at its endpoint. -/
private theorem clock_le_inv_mul_dist_of_mem_segment (ht : RealTree.IsRealTree Z) {r x z : Z}
    (hz : z ∈ RealTree.segment r x) (ν : Measure Z) :
    clock r ν z ≤ (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist r z) := by
  have h4 : RealTree.FourPoint Z := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  rw [clock]
  have hbound : ∀ w ∈ RealTree.segment r z,
      (ν (descendants r w))⁻¹ ≤ (ν (descendants r x))⁻¹ := by
    intro w hw
    have hw' : w ∈ RealTree.segment r x := segment_prefix ht hz hw
    have hsub : descendants r x ⊆ descendants r w := fun u hu => isAncestor_trans ht hw' hu
    exact ENNReal.inv_le_inv' (measure_mono hsub)
  have hae : ∀ᵐ w ∂((RealTree.lengthMeasure Z).restrict (RealTree.segment r z)),
      (ν (descendants r w))⁻¹ ≤ (ν (descendants r x))⁻¹ := by
    filter_upwards [ae_restrict_mem (RealTree.measurableSet_segment r z)] with w hw
    exact hbound w hw
  calc
    ∫⁻ w in RealTree.segment r z, (ν (descendants r w))⁻¹ ∂(RealTree.lengthMeasure Z)
        ≤ ∫⁻ _ in RealTree.segment r z, (ν (descendants r x))⁻¹
            ∂(RealTree.lengthMeasure Z) := lintegral_mono_ae hae
    _ = (ν (descendants r x))⁻¹ * RealTree.lengthMeasure Z (RealTree.segment r z) := by
          rw [setLIntegral_const]
    _ = (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist r z) := by
          rw [RealTree.lengthMeasure_segment h4 (ht r z).1]

/-- For every point `x`, the clock is bounded by `d(ρ, x) / ν(𝒞_x)`. -/
theorem clock_le_div_mass (ht : RealTree.IsRealTree Z) (r x : Z) (ν : Measure Z) :
    clock r ν x ≤ ENNReal.ofReal (dist r x) / ν (descendants r x) := by
  have h := clock_le_inv_mul_dist_of_mem_segment ht (RealTree.right_mem_segment r x) ν
  simpa [div_eq_mul_inv, mul_comm] using h

/-- On a segment ending at a point of positive cone mass, the clock is finite. -/
private theorem clock_lt_top_of_mem_segment (ht : RealTree.IsRealTree Z) {r x z : Z}
    (hz : z ∈ RealTree.segment r x) (ν : Measure Z) (hposx : 0 < ν (descendants r x)) :
    clock r ν z < ⊤ := by
  have hle := clock_le_inv_mul_dist_of_mem_segment ht hz ν
  have hinv_lt : (ν (descendants r x))⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hposx
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hinv_lt ENNReal.ofReal_lt_top)

/-- Splitting the clock at an intermediate ancestor. -/
private theorem clock_eq_add_lintegral_openSegment (ht : RealTree.IsRealTree Z) {r x y : Z}
    (hyx : IsAncestor r y x) (ν : Measure Z) :
    clock r ν x =
      clock r ν y +
        ∫⁻ z in RealTree.openSegment y x, clockIntegrand r ν z ∂(RealTree.lengthMeasure Z) := by
  by_cases hy_eq : y = x
  · rw [hy_eq]
    have hempty : RealTree.openSegment x x = ∅ := by
      simp [RealTree.openSegment, segment_self]
    simp [clock, clockIntegrand, hempty]
  · have hsplit1 : RealTree.segment r x =
        RealTree.segment r y ∪ (RealTree.segment y x \ {y}) := by
      rw [segment_split ht hyx]
      ext z
      constructor
      · intro hz
        rcases hz with hz | hz
        · exact Or.inl hz
        · by_cases hzy : z = y
          · exact Or.inl (by rw [hzy]; exact RealTree.right_mem_segment r y)
          · exact Or.inr ⟨hz, hzy⟩
      · rintro (hz | ⟨hz, _⟩)
        · exact Or.inl hz
        · exact Or.inr hz
    have hdisj1 : Disjoint (RealTree.segment r y) (RealTree.segment y x \ {y}) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hmem : z ∈ RealTree.segment r y ∩ RealTree.segment y x := ⟨hz1, hz2.1⟩
      rw [inter_segment_left_segment_eq_singleton ht hyx] at hmem
      exact hz2.2 (by simpa using hmem)
    have hsplit2 : RealTree.segment y x \ {y} = RealTree.openSegment y x ∪ {x} := by
      ext z
      simp only [RealTree.openSegment, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_union, not_or]
      constructor
      · rintro ⟨hz, hzy⟩
        by_cases hzx : z = x
        · exact Or.inr hzx
        · exact Or.inl ⟨hz, hzy, hzx⟩
      · rintro (⟨hz, hzy, _⟩ | hzx)
        · exact ⟨hz, hzy⟩
        · rw [hzx]
          exact ⟨RealTree.right_mem_segment y x, fun hxy => hy_eq hxy.symm⟩
    have hmeas_sing : MeasurableSet ({x} : Set Z) := measurableSet_singleton x
    have hdisj2 : Disjoint (RealTree.openSegment y x) ({x} : Set Z) := by
      rw [Set.disjoint_singleton_right]
      simp [RealTree.openSegment]
    have hzero_x : ∫⁻ z in ({x} : Set Z), clockIntegrand r ν z
        ∂(RealTree.lengthMeasure Z) = 0 :=
      setLIntegral_measure_zero _ _ (lengthMeasure_singleton ht x)
    have hcl : clock r ν x = ∫⁻ z in RealTree.segment r x, clockIntegrand r ν z
        ∂(RealTree.lengthMeasure Z) := rfl
    rw [hcl, hsplit1,
      lintegral_union ((RealTree.measurableSet_segment y x).diff (measurableSet_singleton y)) hdisj1]
    rw [hsplit2, lintegral_union hmeas_sing hdisj2, hzero_x, add_zero]
    rfl

/-- The clock is strictly increasing along the genealogical order on a segment ending at a point
of positive cone mass. -/
theorem clock_lt_of_strictAncestor (ht : RealTree.IsRealTree Z) (r x : Z) (ν : Measure Z)
    [IsFiniteMeasure ν] (hposx : 0 < ν (descendants r x))
    {y y' : Z} (hy' : IsAncestor r y' x) (hyy' : IsStrictAncestor r y y') :
    clock r ν y < clock r ν y' := by
  have h4 : RealTree.FourPoint Z := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  have hyx : y ∈ RealTree.segment r x := segment_prefix ht hy' hyy'.1
  have hfin_y : clock r ν y < ⊤ := clock_lt_top_of_mem_segment ht hyx ν hposx
  have hsplit := clock_eq_add_lintegral_openSegment ht hyy'.1 ν
  have hpos_int : 0 < ∫⁻ z in RealTree.openSegment y y',
      clockIntegrand r ν z ∂(RealTree.lengthMeasure Z) := by
    set c : ℝ≥0∞ := (ν univ)⁻¹ with hc
    have hc_pos : 0 < c := ENNReal.inv_pos.mpr (measure_ne_top ν univ)
    have hbound : ∀ z, c ≤ clockIntegrand r ν z := by
      intro z
      rw [clockIntegrand, hc]
      exact ENNReal.inv_le_inv' (measure_mono (subset_univ _))
    calc
      0 < c * RealTree.lengthMeasure Z (RealTree.openSegment y y') := by
        rw [RealTree.lengthMeasure_openSegment h4 (ht y y').1]
        exact ENNReal.mul_pos_iff.mpr ⟨hc_pos, ENNReal.ofReal_pos.mpr (dist_pos.mpr hyy'.2)⟩
      _ = ∫⁻ _ in RealTree.openSegment y y', c ∂(RealTree.lengthMeasure Z) := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ z in RealTree.openSegment y y', clockIntegrand r ν z
            ∂(RealTree.lengthMeasure Z) := by
        exact lintegral_mono fun z => hbound z
  rw [hsplit]
  exact ENNReal.lt_add_right hfin_y.ne (ne_of_gt hpos_int)

/-- The real-valued clock has a one-sided Lipschitz bound along an ancestral segment. -/
private theorem clock_toReal_sub_le_of_isAncestor (ht : RealTree.IsRealTree Z) (r x : Z)
    (ν : Measure Z) [IsFiniteMeasure ν] (hposx : 0 < ν (descendants r x))
    {y y0 : Z} (hy : IsAncestor r y x) (hy0 : IsAncestor r y0 x) (hyy0 : IsAncestor r y y0) :
    (clock r ν y0).toReal - (clock r ν y).toReal ≤
      ((ν (descendants r x))⁻¹).toReal * dist y y0 := by
  have h4 : RealTree.FourPoint Z := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  have hsplit := clock_eq_add_lintegral_openSegment ht hyy0 ν
  set J : ℝ≥0∞ := ∫⁻ z in RealTree.openSegment y y0, clockIntegrand r ν z
    ∂(RealTree.lengthMeasure Z) with hJ_def
  have hJ_le : J ≤ (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist y y0) := by
    rw [hJ_def]
    change ∫⁻ z in RealTree.openSegment y y0, (ν (descendants r z))⁻¹
      ∂(RealTree.lengthMeasure Z) ≤ (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist y y0)
    have hbound : ∀ z ∈ RealTree.openSegment y y0,
        (ν (descendants r z))⁻¹ ≤ (ν (descendants r x))⁻¹ := by
      intro z hz
      have hz_rx : z ∈ RealTree.segment r x :=
        segment_prefix ht hy0 (segment_suffix ht hyy0 (RealTree.mem_openSegment_iff.mp hz).1)
      have hsub : descendants r x ⊆ descendants r z := fun u hu => isAncestor_trans ht hz_rx hu
      exact ENNReal.inv_le_inv' (measure_mono hsub)
    have hae : ∀ᵐ z ∂((RealTree.lengthMeasure Z).restrict (RealTree.openSegment y y0)),
        (ν (descendants r z))⁻¹ ≤ (ν (descendants r x))⁻¹ := by
      filter_upwards [ae_restrict_mem (RealTree.measurableSet_openSegment y y0)] with z hz
      exact hbound z hz
    calc
      ∫⁻ z in RealTree.openSegment y y0, (ν (descendants r z))⁻¹
          ∂(RealTree.lengthMeasure Z)
          ≤ ∫⁻ _ in RealTree.openSegment y y0, (ν (descendants r x))⁻¹
              ∂(RealTree.lengthMeasure Z) := lintegral_mono_ae hae
      _ = (ν (descendants r x))⁻¹ * RealTree.lengthMeasure Z (RealTree.openSegment y y0) := by
            rw [setLIntegral_const]
      _ = (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist y y0) := by
            rw [RealTree.lengthMeasure_openSegment h4 (ht y y0).1]
  have hfin_J : J < ⊤ := by
    have hinv_lt : (ν (descendants r x))⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hposx
    exact lt_of_le_of_lt hJ_le (ENNReal.mul_lt_top hinv_lt ENNReal.ofReal_lt_top)
  have hfin_y : clock r ν y < ⊤ := clock_lt_top_of_mem_segment ht hy ν hposx
  have hreal : (clock r ν y0).toReal = (clock r ν y).toReal + J.toReal := by
    rw [hsplit, ENNReal.toReal_add hfin_y.ne hfin_J.ne]
  have hJ_toReal_le : J.toReal ≤ ((ν (descendants r x))⁻¹).toReal * dist y y0 := by
    have hfin_mul : (ν (descendants r x))⁻¹ * ENNReal.ofReal (dist y y0) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hposx) ENNReal.ofReal_lt_top
    calc
      J.toReal ≤ ((ν (descendants r x))⁻¹ * ENNReal.ofReal (dist y y0)).toReal :=
        ENNReal.toReal_mono hfin_mul.ne hJ_le
      _ = ((ν (descendants r x))⁻¹).toReal * dist y y0 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg]
  linarith

/-- The real-valued clock `y ↦ (τ_y).toReal` is continuous on a segment ending at a point of
positive cone mass. -/
theorem continuousOn_clock_toReal_segment (ht : RealTree.IsRealTree Z) (r x : Z) (ν : Measure Z)
    [IsFiniteMeasure ν] (hposx : 0 < ν (descendants r x)) :
    ContinuousOn (fun y => (clock r ν y).toReal) (RealTree.segment r x) := by
  rw [Metric.continuousOn_iff]
  intro y0 hy0 ε hε
  let c : ℝ := ((ν (descendants r x))⁻¹).toReal
  have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (c + 1)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
  have hbound : |(clock r ν y).toReal - (clock r ν y0).toReal| ≤ c * dist y y0 := by
    rcases isAncestor_total_of_ancestor ht hy hy0 with hyy0 | hy0y
    · have hle : clock r ν y ≤ clock r ν y0 := by
        rw [clock_eq_add_lintegral_openSegment ht hyy0 ν]
        exact le_self_add
      have hfin' : clock r ν y0 < ⊤ := clock_lt_top_of_mem_segment ht hy0 ν hposx
      have hnonneg : 0 ≤ (clock r ν y0).toReal - (clock r ν y).toReal :=
        sub_nonneg.mpr (ENNReal.toReal_mono hfin'.ne hle)
      have h := clock_toReal_sub_le_of_isAncestor ht r x ν hposx hy hy0 hyy0
      calc
        |(clock r ν y).toReal - (clock r ν y0).toReal|
            = |(clock r ν y0).toReal - (clock r ν y).toReal| := abs_sub_comm _ _
        _ = (clock r ν y0).toReal - (clock r ν y).toReal := abs_of_nonneg hnonneg
        _ ≤ c * dist y y0 := h
    · have hle : clock r ν y0 ≤ clock r ν y := by
        rw [clock_eq_add_lintegral_openSegment ht hy0y ν]
        exact le_self_add
      have hfin' : clock r ν y < ⊤ := clock_lt_top_of_mem_segment ht hy ν hposx
      have hnonneg : 0 ≤ (clock r ν y).toReal - (clock r ν y0).toReal :=
        sub_nonneg.mpr (ENNReal.toReal_mono hfin'.ne hle)
      have h := clock_toReal_sub_le_of_isAncestor ht r x ν hposx hy0 hy hy0y
      calc
        |(clock r ν y).toReal - (clock r ν y0).toReal|
            = (clock r ν y).toReal - (clock r ν y0).toReal := abs_of_nonneg hnonneg
        _ ≤ c * dist y0 y := h
        _ = c * dist y y0 := by rw [dist_comm]
  have hdist_lt : c * dist y y0 < ε := by
    have h1 : dist y y0 < δ := hdist
    calc
      c * dist y y0 ≤ c * δ := mul_le_mul_of_nonneg_left (le_of_lt h1) hc_nonneg
      _ = c * (ε / (c + 1)) := rfl
      _ < (c + 1) * (ε / (c + 1)) := by
        apply mul_lt_mul_of_pos_right
        · linarith
        · positivity
      _ = ε := by
        exact mul_div_cancel₀ ε (by positivity : c + 1 ≠ 0)
  simpa [Real.dist_eq] using lt_of_le_of_lt hbound hdist_lt

/-- The clock is continuous on a segment ending at a point of positive cone mass. -/
theorem continuousOn_clock_segment (ht : RealTree.IsRealTree Z) (r x : Z) (ν : Measure Z)
    [IsFiniteMeasure ν] (hposx : 0 < ν (descendants r x)) :
    ContinuousOn (clock r ν) (RealTree.segment r x) := by
  intro y0 hy0
  have hfin : ∀ y ∈ RealTree.segment r x, clock r ν y ≠ ⊤ :=
    fun y hy => (clock_lt_top_of_mem_segment ht hy ν hposx).ne
  have hcont_real := continuousOn_clock_toReal_segment ht r x ν hposx
  have hcont_at : ContinuousWithinAt (fun y => (clock r ν y).toReal)
      (RealTree.segment r x) y0 := hcont_real y0 hy0
  have hcomp : Tendsto (fun y => ENNReal.ofReal ((clock r ν y).toReal))
      (𝓝[RealTree.segment r x] y0) (𝓝 (ENNReal.ofReal ((clock r ν y0).toReal))) :=
    ENNReal.tendsto_ofReal hcont_at
  rw [ENNReal.ofReal_toReal (hfin y0 hy0)] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ENNReal.ofReal_toReal (hfin y hy)

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- A point `z` on a segment with `x` between `r` and `z` has `x` on its segment to `r`. -/
private theorem left_mem_segment_of_mem_segment_left (ht : RealTree.IsRealTree Z) {r x y z : Z}
    (hx : x ∈ RealTree.segment r y) (hz : z ∈ RealTree.segment x y) :
    x ∈ RealTree.segment r z := by
  rw [RealTree.mem_segment_iff] at hx hz ⊢
  have hzy : z ∈ RealTree.segment r y := segment_suffix ht hx hz
  rw [RealTree.mem_segment_iff] at hzy
  linarith

/-- A non-leaf with a finite clock has a descendant cone of positive mass. This uses only the
real-tree axioms, nontriviality of the carrier, and finiteness of the clock at non-leaves. -/
theorem descendants_mass_pos_of_finite_clock (ht : RealTree.IsRealTree Z) [Nontrivial Z]
    (r : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hfinite : ∀ z, ¬ RealTree.IsLeaf z → clock r ν z ≠ ⊤)
    {x : Z} (hx : ¬ RealTree.IsLeaf x) :
    0 < ν (descendants r x) := by
  classical
  by_contra hnotpos
  have hzero : ν (descendants r x) = 0 := le_antisymm (le_of_not_gt hnotpos) (zero_le : (0 : ℝ≥0∞) ≤ ν (descendants r x))
  by_cases hxr : x = r
  · rw [hxr, descendants_root, measure_univ] at hzero
    exact one_ne_zero hzero
  · have h4 : RealTree.FourPoint Z := RootedSampledReconstruction.fourPoint_of_isRealTree ht
    have hdeg_ne_one : RealTree.degree x ≠ 1 := fun h =>
      hx ((isLeaf_iff_degree_eq_one ht x).mpr h)
    have hrF : r ∈ ({x}ᶜ : Set Z) := by simpa using (Ne.symm hxr : r ≠ x)
    have hcard_one_le : 1 ≤ RealTree.degree x := by
      rw [RealTree.degree]
      exact (ENat.one_le_card_iff_nonempty _).mpr ⟨ConnectedComponents.mk ⟨r, hrF⟩⟩
    have hdeg_gt_one : (1 : ℕ∞) < RealTree.degree x := by
      rcases lt_or_ge (RealTree.degree x) 1 with hlt | hge
      · exact (hcard_one_le.not_gt hlt).elim
      · exact lt_of_le_of_ne hge (Ne.symm hdeg_ne_one)
    have hnt : Nontrivial (ConnectedComponents ↥(({x}ᶜ : Set Z))) :=
      (ENat.one_lt_card_iff_nontrivial (ConnectedComponents ↥(({x}ᶜ : Set Z)))).mp hdeg_gt_one
    obtain ⟨c1, c2, hc12⟩ := hnt.exists_pair_ne
    let cr : ConnectedComponents ↥(({x}ᶜ : Set Z)) := ConnectedComponents.mk ⟨r, hrF⟩
    let c : ConnectedComponents ↥(({x}ᶜ : Set Z)) := if c1 = cr then c2 else c1
    have hc_ne : c ≠ cr := by
      by_cases h1 : c1 = cr
      · have h2 : c2 ≠ cr := by
          intro h2
          exact hc12 (h1.trans h2.symm)
        simpa [c, h1] using h2
      · simp [c, h1]
    obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe c
    have hpmem : p.1 ∉ connectedComponentIn ({x}ᶜ) r := by
      intro hmem
      have hc_eq : ConnectedComponents.mk p = cr :=
        mk_eq_mk_of_mem_connectedComponentIn p.2 hrF hmem
      exact hc_ne (hp.symm.trans hc_eq)
    have hx_ry : x ∈ RealTree.segment r p.1 := by
      by_contra h
      exact hpmem ((mem_component_iff ht r p.1 x).mpr h)
    have hpx_ne : p.1 ≠ x := p.2
    obtain ⟨γ, hγ⟩ := (ht x p.1).1
    have hdist_pos : 0 < dist x p.1 := dist_pos.mpr (Ne.symm hpx_ne)
    let t : ℝ := dist x p.1 / 2
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_le : t ≤ dist x p.1 := by dsimp [t]; linarith
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (dist x p.1) := ⟨le_of_lt ht_pos, ht_le⟩
    let z := γ t
    have hz_seg : z ∈ RealTree.segment x p.1 := by
      rw [RealTree.segment_eq_image h4 hγ]
      exact ⟨t, ht_mem, rfl⟩
    have hz_ne_x : z ≠ x := by
      intro h
      change γ t = x at h
      have hdist : dist x (γ t) = t := hγ.dist_left ht_mem
      rw [h] at hdist
      simp at hdist
      linarith
    have hz_ne_y : z ≠ p.1 := by
      intro h
      change γ t = p.1 at h
      have hdist : dist (γ t) p.1 = dist x p.1 - t := hγ.dist_right ht_mem
      rw [h] at hdist
      simp at hdist
      dsimp [t] at hdist
      linarith
    have hz_nonleaf : ¬ RealTree.IsLeaf z := by
      intro hleaf
      rcases hleaf x p.1 hz_seg with h | h
      · exact hz_ne_x h
      · exact hz_ne_y h
    have hx_rz : x ∈ RealTree.segment r z :=
      left_mem_segment_of_mem_segment_left ht hx_ry hz_seg
    have htop : clock r ν z = ⊤ := by
      rw [clock]
      have hsub : RealTree.openSegment x z ⊆ RealTree.segment r z := by
        intro w hw
        exact segment_suffix ht hx_rz (RealTree.mem_openSegment_iff.mp hw).1
      have hle : ∫⁻ w in RealTree.openSegment x z, (ν (descendants r w))⁻¹
            ∂(RealTree.lengthMeasure Z) ≤
          ∫⁻ w in RealTree.segment r z, (ν (descendants r w))⁻¹
            ∂(RealTree.lengthMeasure Z) :=
        lintegral_mono_set hsub
      have hcongr : Set.EqOn (fun w => (ν (descendants r w))⁻¹) (fun _ => (⊤ : ℝ≥0∞))
          (RealTree.openSegment x z) := by
        intro w hw
        have hw_seg : w ∈ RealTree.segment x z := (RealTree.mem_openSegment_iff.mp hw).1
        have hx_rw : x ∈ RealTree.segment r w :=
          left_mem_segment_of_mem_segment_left ht hx_rz hw_seg
        have hsub' : descendants r w ⊆ descendants r x := by
          intro u hu
          exact isAncestor_trans ht hx_rw hu
        have hwzero : ν (descendants r w) = 0 := measure_mono_null hsub' hzero
        show (ν (descendants r w))⁻¹ = (⊤ : ℝ≥0∞)
        rw [hwzero]
        simp
      have hinf : ∫⁻ w in RealTree.openSegment x z, (⊤ : ℝ≥0∞)
            ∂(RealTree.lengthMeasure Z) = ⊤ := by
        rw [setLIntegral_const, RealTree.lengthMeasure_openSegment h4 (ht x z).1]
        have hpos : 0 < dist x z := dist_pos.mpr hz_ne_x.symm
        rw [ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))]
      have hdom : ∫⁻ w in RealTree.openSegment x z, (ν (descendants r w))⁻¹
            ∂(RealTree.lengthMeasure Z) = ⊤ := by
        rw [setLIntegral_congr_fun (RealTree.measurableSet_openSegment x z) hcongr, hinf]
      have hge_top : (⊤ : ℝ≥0∞) ≤
          ∫⁻ w in RealTree.segment r z, (ν (descendants r w))⁻¹
            ∂(RealTree.lengthMeasure Z) := by
        rw [← hdom]
        exact hle
      exact top_le_iff.mp hge_top
    exact hfinite z hz_nonleaf htop

/-- The descendant mass tends to `0` at a non-root leaf `ℓ` at which `ν` is atomless. -/
theorem tendsto_descendants_mass_of_isLeaf (ht : RealTree.IsRealTree Z) (r : Z) (ν : Measure Z)
    [IsFiniteMeasure ν] {ℓ : Z} (hℓ : RealTree.IsLeaf ℓ) (hℓr : ℓ ≠ r)
    (hνℓ : ν {ℓ} = 0) :
    Tendsto (fun x => ν (descendants r x)) (𝓝 ℓ) (𝓝 0) := by
  classical
  rw [tendsto_nhds_iff_seq_tendsto]
  intro x hx
  have h4 : RealTree.FourPoint Z := RootedSampledReconstruction.fourPoint_of_isRealTree ht
  have hx_dist : Tendsto (fun k => dist (x k) ℓ) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  let y : ℕ → Z := fun k => meet r (x k) ℓ
  have hy_seg : ∀ k, y k ∈ RealTree.segment r ℓ := fun k => meet_mem_right ht r (x k) ℓ
  have hy_dist : ∀ k, dist (y k) ℓ ≤ dist (x k) ℓ := by
    intro k
    have hmem : y k ∈ RealTree.segment (x k) ℓ := meet_mem_segment_xy ht r (x k) ℓ
    rw [RealTree.mem_segment_iff] at hmem
    linarith [dist_nonneg (x := x k) (y := y k)]
  have hy_tendsto : Tendsto y atTop (𝓝 ℓ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k => dist_nonneg) hy_dist hx_dist
  have hy_lim : Tendsto (fun k => dist r (y k)) atTop (𝓝 (dist r ℓ)) :=
    ((continuous_const.dist continuous_id).tendsto ℓ).comp hy_tendsto
  obtain ⟨γ, hγ⟩ := (ht r ℓ).1
  let a : ℕ → ℝ := fun n => sInf {t : ℝ | ∃ k : ℕ, n ≤ k ∧ t = dist r (y k)}
  have ha_le_y : ∀ n, a n ≤ dist r (y n) := fun n =>
    csInf_le ⟨0, by rintro t ⟨k, hk, rfl⟩; exact dist_nonneg⟩ ⟨n, le_rfl, rfl⟩
  have ha_mem : ∀ n, a n ∈ Set.Icc (0 : ℝ) (dist r ℓ) := by
    intro n
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ sInf {t : ℝ | ∃ k : ℕ, n ≤ k ∧ t = dist r (y k)}
      apply le_csInf (s := {t : ℝ | ∃ k : ℕ, n ≤ k ∧ t = dist r (y k)}) ⟨dist r (y n), ⟨n, le_rfl, rfl⟩⟩
      rintro t ⟨k, hk, rfl⟩
      exact dist_nonneg
    · have hmem : y n ∈ RealTree.segment r ℓ := hy_seg n
      rw [RealTree.mem_segment_iff] at hmem
      linarith [ha_le_y n, dist_nonneg (x := y n) (y := ℓ)]
  have ha_anti : Monotone a := by
    intro n m hnm
    change a n ≤ sInf {t : ℝ | ∃ k : ℕ, m ≤ k ∧ t = dist r (y k)}
    apply le_csInf (s := {t : ℝ | ∃ k : ℕ, m ≤ k ∧ t = dist r (y k)}) ⟨dist r (y m), ⟨m, le_rfl, rfl⟩⟩
    rintro t ⟨k, hk, rfl⟩
    exact csInf_le ⟨0, by rintro s ⟨j, hj, rfl⟩; exact dist_nonneg⟩
      ⟨k, le_trans hnm hk, rfl⟩
  have ha_tendsto : Tendsto a atTop (𝓝 (dist r ℓ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hy_lim
    obtain ⟨N, hN⟩ := hy_lim (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hlow : dist r ℓ - ε / 2 ≤ a n := by
      change dist r ℓ - ε / 2 ≤ sInf {t : ℝ | ∃ k : ℕ, n ≤ k ∧ t = dist r (y k)}
      apply le_csInf (s := {t : ℝ | ∃ k : ℕ, n ≤ k ∧ t = dist r (y k)}) ⟨dist r (y n), ⟨n, le_rfl, rfl⟩⟩
      rintro t ⟨k, hk, rfl⟩
      have h1 := hN k (le_trans hn hk)
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hup : a n ≤ dist r ℓ + ε / 2 := by
      have h1 := hN n hn
      rw [Real.dist_eq] at h1
      have hle : a n ≤ dist r (y n) := ha_le_y n
      linarith [(abs_lt.mp h1).2]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let z : ℕ → Z := fun n => γ (a n)
  have hz_mem : ∀ n, z n ∈ RealTree.segment r ℓ := by
    intro n
    rw [RealTree.segment_eq_image h4 hγ]
    exact ⟨a n, ha_mem n, rfl⟩
  have hz_dist : ∀ n, dist r (z n) = a n := fun n => hγ.dist_left (ha_mem n)
  have hz_tendsto : Tendsto z atTop (𝓝 ℓ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n => dist r ℓ - a n) atTop (𝓝 (dist r ℓ - dist r ℓ)) :=
      tendsto_const_nhds.sub ha_tendsto
    rw [sub_self] at hlim
    refine hlim.congr ?_
    intro n
    have hmem : dist r (z n) + dist (z n) ℓ = dist r ℓ := by
      have := hz_mem n
      rw [RealTree.mem_segment_iff] at this
      exact this
    have hdz : dist r (z n) = a n := hz_dist n
    linarith
  have hanti : Antitone (fun n => descendants r (z n)) := by
    intro n m hnm w hw
    have hanc : IsAncestor r (z n) (z m) := by
      apply isAncestor_of_mem_segment_of_mem_segment_of_dist_le ht (hz_mem n) (hz_mem m)
      rw [hz_dist n, hz_dist m]
      exact ha_anti hnm
    exact isAncestor_trans ht hanc hw
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => descendants r (z n))
    (fun n => (isClosed_descendants ht r (z n)).measurableSet.nullMeasurableSet)
    hanti ⟨0, measure_ne_top ν _⟩
  have hinter : (⋂ n, descendants r (z n)) = {ℓ} := by
    ext w
    simp only [Set.mem_iInter, descendants, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hmem : ℓ ∈ RealTree.segment r w :=
        (RealTree.isClosed_segment r w).mem_of_tendsto hz_tendsto
          (Eventually.of_forall fun n => hw n)
      rcases hℓ r w hmem with h | h
      · exact (hℓr h).elim
      · exact h.symm
    · intro hw n
      rw [hw]
      exact hz_mem n
  rw [hinter, hνℓ] at htend
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend ε hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hmem_y : dist r (y k) ∈ {t : ℝ | ∃ j : ℕ, N ≤ j ∧ t = dist r (y j)} := ⟨k, hk, rfl⟩
  have ha_le : a N ≤ dist r (y k) :=
    csInf_le ⟨0, by rintro t ⟨j, hj, rfl⟩; exact dist_nonneg⟩ hmem_y
  have hanc_zk_yk : IsAncestor r (z N) (y k) :=
    isAncestor_of_mem_segment_of_mem_segment_of_dist_le ht (hz_mem N) (hy_seg k) (by
      rw [hz_dist N]; exact ha_le)
  have hsub : descendants r (x k) ⊆ descendants r (z N) := by
    intro w hw
    have h1 : IsAncestor r (y k) (x k) := meet_mem_left ht r (x k) ℓ
    exact isAncestor_trans ht hanc_zk_yk (isAncestor_trans ht h1 hw)
  exact le_trans (measure_mono hsub) (hN N le_rfl)

end Clock

/-! ## Consequences for `RoutedTree.IsGood` -/

namespace RoutedTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Branchpoints of a good routed tree are countable. -/
theorem IsGood.countable_branchpoints {T : RoutedTree X} (hT : T.IsGood) :
    Countable {x : X | IsBranchpoint x} :=
  countable_branchpoints_of_compact hT.tree hT.compact T.root

/-- Every non-leaf of a good routed tree has a descendant cone of positive mass. -/
theorem IsGood.descendants_mass_pos {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) :
    0 < (T.ν : Measure X) (descendants T.root x) :=
  @AdditiveCoalescentCoupling.descendants_mass_pos_of_finite_clock X _ _ _ hT.tree
    ⟨T.root, T.initialTarget, Ne.symm hT.initialTarget_leaf.2⟩ T.root (T.ν : Measure X) _
    hT.finite_clock x hx

/-- The clock of a good routed tree is bounded by `d(ρ, x) / ν(𝒞_x)`. -/
theorem IsGood.clock_le_div_mass {T : RoutedTree X} (hT : T.IsGood) (x : X) :
    T.τ x ≤ ENNReal.ofReal (dist T.root x) / (T.ν : Measure X) (descendants T.root x) :=
  AdditiveCoalescentCoupling.clock_le_div_mass hT.tree T.root x (T.ν : Measure X)

/-- The clock of a good routed tree is finite at every non-leaf. -/
theorem IsGood.clock_ne_top {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) : T.τ x ≠ ⊤ := by
  have hpos := hT.descendants_mass_pos hx
  have hle := hT.clock_le_div_mass x
  exact (lt_of_le_of_lt hle
    (ENNReal.div_lt_top ENNReal.ofReal_lt_top.ne (ne_of_gt hpos))).ne

/-- The clock is strictly increasing along the genealogical order below a non-leaf. -/
theorem IsGood.clock_lt {T : RoutedTree X} (hT : T.IsGood) {x y y' : X}
    (hx : ¬ RealTree.IsLeaf x) (hy' : IsAncestor T.root y' x)
    (hyy' : IsStrictAncestor T.root y y') : T.τ y < T.τ y' :=
  AdditiveCoalescentCoupling.clock_lt_of_strictAncestor hT.tree T.root x (T.ν : Measure X)
    (hT.descendants_mass_pos hx) hy' hyy'

/-- The real-valued clock is continuous on the segment from the root to a non-leaf. -/
theorem IsGood.continuousOn_τ_toReal {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) :
    ContinuousOn (fun y => (T.τ y).toReal) (RealTree.segment T.root x) :=
  AdditiveCoalescentCoupling.continuousOn_clock_toReal_segment hT.tree T.root x (T.ν : Measure X)
    (hT.descendants_mass_pos hx)

/-- The clock is continuous on the segment from the root to a non-leaf. -/
theorem IsGood.continuousOn_τ {T : RoutedTree X} (hT : T.IsGood) {x : X}
    (hx : ¬ RealTree.IsLeaf x) :
    ContinuousOn T.τ (RealTree.segment T.root x) :=
  AdditiveCoalescentCoupling.continuousOn_clock_segment hT.tree T.root x (T.ν : Measure X)
    (hT.descendants_mass_pos hx)

/-- The descendant mass of a good routed tree tends to `0` at a non-root leaf. -/
theorem IsGood.tendsto_descendants_mass_of_isLeaf {T : RoutedTree X} (hT : T.IsGood) {ℓ : X}
    (hℓ : RealTree.IsLeaf ℓ) (hℓr : ℓ ≠ T.root) :
    Tendsto (fun x => (T.ν : Measure X) (descendants T.root x)) (𝓝 ℓ) (𝓝 0) :=
  AdditiveCoalescentCoupling.tendsto_descendants_mass_of_isLeaf hT.tree T.root
    (T.ν : Measure X) hℓ hℓr (hT.no_atoms ℓ)

end RoutedTree

/-! ## Consequences for `BridgeData` -/

section BridgeDataCorollaries

variable {f : C(I, ℝ)} {u : ℕ → I} {p : RainSlab → FiniteSlab}

/-- Branchpoints of a bridge-data cut-tree are countable. -/
theorem BridgeData.countable_branchpoints (h : BridgeData f u p) :
    Countable {x : CutTreeCarrier f u p | IsBranchpoint x} :=
  countable_branchpoints_of_denseRange h.tree (cutTreeRoot f u p) h.dense

/-- Every non-leaf of a bridge-data cut-tree has a descendant cone of positive mass. -/
theorem BridgeData.descendants_mass_pos (h : BridgeData f u p) {x : CutTreeCarrier f u p}
    (hx : ¬ RealTree.IsLeaf x) :
    0 < ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
      (descendants (cutTreeRoot f u p) x) :=
  @AdditiveCoalescentCoupling.descendants_mass_pos_of_finite_clock (CutTreeCarrier f u p) _ _ _
    h.tree ⟨cutTreeRoot f u p, cutLabel f u p 0, Ne.symm h.root_label.2⟩
    (cutTreeRoot f u p) ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) _
    h.finite_clock x hx

/-- The clock of a bridge-data cut-tree is bounded by `d(ρ, x) / ν(𝒞_x)`. -/
theorem BridgeData.clock_le_div_mass (h : BridgeData f u p) (x : CutTreeCarrier f u p) :
    (routedCutTree f u p).τ x ≤
      ENNReal.ofReal (dist (cutTreeRoot f u p) x) /
        ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
          (descendants (cutTreeRoot f u p) x) :=
  AdditiveCoalescentCoupling.clock_le_div_mass h.tree (cutTreeRoot f u p) x
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))

/-- The clock of a bridge-data cut-tree is finite at every non-leaf. -/
theorem BridgeData.clock_ne_top (h : BridgeData f u p) {x : CutTreeCarrier f u p}
    (hx : ¬ RealTree.IsLeaf x) : (routedCutTree f u p).τ x ≠ ⊤ := by
  have hpos := h.descendants_mass_pos hx
  have hle := h.clock_le_div_mass x
  exact (lt_of_le_of_lt hle
    (ENNReal.div_lt_top ENNReal.ofReal_lt_top.ne (ne_of_gt hpos))).ne

/-- The clock is strictly increasing along the genealogical order below a non-leaf. -/
theorem BridgeData.clock_lt (h : BridgeData f u p) {x y y' : CutTreeCarrier f u p}
    (hx : ¬ RealTree.IsLeaf x) (hy' : IsAncestor (cutTreeRoot f u p) y' x)
    (hyy' : IsStrictAncestor (cutTreeRoot f u p) y y') :
    (routedCutTree f u p).τ y < (routedCutTree f u p).τ y' :=
  AdditiveCoalescentCoupling.clock_lt_of_strictAncestor h.tree (cutTreeRoot f u p) x
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
    (h.descendants_mass_pos hx) hy' hyy'

/-- The real-valued clock is continuous on the segment from the root to a non-leaf. -/
theorem BridgeData.continuousOn_τ_toReal (h : BridgeData f u p) {x : CutTreeCarrier f u p}
    (hx : ¬ RealTree.IsLeaf x) :
    ContinuousOn (fun y => ((routedCutTree f u p).τ y).toReal)
      (RealTree.segment (cutTreeRoot f u p) x) :=
  AdditiveCoalescentCoupling.continuousOn_clock_toReal_segment h.tree (cutTreeRoot f u p) x
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
    (h.descendants_mass_pos hx)

/-- The clock is continuous on the segment from the root to a non-leaf. -/
theorem BridgeData.continuousOn_τ (h : BridgeData f u p) {x : CutTreeCarrier f u p}
    (hx : ¬ RealTree.IsLeaf x) :
    ContinuousOn (routedCutTree f u p).τ (RealTree.segment (cutTreeRoot f u p) x) :=
  AdditiveCoalescentCoupling.continuousOn_clock_segment h.tree (cutTreeRoot f u p) x
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
    (h.descendants_mass_pos hx)

/-- The descendant mass tends to `0` at a non-root leaf at which the cut-tree measure is
atomless. -/
theorem BridgeData.tendsto_descendants_mass_of_isLeaf (h : BridgeData f u p)
    {ℓ : CutTreeCarrier f u p} (hℓ : RealTree.IsLeaf ℓ)
    (hℓr : ℓ ≠ cutTreeRoot f u p)
    (hνℓ : ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) {ℓ} = 0) :
    Tendsto (fun x => ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p))
      (descendants (cutTreeRoot f u p) x)) (𝓝 ℓ) (𝓝 0) :=
  AdditiveCoalescentCoupling.tendsto_descendants_mass_of_isLeaf h.tree (cutTreeRoot f u p)
    ((routedCutTree f u p).ν : Measure (CutTreeCarrier f u p)) hℓ hℓr hνℓ

end BridgeDataCorollaries

end AdditiveCoalescentCoupling
