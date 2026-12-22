module

public import AdditiveCoalescentCoupling.Defs.Recovery

/-!
# The singleton half-routed space

This is a valid, source-independent fallback representative of a half-routed tree.  Its mass is
the Dirac probability measure at its unique point, and both the initial and all other routings are
that point.
-/

@[expose] public section

open MeasureTheory Set
open BGW.ContinuumTrees

namespace AdditiveCoalescentCoupling

/-- The singleton half-routed tree, with Dirac mass and constant routing. -/
noncomputable def singletonHalfRoutedTree : HalfRoutedTree PUnit.{1} where
  root := PUnit.unit
  M := ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
  H₀ := PUnit.unit
  H := fun _ => PUnit.unit

/-- The half-routed space with one point, Dirac mass, and constant routing. -/
noncomputable def singletonHalfRoutedSpace : HalfRoutedSpace where
  carrier := PUnit.{1}
  tree := singletonHalfRoutedTree

/-- The singleton tree satisfies every condition for membership in the half-routed tree space. -/
theorem singletonHalfRoutedTree_isHalfRoutedTree :
    singletonHalfRoutedTree.IsHalfRoutedTree := by
  refine ⟨?_, Set.finite_univ.isCompact, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply RealTree.isRealTree_of_fourPoint
    · intro x y z w
      cases x
      cases y
      cases z
      cases w
      simp
    · intro x y
      cases x
      cases y
      exact ⟨PUnit.unit, by simp⟩
  · intro x
    rw [RealTree.degree_eq_zero_of_subsingleton]
    simp
  · change RealTree.degree (PUnit.unit : PUnit.{1}) ≤ 2
    rw [RealTree.degree_eq_zero_of_subsingleton]
    simp
  · have hleaves : {x : PUnit.{1} | ¬ RealTree.IsLeaf x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, not_not, mem_empty_iff_false, iff_false]
      exact RealTree.isLeaf_of_subsingleton x
    rw [hleaves]
    exact measure_empty
  · exact RealTree.isLeaf_of_subsingleton _
  · intro b hb
    rw [show IsBranchpoint b ↔ 3 ≤ RealTree.degree b from Iff.rfl,
      RealTree.degree_eq_zero_of_subsingleton] at hb
    norm_num at hb
  · intro b _hb
    refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _

/-- The bundled singleton is a valid half-routed tree. -/
theorem singletonHalfRoutedSpace_isHalfRoutedTree :
    singletonHalfRoutedSpace.tree.IsHalfRoutedTree :=
  singletonHalfRoutedTree_isHalfRoutedTree

end AdditiveCoalescentCoupling
