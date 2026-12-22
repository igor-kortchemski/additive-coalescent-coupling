module

public import AdditiveCoalescentCoupling.Defs.Ranking

/-!
# Invariance of ranked masses under mass-preserving bijections

Zero masses do not contribute to any exceedance count.  Consequently, an equivalence between
the positive-mass indices of two families which preserves masses induces an equivalence between
their exceeders at every threshold.  Equality of ranked masses then follows directly from the
definition, without any summability hypothesis.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AdditiveCoalescentCoupling

namespace RankingBij

open BGW.Probability

variable {ι κ : Type*} {a : ι → ℝ≥0} {b : κ → ℝ≥0}

/-- A mass-preserving equivalence of positive-mass indices induces an equivalence of the indices
exceeding any fixed threshold. -/
private def exceedanceEquiv (e : {i // 0 < a i} ≃ {j // 0 < b j})
    (h : ∀ i, b (e i) = a i) (r : ℝ≥0) : {i // r < a i} ≃ {j // r < b j} where
  toFun i :=
    ⟨(e ⟨i, (show 0 ≤ r from bot_le).trans_lt i.2⟩).1, by
      rw [h]
      exact i.2⟩
  invFun j :=
    ⟨(e.symm ⟨j, (show 0 ≤ r from bot_le).trans_lt j.2⟩).1, by
      rw [← h (e.symm ⟨j, (show 0 ≤ r from bot_le).trans_lt j.2⟩), e.apply_symm_apply]
      exact j.2⟩
  left_inv i := by
    apply Subtype.ext
    exact congrArg (fun z : {i // 0 < a i} => z.1)
      (e.left_inv ⟨i, (show 0 ≤ r from bot_le).trans_lt i.2⟩)
  right_inv j := by
    apply Subtype.ext
    exact congrArg (fun z : {j // 0 < b j} => z.1)
      (e.right_inv ⟨j, (show 0 ≤ r from bot_le).trans_lt j.2⟩)

/-- Mass-preserving bijections of positive-mass indices preserve all exceedance counts. -/
private theorem exceedance_eq (e : {i // 0 < a i} ≃ {j // 0 < b j})
    (h : ∀ i, b (e i) = a i) (r : ℝ≥0) : exceedance a r = exceedance b r := by
  exact Set.encard_congr (exceedanceEquiv e h r)

end RankingBij

open BGW.Probability

/-- A mass-preserving equivalence between the positive-mass members of two families gives the
same nonincreasing rearrangement.  No summability assumption is needed. -/
theorem rankedMasses_eq_of_equiv {ι κ : Type*} {a : ι → ℝ≥0} {b : κ → ℝ≥0}
    (e : {i // 0 < a i} ≃ {j // 0 < b j}) (h : ∀ i, b (e i) = a i) :
    rankedMasses a = rankedMasses b := by
  funext k
  unfold rankedMasses
  congr 1
  ext r
  change (exceedance a r < (k : ℕ∞) + 1) ↔ (exceedance b r < (k : ℕ∞) + 1)
  rw [RankingBij.exceedance_eq e h r]

/-- A mass-preserving equivalence between components of positive mass gives equal ranked
component masses. -/
theorem rankedComponentMassesOf_eq_of_equiv
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (S : Set X) (T : Set Y)
    (e : {C : componentsOf S // 0 < (μ C).toNNReal} ≃
      {D : componentsOf T // 0 < (ν D).toNNReal})
    (h : ∀ C, (ν (e C)).toNNReal = (μ C).toNNReal) :
    rankedComponentMassesOf μ S = rankedComponentMassesOf ν T := by
  exact rankedMasses_eq_of_equiv e h

end AdditiveCoalescentCoupling
