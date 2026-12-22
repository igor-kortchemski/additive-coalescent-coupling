module

public import AdditiveCoalescentCoupling.Nodes.ExcursionPieces

public section

open MeasureTheory unitInterval

namespace AdditiveCoalescentCoupling

/-- Lemma 3.16 (`lem:excbrowprop`). The standard Brownian excursion satisfies the three
characterization hypotheses. -/
theorem lemma_3_16_proof :
    CharacterizationHypotheses (excursionLaw : Measure C(I, ℝ)) id where
  zero_at_zero := ExcursionContacts.zero_at_zero_id_excursionLaw
  contact_law := ExcursionContacts.contact_law_excursionLaw
  pieces_law := by
    simpa only [id_eq, Measure.map_id] using ExcursionContacts.pieces_law_excursionLaw

end AdditiveCoalescentCoupling
