module

public import AdditiveCoalescentCoupling.Defs.Source

/-!
# Companion theorem for the Comparator interface

`BGW.Fragmentation.brownianCutLocations` is a definition hole of the Comparator Challenge (its
value goes through private slab coordinates of random-trees-lean). The theorem below pins it:
the cut set `P_t` of the Brownian rain is the set of locations of the atoms of the rain measure
`rainMeasure e v points` with time at most `t`. Since `rainMeasure` is an explicit pushforward
of the (pinned) coordinate rain `BGW.Fragmentation.rainMeasure`, this determines
`brownianCutLocations` at every input.
-/

@[expose] public section

open MeasureTheory unitInterval
open BGW.ContinuumTrees BGW.Fragmentation

namespace AdditiveCoalescentCoupling

/-- The cut set `P_t` of a coded rain is the set of locations of its atoms up to time `t`. -/
theorem brownianCutLocations_eq_rainCuts (e : C(I, ℝ)) (v : ℕ → I)
    (points : RainSlab → FiniteSlab) :
    brownianCutLocations e v points = rainCuts (rainMeasure e v points) :=
  geometricRain_eq_rainCuts (Coding.fourPoint (codedExcursion e))
    (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) (codedMarks e v) points

end AdditiveCoalescentCoupling
