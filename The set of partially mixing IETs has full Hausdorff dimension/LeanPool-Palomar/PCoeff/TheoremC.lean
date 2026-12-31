module

public import PCoeff.WalnutPins
public import PCoeff.FlintGoal

/-! # Theorem C: common first-order asymptotics for all four dimensions -/

@[expose] public section
noncomputable section
namespace PMix.Fixed

/-- The codimension divided by `u^(k-1) * log (1/u)` tends to a positive
constant depending only on `k`. This holds with or without the complementary
rigidity condition, both for the ordinary and for the genuine convention. -/
theorem theoremC : TheoremC := by
  apply Prism.theoremC_of_pinned
  intro k hk π T ht hr
  exact Prism.Hinge.Strand.Gate.Bay.Walnut.pins hk ht hr

end PMix.Fixed
