module

public import PMix.OffUniform
public import PMix.TheoremViews

/-!
# Theorem A: full Hausdorff dimension of partially mixing interval exchanges

The diffuse channels indexed by actual tower floors work simultaneously
for every marked view. Off the geometric diagonal, the strip tests give
factorization; stationarity in the original coordinates and ergodicity
determine the remaining marginal. This discharges the last hypothesis
of the dimension argument.
-/
@[expose] public section
noncomputable section
open MeasureTheory
namespace PMix

open Reversal.Atlas

set_option synthInstance.maxSize 4096

theorem Reversal.Atlas.Admitted.finish_channels
    {n : ℕ} {U : Reversal.Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ}
    {D : Window.Settings U.family.A} (A : U.Admitted ω D δ) :
    A.Finish A.chain.channels := by
  intro u L b k π v
  change Admitted.offLaw L = (L : Measure Admitted.Picture) Depth.apart • μ.prod μ
  rw [A.off_factor v,A.off_uniform v,Measure.prod_smul_left]

/-- Full dimension for every k ≥ 4, with or without the requirement that
each interior cut be a discontinuity. The mixing parameter can vary with
the exchange; the rigidity sequence is common to all measurable sets. -/
theorem theoremA : TheoremA := by
  apply theoremA_of_views
  intro n U ω δ D A
  exact ⟨A.chain.Channel, inferInstance, A.chain.channels,
    A.chain.channels_diffuse, A.finish_channels⟩

end PMix
