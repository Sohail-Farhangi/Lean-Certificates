module

public import PCoeff.Transition
public import PCoeff.Typical
public import PCoeff.Discard

/-! # Critical loss without a separate ergodic-theorem assumption -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}

theorem rate_transition (S : Section k) [MeasurableSpace S.states]
    {μ : Measure S.states} [IsProbabilityMeasure μ] (hk : 4 ≤ k)
    (F : Frequency μ S.tests (scale k) κ) (V : Volumes μ S.gauge S.tests)
    (hκ : 0 < κ) :
    (∀ t, 0 < t → t < κ / (2*S.gauge.rateCut) → S.belowOne t) ∧
    (∀ t, κ / (2*S.gauge.rateCut) < t → S.aboveOne t) :=
  S.transition hk F V (V.typical S.data 0 (F.mix 0).readable)
    (S.gauge.rate_pos S.data) hκ

end Section

end PMix.Fixed
