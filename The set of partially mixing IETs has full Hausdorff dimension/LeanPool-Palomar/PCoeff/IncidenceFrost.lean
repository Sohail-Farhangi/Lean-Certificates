module

public import PCoeff.Plane

/-! # Compact supports with a quantitative ball estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

def Frost (m : ℕ) (ε : ℝ) (μ : Measure X) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
    μ.real (Metric.closedBall x r) ≤ C * (r^m * r^(-ε))

def Rich (m : ℕ) (ε : ℝ) (K : Set X) : Prop :=
  IsCompact K ∧ ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K) ∧ Frost m ε μ

end Incidence

end PMix.Fixed
