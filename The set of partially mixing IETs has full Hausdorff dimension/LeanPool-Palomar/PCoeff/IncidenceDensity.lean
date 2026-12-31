module

public import PCoeff.IncidenceBlur

/-! # Small-ball densities and thickening -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}


def Density (μ : Measure (Space k)) (C r : ℝ) :=
  ∀ y, μ.real (closedBall y r) ≤ C * (2*r)^k

theorem Density.smaller [IsFiniteMeasure μ] (h : Density μ C r) (hν : ν ≤ μ) :
    Density ν C r := fun y ↦ (ENNReal.toReal_mono (measure_ne_top μ _) (hν (closedBall y r))).trans (h y)

theorem Density.thicken [IsFiniteMeasure μ] (h : Density μ C r)
    (hr : 0 < r) (he : MeasurableSet E) (hf : MeasurableSet F) (hb : volume F ≠ ∞)
    (hs : ∀ x ∈ E, closedBall x r ⊆ F) : μ.real E ≤ C * volume.real F := by
  have hg : Integrable (F.indicator (fun _ ↦ (1:ℝ))) volume :=
    (integrableOn_const hb).integrable_indicator hf
  have ht := blur hr h ((integrable_const (1:ℝ)).indicator he) hg
    (indicator_nonneg (fun _ _ ↦ zero_le_one))
    (Eventually.of_forall fun x y hy ↦ by
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx,indicator_of_mem (hs x hx hy)]
      rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  simpa only [integral_indicator_const _ he,integral_indicator_const _ hf,
    smul_eq_mul,mul_one] using ht

def Growth (μ : Measure (Space k)) (ε C : ℝ) :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → Density μ (C*r^(-ε)) r

theorem Frost.growth (h : Frost k ε μ) : ∃ C, 0 ≤ C ∧ Growth μ ε C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun r hr hr' x ↦ (h _ r hr hr').trans ?_⟩
  rw [mul_comm (r^k),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (by linarith) _) (by positivity)

end Incidence

end PMix.Fixed
