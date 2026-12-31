module

public import PCoeff.IncidenceFibers
public import PCoeff.IncidenceSmall

/-! # Radial spread gains one full power of the radius -/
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

variable {B : Kernel k}

variable {i j m n : ℕ}


theorem spread_ball [IsProbabilityMeasure μ] (hf : ∀ᵐ x ∂μ, f x = 1)
    (hr : 0 < r) (hD : 0 ≤ D) (h : ∀ x, μ.real (closedBall x r) ≤ D)
    (y : Space k) : (spread μ).real (closedBall y r) ≤ 2*(‖f‖*r) * D := by
  let E : Set (ℝ × Space k) := action ⁻¹' closedBall y r
  let J := Icc (f y - ‖f‖*r) (f y + ‖f‖*r)
  have he : MeasurableSet E := measurableSet_closedBall.preimage action_meas
  obtain ⟨hi,hj⟩ := fibers (α := radial) (β := μ) he
  have h₀ : (spread μ).real (closedBall y r) = (radial.prod μ).real E := by
    rw [measureReal_def,spread,Measure.map_apply action_meas measurableSet_closedBall]
    rfl
  have hu : MeasurableSet J := measurableSet_Icc
  rw [h₀,hj]
  refine (integral_mono_ae hi ((integrable_const D).indicator hu) ?_).trans ?_
  · filter_upwards [radial_ae] with t ht
    by_cases hJ : t ∈ J
    · rw [indicator_of_mem hJ]
      exact (measureReal_mono (fun x hx ↦ small_base ht hx)
        (measure_ne_top μ (closedBall (t⁻¹ • y) r))).trans (h _)
    have hz : μ (Prod.mk t ⁻¹' E) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hf)
      intro x hx he
      exact hJ (radial_small he hx)
    rw [indicator_of_notMem hJ,measureReal_def,hz,ENNReal.toReal_zero]
  rw [integral_indicator_const _ hu,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (radial_volume _ (mul_nonneg (norm_nonneg f) hr.le)) hD

end Incidence

end PMix.Fixed
