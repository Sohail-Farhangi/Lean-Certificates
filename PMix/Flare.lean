module

public import PMix.Turn

/-! # A one-column displacement controls phase deviations -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


def flare (j : ℕ) (τ : ℝ) := {t | τ ≤ dist (phase (t*j)) 1}

theorem flare_meas (j : ℕ) (τ : ℝ) : MeasurableSet (flare j τ) := by
  have h : Continuous (fun t : ℝ ↦ dist (phase (t*j)) 1) := by unfold phase; fun_prop
  exact measurableSet_le measurable_const h.measurable

theorem flare_bound (j : ℕ) (f : H) {τ : ℝ} (ht : 0 < τ) :
    τ^2 * (law U f).real (flare j τ) ≤ ‖U (up j) f - f‖^2 := by
  rw [law,measureReal_def,Measure.map_apply (turn_meas U) (flare_meas j τ)]
  refine (multiplier_lower U f (spectralCoefficient U (up j) - 1)
    (turn_meas U (flare_meas j τ)) ht.le ?_).trans_eq ?_
  · intro z hz
    rw [ContinuousMap.sub_apply,ContinuousMap.one_apply,turn_time,← dist_eq_norm]
    exact hz
  rw [map_sub,map_one,_root_.sub_apply,spectralCalculus_spectralCoefficient]
  rfl

end PMix.Motion
