module

public import Sharp.GroupWitness

/-! # The unit-norm formulation of the optimality bound -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

theorem integral_norm_square_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) (h : eLpNorm f 2 μ = 1) :
    (∫ x, ‖f x‖^2 ∂μ) = 1 := by
  have hp : 0 ≤ (∫ x, ‖f x‖^2 ∂μ) := integral_nonneg (fun x => sq_nonneg _)
  have he := congrArg ENNReal.toReal h
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)) _),ENNReal.toReal_one] at he
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [← Real.sqrt_eq_rpow] at he
  exact (Real.sq_sqrt hp).symm.trans (by rw [he,one_pow])

end Sharp
