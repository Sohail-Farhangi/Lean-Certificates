module

public import PMix.BoostPower
public import PMix.Chunk

/-! # Second growth survives a bounded right correction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Grouping
open PMix.Wedge Matrix
open scoped Matrix
variable {k d : ℕ} {ι η : Type} {A : ι → Square k} {D : η → Square k} {δ : ℝ} {M N : Square k}


def cost (N : Square k) := ‖(push N⁻¹).toContinuousLinearMap‖ * size N

theorem minors_lower (hN : IsUnit N) (M : Square k) :
    ‖minors M‖ ≤ ‖(push N⁻¹).toContinuousLinearMap‖ * ‖minors (M*N)‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have he : push N⁻¹ (minors (M*N) i j) = minors M i j := by
    rw [minors,Wedge.row_mul,Wedge.row_mul,← push_cross,push_inverse hN]
    rfl
  rw [← he]
  exact ((push N⁻¹).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (minors (M*N) i) j).trans
      (norm_le_pi_norm (minors (M*N)) i)) (norm_nonneg _))

end Grouping

end PMix.Fixed
