module

public import PCoeff.Smooth
public import PCoeff.PairIntegral

/-! # Normalization and commutation for iterated averaging -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


variable {r s : ℝ}

theorem smooth_one (hr : 0 < r) (d : ℕ) : (∫ x : Space d, smooth r x) = 1 := by
  have hi : Integrable (Function.uncurry (fun x u : Space d ↦ bump r u * bump r (x+u)))
      (volume.prod volume) := by
    refine compact_Fubini ?_ (2*r) r ?_
    · unfold Function.uncurry bump cone; fun_prop
    intro x u h
    have hu : ‖u‖ ≤ r := le_of_not_gt fun h' ↦ h (by rw [bump_zero hr h'.le,zero_mul])
    have hu' : ‖x+u‖ ≤ r := le_of_not_gt fun h' ↦ h (by rw [bump_zero hr h'.le,mul_zero])
    have hn := norm_sub_le (x+u) u
    rw [add_sub_cancel_right] at hn
    exact ⟨by linarith,hu⟩
  unfold smooth
  rw [integral_integral_swap hi]
  simp only [integral_const_mul,integral_add_right_eq_self,bump_one d hr,mul_one]

theorem comm_bump (r s : ℝ) (x : Space d) :
    (∫ u, bump r u*bump s (x+u)) = ∫ u, bump s u*bump r (x+u) := by
  have h := integral_affine (fun u ↦ bump r u*bump s (x+u)) (-1) (-x)
  simp only [abs_neg,abs_one,one_pow,inv_one,one_mul,neg_one_smul,← sub_eq_add_neg] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with u
  rw [show -x-u = -(x+u) by abel,show x+ -(x+u) = -u by abel,
    bump_even,bump_even,mul_comm]

end Radial

end PMix.Fixed
