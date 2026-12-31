module

public import PCoeff.PolarLaw
public import PCoeff.Shade

/-! # A linear map on rays and its action on tilted cuts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable (Z : Space k →ₗ[ℝ] ℝ) {x : Space k}

variable (T : Space k →ₗ[ℝ] Space k)


def proj (x : Space k) : Space k := dir L (T x)

theorem split_image (hx : 0 < L x) (hp : 0 < L (T (dir L x))) :
    0 < L (T x) ∧ dir L (T x) = proj L T (dir L x) := by
  have he : T x = L x • T (dir L x) := by rw [← map_smul,dir_restore L hx.ne']
  rw [he,map_smul,smul_eq_mul,dir_scale L hx.ne']
  exact ⟨mul_pos hx hp,rfl⟩

theorem pull_image (hi : Function.Injective T) (hp : 0 < L (T x))
    {y : Space k} (hy : L y = 1) (hz : 0 < L (T y))
    (he : proj L T y = dir L (T x)) : 0 < L x ∧ dir L x = y := by
  have ha := mul_pos hp (inv_pos.mpr hz)
  have h : x = (L (T x)*(L (T y))⁻¹) • y := by
    apply hi
    rw [map_smul,mul_smul,show (L (T y))⁻¹ • T y = proj L T y from rfl,he,
      dir_restore L hp.ne']
  rw [h,map_smul,smul_eq_mul,hy,mul_one,dir_scale L ha.ne']
  exact ⟨ha,by simp [dir,hy]⟩

end Sector
end PMix.Fixed
