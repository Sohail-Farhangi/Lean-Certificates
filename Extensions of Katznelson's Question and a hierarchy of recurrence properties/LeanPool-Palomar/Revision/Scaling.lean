module
public import Revision.Pair
public import Revision.WaveSignal

/-! Normalizing the two coordinates while retaining phase control. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open scoped Quaternion
open Spin

def unit (q : ℍ) (hq : 0 < ‖q‖) : Spin := ⟨‖q‖⁻¹ • q, by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg hq.le,
    inv_mul_cancel₀ hq.ne']⟩

theorem restore (q : ℍ) (h : 0 < ‖q‖) : ‖q‖ • (unit q h).val = q :=
  smul_inv_smul₀ h.ne' _

theorem unit_dist (q : ℍ) (h : 1/4 ≤ ‖q‖) (v : Spin) (r : ℝ) (hr : 0 ≤ r) :
    dist (unit q (by linarith)) v ≤ 8 * ‖q - r • v.val‖ := by
  let a := unit q (by linarith)
  have he : |‖q‖ - r| ≤ ‖q - r • v.val‖ := by
    simpa only [norm_smul,Spin.norm,mul_one,Real.norm_of_nonneg hr] using
      (abs_norm_sub_norm_le q (r • v.val))
  have hp : ‖‖q‖ • v.val - r • v.val‖ ≤ ‖q - r • v.val‖ := by
    rwa [← sub_smul,norm_smul,Spin.norm,mul_one,Real.norm_eq_abs]
  have hh := norm_sub_le_norm_sub_add_norm_sub q (r • v.val) (‖q‖ • v.val)
  rw [norm_sub_rev (r • v.val)] at hh
  have hs : ‖q - ‖q‖ • v.val‖ = ‖q‖ * dist a v := by
    change _ = ‖q‖ * dist a.val v.val
    have hn : ‖q‖ * ‖a.val - v.val‖ = ‖‖q‖ • (a.val - v.val)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    rw [dist_eq_norm,hn,smul_sub,restore]
  change dist a v ≤ _
  rw [hs] at hh
  nlinarith [dist_nonneg (x := a) (y := v)]

end Katznelson.CentralShift
end
