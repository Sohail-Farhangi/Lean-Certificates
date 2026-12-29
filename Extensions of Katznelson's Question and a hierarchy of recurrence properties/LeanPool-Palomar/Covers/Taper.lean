module
public import Covers.Price
public import Katznelson.SwitchBoard

/-! Quaternion estimates allowing either input coefficient to vanish. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

def taper (r : ℝ) (x : Spin) : ℍ := r • x.val

theorem taper_norm {r : ℝ} (h : 0 ≤ r) (x : Spin) : ‖taper r x‖ = r := by
  rw [taper,norm_smul,Spin.norm,mul_one,Real.norm_of_nonneg h]

theorem taper_turn (m : Order) (r : ℝ) (x : Spin) :
    R m 1 (taper r x) = taper r (twist m.val 1 * x) := R_smul _ _ _ _

theorem taper_dist (r s : ℝ) (x : Spin) :
    dist (taper r x) (taper s x) = |r-s| := by
  rw [taper,taper,dist_eq_norm,← sub_smul,norm_smul,Spin.norm,mul_one,Real.norm_eq_abs]

theorem taper_error {r s δ : ℝ} {x y : Spin} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < δ) (hq : |r-s| ≤ 4*δ)
    (he : r ≠ 0 → s ≠ 0 → dist x y ≤ δ) :
    dist (taper r x) (taper s y) ≤ 5*δ := by
  by_cases h : r = 0
  · rw [show taper r x = taper r y by simp [h,taper],taper_dist]; linarith
  by_cases k : s = 0
  · rw [show taper s y = taper s x by simp [k,taper],taper_dist]; linarith
  apply (dist_triangle _ (taper r y) _).trans
  rw [taper_dist, taper, taper,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.1]
  have hj : ‖x.val-y.val‖ ≤ δ := by rw [← dist_eq_norm]; exact he h k
  linarith [mul_le_of_le_one_left (norm_nonneg (x.val-y.val)) hr.2]

theorem shrink {r : ℝ} {x y : ℍ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    dist (r • x) (r • y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.2

end Katznelson.Gears
end
