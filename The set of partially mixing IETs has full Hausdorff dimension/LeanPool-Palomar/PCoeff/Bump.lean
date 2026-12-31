module

public import PCoeff.Cone

/-! # Compact averages of total mass one -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


def bump (r : ℝ) (x : Space d) := (r^d * unit d)⁻¹ * cone 1 (r⁻¹ • x)

variable {r : ℝ}

theorem bump_cont (r : ℝ) : Continuous (bump (d := d) r) := by
  unfold bump cone
  fun_prop

theorem bump_bounds (hr : 0 < r) (x : Space d) :
    0 ≤ bump r x ∧ bump r x ≤ (r^d * unit d)⁻¹ := by
  have hp : 0 ≤ (r^d * unit d)⁻¹ := inv_nonneg.mpr (mul_nonneg (pow_pos hr d).le (unit_pos d).le)
  exact ⟨mul_nonneg hp (cone_nn _ _),mul_le_of_le_one_right hp (cone_le zero_le_one _)⟩

theorem bump_zero (hr : 0 < r) {x : Space d} (hx : r ≤ ‖x‖) :
    bump r x = 0 := by
  have h : 1 ≤ ‖r⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div]
    exact (one_le_div hr).mpr hx
  exact mul_eq_zero_of_right _ (cone_zero h)

theorem bump_int (d : ℕ) (hr : 0 < r) : Integrable (bump (d := d) r) volume :=
  (bump_cont r).integrable_of_hasCompactSupport
    (bounded_support r (fun _ h ↦ bump_zero hr h.le))

theorem bump_one (d : ℕ) (hr : 0 < r) : (∫ x : Space d, bump r x) = 1 := by
  unfold bump
  rw [integral_const_mul, integral_dilate d (cone 1) _,abs_inv,abs_of_pos hr,inv_pow,inv_inv]
  exact inv_mul_cancel₀ (mul_pos (pow_pos hr _) (unit_pos d)).ne'

theorem bump_even (r : ℝ) (x : Space d) : bump r (-x) = bump r x := by
  simp [bump,cone]

theorem integral_affine (f : Space d → ℝ) (s : ℝ) (a : Space d) :
    (∫ x, f (a + s • x)) = (|s|^d)⁻¹ * ∫ x, f x := by
  rw [integral_dilate d (fun y ↦ f (a+y)) s,integral_add_left_eq_self]

theorem bump_cancel (d : ℕ) {s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (t : ℝ) (a : Space d) :
    (∫ x, bump r (a + t • x) - bump s (a + t • x)) = 0 := by
  rw [integral_affine (fun y ↦ bump r y - bump s y) t a,
    integral_sub (bump_int d hr) (bump_int d hs),bump_one d hr,bump_one d hs,sub_self,mul_zero]

end Radial

end PMix.Fixed
