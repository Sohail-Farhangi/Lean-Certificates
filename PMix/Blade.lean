module

public import PMix.MatrixAction
public import PMix.Transvections
public import Mathlib.Tactic.LinearCombination

/-! # Two-row estimates in the coordinate supremum norm

No norm choice for matrices is implicit here: the array of minors is
a function into a function space with the supremum norm.
-/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge

abbrev Row (k : ℕ) := Fin k → ℝ
abbrev Square (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev Blade (k : ℕ) := Fin k → Fin k → ℝ
variable {k : ℕ} {x y : Row k}

def cross (x y : Row k) : Blade k := fun i j ↦ x i * y j - x j * y i

def total (x : Row k) : ℝ := ∑ i, x i

def center (x y : Row k) := y - (total y / total x) • x

theorem abs_entry (x : Row k) (i : Fin k) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem abs_blade (w : Blade k) (i j : Fin k) : |w i j| ≤ ‖w‖ :=
  (abs_entry _ _).trans (norm_le_pi_norm w i)

theorem bound_row {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, |x i| ≤ C) : ‖x‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun i ↦ by rw [Real.norm_eq_abs]; exact h i

theorem bound_blade {C : ℝ} {w : Blade k} (hc : 0 ≤ C) (h : ∀ i j, |w i j| ≤ C) :
    ‖w‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun i ↦ bound_row hc (h i)

theorem bound_sum {C : ℝ} {f : Fin k → ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ k * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ ↦ h i)

theorem norm_total (hx : ∀ i, 0 ≤ x i) : ‖x‖ ≤ total x := by
  apply bound_row (sum_nonneg fun i _ ↦ hx i)
  intro i
  rw [abs_of_nonneg (hx i)]
  exact single_le_sum (fun j _ ↦ hx j) (mem_univ i)

theorem bound_cross (x y : Row k) : ‖cross x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  apply bound_blade (by positivity)
  intro i j
  have he (a b : Fin k) : |x a * y b| ≤ ‖x‖ * ‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_entry _ _) (abs_entry _ _) (abs_nonneg _) (norm_nonneg _)
  exact (abs_sub _ _).trans (by linarith only [he i j,he j i])

theorem cross_sub_smul (x y : Row k) (t : ℝ) :
    cross x (y - t • x) = cross x y := by
  funext i j
  simp only [cross, Pi.sub_apply, Pi.smul_apply,smul_eq_mul]
  ring

theorem center_eq (hx : 0 < total x) (y : Row k) (j : Fin k) :
    center x y j = (∑ i, cross x y i j) / total x := by
  simp only [center,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,cross,sum_sub_distrib,
    ← sum_mul,← mul_sum]
  change y j - total y / total x * x j = (total x * y j - x j * total y) / total x
  field_simp

theorem bound_center (hx : 0 < total x) (y : Row k) :
    ‖center x y‖ ≤ k * ‖cross x y‖ / total x := by
  apply bound_row (by positivity)
  intro j
  rw [center_eq hx,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right (bound_sum fun i ↦ abs_blade _ i _) hx.le

theorem center_zero (hx : 0 < total x) (y : Row k) : total (center x y) = 0 := by
  simp only [total,center,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
  exact sub_eq_zero.mpr (div_mul_cancel₀ (total y) hx.ne').symm

end PMix.Wedge
