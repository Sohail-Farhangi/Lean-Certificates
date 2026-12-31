module

public import PMix.MaximumMinor
public import PMix.Stretch

/-! # A transverse linear functional selected by an endpoint -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


theorem col_norm (h : Nonneg M) (a : Fin k) : ‖M.col a‖ ≤ size M := by
  apply bound_row h.size_ge
  intro i
  rw [Matrix.col_apply,abs_of_nonneg (h i a)]
  exact (show M i a ≤ total (M.row i) from
    single_le_sum (f:=M.row i) (fun j _ ↦ h i j) (mem_univ a)).trans
      (single_le_sum (f:=fun r ↦ total (M.row r)) (fun r _ ↦ h.row r) (mem_univ i))

theorem shear_norm (h : Nonneg M) (hs : 0 < size M) {i j a b : Fin k}
    (he : |cross (M.col a) (M.col b) i j| = ‖minors M‖) (t : ℝ) :
    second M ≤ 2 * ‖M.col b - t • M.col a‖ := by
  rw [second,div_le_iff₀ hs,← he,← cross_sub_smul _ _ t]
  apply (abs_blade _ _ _).trans
  apply (bound_cross _ _).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (col_norm h _) (by positivity)

end PMix.Window.Gate
