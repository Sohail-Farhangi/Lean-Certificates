module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Ambient coordinates and the compact cutoff -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


abbrev Space (d : ℕ) := Fin d → ℝ

def cone (R : ℝ) (x : Space d) := max 0 (R - ‖x‖)

theorem cone_nn (R : ℝ) (x : Space d) : 0 ≤ cone R x := le_max_left _ _

theorem cone_le {R : ℝ} (hR : 0 ≤ R) (x : Space d) : cone R x ≤ R :=
  max_le hR (sub_le_self _ (norm_nonneg _))

theorem cone_zero {R : ℝ} {x : Space d} (h : R ≤ ‖x‖) : cone R x = 0 :=
  max_eq_left (sub_nonpos.mpr h)

theorem cone_cont (R : ℝ) : Continuous (cone (d := d) R) := by
  unfold cone
  fun_prop

theorem cone_lip (R : ℝ) (x y : Space d) :
    |cone R x - cone R y| ≤ ‖x-y‖ := by
  have h := abs_le.mp (abs_norm_sub_norm_le x y)
  have hn := norm_nonneg (x-y)
  unfold cone
  apply abs_le.mpr
  constructor <;> rcases max_choice (0:ℝ) (R-‖x‖) with hx|hx <;>
    rcases max_choice (0:ℝ) (R-‖y‖) with hy|hy <;> rw [hx,hy] <;>
    linarith [h.1,h.2,le_max_left 0 (R-‖x‖),le_max_left 0 (R-‖y‖),
      le_max_right 0 (R-‖x‖),le_max_right 0 (R-‖y‖)]

theorem bounded_support {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (R : ℝ) (h : ∀ x, R < ‖x‖ → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hg ↦ hx (h _ hg)

theorem cone_int (R : ℝ) : Integrable (cone (d := d) R) volume :=
  (cone_cont _).integrable_of_hasCompactSupport
    (bounded_support R (fun _ hx ↦ cone_zero hx.le))

def unit (d : ℕ) := ∫ x : Space d, cone 1 x

theorem unit_pos (d : ℕ) : 0 < unit d := by
  exact integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space d))
    (cone_cont 1) (cone_int 1) (cone_nn 1) (by simp [cone])

theorem integral_dilate (d : ℕ) (f : Space d → ℝ) (s : ℝ) :
    (∫ x : Space d, f (s • x)) = (|s|^d)⁻¹ * (∫ x, f x) := by
  rw [integral_comp_smul volume f s,abs_inv,abs_pow,smul_eq_mul]
  simp [Space]

end Radial

end PMix.Fixed
