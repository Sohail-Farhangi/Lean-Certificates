module

public import PCoeff.GateDuration

/-! # Choosing the admissible entrance-phase range -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


variable {σ ζ : ℝ}

theorem tolerance (hb : 2 ≤ B) (hs : 0 < σ) (hc : 0 < c) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ c/2 ∧
      ∀ j m : ℕ, (j:ℝ) ≤ ζ*m → B^j ≤ exp (c*m) ∧ B^j ≤ exp (σ/4*m) := by
  have hl := log_pos (show 1 < B by linarith)
  have hp : 0 < B := by linarith
  let r := min c (σ/4)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min (c/2) (r/log B),by positivity,min_le_left _ _,fun j m hj ↦ ?_⟩
  have hu := hj.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div] at hu
  have he : B^j ≤ exp (r*m) := by
    conv_lhs => rw [← exp_log hp,← exp_nat_mul]
    exact exp_le_exp.mpr ((le_div_iff₀ hl).mp hu)
  exact ⟨he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))),
    he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))⟩

end PMix.Window.Gate
