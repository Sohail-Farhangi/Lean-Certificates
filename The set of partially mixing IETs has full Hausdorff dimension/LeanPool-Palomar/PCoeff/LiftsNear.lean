module

public import PCoeff.Translate
public import PCoeff.TubeVolume

/-! # A raw tube containing all partners of one lifted point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {A : Space d →ₗ[ℝ] Space d} {S C b r : ℝ}


def errors (C : ℝ) := (4+3*(2*C^2))*C

theorem compare_lifts (hS : 0 < S) (hC : 0 < C)
    {u v : ℝ} {p q x y : Space d}
    (hu : u ∈ Set.Icc (S/(2*C)) (C*S)) (hv : v ∈ Set.Icc (S/(2*C)) (C*S))
    (hx : ‖x-u • p‖ ≤ 3*C*S*b) (hy : ‖y-v • q‖ ≤ 3*C*S*b) (hp : ‖p-q‖ ≤ b) :
    ‖y - (v/u) • x‖ ≤ errors C * S * b := by
  have h := scale_quot hS hC hu hv
  have h₀ : 0 < S/(2*C) := by positivity
  have hu' := h₀.trans_le hu.1
  have hv' := h₀.trans_le hv.1
  have h₁ : ‖v • (q-p)‖ ≤ C*S*b := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hv',norm_sub_rev]
    exact mul_le_mul hv.2 hp (norm_nonneg _) (by positivity)
  have h₂ : ‖(v/u) • (x-u • p)‖ ≤ 2*C^2*(3*C*S*b) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact mul_le_mul h.2 hx (norm_nonneg _) (by positivity)
  rw [show y-(v/u) • x = (y-v • q)+v • (q-p)-(v/u) • (x-u • p) by
    rw [smul_sub,smul_sub,smul_smul,div_mul_cancel₀ _ hu'.ne']
    abel]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hy h₁)) h₂).trans_eq ?_
  unfold errors
  ring

end Radial

end PMix.Fixed
