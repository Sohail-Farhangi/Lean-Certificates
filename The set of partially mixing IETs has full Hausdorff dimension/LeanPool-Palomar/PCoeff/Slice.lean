module

public import PCoeff.Grid

/-! # Adding back the radial variable in a normalization chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


variable {H U b : ℝ}

def Face (P : Law ι) (y : ι → Space d) (b A : ℝ) :=
  ∀ x : Space d, ∀ R : ℝ, b ≤ R → P.prob {i | ‖y i - x‖ ≤ R} ≤ A * R^(d-1)

structure Slice (y : ι → Space d) (H U : ℝ) : Prop where
  hn : 1 ≤ H
  un : 0 ≤ U
  bounded : ∀ i, ‖y i‖ ≤ U
  across : ∀ i j, ∀ a b : ℝ, |a-b| ≤ H * ‖a • y i - b • y j‖

def widen (H U : ℝ) := 2+2*H*U

namespace Slice

omit [Fintype ι] in
theorem recover (S : Slice y H U) (i j : ι) {a a' : ℝ}
    (ha : 1 ≤ a) (h : ‖a • y i - a' • y j‖ ≤ 2*r) :
    ‖y i - y j‖ ≤ widen H U * r ∧ |a-a'| ≤ (2*H)*r := by
  have h' := (S.across i j a a').trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans S.hn))
  refine ⟨?_,by linarith⟩
  have hx : ‖a • (y i-y j)‖ ≤ 2*r+H*(2*r)*U := by
    rw [show a • (y i-y j) = (a • y i-a' • y j)-(a-a') • y j by
      rw [smul_sub,sub_smul]; abel]
    refine (norm_sub_le _ _).trans (add_le_add h ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul h' (S.bounded _) (norm_nonneg _) ((abs_nonneg _).trans h')
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ha)] at hx
  exact (le_mul_of_one_le_left (norm_nonneg _) ha).trans
    (hx.trans_eq (by unfold widen; ring))

end Slice

end Radial

end PMix.Fixed
