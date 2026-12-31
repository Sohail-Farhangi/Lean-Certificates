module

public import PCoeff.RayEnergy

/-! # Scales for dyadic trace estimates -/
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


def mesh (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹
def rad (n : ℕ) := mesh n ^ 8
def gapSize (n : ℕ) := mesh n ^ 4

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_le (n : ℕ) : mesh n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
theorem rad_pos (n : ℕ) : 0 < rad n := pow_pos (mesh_pos n) _
theorem gap_pos (n : ℕ) : 0 < gapSize n := pow_pos (mesh_pos n) _
theorem rad_gap (n : ℕ) : rad n = gapSize n * gapSize n := by unfold gapSize rad; ring
theorem rad_le (n : ℕ) : rad n ≤ gapSize n := by
  rw [rad_gap]
  exact mul_le_of_le_one_right (gap_pos _).le (pow_le_one₀ (mesh_pos _).le (mesh_le _))
theorem mesh_next (n : ℕ) : mesh (n+1) = mesh n / 2 := by
  unfold mesh
  rw [pow_succ,mul_inv_rev]
  ring
theorem rad_next (n : ℕ) : rad (n+1) = rad n / 256 := by
  unfold rad
  rw [mesh_next,div_pow]
  norm_num

end Radial

end PMix.Fixed
