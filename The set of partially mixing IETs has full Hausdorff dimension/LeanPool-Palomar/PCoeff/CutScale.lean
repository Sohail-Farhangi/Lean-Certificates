module

public import PCoeff.Sector

/-! # The homogeneity law for a truncated cone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}


theorem cut_scale (S : Set (Space k)) (hR : 0 < R) : cut L S R = R • cut L S 1 := by
  ext x
  constructor
  · rintro ⟨hx,h₁,h₂⟩
    refine ⟨R⁻¹ • x,?_,smul_inv_smul₀ hR.ne' x⟩
    rw [cut,Set.mem_ofPred,dir_scale L (inv_ne_zero hR.ne'),map_smul,smul_eq_mul]
    exact ⟨hx,mul_pos (inv_pos.mpr hR) h₁,(inv_mul_le_iff₀ hR).mpr (by rwa [mul_one])⟩
  rintro ⟨y,⟨hy,h₁,h₂⟩,rfl⟩
  rw [cut,Set.mem_ofPred,dir_scale L hR.ne',map_smul,smul_eq_mul]
  exact ⟨hy,mul_pos hR h₁,mul_le_of_le_one_right hR.le h₂⟩

theorem cut_volume (S : Set (Space k)) (hR : 0 < R) :
    volume (cut L S R) = ENNReal.ofReal (R^k) * volume (cut L S 1) := by
  rw [cut_scale L S hR,Measure.addHaar_smul_of_nonneg volume hR.le,finrank_pi,Fintype.card_fin]

theorem cut_finite (hs : volume (cut L S 1) ≠ ∞) (hR : 0 < R) :
    IsFiniteMeasure (volume.restrict (cut L S R)) := by
  constructor
  rw [Measure.restrict_apply_univ,cut_volume L S hR]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hs)

end Sector
end PMix.Fixed
