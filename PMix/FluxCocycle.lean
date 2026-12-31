module

public import PMix.FlagMap

/-! # The additive cocycle of logarithmic transverse expansion -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {x y : Row k} {M N : Square k}

theorem Placed.after_cross (h : Placed δ x y) (hm : Admissible δ M) (N : Square k) :
    cross (lead M x ᵥ* N) (tangent M x y ᵥ* N) =
      ‖cross (x ᵥ* M) (y ᵥ* M)‖⁻¹ • cross (x ᵥ* (M*N)) (y ᵥ* (M*N)) := by
  rw [lead,tangent,center,smul_vecMul,smul_vecMul,sub_vecMul,smul_vecMul,
    cross_scale,h.scale hm,vecMul_vecMul,vecMul_vecMul]

theorem Placed.flux_mul (h : Placed δ x y) (hm : Admissible δ M) (hn : Admissible δ N) :
    flux (M*N) x y = flux M x y * flux N (lead M x) (tangent M x y) := by
  have hp := h.total_image hm
  have hq := h.total_image (hm.mul hn)
  have hc := h.cross_image hm
  rw [flux,flux,flux,h.after_cross hm,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hc),lead,smul_vecMul,total_smul,vecMul_vecMul]
  field_simp

theorem Placed.log_flux_mul (h : Placed δ x y) (hm : Admissible δ M) (hn : Admissible δ N) :
    Real.log (flux (M*N) x y) =
      Real.log (flux M x y) + Real.log (flux N (lead M x) (tangent M x y)) := by
  rw [h.flux_mul hm hn,Real.log_mul (h.flux_pos hm).ne' ((h.advance hm).flux_pos hn).ne']

theorem Placed.scale_pair {J : Square k} (h : Placed δ x y)
    (hJ : Jᵀ = -J) (hm : Admissible δ M) (hs : Preserves J M) :
    pair J (tangent M x y) (lead M x) =
      ‖cross (x ᵥ* M) (y ᵥ* M)‖⁻¹ * pair J y x := by
  have he (x y : Row k) (a b : ℝ) : pair J (b • x) (a • y) = a*b * pair J x y := by
    rw [pair,pair,smul_vecMul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [tangent,lead,he,h.scale hm,center,pair_sub_left,pair_diag hJ,mul_zero,sub_zero,hs.apply]

end PMix.Wedge
