module

public import PMix.FluxCocycle

/-! # Composition on the normalized space -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {x y z : Row k} {M N : Square k}

theorem centered_ext (hx : total x = 1) (hy : total y = 0) (hz : total z = 0)
    (h : cross x y = cross x z) : y = z := by
  have hp := zero_lt_one.trans_eq hx.symm
  funext j
  have he := center_eq hp y j
  rw [h,← center_eq hp z] at he
  simpa only [center,hy,hz,zero_div,zero_smul,sub_zero] using he

theorem Placed.lead_mul (h : Placed δ x y) (hm : Admissible δ M) (N : Square k) :
    lead N (lead M x) = lead (M*N) x := by
  have hp := h.total_image hm
  rw [lead,lead,smul_vecMul,total_smul,smul_smul,_root_.mul_inv_rev,inv_inv,
    mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,vecMul_vecMul]
  rfl

theorem Placed.new_cross (h : Placed δ x y) (hm : Admissible δ M) :
    cross (lead M x) (tangent M x y) =
      ‖cross (x ᵥ* M) (y ᵥ* M)‖⁻¹ • cross (x ᵥ* M) (y ᵥ* M) := by
  rw [lead,tangent,center,cross_scale,h.scale hm]

theorem Placed.tangent_mul (h : Placed δ x y) (hm : Admissible δ M) (hn : Admissible δ N) :
    tangent N (lead M x) (tangent M x y) = tangent (M*N) x y := by
  apply centered_ext (h.advance (hm.mul hn)).total_one
  · rw [tangent,total_smul,center_zero ((h.advance hm).total_image hn),mul_zero]
  · rw [tangent,total_smul,center_zero (h.total_image (hm.mul hn)),mul_zero]
  · rw [h.new_cross (hm.mul hn),← h.lead_mul hm N,(h.advance hm).new_cross hn,
      h.after_cross hm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.cross_image hm)),
      smul_smul,_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ (h.cross_image hm).ne',mul_one]

theorem advance_mul (hm : Admissible δ M) (hn : Admissible δ N) (z : Flag k δ) :
    advance hn (advance hm z) = advance (hm.mul hn) z :=
  Subtype.ext (Prod.ext (z.2.1.lead_mul hm N) (z.2.1.tangent_mul hm hn))

theorem advance_one (z : Flag k δ) : advance (Admissible.one k δ) z = z := by
  have h := z.2.1
  apply Subtype.ext
  apply Prod.ext
  · change lead 1 z.1.1 = z.1.1
    rw [lead,vecMul_one,h.total_one,inv_one,one_smul]
  · change tangent 1 z.1.1 z.1.2 = z.1.2
    rw [tangent,flux,center,vecMul_one,vecMul_one,h.total_one,h.unit,
      z.2.2,zero_div,zero_smul,sub_zero,div_one,inv_one,one_smul]

end PMix.Wedge
