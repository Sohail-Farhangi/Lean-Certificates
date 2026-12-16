module
public import Katznelson.Variation
public import Katznelson.Characters
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

def phase (x : ℝ) := ch 1 (x : Torus)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,AddCircle.coe_add,ch_add']; rfl

theorem phase_unit (x : ℝ) : ‖phase x‖ = 1 := ch_norm _ _

theorem phase_int (m : ℤ) : phase m = 1 := by
  unfold phase
  rw [show ((m:ℝ):Torus) = 0 from (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m,by simp⟩,ch_zero]

theorem phase_small (x : ℝ) : ‖phase x - 1‖ ≤ 2*Real.pi*|x| := by
  rw [phase,ch,one_smul,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,mul_comm _ Complex.I]
  apply (Real.norm_exp_I_mul_ofReal_sub_one_le).trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]

theorem phase_close {x y δ : ℝ} (h : Aligned 1 x y δ) :
    ‖phase x - phase y‖ ≤ 2*Real.pi*δ := by
  obtain ⟨m,hm⟩ := h
  rw [Nat.cast_one,mul_one] at hm
  have he : phase x - phase y = (phase (x-y-m)-1)*phase y := by
    have hx : x = x-y-(m:ℝ)+m+y := by ring
    conv_lhs => lhs; rw [hx,phase_add,phase_add,phase_int]
    ring
  rw [he,norm_mul,phase_unit,mul_one]
  exact (phase_small _).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end Katznelson.FiniteRotation.Table
end
