module

public import PMix.Admissible
public import PMix.Flags

/-! # The positive height and centered transverse actions -/
@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {x y : Row k} {M N : Square k}

theorem cross_scale (a b t : ℝ) (x y : Row k) :
    cross (a • x) (b • (y - t • x)) = (a*b) • cross x y := by
  funext i j
  simp only [cross,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem total_smul (a : ℝ) (x : Row k) : total (a • x) = a * total x := by
  simp only [total,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem Placed.total_image (h : Placed δ x y) (hm : Admissible δ M) :
    0 < total (x ᵥ* M) :=
  (zero_lt_one.trans_eq h.total_one.symm).trans_le (hm.inc h.nonneg)

theorem Placed.cross_image (h : Placed δ x y) (hm : Admissible δ M) :
    0 < ‖cross (x ᵥ* M) (y ᵥ* M)‖ := by
  by_contra! he
  have hb := bound_center (h.total_image hm) (y ᵥ* M)
  rw [le_antisymm he (norm_nonneg _),mul_zero,zero_div] at hb
  have hh := (norm_le_zero_iff.mp hb)
  unfold center at hh
  let t := total (y ᵥ* M) / total (x ᵥ* M)
  have hy : (y - t • x) ᵥ* M = 0 := by rw [sub_vecMul,smul_vecMul]; exact hh
  have hz := congrArg (fun v ↦ v ᵥ* M⁻¹) hy
  simp only [vecMul_vecMul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hm.unit),
    vecMul_one,zero_vecMul] at hz
  have ht := h.unit
  rw [← cross_sub_smul x y t,hz] at ht
  have hc : cross x 0 = 0 := by funext i j; simp [cross]
  simp [hc] at ht

theorem Placed.flux_pos (h : Placed δ x y) (hm : Admissible δ M) :
    0 < flux M x y := div_pos (h.cross_image hm) (h.total_image hm)

def lead (M : Square k) (x : Row k) := (total (x ᵥ* M))⁻¹ • (x ᵥ* M)

def tangent (M : Square k) (x y : Row k) :=
  (flux M x y)⁻¹ • center (x ᵥ* M) (y ᵥ* M)

theorem Placed.scale (h : Placed δ x y) (hm : Admissible δ M) :
    (total (x ᵥ* M))⁻¹ * (flux M x y)⁻¹ = ‖cross (x ᵥ* M) (y ᵥ* M)‖⁻¹ := by
  have hp := h.total_image hm
  unfold flux
  rw [inv_div,← mul_div_assoc,inv_mul_cancel₀ hp.ne',one_div]

theorem Placed.advance (h : Placed δ x y) (hm : Admissible δ M) :
    Placed δ (lead M x) (tangent M x y) := by
  have ht := h.total_image hm
  refine ⟨fun i ↦ mul_nonneg (inv_pos.mpr ht).le (hm.nonneg.vec h.nonneg i),?_,?_,?_⟩
  · rw [lead,total_smul,inv_mul_cancel₀ ht.ne']
  · intro i
    rw [lead,total_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hm.inside _ h.nonneg h.spread i) (inv_pos.mpr ht).le
  · rw [lead,tangent,center,cross_scale,h.scale hm,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (h.cross_image hm)),inv_mul_cancel₀ (h.cross_image hm).ne']

def advance (hm : Admissible δ M) (z : Flag k δ) : Flag k δ :=
  ⟨⟨lead M z.1.1,tangent M z.1.1 z.1.2⟩,z.2.1.advance hm,by
    rw [tangent,total_smul,center_zero (z.2.1.total_image hm),mul_zero]⟩

end PMix.Wedge
