module

public import PCoeff.GateSlab
public import PMix.LatticeWalk

/-! # A rounded-endpoint normal is small on every direction contracted by the word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open Window Wedge Window.Gate Matrix
open scoped Matrix
variable {k : ℕ} {M : Square k} {x y z v : Row k}

theorem dual_slab (hu : IsUnit M) (h : Slab M z v)
    (hx : ‖x ᵥ* M‖ ≤ 1) : |x ⬝ᵥ v| ≤ 2 := by
  let y := z ᵥ* M⁻¹
  have he : y ᵥ* M = z := redo_vec _ hu
  have hl := h.2 (y+x) (by rw [add_vecMul,he,sub_add_cancel_left,norm_neg]; exact hx)
  have hr := h.2 (y-x) (by rw [sub_vecMul,he,sub_sub_cancel]; exact hx)
  rw [add_dotProduct] at hl
  rw [sub_dotProduct] at hr
  rw [abs_le] at hl hr ⊢
  constructor <;> linarith

theorem dual_bound (hu : IsUnit M) (h : Slab M z v)
    {B : ℝ} (hb : 0 < B) (hx : ‖x ᵥ* M‖ ≤ B) : |x ⬝ᵥ v| ≤ 2*B := by
  have he := dual_slab (x := B⁻¹ • x) hu h (by
    rw [smul_vecMul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),
      inv_mul_le_iff₀ hb,mul_one]
    exact hx)
  rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hb),
    inv_mul_le_iff₀ hb,mul_comm B] at he
  exact he

end Thread

end PMix.Fixed
