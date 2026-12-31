module

public import PCoeff.ThreadDual
public import PCoeff.LocalAdjust

/-! # Transporting a slab estimate through normalized height coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open Window Wedge Window.Gate Matrix
open scoped Matrix
variable {k : ℕ} {M : Square k} {x y z v : Row k}


open LocalTest Real

theorem normal_small (hu : IsUnit M) (h : Slab M z v)
    (hx : 0 < total x) (hy : 0 < total y) {t a : ℝ} (ha : 0 ≤ a)
    (hs : exp (-a) ≤ |t| * total y)
    (he : ‖z - (t • y) ᵥ* M‖ ≤ 1) (hd : ‖(hat x - hat y) ᵥ* M‖ ≤ 1) :
    |x ⬝ᵥ v| ≤ 4 * total x * exp a := by
  have hh := dual_slab hu h hd
  have hg := h.2 _ he
  rw [smul_dotProduct,smul_eq_mul,abs_mul] at hg
  have h₁ : |hat y ⬝ᵥ v| ≤ 2 * exp a := by
    apply le_of_mul_le_mul_left _ (exp_pos (-a))
    apply (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
    rw [hat,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hy),
      mul_assoc,← mul_assoc (total y),mul_inv_cancel₀ hy.ne',one_mul,
      mul_left_comm (exp (-a)),← exp_add,neg_add_cancel,exp_zero,mul_one]
    exact hg
  have h₂ : |hat x ⬝ᵥ v| ≤ 4 * exp a := by
    rw [← sub_add_cancel (hat x) (hat y),add_dotProduct]
    apply (abs_add_le ..).trans
    linarith only [one_le_exp_iff.mpr ha,hh,h₁]
  rw [hat,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hx),
    inv_mul_le_iff₀ hx,← mul_assoc,mul_comm (total x) 4] at h₂
  exact h₂

end Thread

end PMix.Fixed
