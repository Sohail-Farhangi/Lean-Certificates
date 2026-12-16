module
public import Katznelson.PhaseError

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n p : ℕ} [NeZero p]

def mix (z : Corner n p → ℂ) (i : Fin n) (x : Fin n → ℝ) :=
  ∑ a, (weight i x a : ℂ) * z a

theorem mix_bound (z : Corner n p → ℂ) (hz : ∀ a, ‖z a‖ ≤ 4)
    (i : Fin n) (x : Fin n → ℝ) : ‖mix z i x‖ ≤ 4 := by
  unfold mix
  apply (norm_sum_le _ _).trans
  have hb (a : Corner n p) : ‖(weight i x a : ℂ) * z a‖ ≤ weight i x a * 4 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos ..)]
    exact mul_le_mul_of_nonneg_left (hz a) (weight_pos ..)
  exact (sum_le_sum (fun a _ => hb a)).trans (by rw [← sum_mul,mass,one_mul])

theorem mix_close (z : Corner n p → ℂ) (hz : ∀ a, ‖z a‖ ≤ 4)
    (i : Fin n) {x y : Fin n → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ j, Aligned p (x j) (y j) δ) : ‖mix z i x - mix z i y‖ ≤ 8*n*δ := by
  rw [mix,mix,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hb (a : Corner n p) :
      ‖(weight i x a : ℂ)*z a - (weight i y a : ℂ)*z a‖ ≤
        |weight i x a - weight i y a| * 4 := by
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hz a) (abs_nonneg _)
  apply (sum_le_sum (fun a _ => hb a)).trans
  rw [← sum_mul]
  linarith [weight_l1 i hd h]

def cost (n : ℕ) : ℝ := 8 * n + 8 * Real.pi

theorem cost_pos (n : ℕ) : 0 < cost n := by unfold cost; positivity

theorem rotated_close (z : Corner n p → ℂ) (hz : ∀ a, ‖z a‖ ≤ 4)
    (i : Fin n) {x y : Fin n → ℝ} {δ r s : ℝ} (hd : 0 ≤ δ)
    (h : ∀ j, Aligned p (x j) (y j) δ) (hr : Aligned 1 r s δ) :
    ‖phase r * mix z i x - phase s * mix z i y‖ ≤ cost n * δ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (phase r * mix z i y) _).trans
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,phase_unit,one_mul]
  exact (add_le_add (mix_close z hz i hd h)
    (mul_le_mul (phase_close hr) (mix_bound z hz i y) (norm_nonneg _) (by positivity))).trans
      (by unfold cost; exact le_of_eq (by ring))

end Katznelson.FiniteRotation.Table
end
