module

public import PCoeff.GridBalls

/-! # Tube volume bound for normalized directions in one ball -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


theorem radial_cap (hd : 1 ≤ d) (hb : 0 < b) (hb' : b ≤ 1) :
    (1/b+1) * (2*(b+b*2))^d ≤ 2*6^d*b^(d-1) := by
  have he : b^d = b*b^(d-1) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hd,pow_succ']
    rfl
  rw [show 2*(b+b*2)=6*b by ring,mul_pow,he]
  have hh : (1/b+1)*b ≤ 2 := by rw [add_mul,div_mul_cancel₀ _ hb.ne',one_mul]; linarith
  exact (show _ = ((1/b+1)*b)*6^d*b^(d-1) by ring).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))

theorem ray_volume (hd : 1 ≤ d) (x : Space d) (hb : 0 < b)
    (h : ∀ z ∈ s, ∃ y : Space d, ‖y‖ ≤ 1 ∧ ‖y-x‖ ≤ b ∧ ∃ a ∈ Icc (0:ℝ) 1, z = a • y) :
    volume s ≤ ENNReal.ofReal (2*6^d*b^(d-1)) := by
  rcases s.eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he]
  by_cases hb' : b ≤ 1
  · obtain ⟨y,hy,hh,_⟩ := h z hz
    have hx : ‖x‖ ≤ 2 := by
      rw [norm_sub_rev] at hh
      exact (norm_le_norm_sub_add _ y).trans (by linarith)
    have hi : s ⊆ slab x b 1 (b+b*2) := by
      intro u hu
      obtain ⟨v,_,ht,a,ha,rfl⟩ := h u hu
      refine slab_mem hb ha hx ?_
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans ht
    exact (measure_mono hi).trans ((slab_volume x (by positivity) zero_le_one hb).trans
      (ENNReal.ofReal_le_ofReal (radial_cap hd hb hb')))
  have hi : s ⊆ closedBall 0 1 := by
    intro u hu
    obtain ⟨v,hv,_,a,ha,rfl⟩ := h u hu
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hv
  refine (measure_mono hi).trans ?_
  rw [Real.volume_pi_closedBall _ zero_le_one,Fintype.card_fin,mul_one]
  apply ENNReal.ofReal_le_ofReal
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 6) d).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_of_not_ge hb'))))

end Upper

end Radial

end PMix.Fixed
