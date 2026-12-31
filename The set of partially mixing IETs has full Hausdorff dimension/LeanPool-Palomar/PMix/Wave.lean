module

public import PMix.Turn

/-! # A two-lobe filter for localizing spectral mass on the scale of a block -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


def comb (l : ℕ) (t : ℝ) := ∑ j ∈ range l, phase (t*j)
def wave (l : ℕ) (t : ℝ) := comb l t * (1 - phase (t * (2*l:ℕ)))
def core (l : ℕ) := {t : ℝ | (l:ℝ)/4 ≤ ‖wave l t‖}

theorem core_meas (l : ℕ) : MeasurableSet (core l) := by
  have h : Continuous (wave l) := by
    unfold wave comb phase
    fun_prop
  exact measurableSet_le measurable_const h.norm.measurable

theorem comb_norm (l : ℕ) (t : ℝ) : ‖comb l t‖ ≤ l := by
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem comb_decay (l : ℕ) (t : ℝ) : ‖comb l t‖ * (4*Rounding.error t) ≤ 2 := by
  have hl : 4*Rounding.error t ≤ ‖phase t - 1‖ := by simpa using phase_gap t 0
  have he : comb l t = ∑ j ∈ range l, phase t ^ j := by
    exact sum_congr rfl fun j _ ↦ by rw [phase_pow,mul_comm]
  refine (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans ?_
  rw [← norm_mul,he,geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by simp; norm_num)

theorem phase_high (t : ℝ) (j : ℕ) :
    ‖1-phase (t*j)‖ ≤ 8 * j * Rounding.error t := by
  rw [norm_sub_rev,mul_comm t,← phase_pow,← phase_mod t,phase_pow,norm_phase_sub_one]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_of_pos Real.pi_pos,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  unfold Rounding.error
  nlinarith only [mul_le_mul_of_nonneg_right Real.pi_le_four
    (mul_nonneg (Nat.cast_nonneg j) (abs_nonneg (t-round t)))]

theorem one_phase (x : ℝ) : ‖1-phase x‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by norm_num)

theorem wave_norm (l : ℕ) (t : ℝ) : ‖wave l t‖ ≤ l * (2:ℝ) := by
  rw [wave,norm_mul]
  exact mul_le_mul (comb_norm _ _) (one_phase _) (norm_nonneg _) (Nat.cast_nonneg _)

theorem core_bounds {l : ℕ} (hl : 0 < l) {t : ℝ} (ht : t ∈ core l) :
    1/64 ≤ l * Rounding.error t ∧ l * Rounding.error t ≤ 4 := by
  change (l:ℝ)/4 ≤ ‖wave l t‖ at ht
  rw [wave,norm_mul] at ht
  constructor
  · have hk := ht.trans (mul_le_mul (comb_norm _ _) (phase_high _ _) (norm_nonneg _)
      (Nat.cast_nonneg _))
    push_cast at hk
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < l by exact_mod_cast hl)
    linarith only [hk]
  have hk := ht.trans (mul_le_mul_of_nonneg_left (one_phase _) (norm_nonneg _))
  have he : 0 ≤ Rounding.error t := abs_nonneg _
  linarith only [comb_decay l t,mul_le_mul_of_nonneg_right hk he]

end PMix.Motion
