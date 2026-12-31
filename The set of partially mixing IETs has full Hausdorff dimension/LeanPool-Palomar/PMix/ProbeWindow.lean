module

public import PMix.Filtered

/-! # Separating the test lag from the averaging length -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion



def probe (l j : ℕ) (t : ℝ) := comb l t * (1 - phase (t*j))
def window (l j : ℕ) (ε : ℝ) := {t : ℝ | (l:ℝ)*ε ≤ ‖probe l j t‖}

theorem window_meas (l j : ℕ) (ε : ℝ) : MeasurableSet (window l j ε) := by
  have h : Continuous (probe l j) := by
    unfold probe comb phase
    fun_prop
  exact measurableSet_le measurable_const h.norm.measurable

theorem probe_norm (l j : ℕ) (t : ℝ) : ‖probe l j t‖ ≤ l * (2:ℝ) := by
  rw [probe,norm_mul]
  exact mul_le_mul (comb_norm _ _) (one_phase _) (norm_nonneg _) (Nat.cast_nonneg _)

theorem window_bounds {l j : ℕ} {ε : ℝ} (hl : 0 < l) {t : ℝ} (ht : t ∈ window l j ε) :
    ε ≤ 8 * j * Rounding.error t ∧ ε * (l * Rounding.error t) ≤ 1 := by
  change (l:ℝ)*ε ≤ ‖probe l j t‖ at ht
  rw [probe,norm_mul] at ht
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < l by exact_mod_cast hl)
    exact ht.trans (mul_le_mul (comb_norm _ _) (phase_high _ _) (norm_nonneg _)
      (Nat.cast_nonneg _))
  have hk := ht.trans (mul_le_mul_of_nonneg_left (one_phase _) (norm_nonneg _))
  have he : 0 ≤ Rounding.error t := abs_nonneg _
  linarith only [comb_decay l t,mul_le_mul_of_nonneg_right hk he]

end PMix.Motion
