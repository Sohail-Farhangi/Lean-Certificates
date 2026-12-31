module

public import PMix.Rounding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Phase separation and short aligned sums (§7.1)

Our additive phase takes turns, not radians, as its argument. A lower
bound on distance from the integer lattice costs at least four times the
square of that bound in the norm of a sum of two unit phases.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace PMix.Tower

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * ↑(2 * π * t))

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] theorem phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  rw [show Complex.I * ↑(2 * π * (n : ℝ)) = ↑n * (2 * ↑π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem phase_mod (x : ℝ) : phase (x - round x) = phase x := by
  calc
    _ = phase (x - round x) * phase (round x) := by simp
    _ = _ := by rw [← phase_add, sub_add_cancel]

theorem phase_pow (x : ℝ) (n : ℕ) : phase x ^ n = phase (n * x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← phase_add, Nat.cast_succ, add_mul, one_mul]

theorem norm_phase_sub_one (t : ℝ) :
    ‖phase t - 1‖ = 2 * |sin (π * t)| := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
    show 2 * π * t / 2 = π * t by ring]

theorem norm_phase_sub (x y : ℝ) : ‖phase x - phase y‖ = ‖phase (x-y) - 1‖ := by
  have h : phase x - phase y = (phase (x-y) - 1) * phase y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_phase, mul_one]

theorem phase_gap (x y : ℝ) :
    4 * Rounding.error (x-y) ≤ ‖phase x - phase y‖ := by
  let t := x-y-round (x-y)
  have h : |π * t| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left
      (show |t| ≤ 1/2 from abs_sub_round (x-y)) pi_pos.le]
  have hl := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at hl
  rw [norm_phase_sub, ← phase_mod (x-y), norm_phase_sub_one]
  change 4 * |t| ≤ 2 * |sin (π * t)|
  linarith only [hl]

theorem pair_loss {x y τ : ℝ} (ht : 0 ≤ τ) (h : τ ≤ Rounding.error (x-y)) :
    ‖phase x + phase y‖ ≤ 2 - 4 * τ^2 := by
  have hd := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans (phase_gap x y)
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * τ) hd 2
  have hp := parallelogram_law_with_norm ℂ (phase x) (phase y)
  rw [norm_phase, norm_phase] at hp
  linarith only [hs,hp,sq_nonneg (‖phase x + phase y‖ - 2)]

theorem phase_real (t : ℝ) : (phase t).re = cos (2*π*t) := by
  rw [phase, mul_comm, Complex.exp_ofReal_mul_I_re]

theorem phase_real_lower {t : ℝ} (ht : |t| ≤ 1/8) : 1/2 ≤ (phase t).re := by
  rw [phase_real, ← Real.cos_abs, ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  linarith only [mul_le_mul_of_nonneg_left ht pi_pos.le, pi_pos]

theorem pulse_lower {M : ℕ} {t : ℝ} (ht : M * |t| ≤ 1/8) :
    (M : ℝ) / 2 ≤ ‖∑ j ∈ range M, phase (j * t)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have h : ∀ j ∈ range M, (1:ℝ)/2 ≤ (phase (j * t)).re := by
    intro j hj
    apply phase_real_lower
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (abs_nonneg _)).trans ht
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_one_div] using sum_le_sum h

end PMix.Tower
