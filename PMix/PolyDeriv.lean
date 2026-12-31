module

public import PMix.Parseval
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Derivative bootstrap on oversampled grids -/
@[expose] public section
noncomputable section
open PMix.Tower Finset Real
namespace PMix.Sampling

variable {G i : ℕ} {S : Finset ℕ} {a : ℕ → ℂ}

def damp (G : ℕ) (a : ℕ → ℂ) (i : ℕ) :=
    a i * Complex.I * ↑(2 * π * (i:ℝ)) / ((G:ℂ)/2)

theorem damp_le (hg : 0 < G) (hi : 16*i ≤ G) (ha : ‖a i‖ ≤ 1) :
    ‖damp G a i‖ ≤ 1 := by
  rw [damp,norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_div,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by simp]
  apply (div_le_iff₀ (by positivity)).mpr
  have he : 16 * (i:ℝ) ≤ G := by exact_mod_cast hi
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  linarith only [he,mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg i)]

theorem poly_deriv (hg : 0 < G) (S : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (poly S a) ((G:ℂ)/2 * poly S (damp G a) x) x := by
  unfold poly
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have he : HasDerivAt (fun y : ℝ ↦ 2 * π * (y * i)) (2 * π * (i:ℝ)) x := by
    simpa using (((hasDerivAt_id' x).mul_const (i:ℝ)).const_mul (2*π))
  have h := ((he.ofReal_comp.const_mul Complex.I).cexp.const_mul (a i))
  apply h.congr_deriv
  unfold damp phase
  have hg' : (G:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp

theorem continuous_poly (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (poly S a) :=
  continuous_iff_continuousAt.mpr fun x ↦ (poly_deriv (G:=1) (by decide) S a x).continuousAt

end PMix.Sampling
