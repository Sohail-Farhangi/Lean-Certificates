module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-!
# An explicit exponential bound for the elementary Bohr coloring

This estimate deliberately favors a simple certified absolute constant over
optimizing it. It converts the factorial denominator used in Section 2 into
the stated shape `exp ((C * d^2)^d)`.
-/

@[expose] public section
noncomputable section

namespace NilBohr.BohrNumericalBound

/-- The constant is not intended to be sharp. -/
theorem factorial_exponential_bound (d : ℕ) (hd : 0 < d) :
    6 * (d : ℝ) * (((4096 * d ^ 2) ^ d).factorial : ℝ) ≤
      Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) := by
  let N : ℕ := (4096 * d ^ 2) ^ d
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by positivity
  have hbase : 1 ≤ 4096 * d ^ 2 := by
    have : 0 < d ^ 2 := by positivity
    omega
  have hN1 : 1 ≤ N := one_le_pow₀ hbase
  have hNr1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNr0 : 0 < (N : ℝ) := by positivity
  have hNcast : (N : ℝ) = (4096 * (d : ℝ) ^ 2) ^ d := by
    simp [N]
  have hlogN : Real.log (N : ℝ) ≤ 4098 * (d : ℝ) ^ 2 := by
    rw [hNcast, Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlogC := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4096)
    have hlogd := Real.log_le_self hd0.le
    norm_num only [Nat.cast_ofNat]
    calc
      (d : ℝ) * (Real.log 4096 + 2 * Real.log (d : ℝ))
          ≤ (d : ℝ) * (4096 + 2 * (d : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hd0.le
            linarith
      _ ≤ 4098 * (d : ℝ) ^ 2 := by nlinarith
  have hlog6d : Real.log (6 * (d : ℝ)) ≤ 6 * (d : ℝ) :=
    Real.log_le_self (by positivity)
  have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
    exact_mod_cast Nat.factorial_le_pow N
  have hdPow : (d : ℝ) ^ 2 ≤ (4 : ℝ) ^ d := by
    have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (show d < 2 ^ d from Nat.lt_two_pow_self).le
    calc
      (d : ℝ) ^ 2 ≤ ((2 : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = (4 : ℝ) ^ d := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have h8192 : (8192 : ℝ) ≤ (8192 : ℝ) ^ d :=
    le_self_pow₀ (by norm_num) (by omega)
  have hpoly : 4104 * (d : ℝ) ^ 2 ≤ (32768 : ℝ) ^ d := by
    calc
      4104 * (d : ℝ) ^ 2 ≤ 8192 * (d : ℝ) ^ 2 := by nlinarith [sq_nonneg (d : ℝ)]
      _ ≤ (8192 : ℝ) ^ d * (4 : ℝ) ^ d := mul_le_mul h8192 hdPow (by positivity) (by positivity)
      _ = (32768 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have hbound : Real.log (6 * (d : ℝ) * (N : ℝ) ^ N) ≤
      (134217728 * (d : ℝ) ^ 2) ^ d := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    calc
      Real.log (6 * (d : ℝ)) + (N : ℝ) * Real.log (N : ℝ)
          ≤ 6 * (d : ℝ) + (N : ℝ) * (4098 * (d : ℝ) ^ 2) := by
            gcongr
      _ ≤ 4104 * (d : ℝ) ^ 2 * (N : ℝ) := by
        have hdSq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hNr1 (show 0 ≤ (d : ℝ) ^ 2 by positivity)
        nlinarith
      _ ≤ (32768 : ℝ) ^ d * (N : ℝ) := mul_le_mul_of_nonneg_right hpoly hNr0.le
      _ = (134217728 * (d : ℝ) ^ 2) ^ d := by
        rw [hNcast, ← mul_pow]
        congr 1
        ring
  calc
    6 * (d : ℝ) * (N.factorial : ℝ) ≤ 6 * (d : ℝ) * (N : ℝ) ^ N := by gcongr
    _ ≤ Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) :=
      Real.le_exp_of_log_le hbound

theorem factorial_exponential_bound_div (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    6 * (d : ℝ) * (((4096 * d ^ 2) ^ d).factorial : ℝ) / ε ≤
      Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) / ε :=
  div_le_div_of_nonneg_right (factorial_exponential_bound d hd) hε.le

end NilBohr.BohrNumericalBound
