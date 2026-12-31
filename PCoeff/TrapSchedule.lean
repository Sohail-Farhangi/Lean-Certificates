module

public import PCoeff.TrapPrepare

/-! # Geometric decay of both the overlap and the cardinality term -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}

open Real
variable {T U₀ W : ℝ} {J : ℕ}


theorem two_exp (j : ℕ) : (2:ℝ)^j ≤ exp j := by
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he j

theorem exp_half (j : ℕ) : exp (-(j:ℝ)) ≤ (1/2)^j := by
  rw [exp_neg,div_pow,one_pow,one_div]
  exact inv_anti₀ (by positivity) (two_exp j)

variable (h : Schedule C L T J n)
include h

theorem Schedule.fine (j : ℕ) : width (J*n*j) ≤ 4*exp (-(T/2)*j) := by
  rw [width_eq,neg_mul]
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 4))
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg h.delay) (Nat.cast_nonneg _)

theorem Schedule.coarse_decay (j : ℕ) :
    exp j * (exp j * ((width (J*n*j))^(-(L/n)) * exp (-(T/2)*j))) ≤ (1/2)^j := by
  rw [width_loss J h.pos,h.match_rate,← exp_add,← exp_add,← exp_add]
  exact (exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) j])).trans (exp_half j)

theorem Schedule.fine_decay (j : ℕ) :
    exp j * (exp (C*n*j) * shrink^(J*n*j)) ≤ (1/2)^j := by
  rw [shrink_eq,← exp_add,← exp_add]
  have hh := mul_le_mul_of_nonneg_right h.fast (Nat.cast_nonneg n)
  have hi : 1 + C*n + -(rate J/8)*n ≤ -1 := by
    linarith only [hh,show (1:ℝ) ≤ n by exact_mod_cast h.pos]
  refine (exp_le_exp.mpr ?_).trans (exp_half j)
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg j)]

end Incidence

end PMix.Fixed
