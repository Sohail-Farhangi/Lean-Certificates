module

public import PCoeff.TrapSum

/-! # The dyadic comparison level and its exponential costs -/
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


def rate (J : ℕ) := log 2 * J

theorem choose_rate (C : ℝ) : ∃ J : ℕ, C + 4 ≤ rate J / 8 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (8*(C+4)/log 2)
  exact ⟨J,by unfold rate; linarith only [(div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp hJ]⟩

theorem shrink_eq (J n j : ℕ) :
    shrink^(J*n*j) = exp (-(rate J/8)*n*j) := by
  rw [shrink,← exp_nat_mul]
  unfold rate
  push_cast
  congr 1
  ring

theorem width_eq (J n j : ℕ) :
    width (J*n*j) = exp (-rate J*n*j) := by
  rw [width,shrink_eq,← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem width_loss (J : ℕ) (hn : 0 < n) (j : ℕ) (L : ℝ) :
    width (J*n*j) ^ (-(L/n)) = exp (rate J * L * j) := by
  rw [width_eq,← exp_mul]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

end Incidence

end PMix.Fixed
