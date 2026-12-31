module

public import PCoeff.IncidenceSignal

/-! # Dyadic widths on the eighth-power scale -/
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


def shrink := Real.exp (-(Real.log 2 / 8))

theorem shrink_pos : 0 < shrink := Real.exp_pos _

theorem shrink_lt : shrink < 1 := Real.exp_lt_one_iff.mpr
  (neg_neg_of_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)))

def width (n : ℕ) := (shrink^n)^8

theorem width_pos (n : ℕ) : 0 < width n := pow_pos (pow_pos shrink_pos _) _

theorem width_le (n : ℕ) : width n ≤ 1 :=
  pow_le_one₀ (pow_pos shrink_pos _).le (pow_le_one₀ shrink_pos.le shrink_lt.le)

theorem shrink_pow : shrink^8 = 1/2 := by
  rw [shrink,← Real.exp_nat_mul]
  norm_num
  rw [show -((8:ℝ) * (Real.log 2 / 8)) = -Real.log 2 by ring,
    Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem width_succ (n : ℕ) : width (n+1) = width n / 2 := by
  rw [width,width,pow_succ shrink n,mul_pow,shrink_pow]
  ring

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le shrink_lt).pow 8
  rw [zero_pow (by decide : 8 ≠ 0)] at h
  exact h

end Incidence

end PMix.Fixed
