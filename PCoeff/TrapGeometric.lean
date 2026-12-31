module

public import PCoeff.TrapSchedule

/-! # Combining the two geometric estimates -/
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


theorem Schedule.price (h : Schedule C L T J n) (j : ℕ)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hR : 0 ≤ R) (hK : 0 ≤ K) :
    R * exp j * (exp j * (D * width (J*n*j)^(-(L/n))*M * (4*exp (-(T/2)*j))) +
      exp (C*n*j)*(K*shrink^(J*n*j))) ≤
      (R * (4*D*M+K)) * (1/2)^j := by
  have h₁ := mul_le_mul_of_nonneg_left (h.coarse_decay j)
    (by positivity : 0 ≤ R*(4*D*M))
  have h₂ := mul_le_mul_of_nonneg_left (h.fine_decay j) (mul_nonneg hR hK)
  refine le_trans (le_of_eq ?_) ((add_le_add h₁ h₂).trans_eq ?_) <;> ring

end Incidence

end PMix.Fixed
