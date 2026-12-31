module

public import PCoeff.LinearSlab

/-! # Keeping the translated strips in one fixed ball -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Band
open Matrix Finset Metric
open scoped Matrix
variable {x y z : Space d} {i j : Fin d} {m n : ℕ} {t : ℝ}


theorem within_ball (ht : 0 < t) (hn : n < ⌊1/t⌋₊+1) (hx : x ∈ moved y i t n) :
    x ∈ closedBall (0 : Space d) 4 := by
  have hh : (n:ℝ)*t ≤ 1 := (le_div_iff₀ ht).mp
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ hn)).trans (Nat.floor_le (by positivity)))
  have hs : ‖shift i t n‖ ≤ 3 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
    intro j
    rw [Real.norm_eq_abs,shift]
    by_cases he : j = i
    · subst j
      rw [Pi.single_eq_same,abs_of_nonneg (by positivity)]
      linarith
    simp [Pi.single_eq_of_ne he]
  rw [mem_closedBall,dist_zero_right]
  have h₁ : ‖x+shift i t n‖ ≤ 1 := hx.1
  rw [← add_sub_cancel_right x (shift i t n)]
  exact (norm_sub_le _ _).trans (by linarith only [h₁,hs])

end Band

end Radial

end PMix.Fixed
