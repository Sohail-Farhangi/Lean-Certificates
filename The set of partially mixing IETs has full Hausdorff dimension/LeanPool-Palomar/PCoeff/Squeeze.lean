module

public import PCoeff.Boundary
public import Mathlib.Tactic.Linarith

/-! # The safe sum is at least half the hereditary sum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


open Finset

variable {A B f : ℕ → ℝ}

theorem Boundary.squeeze (h : Boundary A B f) (n : ℕ) : A n ≤ 2 * B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let N := (n+1)/2
    have he (j : ℕ) (hj : j ∈ range N) :
        f j * A (n - (2*j+1)) ≤ (f j / B (2*j+1)) * (2 * B n) := by
      have hm : 2*j+1 ≤ n := by
        have := mem_range.mp hj
        unfold N at this
        omega
      have ha := h.append (n-(2*j+1)) (2*j+1)
      rw [Nat.sub_add_cancel hm] at ha
      rw [div_mul_eq_mul_div,le_div_iff₀ (h.pos _),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (h.nonneg j)
      exact (mul_le_mul_of_nonneg_right (ih (n-(2*j+1)) (by omega)) (h.pos _).le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha (by norm_num))
    have hb := (h.bad n).trans (sum_le_sum he)
    rw [← sum_mul] at hb
    have hh := hb.trans (mul_le_mul_of_nonneg_right (h.cost N)
      (mul_nonneg (by norm_num) (h.pos n).le))
    linarith

end Pressure
end PMix.Fixed
