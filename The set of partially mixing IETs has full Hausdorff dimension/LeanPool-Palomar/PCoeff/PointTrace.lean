module

public import PCoeff.Cloud

/-! # Trace of a positive smoothing kernel against a finite law -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


def traceConst (d : ℕ) := 2*((256:ℝ)^d+1)*(unit d)⁻¹

theorem trace_pos (d : ℕ) : 0 < traceConst d := by
  have h := unit_pos d
  unfold traceConst
  positivity

theorem point_trace (hr : 0 < r) (hp : P.Bound y r A) (x : Space d) :
    2*P.avg (fun i ↦ outer r (r/256) (x-y i)) ≤ traceConst d * A := by
  have hs : 0 < r/256 := by positivity
  have hu := unit_pos d
  have hh := P.sum_event (V := {i | ‖y i-x‖ ≤ r})
    (f := fun i ↦ outer r (r/256) (x-y i))
    (fun i ↦ (abs_of_nonneg (outer_pos hr hs (x-y i))).trans_le
      (add_le_add (bump_bounds hs _).2 (bump_bounds hr _).2)) (by
        intro i hi
        exact outer_zero hr hs (by linarith) ((le_of_not_ge hi).trans_eq (norm_sub_rev _ _)))
  have hv := (le_abs_self _).trans (hh.trans
    (mul_le_mul_of_nonneg_left (hp x r le_rfl) (by positivity)))
  refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold traceConst
  rw [div_pow]
  field_simp

end Radial

end PMix.Fixed
