module

public import PMix.EventBlock

/-! # Evaluating a rounded row on an expanding eigenvector (§3)
The recurrence is valid over any characteristic zero field. The small-value
estimate uses only the distinguished real embedding. -/
@[expose] public section
noncomputable section
open Finset Matrix
open scoped Matrix

namespace PMix.Rounding

variable {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l : ℝ}
variable {K : Type*} [Field K]

def evalRow (v : Fin d → K) (k : Fin d → ℤ) : K := ∑ i, (k i : K) * v i

def traceVal (v : Fin d → K) (β : K) (l u : ℝ) (j : ℕ) : K :=
  β⁻¹ ^ j * evalRow v (nearest d l u j)

def RightEigen (D : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → K) (β : K) : Prop :=
  ∀ i, (∑ j, (D i j : K) * v j) = β * v i

variable {v : Fin d → K} {β : K}

theorem RightEigen.mul (h : RightEigen D v β) (k : Fin d → ℤ) :
    evalRow v (k ᵥ* D) = β * evalRow v k := by
  simp only [evalRow, vecMul, dotProduct, Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, h i]
  ring

theorem correction_eval (h : RightEigen D v β) (l u : ℝ) (j : ℕ) :
    evalRow v (correction D l u j) = evalRow v (nearest d l u (j+1)) -
      β * evalRow v (nearest d l u j) := by
  rw [← h.mul, correction]
  simp only [evalRow, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]

theorem trace_step (h : RightEigen D v β) (hb : β ≠ 0) (l u : ℝ) (j : ℕ) :
    traceVal v β l u (j+1) - traceVal v β l u j =
      β⁻¹ ^ (j+1) * evalRow v (correction D l u j) := by
  rw [correction_eval h]
  simp only [traceVal, mul_sub, pow_succ, mul_assoc, inv_mul_cancel_left₀ hb]

theorem trace_block (h : RightEigen D v β) (hb : β ≠ 0) (l u : ℝ)
    {a b : ℕ} (hab : a ≤ b) :
    traceVal v β l u b = traceVal v β l u a +
      ∑ j ∈ (Ico a b).filter (fun j ↦ correction D l u j ≠ 0),
        β⁻¹ ^ (j+1) * evalRow v (correction D l u j) := by
  rw [← sub_eq_iff_eq_add']
  rw [← sum_Ico_sub (traceVal v β l u) hab, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [trace_step h hb]
  by_cases hc : correction D l u j = 0
  · simp [hc, evalRow]
  · rw [ite_eq_left hc]

theorem trace_small {v : Fin d → ℝ} {β : ℝ} (hb : 0 < β)
    (ho : ∑ i, l^i.val * v i = 0) (u : ℝ) (j : ℕ) :
    |traceVal v β l u j| ≤ β⁻¹ ^ j * ∑ i, (1/2 : ℝ) * |v i| := by
  have hz : ∑ i, exactRow d l u j i * v i = 0 := by
    simp only [exactRow, pow_add, ← mul_assoc]
    simp_rw [mul_assoc (u*l^j), ← mul_sum, ho, mul_zero]
  have hid : evalRow v (nearest d l u j) = ∑ i, residual d l u j i * v i := by
    simp only [residual, sub_mul, sum_sub_distrib, hz, sub_zero, evalRow]
  rw [traceVal, hid, abs_mul, abs_of_nonneg (pow_nonneg (inv_pos.mpr hb).le _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_pos.mpr hb).le _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_residual]
  exact mul_le_mul_of_nonneg_right (error_le_half _) (abs_nonneg _)

end PMix.Rounding
