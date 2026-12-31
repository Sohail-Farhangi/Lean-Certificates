module

public import PMix.TraceVal

/-!
# The real places of the rounded eigenvector sum (§3)

At a place whose eigenvalue is different from the reference multiplier,
the unrounded part vanishes by left-right eigenvector orthogonality.
At a place above the reference multiplier it is instead bounded on the
annulus. The constants below are independent of both time and frequency.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix

namespace PMix.Rounding

variable {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l : ℝ}

section RealPlaces

variable {v : Fin d → ℝ} {β : ℝ}

/-- Orthogonality does not require a basis of eigenvectors. -/
theorem eigen_orthogonal (hl : Eigen D l) (hv : RightEigen D v β) (hne : β ≠ l) :
    ∑ i, l^i.val * v i = 0 := by
  have he : β * (∑ i, l^i.val * v i) = l * (∑ i, l^i.val * v i) := by
    calc
      _ = ∑ i, l^i.val * (∑ j, (D i j : ℝ) * v j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [hv i]
        ring
      _ = ∑ j, (powers d l ᵥ* D.map (Int.cast : ℤ → ℝ)) j * v j := by
        simp only [vecMul, dotProduct, powers, Matrix.map_apply, sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ = _ := by
        unfold Eigen at hl
        rw [hl]
        simp only [Pi.smul_apply, smul_eq_mul, powers, mul_sum, mul_assoc]
  have hz : (β - l) * (∑ i, l^i.val * v i) = 0 := by rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- Includes the exponentially small estimate when β > 1 as well as the
growth bound when β is the reciprocal of an expanding conjugate. -/
theorem trace_small_of_ne (hl : Eigen D l) (hv : RightEigen D v β)
    (hb : 0 < β) (hne : β ≠ l) (u : ℝ) (j : ℕ) :
    |traceVal v β l u j| ≤ β⁻¹ ^ j * ∑ i, (1/2 : ℝ) * |v i| :=
  trace_small hb (eigen_orthogonal hl hv hne) u j

/-- At the matching real place, the unrounded contribution is independent
of time. This identity holds for arbitrary v. -/
theorem trace_matching_eq (v : Fin d → ℝ) (hl : l ≠ 0) (u : ℝ) (j : ℕ) :
    traceVal v l l u j =
      u * (∑ i, l^i.val * v i) + l⁻¹ ^ j * ∑ i, residual d l u j i * v i := by
  have he : ∑ i, exactRow d l u j i * v i = l^j * (u * ∑ i, l^i.val * v i) := by
    simp only [mul_sum, exactRow, pow_add]
    apply sum_congr rfl
    intro i _
    ring
  simp only [residual, sub_mul, sum_sub_distrib, he, traceVal, evalRow]
  rw [mul_sub, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hl)]
  ring

theorem trace_matching_bound (v : Fin d → ℝ) (hl : 1 ≤ l) {b u : ℝ}
    (hu : |u| ≤ b) (j : ℕ) :
    |traceVal v l l u j| ≤ b * |∑ i, l^i.val * v i| + ∑ i, (1/2 : ℝ) * |v i| := by
  have hp := zero_lt_one.trans_le hl
  have hn := (inv_pos.mpr hp).le
  rw [trace_matching_eq v hp.ne']
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hn _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hn (inv_le_one_of_one_le₀ hl))).trans ?_
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_residual]
    exact mul_le_mul_of_nonneg_right (error_le_half _) (abs_nonneg _)

end RealPlaces

section Embeddings

variable {K : Type*} [Field K] {v : Fin d → K} {β : K}
variable {F : Type*} [FunLike F K ℝ] [RingHomClass F K ℝ]

theorem RightEigen.map (h : RightEigen D v β) (σ : F) :
    RightEigen D (fun i => σ (v i)) (σ β) := by
  intro i
  simpa only [map_sum, map_mul, map_intCast] using congrArg σ (h i)

theorem map_evalRow (σ : F) (v : Fin d → K) (k : Fin d → ℤ) :
    σ (evalRow v k) = evalRow (fun i => σ (v i)) k := by
  simp only [evalRow, map_sum, map_mul, map_intCast]

theorem map_traceVal (σ : F) (v : Fin d → K) (β : K) (l u : ℝ) (j : ℕ) :
    σ (traceVal v β l u j) = traceVal (fun i => σ (v i)) (σ β) l u j := by
  simp only [traceVal, map_mul, map_pow, map_inv₀, map_evalRow]

theorem trace_small_map (σ : F) (hl : Eigen D l) (hv : RightEigen D v β)
    (hb : 0 < σ β) (hne : σ β ≠ l) (u : ℝ) (j : ℕ) :
    |σ (traceVal v β l u j)| ≤ (σ β)⁻¹ ^ j * ∑ i, (1/2 : ℝ) * |σ (v i)| := by
  rw [map_traceVal]
  exact trace_small_of_ne hl (hv.map σ) hb hne u j

/-- Uniform bound at every expanding real place, including the one mapping
the eigenvalue to l. -/
theorem trace_bounded_map (σ : F) (hl : Eigen D l) (hv : RightEigen D v β)
    (hb : 1 ≤ σ β) {b u : ℝ} (hu : |u| ≤ b) (j : ℕ) :
    |σ (traceVal v β l u j)| ≤
      b * |∑ i, l^i.val * σ (v i)| + ∑ i, (1/2 : ℝ) * |σ (v i)| := by
  by_cases h : σ β = l
  · rw [map_traceVal, h]
    exact trace_matching_bound (fun i => σ (v i)) (h ▸ hb) hu j
  have hp := zero_lt_one.trans_le hb
  refine (trace_small_map σ hl hv hp h u j).trans ?_
  rw [eigen_orthogonal hl (hv.map σ) h, abs_zero, mul_zero, zero_add]
  exact mul_le_of_le_one_left
    (sum_nonneg fun _ _ => mul_nonneg (half_pos zero_lt_one).le (abs_nonneg _))
    (pow_le_one₀ (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ hb))

end Embeddings

end PMix.Rounding
