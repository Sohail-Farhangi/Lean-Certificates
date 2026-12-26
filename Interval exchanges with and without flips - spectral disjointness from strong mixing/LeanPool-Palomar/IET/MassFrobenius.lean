module

public import IET.MassMatrix

/-! # From normalized prefix products to backward positive matrices -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι]

def frob (A : Matrix ι ι ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

theorem frob_sq (A : Matrix ι ι ℂ) :
    frob A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frob, Real.sq_sqrt (by positivity)]

/-- Matrix with entries scaled by the relative input/output widths and
the inverse square root of the time expansion. -/
def normalized (B : Matrix ι ι ℂ) (w v : ι → ℝ) (b : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun j i => ((Real.sqrt (w j / (b * v i))) : ℂ) * B j i

theorem frob_normalized (B : Matrix ι ι ℂ) {w v : ι → ℝ} {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hb : 0 ≤ b) :
    frob (normalized B w v b) = size B w v b := by
  unfold frob size
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [normalized, Matrix.of_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hw j) (mul_nonneg hb (hv i)))]

theorem gram_trace (A : Matrix ι ι ℂ) :
    (A * Aᴴ).trace = (frob A ^ 2 : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frob_sq, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.mul_conj' (A i j)

theorem gram_entry (A : Matrix ι ι ℂ) (i j : ι) :
    ‖(A * Aᴴ) i j‖ ≤ frob A ^ 2 := by
  have hb (i : ι) : (∑ k, ‖A i k‖ ^ 2) ≤ frob A ^ 2 := by
    rw [frob_sq]
    exact Finset.single_le_sum (f := fun r => ∑ k, ‖A r k‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have he : (∑ k, ‖A i k * Aᴴ k j‖) ≤
      ∑ k, (‖A i k‖ ^ 2 + ‖A j k‖ ^ 2) / 2 := by
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
    nlinarith [sq_nonneg (‖A i k‖ - ‖A j k‖)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at he
  linarith [hb i, hb j]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem gram_integrable {F : X → Matrix ι ι ℂ} (hm : ∀ i j, Measurable (fun x => F x i j))
    (hi : Integrable (fun x => frob (F x) ^ 2) μ) (i j : ι) :
    Integrable (fun x => (F x * (F x)ᴴ) i j) μ := by
  apply hi.mono' _ (.of_forall fun x => gram_entry (F x) i j)
  apply Measurable.aestronglyMeasurable
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

end IET.Mass
end
