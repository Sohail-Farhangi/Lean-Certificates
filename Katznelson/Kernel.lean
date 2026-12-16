module
public import Katznelson.Spectral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniformity in the left endpoint in Wiener's estimate. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

def kernel (a : ℤ) (m : ℕ) (t : Torus) : ℂ :=
  (∑ k ∈ range (m+1), ch (a + (k:ℤ)) t) / (↑(m+1:ℕ):ℂ)

theorem kernel_cont (a : ℤ) (m : ℕ) : Continuous (kernel a m) := by
  unfold kernel
  exact (continuous_finsetSum _ fun _ _ => ch_cont _).div_const _

theorem kernel_bound (a : ℤ) (m : ℕ) (t : Torus) : ‖kernel a m t‖ ≤ 1 := by
  rw [kernel,norm_div,Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity),one_mul]
  apply (norm_sum_le _ _).trans
  simp

theorem kernel_tendsto {t : Torus} (ht : t ≠ 0) (a : ℕ → ℤ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => kernel (a i) (m i) t) atTop (𝓝 0) := by
  have hm' : Tendsto (fun i => ((m i+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_atTop_mono (fun i => Nat.le_succ _) hm)
  refine squeeze_zero_norm (a := fun i => (2 / ‖ch 1 t - 1‖) * ((m i + 1:ℕ):ℝ)⁻¹) ?_ ?_
  · intro i
    unfold kernel
    simp_rw [ch_add,ch_nat,← mul_sum]
    rw [geom_sum_eq (ch_one_ne ht),norm_div,Complex.norm_natCast,norm_mul,ch_norm,
      one_mul,norm_div,div_eq_mul_inv]
    have hle := norm_sub_le (ch 1 t ^ (m i+1)) 1
    rw [norm_pow,ch_norm,one_pow,norm_one] at hle
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
  · simpa only [Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp hm').const_mul (2 / ‖ch 1 t - 1‖)

variable (μ : Measure Torus) [IsFiniteMeasure μ]

theorem ch_integrable (n : ℤ) : Integrable (ch n) μ :=
  (ch_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kernel_integral (a : ℤ) (m : ℕ) (x : Torus) :
    (∫ y, kernel a m (x-y) ∂μ) =
      (∑ k ∈ range (m+1), ch (a+k) x * conj (fourier μ (a+k))) / (↑(m+1:ℕ):ℂ) := by
  simp only [kernel,div_eq_mul_inv,sub_eq_add_neg,ch_add',ch_neg',fourier]
  rw [integral_mul_const,integral_finsetSum]
  · simp_rw [integral_const_mul,integral_conj]
  · intro k _
    apply Integrable.const_mul
    exact (ch_cont _).star.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kernel_squares (a : ℤ) (m : ℕ) :
    (∫ x, (∫ y, kernel a m (x-y) ∂μ) ∂μ) =
      ((↑((∑ k ∈ range (m+1), ‖fourier μ (a+k)‖ ^ 2) / (↑(m+1:ℕ):ℝ))):ℂ) := by
  simp_rw [kernel_integral,div_eq_mul_inv]
  rw [integral_mul_const,integral_finsetSum]
  · simp_rw [integral_mul_const]
    simp only [fourier,Complex.mul_conj,Complex.ofReal_mul, Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.sq_norm]
  · intro k _
    exact (ch_integrable μ _).mul_const _

theorem integral_kernel_cont (a : ℤ) (m : ℕ) :
    Continuous (fun x => ∫ y, kernel a m (x-y) ∂μ) := by
  simp_rw [kernel_integral]
  exact (continuous_finsetSum _ (fun _ _ => (ch_cont _).mul continuous_const)).div_const _

theorem kernel_inner_limit (hμ : ∀ x, μ {x} = 0) (x : Torus)
    (a : ℕ → ℤ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => ∫ y, kernel (a i) (m i) (x-y) ∂μ) atTop (𝓝 0) := by
  have hne : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]; simp only [not_not]; exact hμ x
  have he := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun i y => kernel (a i) (m i) (x-y)) (f := fun _ => 0) (fun _ => 1)
    (fun i => ((kernel_cont _ _).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (integrable_const _) (fun i => ae_of_all _ fun y => kernel_bound _ _ _)
    (hne.mono fun _ h => kernel_tendsto (sub_ne_zero.mpr (Ne.symm h)) a hm)
  simpa using he

theorem wiener (hμ : ∀ x, μ {x} = 0)
    (a : ℕ → ℤ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => (∑ k ∈ range (m i+1), ‖fourier μ (a i+k)‖ ^ 2) /
      (↑(m i+1:ℕ):ℝ)) atTop (𝓝 0) := by
  have he := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun i x => ∫ y, kernel (a i) (m i) (x-y) ∂μ)
    (f := fun _ => 0) (fun _ => 1 * μ.real Set.univ)
    (fun i => (integral_kernel_cont μ _ _).aestronglyMeasurable)
    (integrable_const _)
    (fun _ => ae_of_all _ fun _ =>
      norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => kernel_bound _ _ _))
    (ae_of_all _ fun x => kernel_inner_limit μ hμ x a hm)
  simp_rw [kernel_squares,integral_zero] at he
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using
    (Complex.continuous_re.tendsto _).comp he

end Katznelson
end
