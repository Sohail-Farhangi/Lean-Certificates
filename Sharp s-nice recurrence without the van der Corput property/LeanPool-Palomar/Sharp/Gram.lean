module

public import Sharp.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The integrated Gram form and its mean lower bound -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {I : Type} [Fintype I]

def linComb (a : I → ℝ) (Y : I → X → ℂ) (x : X) := ∑ i, (a i:ℂ) * Y i x

theorem linComb_mem (a : I → ℝ) (Y : I → X → ℂ) (hy : ∀ i, MemLp (Y i) 2 μ) :
    MemLp (linComb a Y) 2 μ :=
  memLp_finsetSum _ fun i _ => (hy i).const_mul (a i)

omit [MeasurableSpace X] in
theorem linComb_sq (a : I → ℝ) (Y : I → X → ℂ) (x : X) :
    ‖linComb a Y x‖^2 =
      ∑ i, ∑ j, a i * a j * (Y i x * conj (Y j x)).re := by
  have hc : linComb a Y x * conj (linComb a Y x) =
      ∑ i, ∑ j, (a i:ℂ) * a j * (Y i x * conj (Y j x)) := by
    unfold linComb
    rw [map_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [Complex.mul_conj] at hc
  have h := congrArg Complex.re hc
  have e (r : ℝ) (w : ℂ) : ((r:ℂ)*w).re = r*w.re := by simp
  simpa only [Complex.normSq_eq_norm_sq,Complex.ofReal_re,Complex.re_sum,← Complex.ofReal_mul,
    e] using h

theorem integrated_gram (a : I → ℝ) (Y : I → X → ℂ) (hy : ∀ i, MemLp (Y i) 2 μ) :
    (∫ x, ‖linComb a Y x‖^2 ∂μ) =
      ∑ i, ∑ j, a i * a j * (∫ x, Y i x * conj (Y j x) ∂μ).re := by
  have h (i j) : Integrable (fun x => Y i x * conj (Y j x)) μ :=
    (hy i).integrable_mul (hy j).star
  have hh (i j) : Integrable (fun x => a i * a j * (Y i x * conj (Y j x)).re) μ :=
    (h i j).re.const_mul _
  simp_rw [linComb_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hh i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul]
  exact congrArg (a i * a j * ·) (integral_re (h i j))

theorem mean_sq [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_
  have h2 : MemLp f (↑(2:ℕ)) μ := by simpa using hf
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ fun x => norm_nonneg _) ((hf.integrable (by norm_num)).norm)
    h2.integrable_norm_pow'

end Sharp
