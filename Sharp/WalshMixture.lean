module

public import Sharp.BooleanLaw

/-! # Tuning a character law at every Hamming radius -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ENNReal

section
variable {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def mix (t : ℝ) : Measure X := ENNReal.ofReal t • μ + ENNReal.ofReal (1-t) • ν

theorem mix_prob {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsProbabilityMeasure (mix μ ν t) := by
  constructor
  rw [mix,Measure.add_apply, Measure.smul_apply, Measure.smul_apply,measure_univ,measure_univ]
  simp only [smul_eq_mul,mul_one,← ENNReal.ofReal_add ht (sub_nonneg.mpr ht'),
    add_sub_cancel,ENNReal.ofReal_one]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem mix_integral {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {f : X → ℝ} (h₁ : Integrable f μ) (h₂ : Integrable f ν) :
    (∫ x, f x ∂mix μ ν t) = t * (∫ x, f x ∂μ) + (1-t)*(∫ x, f x ∂ν) := by
  rw [mix, integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
    (h₂.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (sub_nonneg.mpr ht'),smul_eq_mul,smul_eq_mul]
end

def walLaw (s : ℝ) (b : Block) : Measure (Cube b.n) :=
  if s ≤ b.p then mix (degreeLaw b) (flatLaw (Cube b.n)) (alpha s / alpha b.p)
  else flatLaw (Cube b.n)

theorem walLaw_prob {s : ℝ} (hs : 2 < s) (b : Block) : IsProbabilityMeasure (walLaw s b) := by
  unfold walLaw
  split
  next h =>
    exact mix_prob (degreeLaw b) (flatLaw (Cube b.n)) (div_nonneg (alpha_pos hs).le (alpha_pos b.big).le)
      ((div_le_one (alpha_pos b.big)).mpr (alpha_mono hs h))
  next => infer_instance

theorem walLaw_integral {s : ℝ} (hs : 2 < s) {b : Block} (h : s ≤ b.p) (x : Cube b.n)
    (hx : wt x = b.d) : (∫ y, wal x y ∂walLaw s b) = -alpha s := by
  have hne : x ≠ 0 := fun e => b.dp.ne' (hx.symm.trans (wt_eq_zero.mpr e))
  have hp := alpha_pos b.big
  rw [walLaw, ite_eq_left h, mix_integral _ _ (div_nonneg (alpha_pos hs).le hp.le)
    ((div_le_one hp).mpr (alpha_mono hs h)) Integrable.of_finite Integrable.of_finite,
    degree_one _ _ hx,flatLaw_integral,wal_sum,ite_eq_right hne,zero_div,mul_zero,add_zero,
    mul_neg,div_mul_cancel₀ _ hp.ne']

end Sharp
