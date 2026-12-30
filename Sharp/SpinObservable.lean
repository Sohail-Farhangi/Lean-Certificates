module

public import Sharp.BooleanSkew
public import Sharp.Observable

/-! # A bounded real observable with the optimal mean -/

@[expose] public section

noncomputable section
open Real MeasureTheory

namespace Sharp

open scoped ENNReal

def spinFunc (s : ℝ) (z : SignSpace) : ℝ :=
  (√(alpha s) + spin z) / √(1 + alpha s)

theorem spinFunc_meas (s : ℝ) : Measurable (spinFunc s) :=
  (measurable_const.add spin_meas).div_const _

theorem spinFunc_bound (s : ℝ) (z : SignSpace) :
    ‖spinFunc s z‖ ≤ (√(alpha s)+1) / √(1+alpha s) := by
  unfold spinFunc
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg (1 + alpha s))]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  simpa only [spin,abs_of_nonneg (sqrt_nonneg _),abs_sgn] using
    abs_add_le (√(alpha s)) (spin z)

variable (ν : Measure BoolDual) [IsProbabilityMeasure ν] {s : ℝ}

theorem spinFunc_lp (s : ℝ) (p : ℝ≥0∞) : MemLp (spinFunc s) p (signLaw ν) :=
  MemLp.of_bound (spinFunc_meas s).aestronglyMeasurable _
    (Filter.Eventually.of_forall (spinFunc_bound s))

theorem spin_int : Integrable spin (signLaw ν) :=
  Integrable.of_bound spin_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,spin,abs_sgn])

theorem spinFunc_mean (hs : 2 < s) :
    (∫ z, spinFunc s z ∂signLaw ν) = √(beta s) := by
  rw [beta_form hs,sqrt_div (alpha_pos hs).le]
  unfold spinFunc
  rw [integral_div, integral_add (integrable_const _) (spin_int ν),spin_mean]
  simp

theorem spinFunc_corr (hs : 2 < s) (g : BoolGroup) :
    (∫ z, spinFunc s ((signAction ν).T g z) * spinFunc s z ∂signLaw ν) =
      (alpha s + (∫ ω, chi g ω ∂ν)) / (1 + alpha s) := by
  let μ := signLaw ν
  let S := signAction ν
  let v := fun z => spin (S.T g z)
  have hv : Integrable v μ := by
    apply Integrable.of_bound (spin_meas.comp (S.mp g).measurable).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact (abs_sgn _).le
  have hv0 : (∫ z, v z ∂μ) = 0 := by
    exact (MeasurePreserving.integral_comp' (f := S.equiv g) (S.mp g) spin).trans (spin_mean ν)
  have hi : Integrable (fun z => v z * spin z) μ := by
    apply Integrable.of_bound (hv.aestronglyMeasurable.mul (spin_int ν).aestronglyMeasurable) 1
    exact Filter.Eventually.of_forall fun z => by
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, v, spin, abs_sgn,one_mul,le_refl]
  have ha := alpha_pos hs
  have e (z : SignSpace) :
      spinFunc s (S.T g z) * spinFunc s z =
        (alpha s + √(alpha s) * (v z + spin z) + v z * spin z) / (1+alpha s) := by
    change (√(alpha s) + v z) / _ * ((√(alpha s) + spin z) / _) = _
    rw [div_mul_div_comm,← sq,Real.sq_sqrt (by positivity : 0 ≤ 1 + alpha s)]
    congr 1
    nlinarith [Real.sq_sqrt ha.le]
  change (∫ z, spinFunc s (S.T g z) * spinFunc s z ∂μ) = _
  simp only [e]
  have hj : Integrable (fun z => √(alpha s) * (v z + spin z)) μ :=
    (hv.add (spin_int ν)).const_mul _
  have hk : Integrable (fun z => alpha s + √(alpha s) * (v z + spin z)) μ :=
    (integrable_const _).add hj
  have hc : (∫ z, v z * spin z ∂μ) = ∫ ω, chi g ω ∂ν := spin_corr ν g
  have hm : (∫ z, spin z ∂μ) = 0 := spin_mean ν
  rw [integral_div,integral_add hk hi,hc,integral_add (integrable_const _) hj,
    integral_const_mul,integral_add hv (spin_int ν),hv0,hm,integral_const]
  simp [μ]

end Sharp
