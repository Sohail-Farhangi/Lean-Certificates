module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Explicit one-dimensional Gaussian tail estimates -/

@[expose] public section

noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Topology

namespace Sharp

open scoped NNReal

def tailC : ℝ := exp (-3/2) / √(2*π)
def tailLower (u : ℝ) := tailC * u⁻¹ * exp (-u^2/2)
def tailUpper (q u : ℝ) := exp (-q*u^2/2)

theorem tailC_pos : 0 < tailC := by unfold tailC; positivity
theorem tailLower_pos {u : ℝ} (hu : 1 ≤ u) : 0 < tailLower u := by
  have : 0 < u := by linarith
  have := tailC_pos
  unfold tailLower
  positivity

theorem std_tail {u : ℝ} (hu : 1 ≤ u) :
    tailLower u ≤ (gaussianReal 0 1).real (Ioi u) := by
  have hup : 0 < u := by linarith
  have hu' := inv_pos.mpr hup
  let s := Ioc u (u+u⁻¹)
  let k := tailC * exp (-u^2/2)
  have hk (x : ℝ) (hx : x ∈ s) : k ≤ gaussianPDFReal 0 1 x := by
    have h : x^2 ≤ u^2 + 3 := by
      have h1 : x^2 ≤ (u+u⁻¹)^2 := pow_le_pow_left₀ (hup.trans hx.1).le hx.2 _
      have h2 : (u⁻¹)^2 ≤ 1 := pow_le_one₀ hu'.le (inv_le_one_of_one_le₀ hu)
      nlinarith [mul_inv_cancel₀ hup.ne']
    simp only [k,tailC,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    rw [div_eq_mul_inv,mul_comm (exp _),mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have hs : s ⊆ Ioi u := fun _ hx => hx.1
  apply le_trans _ (measureReal_mono (μ := gaussianReal 0 1) hs)
  rw [Measure.real,gaussianReal_apply_eq_integral 0 one_ne_zero,ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine le_trans ?_ (setIntegral_mono_on (integrableOn_const (by simp [s]) : IntegrableOn
    (fun _ => k) s volume) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hk)
  rw [setIntegral_const, smul_eq_mul, show volume.real s = u⁻¹ by
    simp [s,Real.volume_real_Ioc,hu'.le]]
  unfold tailLower k
  exact le_of_eq (by ring)


theorem gaussian_chernoff (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    (gaussianReal 0 v).real (Ioi u) ≤ exp ((v:ℝ)*t^2/2 - t*u) := by
  have hi := integral_mono
    ((integrable_const (μ := gaussianReal 0 v) (exp (t*u))).indicator measurableSet_Ioi)
    (integrable_exp_mul_gaussianReal t)
    (show (Ioi u).indicator (fun _ => exp (t*u)) ≤ fun x => exp (t*x) from by
      intro x
      by_cases hx : x ∈ Ioi u
      · simpa [hx] using mul_le_mul_of_nonneg_left (le_of_lt hx) ht
      · simp [hx,(exp_pos _).le])
  rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul] at hi
  change _ ≤ mgf id (gaussianReal 0 v) t at hi
  simp only [mgf_id_gaussianReal,zero_mul,zero_add] at hi
  rwa [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]

theorem sum_tail {u a : ℝ} (ha : a < 1) (hu : 1 ≤ u) :
    (gaussianReal 0 (Real.toNNReal (2*(1-a)))).real (Ioi (2*u)) ≤ tailUpper (2/(1-a)) u := by
  have h : 0 < 1-a := sub_pos.mpr ha
  have hp : 0 < u := by linarith
  refine (gaussian_chernoff _ (div_pos hp h).le _).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 2*(1-a)), tailUpper]
  congr 1
  field_simp
  ring


theorem tail_ratio {t q : ℝ} (ht : t < q) :
    Tendsto (fun u => tailUpper q u / tailLower u ^ t) atTop (𝓝 0) := by
  have hC := tailC_pos
  have h : 0 < (q-t)/2 := by linarith
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero t _ h).div_const (tailC^t)
  rw [zero_div] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 1] with u hu
    exact div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (tailLower_pos hu).le _)
  · filter_upwards [eventually_ge_atTop 1] with u hu
    have hp : 0 < u := by linarith
    have hq : tailUpper q u / tailLower u ^ t =
        u^t * exp (-((q-t)/2)*u^2) / tailC^t := by
      rw [tailLower, tailUpper, mul_rpow (by positivity) (by positivity),
        mul_rpow hC.le (by positivity), inv_rpow hp.le, ← exp_mul,
        show -((q-t)/2)*u^2 = -q*u^2/2 - (-u^2/2)*t by ring, Real.exp_sub]
      field_simp
    rw [hq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith : u ≤ u^2)
        (neg_nonpos.mpr h.le))) (by positivity)

end Sharp
