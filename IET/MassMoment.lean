module

public import IET.MassGlobal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # A quantitative obstruction to concentration of the full mass

The two squares M(a - φf)² and (M(1 - φ) - af)² give a linear
inequality in the measure with density g ≥ f². It passes through both
the Cesàro average and any weak limit. No truncated limit is needed.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Young's inequality twice, with a free test function value t. -/
theorem test_point {f g M : ℝ} (a t : ℝ) (hM : 0 ≤ M) (hg : f ^ 2 ≤ g) :
    (2 * M * a) * f ≤ M * a ^ 2 + M * (t ^ 2 * g) + M ^ 2 * (1 - t) ^ 2 + a ^ 2 * g := by
  nlinarith [mul_nonneg hM (sq_nonneg (a - t * f)),
    sq_nonneg (M * (1 - t) - a * f),
    mul_nonneg (mul_nonneg hM (sq_nonneg t)) (sub_nonneg.mpr hg),
    mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hg)]

variable [TopologicalSpace X] [BorelSpace X]

def squared (φ : X →ᵇ ℝ) : X →ᵇ ℝ := φ * φ

omit [MeasurableSpace X] [BorelSpace X] in
theorem squared_apply (φ : X →ᵇ ℝ) (x : X) : squared φ x = φ x ^ 2 := by
  rw [sq]
  rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem one_sub_apply (φ : X →ᵇ ℝ) (x : X) : (1 - φ) x = 1 - φ x := rfl

theorem integrable_test {g : X → ℝ} (hg : Integrable g μ) (φ : X →ᵇ ℝ) :
    Integrable (fun x => φ x * g x) μ :=
  hg.bdd_mul φ.continuous.aestronglyMeasurable (.of_forall φ.norm_coe_le_norm)

/-- The lower bound is linear in the density g. -/
theorem test_bound [IsProbabilityMeasure μ] {f g : X → ℝ} {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hf : Integrable f μ) (hg : Integrable g μ)
    (hl : a ≤ ∫ x, f x ∂μ) (hu : (∫ x, g x ∂μ) ≤ d)
    (hs : ∀ᵐ x ∂μ, f x ^ 2 ≤ g x) (φ : X →ᵇ ℝ) :
    a ^ 2 ≤ (d + 1) * (∫ x, φ x ^ 2 * g x ∂μ) +
      (d + 1) ^ 2 * ∫ x, (1 - φ x) ^ 2 ∂μ := by
  let M := d + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hi : Integrable (fun x => φ x ^ 2 * g x) μ := by
    simpa only [squared_apply] using integrable_test hg (squared φ)
  have hj : Integrable (fun x => (1 - φ x) ^ 2) μ := by
    simpa only [squared_apply, one_sub_apply, mul_one] using
      integrable_test (integrable_const (μ := μ) (1 : ℝ)) (squared (1 - φ))
  have h : (∫ x, (2 * M * a) * f x ∂μ) ≤
      ∫ x, M * a ^ 2 + M * (φ x ^ 2 * g x) + M ^ 2 * (1 - φ x) ^ 2 + a ^ 2 * g x ∂μ := by
    apply integral_mono_ae (hf.const_mul _)
      ((((integrable_const _).fun_add (hi.const_mul _)).fun_add (hj.const_mul _)).add (hg.const_mul _))
    filter_upwards [hs] with x hx
    exact test_point a (φ x) hM hx
  rw [integral_add (((integrable_const _).fun_add (hi.const_mul _)).fun_add (hj.const_mul _))
    (hg.const_mul _), integral_add ((integrable_const _).fun_add (hi.const_mul _)) (hj.const_mul _),
    integral_add (integrable_const _) (hi.const_mul _)] at h
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * M * a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
  unfold M at *
  linarith

end IET.Mass
end
