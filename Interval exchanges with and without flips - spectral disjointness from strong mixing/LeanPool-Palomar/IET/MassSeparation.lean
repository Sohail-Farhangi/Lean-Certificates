module

public import IET.MassGlobal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! # Continuous tests detect a nonzero absolutely continuous part -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ENNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A non-singular finite measure has an integrable nonzero density
for its absolutely continuous part. -/
theorem density_positive (h : ¬ ν ⟂ₘ μ) :
    0 < ∫ x, (ν.rnDeriv μ x).toReal ∂μ := by
  have hi : Integrable (fun x => (ν.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hn : 0 ≤ᵐ[μ] (fun x => (ν.rnDeriv μ x).toReal) :=
    .of_forall fun _ => ENNReal.toReal_nonneg
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun hz => h ?_
  apply (Measure.rnDeriv_eq_zero _ _).mp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm,
    Measure.rnDeriv_ne_top ν μ] with x hx hne
  exact (ENNReal.toReal_eq_zero_iff _).mp hx |>.resolve_right hne

variable [TopologicalSpace X] [NormalSpace X] [BorelSpace X]
  [(ν + μ).WeaklyRegular]

/-- Approximating the separating indicator in L² of the sum of two
singular measures yields one continuous test with small errors for both. -/
theorem separating_test (h : ν ⟂ₘ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : X →ᵇ ℝ, (∫ x, φ x ^ 2 ∂ν) ≤ ε ∧ (∫ x, (1 - φ x) ^ 2 ∂μ) ≤ ε := by
  obtain ⟨s, hs, hν, hμ⟩ := h
  let f := s.indicator (fun _ => (1 : ℝ))
  have hf : MemLp f 2 (ν + μ) := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hf' : MemLp f (ENNReal.ofReal 2) (ν + μ) := by norm_num; exact hf
  obtain ⟨φ, hφ, hi⟩ := hf'.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) hε
  have hi' : MemLp φ 2 (ν + μ) := by norm_num at hi; exact hi
  have he : (∫ x, (f x - φ x) ^ 2 ∂(ν + μ)) ≤ ε := by
    simpa [Real.rpow_two] using hφ
  have hl {ρ : Measure X} (hle : ρ ≤ ν + μ) : (∫ x, (f x - φ x) ^ 2 ∂ρ) ≤ ε :=
    (integral_mono_measure hle (.of_forall fun _ => sq_nonneg _)
      (hf.sub hi').integrable_sq).trans he
  refine ⟨φ, ?_, ?_⟩
  · apply le_trans _ (hl (show ν ≤ ν + μ from Measure.le_add_right le_rfl))
    apply le_of_eq
    apply integral_congr_ae
    have hns : ∀ᵐ x ∂ν, x ∉ s := by simpa [ae_iff] using hν
    filter_upwards [hns] with x hx
    simp [f, hx]
  · apply le_trans _ (hl (show μ ≤ ν + μ from Measure.le_add_left le_rfl))
    apply le_of_eq
    apply integral_congr_ae
    have hms : ∀ᵐ x ∂μ, x ∈ s := ae_iff.mpr hμ
    filter_upwards [hms] with x hx
    simp [f, hx]

/-- A uniform two-test inequality rules out singularity. -/
theorem nonsingular_of_tests {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (ht : ∀ φ : X →ᵇ ℝ,
      a ^ 2 ≤ M * (∫ x, φ x ^ 2 ∂ν) + M ^ 2 * ∫ x, (1 - φ x) ^ 2 ∂μ) :
    ¬ ν ⟂ₘ μ := by
  intro hs
  let ε := a ^ 2 / (2 * (M + M ^ 2))
  obtain ⟨φ, hl, hr⟩ := separating_test hs (show 0 < ε by unfold ε; positivity)
  have h₁ := (ht φ).trans (add_le_add (mul_le_mul_of_nonneg_left hl hM.le)
    (mul_le_mul_of_nonneg_left hr (sq_nonneg _)))
  have h₂ : 2 * (M + M ^ 2) * ε = a ^ 2 := by
    unfold ε
    field_simp
  linarith [sq_pos_of_pos ha]

end IET.Mass
end
