module

public import PMix.Stationary

/-! # Expected occupation measures of a walk on a compact space -/
@[expose] public section
noncomputable section
open Filter MeasureTheory BoundedContinuousFunction
open scoped ENNReal Topology
namespace PMix.Window

variable {X : Type*} [MeasurableSpace X]

def occupation (law : ℕ → X → ProbabilityMeasure X) (n : ℕ) (x : X) :
    ProbabilityMeasure X := by
  by_cases hn : 0 < n
  · refine ⟨(n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, (law j x : Measure X), ?_⟩
    constructor
    simp only [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
      measure_univ,Finset.sum_const, Finset.card_range, nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  · exact law 0 x

variable [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
theorem occupation_apply (law : ℕ → X → ProbabilityMeasure X)
    (f : X →ᵇ ℝ) (n : ℕ) (hn : 0 < n) (x : X) :
    ∫ z, f z ∂(occupation law n x) =
      (∑ j ∈ Finset.range n, ∫ z, f z ∂(law j x)) / n := by
  have he : (occupation law n x : Measure X) =
      (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, (law j x : Measure X) := by
    simp [occupation,hn]
  rw [he,integral_smul_measure, integral_finsetSum_measure (fun i _ ↦
    BoundedContinuousFunction.integrable (law i x : Measure X) f)]
  simp [div_eq_mul_inv,mul_comm]

theorem uniform_drift [FirstCountableTopology (ProbabilityMeasure X)]
    (T : (X →ᵇ ℝ) → X →ᵇ ℝ) (law : ℕ → X → ProbabilityMeasure X)
    (step : ∀ f j x, (∫ z, T f z ∂(law j x)) = ∫ z, f z ∂(law (j+1) x))
    (g : X →ᵇ ℝ) {a : ℝ} (ha : 0 < a)
    (hs : ∀ μ : ProbabilityMeasure X, (∀ f, (∫ z, T f z ∂μ) = ∫ z, f z ∂μ) →
      a ≤ ∫ z, g z ∂μ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, (n:ℝ)*a/2 ≤
      ∑ j ∈ Finset.range n, ∫ z, g z ∂(law j x) :=
  drift_of_occupation T (fun f (μ : ProbabilityMeasure X) ↦ ∫ z, f z ∂μ)
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction law
    (occupation law) step (occupation_apply law) g ha hs

end PMix.Window
