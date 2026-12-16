module
public import Katznelson.Extreme
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Finite mixtures with equal weights; used both for empirical laws and
the auxiliary finite graphs. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction
variable {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def mix (s : Finset ι) (hs : s.Nonempty) (μ : ι → ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (μ i : Measure X), by
    constructor
    rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
    simp only [measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by finiteness)⟩

variable {s : Finset ι} (hs : s.Nonempty) (μ : ι → ProbabilityMeasure X)

theorem mix_coe : (mix s hs μ : Measure X) =
    (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (μ i : Measure X) := rfl

theorem mix_apply (U : Set X) :
    (mix s hs μ : Measure X) U = (s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, (μ i : Measure X) U := by
  simp only [mix_coe, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]

theorem mix_map {f : X → Y} (hf : Measurable f) :
    (mix s hs μ).map f = mix s hs (fun i => (μ i).map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [mix_coe,ProbabilityMeasure.toMeasure_map, Measure.map_smul _ hf.aemeasurable,
    Measure.map_finset_sum hf.aemeasurable]

theorem mix_const (ν : ProbabilityMeasure X) : mix s hs (fun _ => ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  ext U _
  rw [mix_apply,Finset.sum_const,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by finiteness),one_mul]

theorem mix_bound {U : Set X} {b : ℝ≥0∞} (h : ∀ i ∈ s, (μ i : Measure X) U ≤ b) :
    (mix s hs μ : Measure X) U ≤ b := by
  rw [mix_apply]
  refine (mul_le_mul_right (Finset.sum_le_sum h) _).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by finiteness),one_mul]

theorem mix_integral [TopologicalSpace X] [OpensMeasurableSpace X] (g : X →ᵇ ℝ) :
    (∫ x, g x ∂(mix s hs μ : Measure X)) =
      (s.card:ℝ)⁻¹ * ∑ i ∈ s, ∫ x, g x ∂(μ i : Measure X) := by
  change (∫ x, g x ∂((s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (μ i : Measure X))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => g.integrable (μ i : Measure X)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

def point (x : X) : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩

theorem point_apply [MeasurableSingletonClass X] (x : X) (U : Set X) :
    (point x : Measure X) U = U.indicator 1 x := Measure.dirac_apply x U

theorem point_map {f : X → Y} (hf : Measurable f) (x : X) :
    (point x).map f = point (f x) :=
  ProbabilityMeasure.toMeasure_injective (by
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_dirac' hf x)

end Katznelson
end
