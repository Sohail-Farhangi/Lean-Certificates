module

public import PMix.Occupation
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Finite positive walks on a compact metric space -/
@[expose] public section
noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal
namespace PMix.Window

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι]

structure WalkLaw (ι X : Type*) [Fintype ι] [MetricSpace X] where
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  sum : ∑ i, w i = 1
  move : ι → X → X
  cont : ∀ i, Continuous (move i)

namespace WalkLaw

variable (L : WalkLaw ι X) (μ : Measure X)

def push : Measure X := ∑ i, ENNReal.ofReal (L.w i) • μ.map (L.move i)

theorem push_set {s : Set X} (hs : MeasurableSet s) :
    L.push μ s = ∑ i, ENNReal.ofReal (L.w i) * μ (L.move i ⁻¹' s) := by
  rw [push,Measure.finsetSum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (L.cont i).measurable hs]

theorem push_total : L.push μ Set.univ = μ Set.univ := by
  rw [L.push_set μ MeasurableSet.univ]
  simp only [preimage_univ,← sum_mul,← ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ (L.pos i).le),L.sum,ENNReal.ofReal_one,one_mul]

instance push_finite [IsFiniteMeasure μ] : IsFiniteMeasure (L.push μ) :=
  ⟨by rw [push_total]; exact measure_lt_top _ _⟩

instance push_prob [IsProbabilityMeasure μ] : IsProbabilityMeasure (L.push μ) :=
  ⟨by rw [push_total,measure_univ]⟩

variable [IsFiniteMeasure μ]

theorem push_real {s : Set X} (hs : MeasurableSet s) :
    (L.push μ).real s = ∑ i, L.w i * μ.real (L.move i ⁻¹' s) := by
  rw [measureReal_def,push_set L μ hs, ENNReal.toReal_sum (fun i _ ↦ by finiteness)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (L.pos i).le]
  rfl

variable [CompactSpace X]

theorem push_integral {f : X → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(L.push μ) = ∑ i, L.w i * ∫ x, f (L.move i x) ∂μ := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (L.w i) • μ.map (L.move i)) :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      ENNReal.ofReal_ne_top
  rw [push,integral_finsetSum_measure hi]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (L.pos i).le,
    integral_map (L.cont i).measurable.aemeasurable hf.measurable.aestronglyMeasurable]

theorem fixed_iff : L.push μ = μ ↔ ∀ f : X → ℝ, Continuous f →
    ∑ i, L.w i * ∫ x, f (L.move i x) ∂μ = ∫ x, f x ∂μ := by
  constructor
  · intro h f hf
    rw [← L.push_integral μ hf,h]
  · intro h
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [L.push_integral μ f.continuous]
    exact h f f.continuous

end WalkLaw
end PMix.Window
