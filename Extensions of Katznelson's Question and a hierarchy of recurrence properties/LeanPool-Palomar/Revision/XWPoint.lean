module
public import Revision.XWPure
public import Mathlib.MeasureTheory.Measure.Support

/-! At a support point, vanishing of the integral of a continuous nonnegative function forces pointwise vanishing. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

omit [BorelSpace X] in
theorem point [MetrizableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    μ.support.Nonempty :=
  (show ∀ᵐ y ∂μ, y ∈ μ.support from Measure.support_mem_ae).exists

theorem positive_at {x : X} (hx : x ∈ μ.support) {f : X → ℝ}
    (hf : Continuous f) (h₀ : 0 ≤ f) (h : f x ≠ 0) :
    0 < ∫ y, f y ∂μ := by
  apply (integral_pos_iff_support_of_nonneg h₀
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  exact (Measure.mem_support_iff_forall x).mp hx _ ((isOpen_ne_fun hf continuous_const).mem_nhds h)

theorem translate {ν : ProbabilityMeasure X} {x : X} (hx : x ∈ (ν : Measure X).support)
    {f : C(X,UnitAddCircle)} (h : ν ∈ Pure f) :
    (∫ y, e (f y - f x) ∂(ν : Measure X)) = ∫ y, e (f y) ∂(ν : Measure X) := by
  rcases h with h|h
  · simp only [sub_eq_add_neg,e_add,integral_mul_const,h,zero_mul]
  have hz : f x = 0 := by
    by_contra hh
    exact (positive_at hx f.continuous.norm (fun y => norm_nonneg _) (norm_ne_zero_iff.mpr hh)).ne h.symm
  simp only [hz,sub_zero]


end Katznelson.Lifting.Averaging.Phase
end
