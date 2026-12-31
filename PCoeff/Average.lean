module

public import PCoeff.Law

/-! # Finite averaging, integration and square bounds -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Law
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Law ι) (Q : Law κ)


theorem abs_avg (f : ι → ℝ) : |P.avg f| ≤ P.avg (fun i ↦ |f i|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ by rw [abs_mul,abs_of_nonneg (P.nn _)]

theorem avg_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ P.avg fun i ↦ f i x) μ :=
  integrable_finsetSum _ fun i _ ↦ (hf i).const_mul (P.w i)

theorem avg_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, P.avg fun i ↦ f i x ∂μ) = P.avg (fun i ↦ ∫ x, f i x ∂μ) := by
  unfold avg
  rw [integral_finsetSum _ (fun i _ ↦ (hf i).const_mul (P.w i))]
  simp only [integral_const_mul]

theorem square (f : ι → ℝ) :
    (P.avg f)^2 = P.avg (fun i ↦ P.avg (fun j ↦ f i*f j)) := by
  simp only [left,right,pow_two]

theorem sq_le (f : ι → ℝ) : (P.avg f)^2 ≤ P.avg (fun i ↦ (f i)^2) := by
  have h := P.pos (f := fun i ↦ f i ^ 2 - 2 * P.avg f * f i + (P.avg f)^2)
    (fun i ↦ by nlinarith only [sq_nonneg (f i-P.avg f)])
  rw [P.add,P.sub,P.const,P.left] at h
  linarith

theorem avg_cont {α : Type*} [TopologicalSpace α] {f : ι → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ P.avg fun i ↦ f i x) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hf i)

theorem sum_event {V : Set ι} {f : ι → ℝ} {B : ℝ}
    (h : ∀ i, |f i| ≤ B) (he : ∀ i ∉ V, f i = 0) : |P.avg f| ≤ B * P.prob V := by
  rw [prob,← P.left]
  refine (P.abs_avg f).trans (P.mono fun i ↦ ?_)
  by_cases hi : i ∈ V
  · simpa only [indicator_of_mem hi,mul_one] using h i
  simp [hi,he i hi]

end Law

end Radial

end PMix.Fixed
