module
public import NilBohr.RoundedProducts
public import Katznelson.NilGeometry

/-! Rounding a correctable expression agrees near the arithmetic origin with one fixed signed sum. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.PolynomialReturns
open Finset
open Set Filter Topology Function
open TopologicalSpace

open NilBohr Arithmetic NilSystems Polynomial

theorem rounded {f : ℕ → ℝ} (hf : Correctable f) :
    Germ (fun d => (round (f d) : ℝ)) ∧ Tendsto (fun d => integerDistance (f d))
      arithmeticFilter (𝓝 0) := by
  obtain ⟨y,hy,ht⟩ := hf
  have he : (fun d => (round (f d) : ℝ)) =ᶠ[arithmeticFilter] (fun d => -y d) := by
    filter_upwards [Metric.tendsto_nhds.mp ht (1/2) (by norm_num)] with d hd
    rw [Real.dist_eq,sub_zero,abs_lt] at hd
    obtain ⟨z,hz⟩ := hy.integral d
    rw [← hz] at hd ⊢
    have hh : round (f d) = -z := round_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [hh,Int.cast_neg]
  refine ⟨⟨_,hy.neg,he⟩,?_⟩
  have h := ht.abs
  rw [abs_zero] at h
  apply h.congr'
  filter_upwards [he] with d hd
  simp only [integerDistance,hd,sub_neg_eq_add]


end Katznelson.Revised.PolynomialReturns
end
