module

public import PCoeff.Edges

/-! # Controlling the error from ambiguous windows and endpoints -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}

theorem compare (h : ∀ i, μ.real (ambig W j i) ≤ δ*q)
    (h₀ : ∀ i, μ.real (mark W 0 i) ≤ C*q) (n : ℕ) :
    |μ.real (survive W n) - μ.real (avoid (mark W j) n)| ≤
      (n*q)*δ + 2*(j*q)*C := by
  have hc := measureReal_nonneg.trans (h₀ 0)
  have hd := measureReal_nonneg.trans (h 0)
  have ht := (measureReal_mono (μ := μ) (survive_upper W j n)
    (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (union_bound (Finset.range n) (ambig W j) (fun i _ ↦ h i))))
  rw [Finset.card_range] at ht
  have hb := (measureReal_mono (μ := μ) (survive_lower W j n)
    (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (union_bound (edge j n) (mark W 0) (fun i _ ↦ h₀ i))))
  have hj := mul_le_mul_of_nonneg_right
    (show ((edge j n).card : ℝ) ≤ 2*j by exact_mod_cast edge_card j n) hc
  apply abs_le.mpr
  constructor <;> linarith only [hb,ht,hj,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hc]

theorem comparison_limit {W : ℝ → Window ι X} {j n : ℝ → ℕ} {δ q : ℝ → ℝ} {B L : ℝ}
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, μ.real (ambig (W u) (j u) i) ≤ δ u * q u)
    (h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, μ.real (mark (W u) 0 i) ≤ C * q u)
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hj : Tendsto (fun u ↦ (j u : ℝ)*q u) (𝓝[>] 0) (𝓝 0))
    (hn : Tendsto (fun u ↦ (n u : ℝ)*q u) (𝓝[>] 0) (𝓝 B))
    (ha : Tendsto (fun u ↦ μ.real (avoid (mark (W u) (j u)) (n u))) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun u ↦ μ.real (survive (W u) (n u))) (𝓝[>] 0) (𝓝 L) := by
  have ht := (hn.mul hδ).add ((hj.const_mul 2).mul_const C)
  simp only [mul_zero,zero_mul,zero_add] at ht
  refine near_limit ?_ ha ht
  filter_upwards [h,h₀] with u hu h₀u using compare hu h₀u (n u)

end Rare
end PMix.Fixed
