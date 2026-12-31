module

public import PCoeff.Control

/-! # No-hit law for a triangular array of event windows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {E : ℝ → ℕ → Set X} {C κ B : ℝ} {m n : ℝ → ℕ} {q δ : ℝ → ℝ}

theorem near_limit {f g h : ℝ → ℝ} {L : ℝ}
    (hb : ∀ᶠ u in 𝓝[>] (0:ℝ), |f u - g u| ≤ h u)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 L)) (hh : Tendsto h (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun u ↦ g u - h u) _ (𝓝 L) by simpa using hg.sub hh)
    (show Tendsto (fun u ↦ g u + h u) _ (𝓝 L) by simpa using hg.add hh) ?_ ?_
  · filter_upwards [hb] with u hu
    linarith [(abs_le.mp hu).1]
  · filter_upwards [hb] with u hu
    linarith [(abs_le.mp hu).2]

theorem law (h : ∀ᶠ u in 𝓝[>] (0:ℝ), Control μ (E u) C (q u) κ (δ u) (m u))
    (hC : 0 ≤ C) (hk : 0 ≤ κ) (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u)
    (hq' : Tendsto q (𝓝[>] 0) (𝓝 0)) (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hm : Tendsto (fun u ↦ (m u : ℝ) * q u) (𝓝[>] 0) (𝓝 0))
    (hn : Tendsto (fun u ↦ (n u : ℝ) * q u) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun u ↦ μ.real (avoid (E u) (n u))) (𝓝[>] 0) (𝓝 (Real.exp (-(κ*B)))) := by
  have hs := hn.mul ((hδ.add (hq'.const_mul (κ^2))).add ((hm.mul_const C).mul_const (1+κ)))
  simp only [mul_zero,zero_add,zero_mul] at hs
  refine near_limit ?_ (hn.const_mul κ).neg.rexp hs
  have hk' := hq'.const_mul κ
  rw [mul_zero] at hk'
  filter_upwards [h,hq,hk'.eventually (gt_mem_nhds zero_lt_one)] with u hu hu' hu''
  exact hu.error hC hu'.le ⟨mul_nonneg hk hu'.le,le_of_lt hu''⟩ (n u)

end Rare
end PMix.Fixed
