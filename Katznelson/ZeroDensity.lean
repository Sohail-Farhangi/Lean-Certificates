module
public import Katznelson.Intervals
public import Katznelson.Kernel

/-! Exceptional frequencies of a continuous measure. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Finset

theorem zero_density (μ : Measure Torus) [IsFiniteMeasure μ]
    (hμ : ∀ x, μ {x} = 0) {c : ℝ} (hc : 0 < c)
    {D : Set ℤ} (hD : ∀ n ∈ D, c ≤ ‖fourier μ n‖) : ¬ Positive D := by
  classical
  rintro ⟨δ,hδ,h⟩
  choose m hm a ha using h
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hu : δ * c^2 ≤ 0 := by
    apply ge_of_tendsto (wiener μ hμ a ht)
    refine Eventually.of_forall fun i => ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = δ * ((m i:ℝ)+1) * c^2 := by push_cast; ring
      _ ≤ ((offsets D (a i) (m i)).card:ℝ) * c^2 :=
        mul_le_mul_of_nonneg_right (ha i) (sq_nonneg c)
      _ = ∑ _ ∈ offsets D (a i) (m i), c^2 := by simp
      _ ≤ ∑ k ∈ offsets D (a i) (m i), ‖fourier μ (a i + k)‖ ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        exact pow_le_pow_left₀ hc.le (hD _ (mem_offsets.mp hk).2) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  exact (not_le.mpr (by positivity)) hu

end Katznelson
end
