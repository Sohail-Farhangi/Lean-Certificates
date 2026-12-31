module

public import PCoeff.Carry

/-! # Geometric domination upgrades pointwise vanishing to a uniform estimate -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


theorem geometric_uniform {f : ℝ → ℕ → ℝ} {r C : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (hf : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j, f u j ≤ C*r^j)
    (hz : ∀ j, Tendsto (fun u ↦ f u j) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ j, f u j ≤ ε * ρ^j := by
  obtain ⟨ρ,h₁,h₂⟩ := exists_between hr.2
  have hp := hr.1.trans h₁
  refine ⟨ρ,⟨hp,h₂⟩,fun ε he ↦ ?_⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.1.le hp.le)
    ((div_lt_one hp).mpr h₁)).const_mul C
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds he))
  have hc : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range N, f u j < ε * ρ^j :=
    (eventually_all_finset _).mpr fun j _ ↦ (hz j).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hc,hf] with u hu hu' j
  rcases lt_or_ge j N with hj|hj
  · exact (hu j (Finset.mem_range.mpr hj)).le
  have hh : C * (r/ρ)^j < ε := hN j hj
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hp _)] at hh
  exact (hu' j).trans hh.le

end Pressure
end PMix.Fixed
