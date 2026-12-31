module

public import PCoeff.Steps
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Sqrt

/-! # Choosing a gap without a regularity hypothesis on the rate -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare

variable {q : ℝ → ℝ} {r : ℝ}

theorem choose_radius (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u)
    (ht : Tendsto q (𝓝[>] 0) (𝓝 0)) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ (j : ℝ → ℕ) (s : ℝ → ℝ),
      Tendsto j (𝓝[>] 0) atTop ∧
      Tendsto (fun u ↦ (j u : ℝ)*q u) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto s (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), r^(j u) ≤ s u * q u := by
  let a := fun u ↦ Real.sqrt (q u)
  have ha : Tendsto a (𝓝[>] 0) (𝓝 0) := by simpa [a] using ht.sqrt
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < a u := hq.mono fun _ h ↦ Real.sqrt_pos.2 h
  let j := steps 1 a
  have hj := steps_top zero_lt_one hp ha
  have hs := steps_mul zero_lt_one hp ha
  let s := fun u ↦ 2*((j u:ℝ)^2*r^(j u))
  refine ⟨j,s,hj,?_,?_,?_⟩
  · have h := hs.mul ha
    rw [one_mul] at h
    refine h.congr' (hq.mono fun u hu ↦ ?_)
    change (j u:ℝ)*Real.sqrt (q u)*Real.sqrt (q u) = _
    rw [mul_assoc,Real.mul_self_sqrt hu.le]
  · have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hr.1.le hr.2).comp hj).const_mul 2
    rw [mul_zero] at h
    exact h
  · have h := hs.pow 2
    rw [one_pow] at h
    filter_upwards [hq,h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with u hu h'
    change (1:ℝ)/2 < ((j u:ℝ)*Real.sqrt (q u))^2 at h'
    rw [mul_pow,Real.sq_sqrt hu.le] at h'
    have h'' := mul_le_mul_of_nonneg_left
      (show 1 ≤ 2*((j u:ℝ)^2*q u) by linarith) (pow_nonneg hr.1.le (j u))
    dsimp [s]
    linarith only [h'']

end Rare
end PMix.Fixed
