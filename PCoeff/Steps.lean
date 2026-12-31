module

public import PCoeff.NoHit

/-! # Observation time for rare events -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare


def steps (B : ℝ) (q : ℝ → ℝ) (u : ℝ) := ⌊B / q u⌋₊ + 1

variable {B : ℝ} {q : ℝ → ℝ}

theorem steps_pos (B : ℝ) (q : ℝ → ℝ) (u : ℝ) : 0 < steps B q u := Nat.succ_pos _

theorem steps_mul (hB : 0 < B) (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u)
    (ht : Tendsto q (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun u ↦ (steps B q u : ℝ)*q u) (𝓝[>] 0) (𝓝 B) := by
  refine near_limit ?_ (tendsto_const_nhds (x := B)) ht
  filter_upwards [hq] with u hu
  have h₁ := (le_div_iff₀ hu).mp (Nat.floor_le (div_pos hB hu).le)
  have h₂ := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (B / q u))
  rw [steps,Nat.cast_add,Nat.cast_one]
  exact abs_le.mpr (by constructor <;> linarith)

theorem steps_top (hB : 0 < B) (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u)
    (ht : Tendsto q (𝓝[>] 0) (𝓝 0)) :
    Tendsto (steps B q) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  have h := ht.const_mul (M:ℝ)
  rw [mul_zero] at h
  filter_upwards [hq,h.eventually (gt_mem_nhds hB)] with u hu h'
  have h₁ : (M:ℝ)*q u < B := h'
  exact (Nat.le_floor ((le_div_iff₀ hu).mpr h₁.le)).trans (Nat.le_succ _)

end Rare
end PMix.Fixed
