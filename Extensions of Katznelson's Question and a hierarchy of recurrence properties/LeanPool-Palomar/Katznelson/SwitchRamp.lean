module
public import Katznelson.ProbeSparse
public import Katznelson.Blend

/-! Piecewise linear ramps used for the status and high tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

def clip (v : ℝ) := min 1 (max 0 v)
variable {z w ε : ℝ}

theorem clip_mem (v : ℝ) : clip v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_zero (h : z ≤ 0) : clip z = 0 := by simp [clip,max_eq_left h]
theorem clip_one (h : 1 ≤ z) : clip z = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

theorem clip_shift (h : z ≤ w + ε) (he : 0 ≤ ε) : clip z ≤ clip w + ε := by
  unfold clip
  rw [← min_add_add_right,← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right he)
    (max_le_max (le_add_of_nonneg_right he) h)

theorem clip_close (h : |z-w| ≤ ε) : |clip z - clip w| ≤ ε := by
  have he := (abs_nonneg _).trans h
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨clip_shift (by linarith [(abs_sub_le_iff.mp h).1]) he,
    clip_shift (by linarith [(abs_sub_le_iff.mp h).2]) he⟩

end Katznelson.Switches
end
