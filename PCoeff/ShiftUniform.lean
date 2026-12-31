module

public import PCoeff.ShiftBound

/-! # A uniform obstruction to repeated high-mass shifted near returns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shift
open Finset
variable {T : ℝ → ℝ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {α : ℝ} {A B : Set ℝ} {N : ℕ}


theorem uniform (hT : MeasurePreserving T μ μ) (hpm : PM T α) (ha : 0 ≤ α)
    (N : ℕ) {v : ℝ} (hv : 1-α < v) :
    ∃ e : ℝ, 0 < e ∧ ∃ n, ∀ m ≥ n, μ.real (tube T N m e) < v := by
  by_contra h
  push Not at h
  let δ : ℕ → ℝ := fun j ↦ (1/2:ℝ)^j
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose q hq h using fun j : ℕ ↦ h (δ j) (pow_pos (by norm_num) _) j
  have ht := tendsto_atTop_mono hq tendsto_id
  have hu := bound hT hpm ht hd N ha MeasurableSet.univ
  simp only [probReal_univ,mul_one] at hu
  obtain ⟨j,hj⟩ := (eventually_lt_of_limsup_lt (hu.trans_lt hv)
    (mass_above N T q δ Set.univ)).exists
  exact (h j).not_gt (by simpa [mass] using hj)

end Shift

end PMix.Fixed
