module

public import PCoeff.JointMeasure

/-! # The normalization factor for ordinary shells -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


def kernel (r : ℝ) := (Ioi (1:ℝ)).indicator (fun a ↦ ENNReal.ofReal a⁻¹) r

theorem kernel_meas : Measurable kernel :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

def factor (k : ℕ) := ∫⁻ r, kernel r ∂bar ((2:ℝ)^k)

theorem factor_finite (k : ℕ) : factor k ≠ ∞ := by
  have h (r : ℝ) : kernel r ≤ 1 := by
    by_cases hr : r ∈ Ioi (1:ℝ)
    · rw [kernel,indicator_of_mem hr]
      exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (le_of_lt hr))
    rw [kernel,indicator_of_notMem hr]
    exact zero_le
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono h) ?_)
  simp [bar]

theorem factor_pos (hk : k ≠ 0) : 0 < factor k := by
  have ht : 1 < (2:ℝ)^k := one_lt_pow₀ (by norm_num) hk
  have hl (r : ℝ) (hr : r ∈ Ioc 1 ((2:ℝ)^k)) :
      ENNReal.ofReal ((2:ℝ)^k)⁻¹ ≤ kernel r := by
    rw [kernel,indicator_of_mem (show r ∈ Ioi (1:ℝ) from hr.1)]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (zero_lt_one.trans hr.1) hr.2)
  have hm := setLIntegral_mono' (μ:=volume) measurableSet_Ioc hl
  rw [setLIntegral_const,Real.volume_Ioc] at hm
  exact (show 0 < ENNReal.ofReal ((2:ℝ)^k)⁻¹ * ENNReal.ofReal ((2:ℝ)^k-1)
    by have := sub_pos.mpr ht; positivity).trans_le (hm.trans
      (lintegral_mono_set (Ioc_subset_Ioc zero_le_one le_rfl)))

end Shell
end PMix.Fixed
