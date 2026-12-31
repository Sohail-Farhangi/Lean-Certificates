module

public import PCoeff.DefectSeam

/-! # Uniform cost of a short displacement on either axis -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable {W : Axes μ} {d a b M : ℝ} (S : Seam W d K)


include S
theorem Seam.small_pos (hd : 0 < d) (hk : 0 ≤ K)
    (ha : a ∈ Ioc 0 d) (t : ℝ) : a ≤ 2*K/d * error W (-a) t := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  have he := S.dispute ha (show d ∈ Ioc 0 d from ⟨hd,le_rfl⟩)
  linarith only [he,mul_le_mul_of_nonneg_left (control' W (-a) d t) hk]

theorem Seam.small_ver (hd : 0 < d) (hk : 0 ≤ K)
    (hb : b ∈ Ioc 0 d) (s : ℝ) : b ≤ 2*K/d * error W s b := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  have he := S.dispute (show d ∈ Ioc 0 d from ⟨hd,le_rfl⟩) hb
  linarith only [he,mul_le_mul_of_nonneg_left (control W (-d) b s) hk]

theorem Seam.short_h (hd : 0 < d) (hk : 0 ≤ K) (ha : |s| ≤ d) (t : ℝ) :
    |s| ≤ 2*K/d * error W s t := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [abs_of_neg h] at *
    simpa only [neg_neg] using S.small_pos hd hk (a:=-s) ⟨neg_pos.mpr h,ha⟩ t
  · rw [h,abs_zero]
    exact mul_nonneg (by positivity) measureReal_nonneg
  rw [abs_of_pos h] at *
  simpa only [symmetric] using S.small_pos hd hk (a:=s) ⟨h,ha⟩ (-t)

theorem Seam.short_v (hd : 0 < d) (hk : 0 ≤ K) (hb : |t| ≤ d) (s : ℝ) :
    |t| ≤ 2*K/d * error W s t := by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [abs_of_neg h] at *
    simpa only [symmetric] using S.small_ver hd hk (b:=-t) ⟨neg_pos.mpr h,hb⟩ (-s)
  · rw [h,abs_zero]
    exact mul_nonneg (by positivity) measureReal_nonneg
  rw [abs_of_pos h] at *
  exact S.small_ver hd hk ⟨h,hb⟩ s

end Defect

end PMix.Fixed
