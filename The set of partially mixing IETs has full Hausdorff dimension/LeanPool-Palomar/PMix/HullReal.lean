module

public import PMix.HullDichotomy

/-! # Large real parts persist under finite averages -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}


variable [IsProbabilityMeasure m]

def realMean (m : Measure X) (f : X → ℂ) := ∫ x, (f x).re ∂m

theorem mean_pos (hf : IsPhase f) (h : meanError m f < 1/2) :
    1/2 ≤ realMean m f := by
  have hi : Integrable (fun x ↦ (f x).re) m := hf.int.re
  have hj : Integrable (fun x ↦ ‖f x-1‖) m := (hf.int.sub (integrable_const _)).norm
  have ht : (∫ _ : X, (1:ℝ) ∂m) ≤ ∫ x, (f x).re + ‖f x-1‖ ∂m := by
    apply integral_mono (integrable_const _) (hi.add hj)
    intro x
    change (1:ℝ) ≤ (f x).re + ‖f x-1‖
    have he := Complex.abs_re_le_norm (f x-1)
    rw [Complex.sub_re,Complex.one_re] at he
    linarith only [(abs_le.mp he).1]
  rw [integral_const,probReal_univ,one_smul,integral_add hi hj] at ht
  unfold realMean
  unfold meanError at h
  linarith

omit [IsProbabilityMeasure m] in
theorem mean_half (hf : Integrable f m) (hg : Integrable g m) :
    realMean m (fun x ↦ (f x+g x)/2) = (realMean m f + realMean m g)/2 := by
  have hi : Integrable (fun x ↦ (f x).re) m := hf.re
  have hj : Integrable (fun x ↦ (g x).re) m := hg.re
  have he (x : X) : ((f x + g x)/2).re = ((f x).re + (g x).re)/2 := by
    rw [div_eq_mul_inv,Complex.mul_re]
    simp [div_eq_mul_inv]
  unfold realMean
  simp_rw [he]
  rw [integral_div,integral_add hi hj]

end Hull
end PMix.Twist
