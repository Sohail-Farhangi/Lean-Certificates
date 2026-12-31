module

public import PCoeff.IncidenceTail

/-! # A positive integral in the target parameter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}


theorem tent_int (hr : 0 < r) {F : ℝ → ℝ} (hf : Continuous F) (a b : ℝ) :
    IntegrableOn (fun t ↦ tent r (F t)) (Icc a b) :=
  by
    have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
    apply Integrable.of_bound ((continuous_tent _).comp hf).aestronglyMeasurable (1/r)
    filter_upwards with t
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (tent_nn _ _)]
    exact tent_bound hr _

theorem tent_lower (hr : 0 < r) (hC : 0 < C) (hs : 0 < s) (hb : s ≤ C)
    (h₁ : a ≤ t/s - r/(2*C)) (h₂ : t/s + r/(2*C) ≤ b) :
    1/(2*C) ≤ ∫ u in Icc a b, tent r (t-u*s) := by
  let J := Icc (t/s-r/(2*C)) (t/s+r/(2*C))
  have hi : J ⊆ Icc a b := Icc_subset_Icc h₁ h₂
  have hf := tent_int hr (F := fun u ↦ t-u*s) (by fun_prop) a b
  have hh (u) (hu : u ∈ J) : 1/(2*r) ≤ tent r (t-u*s) := by
    apply tent_core hr
    have he : |t/s-u| ≤ r/(2*C) := by
      rw [abs_le]
      constructor <;> linarith only [hu.1,hu.2]
    rw [show t-u*s = (t/s-u)*s by rw [sub_mul,div_mul_cancel₀ _ hs.ne'],
      abs_mul,abs_of_pos hs]
    refine (mul_le_mul he hb hs.le (by positivity)).trans_eq ?_
    field_simp
  have he : (∫ _ in J, (1:ℝ)/(2*r)) = 1/(2*C) := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Icc,
      show t/s+r/(2*C) - (t/s-r/(2*C)) = r/C by ring,ENNReal.toReal_ofReal (by positivity)]
    field_simp
  rw [← he]
  refine (setIntegral_mono_on (integrableOn_const (by simp [J])) (hf.mono_set hi)
    measurableSet_Icc hh).trans ?_
  exact setIntegral_mono_set hf (Eventually.of_forall fun _ ↦ tent_nn _ _)
    (Eventually.of_forall fun _ h ↦ hi h)

end Incidence

end PMix.Fixed
