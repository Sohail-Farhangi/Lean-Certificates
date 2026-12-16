module
public import Katznelson.SwitchCrest

/-! Angles are full before the first large band, vanish after the first blocking band, and do not depend on later bands. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Fin B → ℝ} {b : Fin B} {ε : ℝ}

def angle (f : Fin B → ℝ) (b : Fin B) : Angle :=
  ⟨π/2 * clip (3-crest f b),mul_nonneg (by positivity) (clip_mem _).1,
    mul_le_of_le_one_right (by positivity) (clip_mem _).2⟩

theorem lit (h : ∀ i < b, f i ≤ 2) : angle f b = full := by
  have he := crest_le (by norm_num : (0:ℝ) ≤ 2) h
  exact Subtype.ext (show π/2 * clip (3-crest f b) = π/2 by
    rw [clip_one (by linarith),mul_one])

theorem dark {i : Fin B} (hi : i < b) (h : 3 ≤ f i) : angle f b = shut := by
  have he := h.trans (under hi)
  exact Subtype.ext (show π/2 * clip (3-crest f b) = 0 by
    rw [clip_zero (by linarith),mul_zero])

theorem angle_same (h : ∀ i < b, f i = g i) : angle f b = angle g b := by
  apply Subtype.ext
  simp only [angle,crest_same h]

theorem angle_close (he : 0 ≤ ε) (h : ∀ i, |f i - g i| ≤ ε) :
    dist (angle f b) (angle g b) ≤ π/2 * ε := by
  simp only [angle,Subtype.dist_eq,Real.dist_eq,← mul_sub,abs_mul,
    abs_of_pos (show 0 < π/2 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply clip_close
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact crest_close he h

end Katznelson.Switches
end
