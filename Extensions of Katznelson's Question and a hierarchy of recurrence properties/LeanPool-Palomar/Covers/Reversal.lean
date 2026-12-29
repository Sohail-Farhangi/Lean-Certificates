module
public import Katznelson.Shifted

/-! The fixed change of frame on the answer sphere reverses the quarter turn. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies
open Spin FiniteRotation

def frame : Spin := ⟨joinQ 0 1,joinQ_norm_one _ _ (by norm_num)⟩

theorem reverse_phase (a : Torus) : frame * rot a = (rot a)⁻¹ * frame := by
  have h : rot (-a) = (rot a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← rot_add,neg_add_cancel,rot_zero]
  rw [← h]
  apply Subtype.ext
  simp only [Metric.unitSphere.coe_mul,frame,rot,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
  ext <;> simp [joinQ]

theorem reversed (a b c : Spin) (θ : Torus) (h : b = rot θ) :
    dist (frame * c) (b⁻¹ * (frame * a)) = dist c (b * a) := by
  rw [h,← mul_assoc,← reverse_phase,mul_assoc,spin_left]

theorem straight (a b c : Spin) (θ : Torus) (h : b = rot θ) :
    dist (frame * c) (b * (frame * a)) = dist c (b⁻¹ * a) := by
  have hh : frame * b⁻¹ = b * frame := by
    rw [mul_inv_eq_iff_eq_mul]
    rw [mul_assoc,h,reverse_phase,mul_inv_cancel_left]
  rw [← mul_assoc,← hh,mul_assoc,spin_left]

end Katznelson.FourCopies
end
