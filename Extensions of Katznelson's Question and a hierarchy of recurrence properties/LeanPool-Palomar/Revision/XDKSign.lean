module
public import Revision.XDKArc
public import Katznelson.PowerTest

/-! A separating trigonometric polynomial, without limits at the endpoints. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Real
theorem cosine_nonneg (x : ℝ) (h : ‖(x : UnitAddCircle)‖ ≤ (1:ℝ)/4) :
    0 ≤ (e x).re := by
  rw [AddCircle.norm_eq] at h
  simp only [inv_one,one_mul,mul_one] at h
  have hz : ((↑(round x) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round x,by simp⟩
  have he : e x = e (x - round x) := by rw [e,e,AddCircle.coe_sub,hz,sub_zero]
  rw [he,e,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 Real.pi_pos.le]
  · nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h).2 Real.pi_pos.le]

theorem cosine_bound (x : ℝ) (h : ‖(x : UnitAddCircle)‖ ≤ (1:ℝ)/4) :
    1 + (e (x+x)).re ≤ 2 * (e x).re := by
  have h1 := cosine_nonneg x h
  have h2 := (le_abs_self _).trans ((Complex.abs_re_le_norm (e x)).trans_eq (unit_e x))
  have h3 := Complex.sq_norm (e x)
  rw [unit_e,one_pow,Complex.normSq_apply] at h3
  rw [add_e,Complex.mul_re]
  nlinarith

end Katznelson.Steps.Bands
end
