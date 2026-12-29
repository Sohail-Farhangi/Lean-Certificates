module
public import Covers.Blade

/-! Rotation formula for all integer exponents. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

def R (m : Order) (a : ℤ) (x : ℍ) : ℍ := (twist m.val a).val * x

@[simp] theorem R_zero (m : Order) (a : ℤ) : R m a 0 = 0 := mul_zero _
@[simp] theorem zero_R (m : Order) (x : ℍ) : R m 0 x = x := by simp [R]

theorem R_smul (m : Order) (a : ℤ) (r : ℝ) (x : ℍ) :
    R m a (r • x) = r • R m a x := mul_smul_comm _ _ _

theorem R_swap (m : Order) (a : ℤ) (x y : ℍ) :
    R m a (x*y) = R m a x * y := (mul_assoc ..).symm

theorem extend_turn (m : Order) (a : ℤ) (x : Four → ℂ) :
    extend m (fun i => ch a (root (up m).val) * x i) = R m a (extend m x) := by
  let y := fun i => ch a (root (up m).val) * x i
  have hl : len y = len x := by simp [y,len,size]
  by_cases h : len x ≠ 0
  · have hy := hl.trans_ne h
    have hv : normal y hy = UnitVector.turn (a • root (up m).val) (normal x h) := by
      apply Subtype.ext
      funext i
      simp only [normal,UnitVector.turn,hl]
      simp [y,ch,mul_div_assoc]

    change extend m y = _
    unfold extend
    rw [dite_eq_left hy,dite_eq_left h,hv,hl,up,(blade m).rot,R_smul,Metric.unitSphere.coe_mul]
    rfl
  have hy : ¬len y ≠ 0 := by rwa [hl]
  change extend m y = _
  unfold extend
  rw [dite_eq_right hy,dite_eq_right h,R_zero]

end Katznelson.Iris
end
