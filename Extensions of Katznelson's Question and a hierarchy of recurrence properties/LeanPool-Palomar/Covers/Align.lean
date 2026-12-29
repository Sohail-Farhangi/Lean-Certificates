module
public import Covers.Bundle

/-! Unifying the boundary orders by passing unused inputs through a zero branch. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

def unit (x : ℍ) (h : ‖x‖^2 = 1) : Spin :=
  ⟨x,by rw [Metric.mem_sphere,dist_zero_right]; nlinarith [norm_nonneg x]⟩

@[simp] theorem unit_val (x : ℍ) (h) : (unit x h).val = x := rfl

def pad (m : Order) (x : ℍ) := merge m x 0

theorem pad_cont (m : Order) : Continuous (pad m) :=
  (merge_cont m).comp (f := fun x : ℍ => (x,(0:ℍ)))
    (continuous_id.prodMk continuous_const)

@[simp] theorem pad_sq (m : Order) (x : ℍ) : ‖pad m x‖^2 = ‖x‖^2 := by
  simp only [pad,merge_sq,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero]

theorem pad_turn (m : Order) (a : ℤ) (x : ℍ) :
    pad m (R (up m) a x) = R m a (pad m x) := by
  simpa only [pad,R_zero] using merge_turn m a x 0

def lower (m : Order) (x : Spin) := unit (pad m x.val) (by rw [pad_sq,Spin.norm,one_pow])

theorem lower_cont (m : Order) : Continuous (lower m) :=
  ((pad_cont m).comp (continuous_subtype_val (p:=fun x : ℍ => x ∈ Spin))).subtype_mk _

theorem lower_turn (m : Order) (a : ℤ) (x : Spin) :
    lower m (twist (up m).val a * x) = twist m.val a * lower m x :=
  Subtype.ext (pad_turn m a x.val)

theorem R_hold (m : Order) (a : ℤ) (x : Spin) :
    R m a x.val = (twist m.val a * x).val := rfl

end Katznelson.Iris
end
