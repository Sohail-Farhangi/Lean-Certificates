module
public import Covers.Bud

/-! If the local input fills the guard, the incoming direction is immaterial. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

theorem sq_smul (r : ℝ) (x : ℍ) : ‖r • x‖^2 = r^2 * ‖x‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

def feed (m : Order) (b : Bud) (x : Spin) :=
  Iris.unit (merge m b.head (b.tail • x.val)) (by
    rw [merge_sq,sq_smul,Spin.norm,one_pow,mul_one,b.rule])

theorem feed_cont (m : Order) : Continuous (uncurry (feed m)) := by
  exact ((merge_cont m).comp (f := fun x : Bud × Spin =>
    (x.1.head,x.1.tail • x.2.val))
    ((Bud.head_cont.comp continuous_fst).prodMk
    ((Bud.tail_cont.comp continuous_fst).smul continuous_snd.subtype_val))).subtype_mk _

theorem feed_turn (m : Order) (b : Bud) (a : ℤ) (x : Spin) :
    feed m (b.act (up m) a) (twist (up m).val a * x) = twist m.val a * feed m b x := by
  apply Subtype.ext
  change merge m (R (up m) a b.head) (b.tail • R (up m) a x.val) =
    R m a (merge m b.head (b.tail • x.val))
  rw [← R_smul,merge_turn]

theorem feed_full (m : Order) (b : Bud) (a : ℤ) (x y : Spin) (h : b.tail = 0) :
    feed m (b.act (up m) a) y = twist m.val a * feed m b x := by
  rw [← feed_turn]
  apply Subtype.ext
  simp only [feed,unit_val,Bud.act_tail,h,zero_smul]

end Katznelson.Iris
end
