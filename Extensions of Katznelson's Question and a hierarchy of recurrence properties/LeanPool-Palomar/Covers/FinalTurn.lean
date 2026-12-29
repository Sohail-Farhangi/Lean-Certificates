module
public import Covers.ShiftV

/-! Combining low and high changes. Both channels agree on the root exponent. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} {t : ℕ} {p : S} {x y : Ribbon S} {s : Settings}

theorem act_phase (m : Iris.Order) (lo a : ℤ) (z : Torus) (u : ℍ) :
    (rot (lo • root m.val + z)).val * R m a u = R m (lo+a) ((rot z).val * u) := by
  have hh : rot z * twist m.val a = twist m.val a * rot z := by
    rw [twist,← rot_add,add_comm,rot_add]
  rw [R,R,twist_add,rot_add,Metric.unitSphere.coe_mul,Metric.unitSphere.coe_mul]
  have he := congrArg Subtype.val hh
  simp only [Metric.unitSphere.coe_mul] at he
  rw [mul_assoc,← mul_assoc (rot z).val,he,mul_assoc,mul_assoc]
  rfl

theorem joint_turn {lo hi a b : ℤ}
    (hf : V t p (change t lo hi s) y (t,false) = R (common t) a (V t p s x (t,false)))
    (ht : V t p (change t lo hi s) y (t,true) = R (common t) b (V t p s x (t,true)))
    (he : lo+b = a) :
    joint t p (change t lo hi s) y = R (lowerAt t) a (joint t p s x) := by
  unfold joint
  rw [hf,ht]
  have hh : (change t lo hi s).1 = lo • root (common t).val + s.1 := rfl
  rw [hh,act_phase,he]
  exact merge_turn _ _ _ _

theorem out_turn {s' : Settings} {a b : ℤ} {e d : Spin}
    (he : joint t p s' y = R (lowerAt t) a (joint t p s x))
    (hd : e = twist (order (t+1)).val b * d) :
    out t p s' y e = twist (order t).val (a+b) * out t p s x d := by
  apply Subtype.ext
  have h : e.val = R (incoming t) b d.val := by rw [hd,order_succ]; rfl
  simp only [out,unit_val,Metric.unitSphere.coe_mul,he,h]
  unfold incoming
  rw [pad_turn,pad_turn,pad_turn]
  exact cross_turn _ _ _ _ _

end Katznelson.Answer
end
