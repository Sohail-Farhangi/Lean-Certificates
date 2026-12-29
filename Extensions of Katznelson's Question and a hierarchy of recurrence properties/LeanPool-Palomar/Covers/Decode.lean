module
public import Covers.Delay

/-! If the eventual bit is one, the unperturbed lag has a visible quarter turn. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} {P : Choice S} {r : Locks} {q : EndLocks}
namespace Path
variable {x y : Path P r q} {a b : Script}

theorem Delay.detect (ht : x.SameTail y) {i : ℕ} (h : Delay x y i)
    (hx : (x.x i).prob.mass (test (i,false)) = 0) :
    y.d 0 = twist (order 0).val (-1) * x.d 0 := by
  have hv : joint i (P i) (y.cfg i) (y.x (i+1)) =
      R (lowerAt i) (-1) (joint i (P i) (x.cfg i) (x.x (i+1))) := by
    have ha := h.V_eq ht (i,false)
    have hb := h.V_eq ht (i,true)
    have hc := h i
    rw [ite_eq_left rfl] at hc
    rw [hc] at ha hb ⊢
    apply joint_turn (b:=0) _ _ (add_zero _)
    · rw [ha,no_false hx,R_zero]
    rw [hb,zero_R]
  have hd : y.d (i+1) = twist (order (i+1)).val 0 * x.d (i+1) := by
    rw [h.late ht,twist_zero,one_mul]
  apply Watch.backwards (P:=fun t => y.d t = twist (order t).val (-1) * x.d t)
    (b:=i) _ _ (Nat.zero_le _)
  · rw [y.tail,x.tail,out_turn hv hd,add_zero,mul_assoc]
  intro t _ hj ih
  have he : joint t (P t) (y.cfg t) (y.x (t+1)) =
      R (lowerAt t) 0 (joint t (P t) (x.cfg t) (x.x (t+1))) := by
    rw [h t,ite_eq_right hj.ne,unchanged,h.same ht,zero_R]
  rw [y.tail,x.tail,out_turn he ih,zero_add,mul_assoc]

end Path

end Katznelson.Answer
end
