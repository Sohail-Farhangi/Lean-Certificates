module
public import Covers.Script

/-! Checking a phase script all the way to the answer observable. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} {P : Choice S} {r : Locks} {q : EndLocks}
namespace Path
variable {x y : Path P r q} {a b : Script}

structure OK (x y : Path P r q) (a : Script) (t : ℕ) : Prop where
  same : (y.x t).prob = (x.x t).prob
  moved : ∀ v : Site, v.1 ≤ t → (y.x t).lane v = R (order t) (a.dv t v) ((x.x t).lane v)
  answer : y.d t = twist (order t).val (a.root t) * x.d t

theorem Exact.step (h : x.Exact a) (e : x.Runs y a) (t : ℕ)
    (ih : OK x y a (t+1)) : OK x y a t := by
  have hv (v : Site) (ha : v.1 ≤ t) :
      V t (P t) (y.cfg t) (y.x (t+1)) v =
        R (common t) (a.dv t v) (V t (P t) (x.cfg t) (x.x (t+1)) v) := by
    rw [e t]
    exact V_change _ _ ih.same (ih.moved v (Nat.le_succ_of_le ha)) (h.high t v) (h.stop t v ha)
  constructor
  · rw [y.prob,x.prob,e t]
    exact same_profile _ _ _ _ _ ih.same
  · intro v hv'
    rw [y.amp,x.amp,bank_turn (hv v hv'),R_swap]
  have hj : joint t (P t) (y.cfg t) (y.x (t+1)) =
      R (lowerAt t) (a.dv t (t,false)) (joint t (P t) (x.cfg t) (x.x (t+1))) := by
    simp only [e t] at hv ⊢
    exact joint_turn (hv (t,false) le_rfl) (hv (t,true) le_rfl) (h.low t)
  rw [y.tail,x.tail,out_turn hj ih.answer,h.result t,mul_assoc]

theorem Exact.correct (h : x.Exact a) (e : x.Runs y a) (ht : x.SameTail y) (t : ℕ) :
    OK x y a t := by
  refine Watch.tailwards (P:=OK x y a) ?_ (fun i _ => h.step e i)
  filter_upwards [h.done,ht] with j hj hh
  exact ⟨by rw [hh.1], fun v _ => by rw [hh.1,hj.1,zero_R],
    by rw [hh.2,hj.2,twist_zero,one_mul]⟩

end Path

end Katznelson.Answer
end
