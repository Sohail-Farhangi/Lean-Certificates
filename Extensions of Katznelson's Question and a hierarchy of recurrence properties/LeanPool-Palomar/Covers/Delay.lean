module
public import Covers.Correct

/-! Decoding a zero from the common lag only needs the branch whose false amplitude vanishes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} {P : Choice S} {r : Locks} {q : EndLocks}
namespace Path
variable {x y : Path P r q} {a b : Script}

def Delay (x y : Path P r q) (i : ℕ) :=
  ∀ t, y.cfg t = change t (if t = i then -1 else 0) 0 (x.cfg t)

theorem Delay.same (ht : x.SameTail y) {i : ℕ} (h : Delay x y i) (n : ℕ) :
    y.x n = x.x n := by
  apply Watch.tailwards (P:=fun t => y.x t = x.x t)
  · exact Filter.Eventually.mono ht fun _ he => he.1
  intro t _ ih
  apply Subtype.ext
  apply Prod.ext
  · change (y.x t).prob = (x.x t).prob
    rw [y.prob,x.prob,h t,ih]; exact same_profile _ _ _ _ _ rfl

  funext v
  change (y.x t).lane v = (x.x t).lane v
  rw [y.amp,x.amp,h t,ih]
  simp only [bank,Ribbon.lane,V,pole,Y,conditional,reset,change,Bud.act_head,
    Bud.act_tail,zero_R]

theorem Delay.late (ht : x.SameTail y) {i : ℕ} (h : Delay x y i) :
    y.d (i+1) = x.d (i+1) := by
  apply Watch.tailwards (P:=fun t => y.d t = x.d t)
  · exact Filter.Eventually.mono ht fun _ he => he.2
  intro t ht' ih
  rw [y.tail,x.tail,ih,h.same ht (t+1),h t,ite_eq_right (by omega : t ≠ i),unchanged]

theorem Delay.V_eq (ht : x.SameTail y) {i : ℕ} (h : Delay x y i) (v : Site) :
    V i (P i) (y.cfg i) (y.x (i+1)) v = V i (P i) (x.cfg i) (x.x (i+1)) v := by
  rw [h.same ht,h i]
  simp only [V,pole,Y,conditional,reset,change,Bud.act_head,Bud.act_tail,zero_R]

theorem no_false {i : ℕ} (hx : (x.x i).prob.mass (test (i,false)) = 0) :
    V i (P i) (x.cfg i) (x.x (i+1)) (i,false) = 0 := by
  rw [x.prob] at hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((V_norm _ _ _ _ _).trans hx))

end Path

end Katznelson.Answer
end
