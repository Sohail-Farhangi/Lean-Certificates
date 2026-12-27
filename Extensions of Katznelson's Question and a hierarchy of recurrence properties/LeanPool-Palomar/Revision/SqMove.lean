module
public import Revision.SqMap

/-! Translation on the first coordinate and fiber symmetry at every integer time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


open Paper
variable {a : Plane} (R : Run a)

abbrev Run.T := action R.skew

theorem Run.fst (n : ℤ) (x : Plane) :
    (R.T n x).1 = n • a.1 + x.1 := by
  induction n using Int.induction_on with
  | zero => rw [R.T.zero,zero_smul,zero_add]
  | succ i ih =>
    rw [R.T.add,R.T.commute,show R.T 1 = _ from at_one _]
    change (R.T (i:ℤ) x).1 + a.1 = _
    rw [ih,add_smul,one_zsmul]
    abel
  | pred i ih =>
    have hn (y : Plane) : (R.T (-1) y).1 + a.1 = y.1 := by
      have hh := congrArg Prod.fst (R.T.add 1 (-1) y)
      rw [add_neg_cancel,R.T.zero,show R.T 1 = _ from at_one _] at hh
      exact hh.symm
    rw [sub_eq_add_neg,R.T.add,R.T.commute,add_smul,neg_smul (1:ℤ),one_zsmul]
    rw [eq_sub_of_add_eq (hn _),ih]
    abel

def twist (v : Torus) (x : Plane) : Plane := (x.1,x.2+v)

theorem Run.comm (v : Torus) (n : ℤ) (x : Plane) :
    twist v (R.T n x) = R.T n (twist v x) := by
  have he (p : Plane) : twist v (R.T 1 p) = R.T 1 (twist v p) := by
    rw [show R.T 1 = _ from at_one _]
    exact Prod.ext rfl (by simp [twist,skew]; abel)
  induction n using Int.induction_on with
  | zero => rw [R.T.zero,R.T.zero]
  | succ i ih => rw [add_comm,R.T.add,R.T.add,he,ih]
  | pred i ih =>
    apply (R.T.homeo 1).injective
    change R.T 1 _ = R.T 1 _
    rw [← he,← R.T.add,← R.T.add,show 1 + (-(i:ℤ)-1) = -(i:ℤ) by omega,ih]

end Katznelson.Square
end
