module
public import Revision.XQBend

/-! Linear maps retain their slope after every recentering. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

theorem bend_linear {p : Pol} (hp : p.eval 0 = 0) (hl : p.natDegree ≤ 1)
    (k : ℤ) : bend p k = p := by
  have he := eq_X_add_C_of_natDegree_le_one hl
  rw [coeff_zero_eq_eval_zero,hp,map_zero,add_zero] at he
  have hf (n : ℤ) : p.eval n = p.coeff 1 * n :=
    (congrArg (Polynomial.eval n) he).trans (by rw [eval_mul,eval_C,eval_X])
  apply Polynomial.funext
  intro n
  rw [bend_eval,hf,hf,hf]
  ring


end Katznelson.Progression
end
