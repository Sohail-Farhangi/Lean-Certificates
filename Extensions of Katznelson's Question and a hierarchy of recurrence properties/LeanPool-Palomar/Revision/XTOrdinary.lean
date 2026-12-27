module
public import Revision.AYCycles

/-! Every integer polynomial with zero constant term gives an admissible expression. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Times
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
theorem pow_gp (k : ℕ) : GP (fun n => n^k) := by
  induction k with
  | zero => simpa using GP.const 1
  | succ k ih => simpa only [pow_succ,id_eq] using GP.mul ih GP.var

theorem usual (p : Polynomial ℤ) : GP (fun n => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using GP.add hp hq
  | monomial k a => simpa only [eval_monomial] using GP.mul (GP.const a) (pow_gp k)

theorem ordinary (p : Polynomial ℤ) (h : p.eval 0 = 0) : Admissible (fun n => p.eval n) := by
  obtain ⟨q,rfl⟩ := Polynomial.X_dvd_iff.mpr (by simpa only [eval_zero,coeff_zero_eq_eval_zero] using h : p.coeff 0 = 0)
  simpa only [eval_mul,eval_X,id_eq] using Admissible.var.ideal (usual q)


end Katznelson.Lifting.Times
end
