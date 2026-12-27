module
public import Revision.UCMod
public import Revision.XTTime

/-! Section 16.1 with the paper's upper tie convention and arbitrary finite linear combinations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


def up (x : ℝ) := ⌊x+1/2⌋

inductive Expr : Time → Prop
  | var : Expr id
  | add {p q} : Expr p → Expr q → Expr (fun n => p n + q n)
  | sub {p q} : Expr p → Expr q → Expr (fun n => p n - q n)
  | mul {p q} : Expr p → Expr q → Expr (fun n => p n * q n)
  | bracket {k : ℕ} (a : Fin k → ℝ) (p : Fin k → Time) :
      (∀ i, Expr (p i)) → Expr (fun n => up (lin a p n))

theorem shift_gp {k : ℕ} (b : ℝ) (a : Fin k → ℝ) (p : Fin k → Time)
    (h : ∀ i, GP (p i)) : GP (fun n => ⌊b + lin a p n⌋) := by
  have hp (i : Fin (k+1)) : GP (Fin.cons (α:=fun _ => Time) (fun _ => 1) p i) := by
    cases i using Fin.cases
    · simp only [Fin.cons_zero]; exact GP.const _
    · simp only [Fin.cons_succ]; exact h _
  simpa only [lin,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Int.cast_one,mul_one] using
    GP.floor (Fin.cons (α:=fun _ => ℝ) b a) _ hp

theorem gp_of_admissible {p : Time} (h : Admissible p) : GP p := by
  induction h with
  | zero => exact GP.const _
  | var => exact GP.var
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | ideal _ h ih => exact ih.mul h
  | floor θ _ _ a q _ ih => exact shift_gp θ a q ih

theorem Expr.admissible {p : Time} (h : Expr p) : Admissible p := by
  induction h with
  | var => exact .var
  | add _ _ ih jh => exact .add ih jh
  | sub _ _ ih jh => simpa only [sub_eq_add_neg] using ih.add jh.neg
  | mul _ _ ih jh => exact ih.ideal (gp_of_admissible jh)
  | bracket a q _ ih =>
    simpa only [up,add_comm (1/2:ℝ)] using Admissible.floor (1/2) (by norm_num) (by norm_num) a q ih


end Katznelson.Expressions.Printed
end
