module
public import Revision.XHTerms

/-! Upper ties by sign change; no small-phase restriction is required for this inclusion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


theorem up_eq (x : ℝ) : up x = -rnd (-x) := by simp [up,rnd,add_comm]

theorem center_up {f : Phase} (hf : Centered f) : IntegralCentered (fun n => up (f n)) := by
  simpa only [IntegralCentered,up_eq,neg_one_mul,Int.cast_neg] using
    (((hf.scale (-1)).round).scale (-1))

theorem Expr.lower {p : Time} (hp : Expr p) : IntegralCentered p := by
  induction hp with
  | var => exact Centered.var
  | add _ _ ih jh =>
    simp only [IntegralCentered,Int.cast_add]
    exact Centered.add ih jh
  | sub _ _ ih jh =>
    simpa only [IntegralCentered,Int.cast_sub,Int.cast_add,Int.cast_neg,neg_one_mul,sub_eq_add_neg] using
      Centered.add ih (Centered.scale (-1) jh)
  | mul _ _ ih jh =>
    simp only [IntegralCentered,Int.cast_mul]
    exact Centered.mul ih jh
  | bracket a p _ ih =>
    exact center_up (Register.centerSum univ (fun i n => a i * p i n)
      (fun i => Centered.scale _ (ih i)))


end Katznelson.Expressions.Printed
end
