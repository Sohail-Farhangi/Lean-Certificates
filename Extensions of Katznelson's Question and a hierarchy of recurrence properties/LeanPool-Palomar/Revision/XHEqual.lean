module
public import Revision.XHSums
public import Revision.XHDown

/-! The printed class is exactly the internal class. No equality up to a negligible or exceptional set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


theorem Sums.upward {f : Phase} (hf : Sums f) : Expr (fun n => up (f n)) := by
  obtain ⟨k,a,p,h,rfl⟩ := hf.finite
  exact Expr.bracket _ _ h

theorem down_eq (x : ℝ) : rnd x = - up (-x) := by
  rw [up_eq,neg_neg,neg_neg]

theorem Expr.zero : Expr (fun _ => 0) := by simpa using Expr.var.sub Expr.var

theorem Expr.neg {p : Time} (h : Expr p) : Expr (fun n => -p n) := by
  simpa only [zero_sub] using Expr.zero.sub h

theorem real_span {f : Phase} (hf : Centered f) : Sums f := by
  induction hf with
  | zero => exact .zero
  | var => simpa only [one_mul,id_eq] using Sums.term 1 Expr.var
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | scale a _ ih => exact ih.scale a
  | round _ ih =>
    simpa only [down_eq,one_mul,neg_one_mul] using Sums.term 1 (ih.scale (-1)).upward.neg

theorem integer_iff (p : Time) : IntegralCentered p ↔ Expr p := by
  refine ⟨fun hp => ?_,Expr.lower⟩
  have ht (x : ℤ) : up x = x := by
    simp only [up_eq,← Int.cast_neg,rnd_int,neg_neg]
  simpa only [ht] using (real_span hp).upward

theorem real_iff (f : Phase) : Centered f ↔
    ∃ (k : ℕ) (a : Fin k → ℝ) (p : Fin k → Time), (∀ i, Expr (p i)) ∧ f = lin a p := by
  refine ⟨fun hf => (real_span hf).finite,?_⟩
  rintro ⟨k,a,p,h,rfl⟩
  exact Register.centerSum univ (fun i n => a i * p i n)
    (fun i => Centered.scale _ (h i).lower)


end Katznelson.Expressions.Printed
end
