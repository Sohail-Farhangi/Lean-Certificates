module
public import Revision.XHTerms

/-! Products of phases expand as genuine finite linear combinations of integer expressions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


inductive Sums : Phase → Prop
  | zero : Sums (fun _ => 0)
  | term {p : Time} (a : ℝ) (h : Expr p) : Sums (fun n => a * p n)
  | add {f g} : Sums f → Sums g → Sums (fun n => f n + g n)

variable {f g : Phase}

theorem Sums.scale (hf : Sums f) (b : ℝ) : Sums (fun n => b*f n) := by
  induction hf with
  | zero => simp only [mul_zero]; exact .zero
  | term a h => simp only [← mul_assoc]; exact .term _ h
  | add _ _ ih jh => simp only [mul_add]; exact ih.add jh

theorem Sums.mul (hf : Sums f) (hg : Sums g) : Sums (fun n => f n * g n) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | term a h =>
    induction hg with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
    | term b k =>
      simpa only [Int.cast_mul,mul_mul_mul_comm a b] using Sums.term (a*b) (h.mul k)

theorem Sums.finite (hf : Sums f) :
    ∃ (k : ℕ) (a : Fin k → ℝ) (p : Fin k → Time), (∀ i, Expr (p i)) ∧ f = lin a p := by
  induction hf with
  | zero => exact ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,by ext; simp [lin]⟩
  | @term p a h => exact ⟨1,fun _ => a,fun _ => p,fun _ => h,by ext; simp [lin]⟩
  | add _ _ ih jh =>
    obtain ⟨k,a,p,hp,rfl⟩ := ih
    obtain ⟨l,b,q,hq,rfl⟩ := jh
    refine ⟨k+l,Fin.append a b,Fin.append p q,?_,?_⟩
    · intro i
      cases i using Fin.addCases
      · rename_i i; simpa using hp i
      · rename_i i; simpa using hq i
    funext n
    simp [lin,Fin.sum_univ_add]


end Katznelson.Expressions.Printed
end
