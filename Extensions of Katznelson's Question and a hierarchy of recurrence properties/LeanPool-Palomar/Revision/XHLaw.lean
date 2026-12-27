module
public import Revision.XHFlatten

/-! Section 16.2. One fixed combination per requested time on a common neighborhood; a grading orders the lower unitriangular matrix. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open scoped Classical
open Matrix

theorem equation16_1 (S : Set Time) (h : S.Finite) (hs : ∀ f ∈ S, Expr f) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℕ) (P : ℤ → I → ℤ)
        (B : ℤ → Matrix I I ℤ) (r : S → I → ℤ),
      (∀ i, Expr (fun n => P n i)) ∧ (∀ t i, B t i i = 1) ∧
      (∀ i j, i ≠ j → Expr (fun t => B t i j)) ∧
      (∀ t i j, i ≠ j → B t i j ≠ 0 → w j < w i) ∧
      (∀ᶠ t in around, ∀ p : S, p.val t = ∑ i, r p i * P t i) ∧
      (∀ᶠ t in around, ∀ᶠ s in around, P (t+s) = P t + B t *ᵥ P s ∧ B (t+s) = B t * B s) := by
  obtain ⟨A,ha⟩ := together (h.insert id) (by
    intro f hf
    rcases Set.mem_insert_iff.mp hf with e|k
    · rw [e]; exact Expr.var.lower
    exact (hs f k).lower)
  choose r hr using fun p : S => (ha p.val (Set.mem_insert_of_mem _ p.property)).read
  let := h.fintype
  refine ⟨J A,inferInstance,fun i => A.wt i.1,column A,matrix A,fun p i => r p i.1 i.2,
    ?_,?_,?_,?_,?_,col_eq A⟩
  · intro i
    by_cases he : i.1 = i.2
    · simp [column,Register.col,he,A.diag]; exact Expr.zero
    simp only [column,A.col_off he]
    exact (integer_iff _).mp (A.real i.1 i.2 he)
  · intro t i
    simp [matrix,A.diag]
  · intro i j hij
    by_cases he : i.2 = j.2
    · simp only [matrix,Matrix.of_apply,ite_eq_left he]
      exact (integer_iff _).mp (A.real i.1 j.1 (fun e => hij (Prod.ext e he)))
    simp only [matrix,Matrix.of_apply,ite_eq_right he]
    exact Expr.zero
  · intro t i j hij h0
    by_cases he : i.2 = j.2
    · exact A.low t _ _ (fun e => hij (Prod.ext e he)) (by simpa [matrix,he] using h0)
    simp [matrix,he] at h0
  filter_upwards [eventually_all.mpr hr] with t ht p
  exact (ht p).trans (col_time A (r p) t)


end Katznelson.Expressions.Printed
end
