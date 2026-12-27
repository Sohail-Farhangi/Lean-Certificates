module
public import Revision.XHGood
public import Revision.GFetch

/-! One column indexed by all matrix entries and its ordered local translation law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open Matrix
open scoped Classical
variable (A : Register)

abbrev J := A.I × A.I
def column (t : ℤ) (i : J A) := A.col i.2 t i.1
def matrix (t : ℤ) : Matrix (J A) (J A) ℤ :=
  Matrix.of fun i j => if i.2 = j.2 then A.M t i.1 j.1 else 0

theorem col_eq : ∀ᶠ t in around, ∀ᶠ s in around,
    column A (t+s) = column A t + matrix A t *ᵥ column A s ∧
    matrix A (t+s) = matrix A t * matrix A s := by
  have h : ∀ᶠ t in around, ∀ᶠ s in around, ∀ j i,
      A.col j (t+s) i = A.col j t i + ∑ k, A.M t i k * A.col j s k := by
    have ha := A.col_add
    simp only [eventually_all] at ha ⊢
    exact ha
  filter_upwards [h,A.mul] with t ht h
  filter_upwards [ht,h] with s hs h'
  constructor
  · funext i
    simp [column,matrix,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul,hs]
  ext i j
  by_cases he : i.2 = j.2 <;>
    simp [matrix,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,h',he]

theorem col_time (r : A.Row) (t : ℤ) :
    A.time r t = ∑ i : J A, r i.1 i.2 * column A t i := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm


end Katznelson.Expressions.Printed
end
