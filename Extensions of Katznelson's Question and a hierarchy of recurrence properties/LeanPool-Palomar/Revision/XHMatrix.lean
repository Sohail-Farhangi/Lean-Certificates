module
public import Revision.XHTerms

/-! The two examples of (16.1), with explicit lower triangular matrices. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open Matrix
def p2 (t : ℤ) := ![t,t^2]
def a2 (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;2*t,1]

theorem two (t s : ℤ) :
    p2 (t+s) = p2 t + a2 t *ᵥ p2 s ∧ a2 (t+s) = a2 t * a2 s := by
  constructor
  · ext i
    fin_cases i <;> simp [p2,a2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a2,Matrix.mul_apply,Fin.sum_univ_two]; ring

def p3 (f : Time) (t : ℤ) := ![t,f t,t*f t]
def a3 (f : Time) (t : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0;0,1,0;f t,t,1]

theorem three (f : Time) (t s : ℤ) (h : f (t+s) = f t + f s) :
    p3 f (t+s) = p3 f t + a3 f t *ᵥ p3 f s ∧ a3 f (t+s) = a3 f t * a3 f s := by
  constructor
  · ext i
    fin_cases i <;> simp [p3,a3,h]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a3,Matrix.mul_apply,Fin.sum_univ_three,h]



open Matrix

theorem up_add (x y : ℝ) (hx : ‖(x : UnitAddCircle)‖ < 1/4)
    (hy : ‖(y : UnitAddCircle)‖ < 1/4) : up (x+y) = up x + up y := by
  rw [UnitAddCircle.norm_eq,abs_lt] at hx hy
  simp only [up,← round_eq]
  rw [round_eq_iff,Set.mem_Ico,Int.cast_add]
  constructor <;> linarith

def u (α : ℝ) (t : ℤ) := up (α*t)

theorem round_column (α : ℝ) (t s : ℤ)
    (hx : ‖((α*t : ℝ) : UnitAddCircle)‖ < 1/4)
    (hy : ‖((α*s : ℝ) : UnitAddCircle)‖ < 1/4) :
    p3 (u α) (t+s) = p3 (u α) t + a3 (u α) t *ᵥ p3 (u α) s ∧
    a3 (u α) (t+s) = a3 (u α) t * a3 (u α) s := by
  apply three
  unfold u
  rw [Int.cast_add,mul_add]
  exact up_add _ _ hx hy

end Katznelson.Expressions.Printed
end
