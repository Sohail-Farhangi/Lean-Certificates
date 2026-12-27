module
public import Revision.GSmall

/-! Finite unitriangular representations, with a local multiplication law in the ordered phase filter. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


structure Register where
  I : Type
  fin : Fintype I
  wt : I → ℕ
  M : ℤ → I → I → ℤ
  diag : ∀ t i, M t i i = 1
  low : ∀ t i j, i ≠ j → M t i j ≠ 0 → wt j < wt i
  real : ∀ i j, i ≠ j → Centered (fun t => M t i j)
  mul : ∀ᶠ t in around, ∀ᶠ s in around, ∀ i j,
    M (t+s) i j = ∑ k, M t i k * M s k j

attribute [instance] Register.fin

def basic : Register where
  I := Fin 2
  fin := inferInstance
  wt := Fin.val
  M t i j := if i = j then 1 else if i = 1 then t else 0
  diag _ _ := ite_eq_left rfl
  low t i j h h' := by fin_cases i <;> fin_cases j <;> simp_all
  real i j h := by
    simp only [ite_eq_right h]
    split
    · exact .var
    · simp only [Int.cast_zero]; exact .zero
  mul := Eventually.of_forall fun t => Eventually.of_forall fun s i j => by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,add_comm]

end Katznelson.Expressions
end
