module
public import Revision.UAExtend

/-! Finite coordinate tests and their real pairings with lattice fields. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Jets
open scoped Classical
variable {A : Register} {J : Type} [Fintype J]

abbrev Field (A : Register) (J : Type) := A.Row → J → ℝ

def atom (a : A.Row) (j : J) : M A J := fun i => if j = i then z a else 0

def eval (v : Field A J) : M A J →ₗ[ℝ] ℝ :=
  ∑ i, (Finsupp.linearCombination ℝ (fun a : A.Row => v a i)).comp
    ((AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap.comp (LinearMap.proj i))

theorem on_atom (v : Field A J) (a : A.Row) (j : J) : eval v (atom a j) = v a j := by
  simp only [eval,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,atom]
  rw [sum_eq_single j]
  · simp [z,AddMonoidAlgebra.coeff_single]
  · intro i _ h
    simp [Ne.symm h]
  simp


end Jets

end Katznelson.Expressions
end
