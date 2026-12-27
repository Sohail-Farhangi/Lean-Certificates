module
public import Revision.XIDual

/-! A nonzero common scalar polynomial can be canceled in every linear identity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J : Type} [Fintype J]
theorem cancel_common {D : M I} (hn : D ≠ 0)
    (p : J → M I) (U : Submodule ℚ (J → ℚ))
    (h : ∀ x : I → ℚ, (fun j => eval x (D * p j)) ∈ U) (x : I → ℚ) :
    (fun j => eval x (p j)) ∈ U := by
  apply dual_mem
  intro L hL
  obtain ⟨c,hc⟩ := dual_coordinates L
  have hp : D * ∑ j, C (c j) * p j = 0 := by
    apply MvPolynomial.funext
    intro y
    have hh := hL _ (h y)
    rw [hc] at hh
    simpa [map_sum,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using hh
  rw [hc]
  have ht := congrArg (MvPolynomial.eval x) ((mul_eq_zero.mp hp).resolve_left hn)
  simpa using ht


end Katznelson.Substitutions
end
