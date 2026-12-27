module
public import Revision.XIUniform

/-! Convert membership over a localization into a genuine multiple in the global module. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J K L B : Type} [Fintype I] [Fintype J] [CommRing B] [Algebra (M I) B]
omit [Fintype I] [Fintype J] in
theorem lift_span {D : M I} [IsLocalization.Away D B] (hD : D ≠ 0) (V : K → J → M I)
    {x : J → M I} (h : liftVector B x ∈ Submodule.span B
      (Set.range fun k => liftVector B (V k))) :
    ∃ n : ℕ, D ^ n • x ∈ Submodule.span (M I) (Set.range V) := by
  obtain ⟨n,z,hz,he⟩ := clear_local D _ _ h
  refine ⟨n,?_⟩
  have ht : D ^ n • x = z := by
    funext j
    apply IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
    rw [Pi.smul_apply,smul_eq_mul,map_mul,map_pow,he]
    rfl
  rw [ht]
  exact hz


end Katznelson.Substitutions
end
