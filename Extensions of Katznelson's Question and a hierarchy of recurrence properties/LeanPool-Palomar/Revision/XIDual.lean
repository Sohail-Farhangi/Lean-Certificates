module
public import Revision.XICore
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Interpolation by testing rational linear relations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {V : Type} [AddCommGroup V] [Module ℚ V] {J : Type} [Fintype J]
theorem dual_mem (U : Submodule ℚ V) (v : V)
    (h : ∀ L : V →ₗ[ℚ] ℚ, (∀ u ∈ U, L u = 0) → L v = 0) : v ∈ U := by
  by_contra hn
  obtain ⟨F,hF⟩ := Module.Projective.exists_dual_ne_zero ℚ
    (show U.mkQ v ≠ 0 by simpa using hn)
  apply hF
  exact h (F.comp U.mkQ) (fun u hu => by
    change F (Submodule.Quotient.mk u) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hu,map_zero])

theorem dual_coordinates (L : (J → ℚ) →ₗ[ℚ] ℚ) :
    ∃ c : J → ℚ, ∀ v : J → ℚ, L v = ∑ j, c j * v j := by
  classical
  let b (j k : J) : ℚ := if k = j then 1 else 0
  refine ⟨fun j => L (b j),fun v => ?_⟩
  have hv : v = ∑ j, v j • b j := by
    ext k
    simp [Finset.sum_apply,b]
  conv => lhs; rw [hv]
  simp [map_sum,mul_comm]


end Katznelson.Substitutions
end
