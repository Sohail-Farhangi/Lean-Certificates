module
public import Revision.XIGrid

/-! Extend formal inputs from ℚ to a coefficient algebra; expand identities in lifted constant vectors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J A : Type} [Fintype J] [CommRing A] [Algebra ℚ A]
theorem extend_inputs (p : J → MvPolynomial I A) (U : Submodule A (J → A))
    (h : ∀ x : I → ℚ, (fun j => eval (fun i => algebraMap ℚ A (x i)) (p j)) ∈ U)
    (y : I → A) : (fun j => eval y (p j)) ∈ U := by
  have he : (fun j => eval y (p j)) =
      ∑ d ∈ grid p, powerTerm y d • fun j => (p j).coeff d := by
    funext j
    conv => lhs; rw [on_grid p j]
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp only [map_sum,eval_monomial,smul_eq_mul,powerTerm]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  apply U.sum_mem
  intro d hd
  exact U.smul_mem _ (grid_mem p (U.restrictScalars ℚ) h hd)

def liftQ (A : Type) [CommRing A] [Algebra ℚ A] (v : J → ℚ) :=
  fun j => algebraMap ℚ A (v j)

theorem polynomial_in_span (p : J → M I) (U : Submodule ℚ (J → ℚ))
    (h : ∀ x : I → ℚ, (fun j => eval x (p j)) ∈ U) :
    p ∈ Submodule.span (M I) (liftQ (M I) '' (U : Set (J → ℚ))) := by
  let S := Submodule.span (M I) (liftQ (M I) '' (U : Set (J → ℚ)))
  have he : p = ∑ d ∈ grid p, (monomial d (1:ℚ)) •
      liftQ (M I) (fun j => (p j).coeff d) := by
    funext j
    conv => lhs; rw [on_grid p j]
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp only [smul_eq_mul,liftQ,algebraMap_eq,monomial_eq]
    simp [mul_comm]
  rw [he]
  apply S.sum_mem
  intro d hd
  refine S.smul_mem _ (Submodule.subset_span ⟨_,?_,rfl⟩)
  exact grid_mem p U (by simpa using h) hd


end Katznelson.Substitutions
end
