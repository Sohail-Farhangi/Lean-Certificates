module
public import Revision.XICoeffs

/-! Interpolate a finite vector of polynomials with a common finite support bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J A : Type} [Fintype J] [CommRing A]

def grid (p : J → MvPolynomial I A) : Finset (I →₀ ℕ) := by
  classical
  exact univ.biUnion fun j => (p j).support

theorem grid_in (p : J → MvPolynomial I A) (j : J) : (p j).support ⊆ grid p := by
  classical
  intro d hd
  exact Finset.mem_biUnion.mpr ⟨j,mem_univ _,hd⟩

theorem on_grid (p : J → MvPolynomial I A) (j : J) :
    p j = ∑ d ∈ grid p, monomial d ((p j).coeff d) := by
  refine (p j).as_sum.trans (Finset.sum_subset (grid_in p j) ?_)
  intro d _ hd
  simp [notMem_support_iff.mp hd]

theorem grid_mem [Algebra ℚ A] (p : J → MvPolynomial I A) (U : Submodule ℚ (J → A))
    (h : ∀ x : I → ℚ, (fun j => eval (fun i => algebraMap ℚ A (x i)) (p j)) ∈ U)
    {d : I →₀ ℕ} (hd : d ∈ grid p) :
    (fun j => (p j).coeff d) ∈ U := by
  refine interpolate U (grid p) (fun d j => (p j).coeff d) ?_ hd
  intro x
  convert h x using 1
  funext j
  conv => rhs; rw [on_grid p j]
  simp only [Finset.sum_apply,Pi.smul_apply]
  simp only [map_sum,eval_monomial,Algebra.smul_def,
    powerTerm,Finsupp.prod,map_prod,map_pow]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _


end Katznelson.Substitutions
end
