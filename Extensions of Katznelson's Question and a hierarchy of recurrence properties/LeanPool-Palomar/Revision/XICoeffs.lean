module
public import Revision.XIInterpolation

/-! Span membership of coefficients and of values upon extending a scalar variable. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I A : Type} [CommRing A] [Algebra ℚ A]

theorem sum_power_eval (p : MvPolynomial I A) (x : I → ℚ) :
    eval (fun i => algebraMap ℚ A (x i)) p =
      ∑ d ∈ p.support, powerTerm x d • p.coeff d := by
  conv => lhs; rw [p.as_sum]
  simp only [map_sum,eval_monomial,Algebra.smul_def,powerTerm,Finsupp.prod,map_prod,map_pow]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem coeff_mem (U : Submodule ℚ A) (p : MvPolynomial I A)
    (h : ∀ x : I → ℚ, eval (fun i => algebraMap ℚ A (x i)) p ∈ U)
    (d : I →₀ ℕ) : p.coeff d ∈ U := by
  by_cases hd : d ∈ p.support
  · refine interpolate U p.support p.coeff ?_ hd
    intro x
    rw [← sum_power_eval]
    exact h x
  simp [notMem_support_iff.mp hd]


end Katznelson.Substitutions
end
