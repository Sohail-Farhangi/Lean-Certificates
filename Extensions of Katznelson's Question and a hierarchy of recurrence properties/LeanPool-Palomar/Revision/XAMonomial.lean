module
public import Revision.XAFunctional

/-! Compatibility of the additive extension with pure tensors of monomials. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions MvPolynomial
variable {I B : Type} [Fintype I] [AddCommGroup B]

theorem mono_product (r : I → ℚ) (d : I →₀ ℕ) :
    purePoly (fun i => Polynomial.C (r i) * Polynomial.X ^ d i) =
      monomial d (∏ i, r i) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [purePoly,map_mul,map_pow,atX_C,atX_var,map_prod,Finset.prod_mul_distrib]

variable [DecidableEq I]
theorem mono_value (L : MultilinearMap ℤ (fun _ : I => R) B) (i : I)
    (r : I → ℚ) (n : I → ℕ) :
    functional L i (purePoly (fun j => Polynomial.C (r j) * Polynomial.X ^ n j)) =
      L (fun j => Polynomial.C (r j) * Polynomial.X ^ n j) := by
  let d := Finsupp.equivFunOnFinite.symm n
  change functional L i (purePoly (fun j => Polynomial.C (r j) * Polynomial.X ^ d j)) = _
  rw [mono_product,functional,AddMonoidHom.comp_apply,coeffVector_mono,
    Finsupp.liftAddHom_apply_single]
  let a j : ℚ := if j = i then ∏ k, r k else 1
  let v (j : I) : R := Polynomial.X ^ n j
  have he : update v i ((∏ k, r k) • v i) = fun j => a j • v j := by
    funext j
    by_cases e : j = i <;> simp [e,a]
  change L (update v i ((∏ k, r k) • v i)) = _
  rw [he,redistribute L v (b := r) (by simp [a])]
  simp [v,Polynomial.smul_eq_C_mul]


end Katznelson.Additive
end
