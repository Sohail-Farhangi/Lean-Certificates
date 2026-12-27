module
public import Revision.XAMonomial

/-! Universal property needed here: every integer-multilinear form factors through the rational polynomial tensor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions MvPolynomial
variable {I B : Type} [Fintype I] [AddCommGroup B]

variable [DecidableEq I]
theorem evaluate_tensor (L : MultilinearMap ℤ (fun _ : I => R) B) (i : I)
    (v : I → R) : functional L i (purePoly v) = L v := by
  let a (j : I) (n : ℕ) : R := Polynomial.C ((v j).coeff n) * Polynomial.X ^ n
  let D (j : I) := (v j).support
  have he : v = fun j => ∑ n ∈ D j, a j n :=
    funext fun j => (v j).as_sum_support_C_mul_X_pow
  rw [he,L.map_sum_finset]
  unfold purePoly
  simp only [map_sum]
  rw [Finset.prod_univ_sum D (fun j n => atX j (a j n)),map_sum]
  exact Finset.sum_congr rfl fun r _ => mono_value L i (fun j => (v j).coeff (r j)) r


end Katznelson.Additive
end
