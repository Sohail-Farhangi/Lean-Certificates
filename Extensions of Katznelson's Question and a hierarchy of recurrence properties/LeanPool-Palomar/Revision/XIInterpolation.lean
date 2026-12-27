module
public import Revision.XIDual

/-! Vector-valued polynomial interpolation on all rational assignments. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I V : Type} [AddCommGroup V] [Module ℚ V]
def powerTerm {A : Type} [CommMonoid A] (x : I → A) (d : I →₀ ℕ) : A :=
  d.prod fun i e => x i ^ e

theorem interpolate (U : Submodule ℚ V) (D : Finset (I →₀ ℕ)) (a : (I →₀ ℕ) → V)
    (h : ∀ x : I → ℚ, ∑ d ∈ D, powerTerm x d • a d ∈ U)
    {d : I →₀ ℕ} (hd : d ∈ D) : a d ∈ U := by
  classical
  apply dual_mem
  intro L hL
  have hp : ∑ b ∈ D, monomial b (L (a b)) = (0 : M I) := by
    apply MvPolynomial.funext
    intro x
    have hh := hL _ (h x)
    simpa [powerTerm,eval_monomial,map_sum,mul_comm] using hh
  have he := congrArg (fun p : M I => p.coeff d) hp
  simpa [MvPolynomial.coeff_sum,hd] using he


end Katznelson.Substitutions
end
