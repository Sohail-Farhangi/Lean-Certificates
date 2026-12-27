module
public import Revision.XIDual

/-! Isolating exponents by polynomial identity; the constant of integration is determined by the prescribed factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

open Polynomial
variable {J : Type} [Fintype J] {g : R}

theorem isolate (a : J → ℚ) (k : J → ℕ)
    (h : ∀ t : ℚ, ∑ j, a j * t ^ k j = 0) (n : ℕ) :
    ∑ j, (if k j = n then a j else 0) = 0 := by
  have he : ∑ j, Polynomial.C (a j) * Polynomial.X ^ k j = (0 : R) := by
    apply Polynomial.funext
    intro t
    simpa [Polynomial.eval_finsetSum] using h t
  have hv := congrArg (fun p : R => p.coeff n) he
  simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,eq_comm] using hv

theorem no_constant (hg : 0 < g.natDegree) {q : R} (hd : g ∣ q)
    (hk : derivative q = 0) : q = 0 := by
  by_contra hn
  have hv := Polynomial.natDegree_le_of_dvd hd hn
  have ht := Polynomial.derivative_eq_zero.mp hk
  omega


end Katznelson.Substitutions
end
