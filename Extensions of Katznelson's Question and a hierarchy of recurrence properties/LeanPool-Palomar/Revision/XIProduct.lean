module
public import Revision.XIHigh
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! High individual vanishing gives simultaneous divisibility, without choosing orientations or factoring the boundary polynomial. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem large_product {J : Type} [Fintype J] [Nonempty J] (v : J → M I) (k : ℕ)
    (h : ∀ j, v j ^ (k * Fintype.card J) ∣ p) :
    (∏ j, v j) ^ k ∣ p := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (Fintype.card_ne_zero (α := J))).mp
  have e := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
    (fun j => v j ^ (k * Fintype.card J)) (fun _ => p) (fun j _ => h j)
  rw [← pow_mul,← Finset.prod_pow]
  simpa using e

abbrev Sites (I : Type) := I ⊕ I × I

open scoped Classical in
def divisor (g : R) : Sites I → M I
  | .inl i => atX i g
  | .inr (i,j) => if i = j then 1 else wall i j

def denom (g : R) (I : Type) [Fintype I] : M I := ∏ j, divisor g j


end Katznelson.Substitutions
end
