module
public import Revision.XICoeffs

/-! A universal polynomial with prescribed finite coefficient support. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]

def freeCoeffs (D : Finset ℕ) (y : ℕ → A) : Polynomial A :=
  ∑ d ∈ D, C (y d) * X ^ d

theorem free_map (h : A →+* B) (D : Finset ℕ) (y : ℕ → A) :
    (freeCoeffs D y).map h = freeCoeffs D (fun d => h (y d)) := by
  simp [freeCoeffs,Polynomial.map_sum]

theorem free_id (p : Polynomial A) : freeCoeffs p.support p.coeff = p :=
  p.as_sum_support_C_mul_X_pow.symm

def formalPoly (A : Type) [CommRing A] (D : Finset ℕ) :
    Polynomial (MvPolynomial ℕ A) := freeCoeffs D MvPolynomial.X

theorem formal_eval (D : Finset ℕ) (x : ℕ → A) :
    (formalPoly A D).map (MvPolynomial.eval x) = freeCoeffs D x := by
  simp [formalPoly,free_map]


end Katznelson.Substitutions
end
