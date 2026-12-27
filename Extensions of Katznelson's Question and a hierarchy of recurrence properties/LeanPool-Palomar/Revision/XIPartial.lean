module
public import Revision.XICore

/-! Chain rule for a univariate parameter substituted in a single coordinate, and then in every coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type}

theorem atX_var (i : I) : atX i Polynomial.X = X i := Polynomial.aeval_X _
theorem atX_C (i : I) (c : ℚ) : atX i (Polynomial.C c) = C c := by
  rw [atX,Polynomial.aeval_C]; rfl

theorem partial_atX (i j : I) (f : R) :
    pderiv i (atX j f) = atX j (Polynomial.derivative f) * pderiv i (X j) := by
  induction f using Polynomial.induction_on with
  | C a => simp [atX_C]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,Polynomial.derivative_mul,map_mul,pderiv_mul,ih]
    simp only [Polynomial.derivative_X,mul_one,map_add,map_mul,atX_var]
    ring

theorem partial_plug (i : I) (f : R) (p : M I) :
    pderiv i (plug f p) = plug f (pderiv i p) * atX i (Polynomial.derivative f) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [plug]
  | add p q h k => rw [map_add,map_add,h,k,map_add,map_add,add_mul]
  | mul_X p j h =>
    rw [map_mul,pderiv_mul,h,plug_X,partial_atX,pderiv_mul]
    by_cases he : j = i
    · subst j
      simp only [pderiv_X_self,map_add,map_mul,map_one,plug_X]
      ring
    simp only [pderiv_X_of_ne he,map_add,map_mul,map_zero,plug_X]
    ring


end Katznelson.Substitutions
end
