module
public import Revision.XIDiagonal
public import Revision.XISpan

/-! Zero-weight coordinates differentiate only the original polynomial, not the multiplier. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem partial_prod_zero (i : I) {J : Type} {D : Finset J} {A : J → M I}
    (h : ∀ j ∈ D, pderiv i (A j) = 0) :
    pderiv i (∏ j ∈ D, A j) = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hj,pderiv_mul,h.1,ih h.2,mul_zero,zero_mul,add_zero]

variable [Fintype I]
theorem skip_zero (h : w i = 0) (f : R) :
    pderiv i (multiplier w f) = 0 := by
  classical
  apply partial_prod_zero
  intro j _
  by_cases he : j = i
  · simp [he,h]
  rw [pderiv_pow,partial_atX,pderiv_X_of_ne he,mul_zero,mul_zero]

theorem act_partial (h : w i = 0) (p : M I) (f : R) :
    pderiv i (act w f p) = multiplier w f * (plug f (pderiv i p) * atX i (Polynomial.derivative f)) := by
  rw [act_def,pderiv_mul,skip_zero h,zero_mul,zero_add,partial_plug]


end Katznelson.Substitutions
end
