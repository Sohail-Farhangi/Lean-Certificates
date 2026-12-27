module
public import Revision.XDPoint
public import Revision.XDBlock

/-! Differentiate a weighted univariate symbol in its two independent jet coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

theorem partial_local {A L : Type} [CommRing A] [Algebra ℚ A]
    (i j : L) (q : R) :
    pderiv i (Polynomial.aeval (X j : MvPolynomial L A) q) =
      Polynomial.aeval (X j) (Polynomial.derivative q) * pderiv i (X j) := by
  let H := MvPolynomial.map (σ := L) (algebraMap ℚ A)
  have h (q : R) : H (atX j q) = Polynomial.aeval (X j) q := by
    simp [H,atX,map_evalQ]
  rw [← h,← h]
  unfold H
  rw [pderiv_map,partial_atX,map_mul,← pderiv_map,map_X]

theorem other_local (i j : I) (h : j ≠ i) (s : Bool) (w : ℕ) (q : R) :
    pderiv (i,s) (localForm j w q) = 0 := by
  classical
  rw [localForm,pderiv_mul,pderiv_pow,partial_local]
  simp [pderiv_X,h]


end Katznelson.Substitutions
end
