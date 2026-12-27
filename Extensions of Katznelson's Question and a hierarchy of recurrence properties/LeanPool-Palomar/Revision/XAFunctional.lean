module
public import Revision.XAScalars
public import Revision.XDSymmetric

/-! Extend an additive tensor prescription on coefficient monomials by the finite-support universal property. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions MvPolynomial
variable {I B : Type} [Fintype I] [AddCommGroup B]

def coeffVector : M I →+ ((I →₀ ℕ) →₀ ℚ) where
  toFun p := Finsupp.onFinset p.support p.coeff (fun _ h => mem_support_iff.mpr h)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

omit [Fintype I] in
theorem coeffVector_mono (d : I →₀ ℕ) (r : ℚ) :
    coeffVector (monomial d r) = Finsupp.single d r := by
  classical
  ext e
  simp [coeffVector,Finsupp.single_apply]

variable [DecidableEq I]
def coordM (L : MultilinearMap ℤ (fun _ : I => R) B) (i : I) (d : I →₀ ℕ) : ℚ →+ B :=
  let v (j : I) : R := Polynomial.X ^ d j
  AddMonoidHom.mk' (fun a => L (update v i (a • v i)))
    (fun a b => by rw [add_smul,L.map_update_add])

def functional (L : MultilinearMap ℤ (fun _ : I => R) B) (i : I) : M I →+ B :=
  (Finsupp.liftAddHom (coordM L i)).comp coeffVector


end Katznelson.Additive
end
