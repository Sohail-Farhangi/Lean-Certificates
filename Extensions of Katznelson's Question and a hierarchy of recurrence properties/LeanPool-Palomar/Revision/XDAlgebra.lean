module
public import Revision.XIInterpolation
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! The algebra of constant-coefficient differential operators on polynomial functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J L A : Type} [CommRing A]

abbrev Ops (I A : Type) [CommRing A] :=
  Algebra.adjoin A (Set.range fun i : I =>
    ((pderiv i).toLinearMap : Module.End A (MvPolynomial I A)))

theorem ops_comm (u v : Ops I A) : u * v = v * u := by
  have : IsMulCommutative (Ops I A) := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact show ((pderiv i).toLinearMap : Module.End A (MvPolynomial I A)) *
        (pderiv j).toLinearMap = (pderiv j).toLinearMap * (pderiv i).toLinearMap from
      LinearMap.ext (pderiv_comm i j)
  exact mul_comm' u v

scoped instance opsRing (I A : Type) [CommRing A] : CommRing (Ops I A) where
  __ := (inferInstance : Ring (Ops I A))
  mul_comm := ops_comm

def diffOp (A : Type) [CommRing A] (i : I) : Ops I A :=
  ⟨(pderiv i).toLinearMap,Algebra.subset_adjoin ⟨i,rfl⟩⟩

theorem diff_apply (i : I) (p : MvPolynomial I A) :
    (diffOp A i).val p = pderiv i p := rfl


end Katznelson.Substitutions
end
