module
public import Revision.AHandle

/-! Complex L² pullback along a measurable plane factor tests all nearly rigid vectors using the tower lemma. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace QuotientMap
variable {P Z : Plane} (q : QuotientMap P Z)

def copyC : Z.HC →ₗᵢ[ℝ] P.HC := Lp.compMeasurePreservingₗᵢ ℝ _ q.mp

theorem copy_ae (x : Z.HC) : (q.copyC x : P.HC) =ᵐ[P.μ] x ∘ q.f :=
  Lp.coeFn_compMeasurePreserving x q.mp

theorem imageC (a : Pair) (v : Z.HC) : q.copyC (Z.CU a v) = P.CU a (q.copyC v) := by
  apply Lp.ext
  refine (q.copy_ae _).trans (EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ (P.mp a)).symm)
  filter_upwards [q.eq a,q.mp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving v (Z.mp a)),
    (P.mp a).quasiMeasurePreserving.ae (q.copy_ae v)] with z h he hf
  exact he.trans ((congrArg v h.symm).trans hf.symm)

theorem handles {V : Times} (hv : Windows V) (hj : Joint Z) (v : Z.HC) :
    P.CP.Handles V (q.copyC v) :=
  Powers.Handles.factor (U:=P.CP) (Z.detects (joint_rigidity hv hj)) q.copyC.toContinuousLinearMap
    (fun i => q.imageC (b i)) v
end QuotientMap

end Katznelson.Lifting.Averaging
end
