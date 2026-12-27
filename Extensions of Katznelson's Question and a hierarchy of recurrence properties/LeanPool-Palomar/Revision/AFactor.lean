module
public import Revision.ARigid

/-! On an increasing join the adjoints of factor pullbacks detect every vector. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

structure QuotientMap (P Z : Plane) where
  f : P.X → Z.X
  mp : MeasurePreserving f P.μ Z.μ
  eq : ∀ a, ∀ᵐ x ∂P.μ, f (P.S a x) = Z.S a (f x)

namespace QuotientMap
variable {P Z : Plane} (q : QuotientMap P Z)
def pull : Z.H →ₗᵢ[ℝ] P.H := Lp.compMeasurePreservingₗᵢ ℝ q.f q.mp
def cond : P.H →L[ℝ] Z.H := ContinuousLinearMap.adjoint q.pull.toContinuousLinearMap

theorem equation (x : P.H) (y : Z.H) : ⟪q.cond x,y⟫ = ⟪x,q.pull y⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem pull_ae (v : Z.H) : q.pull v =ᵐ[P.μ] v ∘ q.f :=
  Lp.coeFn_compMeasurePreserving v q.mp

theorem image (a : Pair) (v : Z.H) : q.pull (Z.U a v) = P.U a (q.pull v) := by
  apply Lp.ext
  refine (q.pull_ae _).trans (EventuallyEq.trans ?_ (P.u_ae _ _).symm)
  filter_upwards [q.eq a,q.mp.quasiMeasurePreserving.ae (Z.u_ae a v),
    (P.mp a).quasiMeasurePreserving.ae (q.pull_ae v)] with z h he hf
  rw [comp_apply,comp_apply,he,hf,comp_apply,comp_apply,h]

theorem intertwine (a : Pair) (x : P.H) : q.cond (P.U a x) = Z.U a (q.cond x) := by
  apply ext_inner_right ℝ
  intro v
  rw [q.equation,← (Z.U (-a)).inner_map_map (Z.U a _) v,← Z.u_add,neg_add_cancel,Z.u_zero,
    q.equation,q.image,← (P.U (-a)).inner_map_map (P.U a _) _,← P.u_add,neg_add_cancel,P.u_zero]

theorem descend {V : Times} {x : P.H} (hx : Quiet V P x) : Quiet V Z (q.cond x) := by
  intro n hn
  simpa only [comp_def,q.intertwine] using (q.cond.continuous.tendsto _).comp (hx n hn)
end QuotientMap

end Katznelson.Lifting.Averaging
end
