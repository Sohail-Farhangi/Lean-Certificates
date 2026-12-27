module
public import Revision.ZMMap

/-! The commuting Koopman transformations as automorphisms of the bounded algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
def onAlg (P : Plane) (a : Pair) : Sym (B P.μ) :=
  AlgEquiv.ofAlgHom (B.pull (P.mp a)) (B.pull (P.mp (-a)))
    (AlgHom.ext fun x => (B.pull_comp (P.mp a) (P.mp (-a)) x).trans (B.pull_id _
      (fun z => by rw [Function.comp_apply,← P.add,neg_add_cancel,P.zero]) x))
    (AlgHom.ext fun x => (B.pull_comp (P.mp (-a)) (P.mp a) x).trans (B.pull_id _
      (fun z => by rw [Function.comp_apply,← P.add,add_neg_cancel,P.zero]) x))

theorem along (a : Pair) (x : B P.μ) :
    (onAlg P a x).rep =ᵐ[P.μ] (x.rep ∘ P.S a) := B.pull_ae (P.mp a) x

theorem toU (a : Pair) (x : B P.μ) :
    (onAlg P a x).vec = P.U a x.vec := B.pull_vec (P.mp a) x

theorem on_add (a c : Pair) (x : B P.μ) :
    onAlg P (a+c) x = onAlg P a (onAlg P c x) := by
  apply B.injective
  rw [toU,toU,toU,P.u_add]
theorem on_zero (x : B P.μ) : onAlg P 0 x = x :=
  B.injective ((toU 0 x).trans (P.u_zero _))
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
