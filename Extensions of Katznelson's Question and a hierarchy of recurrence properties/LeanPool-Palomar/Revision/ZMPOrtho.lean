module
public import Revision.ZMPAction
public import Revision.ZABDescend

/-! Bounded quiet derivatives, and why orthogonality to them is exactly the required test on an invariant subalgebra. -/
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
variable {Y : Base (B.state P.μ)} {H : Acts (B P.μ)} {x y : B P.μ}
def tests (P : Plane) (V : Times) : Set (B P.μ) :=
  {z | ∃ x : B P.μ, Quiet V P x.vec ∧ z = onAlg P (b 1) x - x}

theorem test_zero (P : Plane) (V : Times) :
    ∀ z ∈ tests P V, (B.state P.μ).m z = 0 := by
  rintro _ ⟨x,_,rfl⟩
  rw [map_sub,sub_eq_zero]
  exact B.pull_int (P.mp _) x

theorem fix_base (hy : ∀ x ∈ Y.S, Shields (B.state P.μ) (tests P V) x)
    (hr : Respect Y (onAlg P (b 1))) (hx : x ∈ Y.S)
    (hq : Quiet V P x.vec) : onAlg P (b 1) x = x := by
  apply sub_eq_zero.mp
  apply (B.state P.μ).separate
  exact hy _ (Y.S.toSubmodule.sub_mem (hr.mem hx) hx) _ ⟨x,hq,rfl⟩

theorem deriv {x : B P.μ} : (onAlg P (b 1) x - x).vec = P.U (b 1) x.vec - x.vec :=
  ((B.lin P.μ).map_sub _ _).trans (congrArg (· - x.vec) (toU _ _))
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
