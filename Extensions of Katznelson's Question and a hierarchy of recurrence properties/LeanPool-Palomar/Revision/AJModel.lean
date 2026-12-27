module
public import Revision.AJErgodic
public import Revision.AComplexLemma
public import Revision.ACWindow

/-! The path comparison with the ordinary limit: the exact remaining dynamical input is detection for the parameter shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {P : Process → Prop} {V : Times}

def Controls (V : Times) (Z : Process) :=
  ∃ J : Law Z, Moments J ∧ J.plane.CP.Detects V

theorem modelled (hc : ∀ Z, P Z → Controls V Z) : Modelled V P := by
  intro Z hz w _
  obtain ⟨J,h,hJ⟩ := hc Z hz
  refine ⟨⟨J.plane.HC,inferInstance,inferInstance,inferInstance,J.plane.CP,(J.cyl w).vec,hJ⟩,?_⟩
  exact fun i j => equation21_4 h w w i j

theorem average_on (hv : Windows V) (hc : ∀ Z, P Z → Controls V Z) :
    Placement P V :=
  placement hv (Walsh.uniform P) (modelled hc)

theorem controls_of_joint (hv : Windows V) {Z : Process} (J : Law Z)
    (h : Moments J) (hj : Joint J.plane) : Controls V Z :=
  ⟨J,h,J.plane.detects (joint_rigidity hv hj)⟩
end Joining

end Katznelson.Lifting.Averaging
end
