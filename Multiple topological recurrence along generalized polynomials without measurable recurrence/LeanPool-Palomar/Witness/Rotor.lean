module
public import Witness.Circle
public import Witness.Dynamics
/-! Rotations and skew rotations on the circle and its Cartesian square. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

section
variable {X : Type*} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

def plus (a : X) : X ≃ᵐ X where
  toFun x := a+x
  invFun x := -a+x
  left_inv x := neg_add_cancel_left a x
  right_inv x := add_neg_cancel_left a x
  measurable_toFun := measurable_const.add measurable_id
  measurable_invFun := measurable_const.add measurable_id

def rotation (a : X) := ofMap μ (plus a) (measurePreserving_add_left μ a)

theorem rotate (a x : X) : (rotation μ a).act step x = a+x := by
  exact congrFun (ofMap_step μ (plus a) (measurePreserving_add_left μ a)) x
end

def rotor (a b : C1) (g : C(C1,ℝ)) :=
  skew m (rotation m a) (c := fun x => b + wrap (g x))
    ((show Continuous fun x => b + wrap (g x) by fun_prop).measurable)

theorem rotor_step (a b : C1) (g : C(C1,ℝ)) (p : Square) :
    (rotor a b g).act step p = (p.1+a,p.2+b+wrap (g p.1)) := by
  rw [rotor,skew_step,rotate]
  exact Prod.ext (add_comm _ _) (by dsimp only; abel)

def H (p : Square) := (p.1,p.2+half)

theorem H_preserves : MeasurePreserving H area area :=
  (MeasurePreserving.id m).prod (measurePreserving_add_right m half)

theorem H_twice : Function.Involutive H := by
  intro p
  simp [H,add_assoc,half_twice]

theorem H_commutes (a b : C1) (g : C(C1,ℝ)) :
    Function.Commute ((rotor a b g).act step) H := by
  intro p
  simp only [H,rotor_step]
  exact Prod.ext rfl (by dsimp only; abel)
end Witness.Torus
