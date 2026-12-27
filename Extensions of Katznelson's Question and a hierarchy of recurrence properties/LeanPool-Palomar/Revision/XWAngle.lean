module
public import Revision.XWPure

/-! The additive phase of an arbitrary torus monomial. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

open UnitAddTorus
variable {I : Type} [Fintype I]

def angle (w : I → ℤ) : UnitAddTorus I →+ UnitAddCircle where
  toFun y := ∑ i, w i • y i
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,Finset.sum_add_distrib]

theorem cont_angle (w : I → ℤ) : Continuous (angle w) := by
  change Continuous (fun y : UnitAddTorus I => ∑ i, w i • y i)
  fun_prop

theorem fourier_eq (w : I → ℤ) (y : UnitAddTorus I) : mFourier w y = e (angle w y) := by
  change (∏ i, _root_.fourier (w i) (y i)) = e (∑ i, w i • y i)
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [e_zero]
  | @insert i s h ih => rw [prod_insert h,sum_insert h,ih,e_add,_root_.fourier_apply]; rfl


end Katznelson.Lifting.Averaging.Phase
end
