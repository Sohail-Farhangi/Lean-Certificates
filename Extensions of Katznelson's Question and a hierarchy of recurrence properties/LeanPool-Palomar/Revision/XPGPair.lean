module
public import Revision.XPGOrder
public import Katznelson.UnitVector

/-! The same equivariant three-sphere, in the two complex coordinates of the paper. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Tower Spin
open scoped Matrix.Norms.L2Operator

open scoped Quaternion
def asPair (q : Spin) : CS 2 :=
  ⟨![z q,w q],by simpa [Fin.sum_univ_two] using Spin.unit q⟩
theorem asPair_cont : Continuous asPair := by
  unfold asPair
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact z_cont
  exact w_cont

def asSpin (u : CS 2) : Spin :=
  ⟨joinQ (u.val 0) (u.val 1),joinQ_norm_one _ _ (by simpa [Fin.sum_univ_two] using u.property)⟩
theorem asSpin_cont : Continuous asSpin :=
  (joinQ_cont ((continuous_apply _).comp continuous_subtype_val)
    ((continuous_apply _).comp continuous_subtype_val)).subtype_mk _

theorem asSpin_rot (u : CS 2) (a : Torus) :
    asSpin (UnitVector.turn a u) = rot a * asSpin u :=
  Subtype.ext (rot_join a (asSpin u)).symm


end Katznelson.CentralShift
end
