module
public import Revision.ASelect

/-! Coordinate-free notation for the projection onto the B-invariant functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Plane

variable (P : Plane)

def power : Powers P.H where
  A n := P.U (b n)
  zero x := P.u_zero x
  add i j x := by rw [b_add,P.u_add]

def PB (f : P.H) := P.power.proj f

theorem one {V : Times} (h : Windows V) (hj : Joint P) (f : P.H) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ α : Weight, α.On (V r) ∧ dist (α.avg (fun i => P.U (b i) f)) (P.PB f) < ε := by
  apply P.power.approximate h _ f r he
  intro x hx
  exact (P.power.mem x).mpr (joint_rigidity h hj x hx)

end Plane

end Katznelson.Lifting.Averaging
end
