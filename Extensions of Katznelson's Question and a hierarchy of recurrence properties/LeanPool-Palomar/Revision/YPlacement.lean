module
public import Revision.ZMJRResolve
public import Revision.AYResult

/-! Proposition 21.1 without an external structure or convergence hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open ZeroMean.Realized
open Polynomial Degree Clock Weight Joining
namespace Positive
theorem proposition21_1 {V : Times} (hv : Windows V) : Placement Host V := by
  apply average_on hv
  rintro _ ⟨Y,_,_,_,_,_,T,μ,he,ht,hd,rfl⟩
  exact controlled hv (measured he.1) (pair_ergodic he) (based_of_distal hd ht he)
end Positive

end Katznelson.Lifting.Averaging
end
