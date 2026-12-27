module
public import Revision.AJMoment
public import Revision.AJScalar
public import Revision.AJConverge

/-! The polynomial joining exists, with its exact moment identity for every bounded measurable cylindrical product. -/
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
variable (Z : Process) [TopologicalSpace Z.Y] [MetrizableSpace Z.Y] [CompactSpace Z.Y] [BorelSpace Z.Y]

theorem realize : ∃ J : Law Z, Moments J := by
  obtain ⟨J,φ,hφ,h⟩ := exists_law Z
  refine ⟨J,fun w => ?_⟩
  obtain ⟨b,hb⟩ := exists_scalar w
  have h' := converge J.mark h w (fun _ => 1) continuous_const
  simp only [one_mul,stage_int] at h'
  rw [← tendsto_nhds_unique (hb.comp hφ.tendsto_atTop) h']
  exact hb
end Joining

end Katznelson.Lifting.Averaging
end
