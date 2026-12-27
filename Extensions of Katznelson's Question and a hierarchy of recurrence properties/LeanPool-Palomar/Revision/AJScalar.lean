module
public import Revision.AJRead

/-! Scalar polynomial correlations converge along the full sequence, by (21.3). -/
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

variable {Z : Process}

def integrate (Z : Process) : Space Z →L[ℝ] ℂ :=
  (innerSL ℂ (Signal.const Z 1).vec).restrictScalars ℝ

theorem scalar (a : Signal Z) : integrate Z a.vec = ∫ x, a x ∂Z.μ := by
  change inner ℂ (Signal.const Z 1).vec a.vec = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Signal.const Z 1).ae,a.ae] with x hx hx'
  rw [hx,hx',RCLike.inner_apply]
  simp [Signal.const]

theorem exists_scalar (w : Word Z) : ∃ b : ℂ, Tendsto
    (fun k => (Weight.block k).avg (fun t => ∫ y, Word.raw w t y ∂Z.μ))
    atTop (𝓝 b) := by
  obtain ⟨L,hL⟩ := Walsh.interval_convergence w
  refine ⟨integrate Z L,?_⟩
  have h := ((integrate Z).continuous.tendsto _).comp hL.tendsto
  simp only [Function.comp_def,Weight.avg,map_sum,map_smul,Word.x,scalar] at h
  exact h

end Joining

end Katznelson.Lifting.Averaging
end
