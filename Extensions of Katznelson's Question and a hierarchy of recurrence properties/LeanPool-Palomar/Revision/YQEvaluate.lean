module
public import Revision.YQRect
public import Revision.ZMCoordinates

/-! Evaluation of an algebra-valued finite sum of products on a common conull set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {ι : Type} [Fintype ι]
theorem eval_dot {a b : ι → B μ} {u v : ι → Ω → ℝ}
    (ha : ∀ i, (a i).rep =ᵐ[μ] u i) (hb : ∀ i, (b i).rep =ᵐ[μ] v i) :
    (∑ i, a i * b i).rep =ᵐ[μ] fun z => ∑ i, u i z * v i z := by
  filter_upwards [B.sum (fun i => a i * b i),ae_all_iff.mpr ha,ae_all_iff.mpr hb,
    ae_all_iff.mpr (fun i => B.mul (a i) (b i))] with z hz h₁ h₂ h₃
  rw [hz]
  exact sum_congr rfl fun i _ => (h₃ i).trans (congrArg₂ (· * ·) (h₁ i) (h₂ i))

end Katznelson.Lifting.Fibres
end
