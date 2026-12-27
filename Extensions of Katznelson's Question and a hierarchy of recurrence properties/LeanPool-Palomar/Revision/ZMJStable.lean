module
public import Revision.ZMJIndex

/-! Exact invariance under all polynomial translations passes to the limiting path law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
open Polynomial Degree Clock Joining
variable {Z : Process} {J : Law Z}
def Stable (J : Law Z) : Prop :=
  ∀ u t, MeasurePreserving (reindex Z u t) J.seq.μ J.seq.μ

theorem stable [TopologicalSpace Z.Y] [MetrizableSpace Z.Y] [CompactSpace Z.Y] [BorelSpace Z.Y]
    {φ : ℕ → ℕ} (ht : Tendsto (fun n => stage Z (φ n)) atTop (𝓝 J.ξ)) : Stable J := by
  intro u t
  have hp : MeasurePreserving (reindex Z u 0) J.seq.μ J.seq.μ := by
    have hc : Continuous (reindex Z u 0) := continuous_pi fun _ => continuous_apply _
    have hh := ((ProbabilityMeasure.continuous_map hc).tendsto J.ξ).comp ht
    simp only [Function.comp_def,r_stage] at hh
    exact ⟨r_meas _ _ _,congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hh ht)⟩
  have he : reindex Z u t = slide Z (b t) ∘ reindex Z u 0 := by
    funext z p
    simp [b,slide,reindex]
  rw [he]
  exact (J.invariant _).comp hp

theorem stable_law (Z : Process) [TopologicalSpace Z.Y] [MetrizableSpace Z.Y] [CompactSpace Z.Y]
    [BorelSpace Z.Y] : ∃ J : Law Z, Moments J ∧ Stable J := by
  obtain ⟨J,φ,hφ,h⟩ := exists_law Z
  refine ⟨J,fun w => ?_,stable h⟩
  obtain ⟨b,hb⟩ := exists_scalar w
  have h' := converge J.mark h w (fun _ => 1) continuous_const
  simp only [one_mul,stage_int] at h'
  rw [← tendsto_nhds_unique (hb.comp hφ.tendsto_atTop) h']
  exact hb
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
