module
public import Revision.AEqual

/-! A vanishing mean-square fiber distance gives an almost surely converging subsequence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z W : Type} [MeasurableSpace Z] [MetricSpace W] {μ : Measure Z}

theorem closer {f : ℕ → Z → W} {g : Z → W}
    (hm : ∀ i, Measurable (fun z => dist (f i z) (g z)))
    (hi : ∀ i, Integrable (fun z => dist (f i z) (g z)^2) μ)
    (ht : Tendsto (fun i => ∫ z, dist (f i z) (g z)^2 ∂μ) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ z ∂μ, Tendsto (fun i => f (ψ i) z) atTop (𝓝 (g z)) := by
  have hl (i) := (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr (hi i)
  let v (i) := (hl i).toLp _
  have hv : ∀ᵐ z ∂μ, ∀ i, v i z = dist (f i z) (g z) :=
    ae_all_iff.mpr fun i => (hl i).coeFn_toLp
  have hh (i) : ‖v i‖ ^ 2 = ∫ z, dist (f i z) (g z)^2 ∂μ := by
    rw [sq]
    apply integral_congr_ae
    filter_upwards [hv] with z hz using congrArg (· ^ 2) (hz i)
  simp_rw [← hh] at ht
  have hh' : Tendsto v atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt)
  obtain ⟨ψ,hmono,hψ⟩ := (tendstoInMeasure_of_tendsto_Lp hh').exists_seq_tendsto_ae
  refine ⟨ψ,hmono,?_⟩
  filter_upwards [hψ,hv,Lp.coeFn_zero ℝ 2 μ] with z hz he hzero
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [he,hzero,Pi.zero_apply] using hz

end Katznelson.Lifting.Averaging
end
