module
public import Revision.ASlice

/-! Fubini for L² distances, with exceptional slices removed explicitly. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z K : Type} [MeasurableSpace Z] [MeasurableSpace K] {μ : Measure Z}
    (ν : Measure K) [SFinite ν] [SFinite μ]

theorem ae_slice {u : Z × K → ℝ} (hu : Measurable u) (h : MemLp u 2 (μ.prod ν)) :
    ∀ᵐ z ∂μ, slice ν u z =ᵐ[ν] (fun k => u (z,k)) := by
  filter_upwards [((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp h).prod_right_ae]
    with z hz
  apply slice_eq
  exact (memLp_two_iff_integrable_sq
    (show Measurable (fun k => u (z,k)) from hu.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hz

theorem sq_sections {u v : Z × K → ℝ} (hu : Measurable u) (hv : Measurable v)
    (h : MemLp u 2 (μ.prod ν)) (g : MemLp v 2 (μ.prod ν)) :
    ∫ z, dist (slice ν u z) (slice ν v z)^2 ∂μ =
      ∫ p, (u p - v p)^2 ∂μ.prod ν := by
  have hs : Integrable (fun p => (u p - v p)^2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq (hu.sub hv).aestronglyMeasurable).mp (h.sub g)
  rw [integral_prod _ hs]
  apply integral_congr_ae
  filter_upwards [ae_slice ν hu h,ae_slice ν hv g] with z hz hv'
  exact formula hz hv'

end Katznelson.Lifting.Averaging
end
