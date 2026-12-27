module
public import Revision.YDSliced

/-! Pulling back the event and cutting down to an open identity neighborhood. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open Reduction
open scoped ENNReal
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {Z Y : Process} (a : Raw Z K) (p : RawCover a ν Y)

include p in
theorem ample {A : Set Y.Y} (ha : Y.Pos A) {F : Set R} (hf : F.Finite) :
    ∃ B, Z.Pos B ∧ ∃ V ∈ 𝓝 (1:K), MeasurableSet V ∧ ∃ η : ℝ≥0∞, 0 < η ∧ ∀ t,
      η * Z.μ (good a B F V t) ≤ Y.μ (conf Y A F t) := by
  have hs : (timesFor F).Finite := hf.image _
  have hp := p.mp.measure_preimage ha.1.nullMeasurableSet
  obtain ⟨B,hb,V,hv,η,he,h⟩ := ample_core a (p.mp.measurable ha.1)
    (ha.2.trans_eq hp.symm) hs
  refine ⟨B,hb,interior V,interior_mem_nhds.mpr hv,isOpen_interior.measurableSet,
    η,he,fun t => ?_⟩
  rw [conf_eq]
  apply sliced a p ha hs t (good_meas a hb.1 hf isOpen_interior.measurableSet t)
  intro z hz
  apply h t z hz.1
  rintro _ ⟨f,hf',rfl⟩
  exact ⟨(hz.2 f hf').1,interior_subset (hz.2 f hf').2⟩


end Katznelson.Lifting.Averaging.FinitePattern
end
