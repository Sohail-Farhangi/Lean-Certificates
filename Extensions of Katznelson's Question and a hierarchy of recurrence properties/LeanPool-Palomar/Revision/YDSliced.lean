module
public import Revision.YDStrong

/-! Fubini transfers a quantitative estimate across a factor that intertwines only almost everywhere. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open Reduction
open scoped ENNReal
variable {K : Type} [Group K] [MeasurableSpace K] {Z Y : Process}
    (a : Raw Z K) {B : Set Z.Y} {F : Set R} {V : Set K}
open Sections
variable {ν : Measure K} [IsProbabilityMeasure ν]

theorem sliced (p : RawCover a ν Y) {A : Set Y.Y} (ha : Y.Pos A) {S : Set Time}
    (hs : S.Finite) (t : ℤ) {D : Set Z.Y} (hd : MeasurableSet D) {η : ℝ≥0∞}
    (h : ∀ z ∈ D, η ≤ ν (Prod.mk z ⁻¹' sliceAt a (p.π ⁻¹' A) S t)) :
    η * Z.μ D ≤ Y.μ (Y.Part A S t) := by
  have hm := Y.measure_part ha hs t
  rw [← p.mp.measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply (p.mp.measurable hm), ← setLIntegral_const]
  apply le_trans _ (setLIntegral_le_lintegral D _)
  apply lintegral_mono_ae
  rw [ae_restrict_iff' hd]
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_all_iff.mpr p.intertwine)] with z hz hD
  apply (h z hD).trans
  apply measure_mono_ae
  filter_upwards [hz] with y hy hh
  apply Y.mem.mpr
  refine ⟨hh.1,fun f hf => ?_⟩
  rw [← hy (f t)]
  exact Set.mem_iInter₂.mp hh.2 f hf


end Katznelson.Lifting.Averaging.FinitePattern
end
