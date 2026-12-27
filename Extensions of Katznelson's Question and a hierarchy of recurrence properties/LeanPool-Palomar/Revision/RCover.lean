module
public import Revision.RCore

/-! Arbitrary compact skew products: measurable factor maps and transfer of simultaneous positivity through almost-everywhere identities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open Sections
open TopologicalSpace
open scoped ENNReal

open RegisterAction
variable {K : Type} [Group K] [MeasurableSpace K]
    {Z : Process} (α : Raw Z K) (ν : Measure K) (Y : Process)

structure RawCover where
  π : Z.Y × K → Y.Y
  mp : MeasurePreserving π (Z.μ.prod ν) Y.μ
  intertwine : ∀ t : ℤ, ∀ᵐ y ∂Z.μ.prod ν,
    π (Z.R t y.1, α.c t y.1 * y.2) = Y.R t (π y)

namespace RawCover
variable {α ν Y} (p : RawCover α ν Y) [IsFiniteMeasure ν]

theorem transfer {A : Set Y.Y} (ha : Y.Pos A) {F : Set Time} (hf : F.Finite)
    {t : ℤ} {D : Set Z.Y} (hd : Z.Pos D)
    (h : ∀ z ∈ D, 0 < ν (Prod.mk z ⁻¹' sliceAt α (p.π ⁻¹' A) F t)) :
    Y.Pos (Y.Part A F t) := by
  have hm := Y.measure_part ha hf t
  refine ⟨hm,?_⟩
  by_contra! hn
  have hz : (Z.μ.prod ν) (p.π ⁻¹' Y.Part A F t) = 0 :=
    (p.mp.measure_preimage hm.nullMeasurableSet).trans (nonpos_iff_eq_zero.mp hn)

  have he : ∀ᵐ y ∂Z.μ.prod ν, y ∉ sliceAt α (p.π ⁻¹' A) F t := by
    have h₁ : ∀ᵐ y ∂Z.μ.prod ν, y ∉ p.π ⁻¹' Y.Part A F t :=
      ae_iff.mpr (by simpa only [not_not] using! hz)
    filter_upwards [h₁,ae_all_iff.mpr p.intertwine] with y hy he' hh
    apply hy
    apply Y.mem.mpr
    refine ⟨hh.1,fun f hf' => ?_⟩
    rw [← he' (f t)]
    exact Set.mem_iInter₂.mp hh.2 f hf'
  have hn' : ∀ᵐ z ∂Z.μ, z ∉ D := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with z h' hz'
    apply (h z hz').ne'
    simpa only [not_not] using! (ae_iff.mp h')
  exact hd.2.ne' (by simpa only [not_not] using! ae_iff.mp hn')

end RawCover

end Reduction

end Katznelson.Lifting
end
