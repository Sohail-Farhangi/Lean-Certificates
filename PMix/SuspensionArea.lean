module

public import PMix.SuspensionPieces

/-! # Invariance of suspension area at every time -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set MeasureTheory
variable {A : Type*} [MeasurableSpace A] {R : RoofMap A}
  {μ : Measure A} [SFinite μ]



namespace Regular
variable (h : R.Regular) (hp : MeasurePreserving R.base μ μ)
include h hp

theorem area_le {E : Set R.Phase} (he : MeasurableSet E) (t : ℝ) :
    R.area μ (R.move t ⁻¹' E) ≤ R.area μ E := by
  unfold area
  have hf := he.preimage (h.move t)
  rw [Measure.map_apply h.project hf,Measure.map_apply h.project he,
    Measure.restrict_apply (hf.preimage h.project),Measure.restrict_apply (he.preimage h.project)]
  apply le_trans (measure_mono (R.pieces t E))
  refine (measure_iUnion_le _).trans ?_
  have hi (i : ℤ) :
      (μ.prod volume) ((⇑(R.deck ^ i) ∘ translate t) ⁻¹' R.patch t E i) =
      (μ.prod volume) (R.patch t E i) :=
    ((h.preserve_pow hp i).comp (preserve_translate μ t)).measure_preimage
      (h.piece_meas he t i).nullMeasurableSet
  simp_rw [hi]
  rw [← measure_iUnion (R.apart t E) (h.piece_meas he t)]
  exact measure_mono (iUnion_subset fun _ ↦ inter_subset_left)

theorem invariant (t : ℝ) :
    MeasurePreserving (R.move t) (R.area μ) (R.area μ) := by
  refine ⟨h.move t,?_⟩
  ext E he
  rw [Measure.map_apply (h.move t) he]
  apply le_antisymm (h.area_le hp he t)
  have hl := h.area_le hp (he.preimage (h.move t)) (-t)
  have heq : R.move (-t) ⁻¹' (R.move t ⁻¹' E) = E := by
    ext p
    change R.advance t (R.advance (-t) p) ∈ E ↔ p ∈ E
    rw [← R.advance_add,neg_add_cancel,R.advance_zero]
  rwa [heq] at hl

end Regular
end PMix.RoofMap
