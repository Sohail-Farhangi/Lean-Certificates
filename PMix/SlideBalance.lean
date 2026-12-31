module

public import PMix.SlideRegion

/-! # Uniform conditional height by reversing the order of integration -/
@[expose] public section
noncomputable section
namespace PMix.Slicing
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {A : Set X} {I : Set ℝ}

theorem compare [IsFiniteMeasure ν] {B : Set X} {J : Set ℝ} {y : X → ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hy : Measurable y)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    (he : ∀ t : ℝ, ν {x | x ∈ A ∧ y x+t ∈ I} = ν {x | x ∈ B ∧ y x-t ∈ J}) :
    volume I * ν A = volume J * ν B := by
  have hp : Measurable (fun z : X × ℝ ↦ y z.1 + z.2) :=
    (hy.comp measurable_fst).add measurable_snd
  have hn : Measurable (fun z : X × ℝ ↦ y z.1 - z.2) :=
    (hy.comp measurable_fst).sub measurable_snd
  have : (volume : Measure ℝ).IsNegInvariant := by
    constructor
    change Measure.map (fun x : ℝ ↦ -x) volume = volume
    simpa [neg_mul] using Real.map_volume_mul_left (by norm_num : (-1:ℝ) ≠ 0)
  rw [← region_mass ν ha hp hi (fun x ↦ measure_preimage_add volume (y x) I),
    ← region_mass ν hb hn hj (fun x ↦
      (volume.measurePreserving_sub_left (y x)).measure_preimage hj.nullMeasurableSet),
    Measure.prod_apply_symm (region_meas ha hp hi),Measure.prod_apply_symm (region_meas hb hn hj)]
  exact lintegral_congr he

end PMix.Slicing
