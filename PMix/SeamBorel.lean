module

public import PMix.SeamChart
public import PMix.SuspensionArea
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Borel structures of the interval strips -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ}

theorem strip_std (w : Fin n → ℝ) : StandardBorelSpace (Strip w) := by
  have hm : MeasurableSet {z : Fin n × ℝ | z.2 ∈ Ico 0 (w z.1)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_of_countable w).comp measurable_fst))
  exact hm.standardBorel

theorem inverse_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y] (E : X ≃ Y)
    (h : Measurable E) : Measurable E.symm := by
  intro s hs
  rw [← E.image_eq_preimage_symm]
  exact (h.measurableEmbedding E.injective).measurableSet_image.mpr hs

end PMix.Sectors
