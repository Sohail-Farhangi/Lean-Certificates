module

public import PMix.OffsetMidpoint
public import PMix.OffsetWord

/-! # Horizontal cuts of a whole overlap in the original chart

Horizontal coordinate first, vertical second. The original chart area
only needs to coincide with Euclidean area on the chosen cell.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PMix.Offset

def rawCell (A : Set ℝ) (S a r b : ℝ) :=
  A ×ˢ (localHeight S a ⁻¹' window r b)

def rawLevel (S a : ℝ) (x : ℝ × ℝ) := localHeight S a x.2

theorem rawLevel_measurable (S a : ℝ) : Measurable (rawLevel S a) :=
  (measurable_localHeight S a).comp measurable_snd

variable {A : Set ℝ} {S a r b : ℝ} {m : Measure (ℝ × ℝ)}

theorem rawCell_measurable (ha : MeasurableSet A) (S a r b : ℝ) :
    MeasurableSet (rawCell A S a r b) :=
  ha.prod ((window_measurable r b).preimage (measurable_localHeight S a))

theorem rawCell_uniform (hs : 0 < S) (ha : volume A ≠ ⊤)
    (hm : m.restrict (rawCell A S a r b) =
      (volume.prod volume).restrict (rawCell A S a r b)) :
    (m.restrict (rawCell A S a r b)).map (rawLevel S a) =
      ENNReal.ofReal (volume.real A / S) • volume.restrict (window r b) := by
  ext Z hZ
  have he : rawLevel S a ⁻¹' Z ∩ rawCell A S a r b =
      A ×ˢ (localHeight S a ⁻¹' (Z ∩ window r b)) := by
    ext x
    simp only [rawCell, mem_prod, mem_preimage, rawLevel, mem_inter_iff]
    tauto
  rw [hm,Measure.map_apply (rawLevel_measurable S a) hZ,
    Measure.restrict_apply (hZ.preimage (rawLevel_measurable S a)),he,Measure.prod_prod,
    localHeight_preimage hs,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hZ,
    div_eq_mul_inv,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal ha,mul_assoc]

end PMix.Offset
