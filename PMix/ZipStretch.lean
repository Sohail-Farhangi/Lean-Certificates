module

public import PMix.TileInvariant
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Area of a diagonal stretch -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open MeasureTheory Set

def planeStretch (c : ℝ) := Prod.map (c * ·) (c⁻¹ * ·)

theorem planeStretch_area {c : ℝ} (hc : c ≠ 0) :
    MeasurePreserving (planeStretch c) volume volume := by
  have h (a : ℝ) : Measurable (a * ·) := measurable_const.mul measurable_id
  refine ⟨(h c).prodMap (h c⁻¹),?_⟩
  rw [planeStretch,Measure.volume_eq_prod,← Measure.map_prod_map _ _ (h c) (h c⁻¹),
    Real.map_volume_mul_left hc, Real.map_volume_mul_left (inv_ne_zero hc),
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,inv_inv,
    ← ENNReal.ofReal_mul (abs_nonneg _),← abs_mul,inv_mul_cancel₀ hc,
    abs_one,ENNReal.ofReal_one,one_smul]

theorem planeStretch_embed {c : ℝ} (hc : c ≠ 0) :
    MeasurableEmbedding (planeStretch c) := by
  refine (planeStretch_area hc).measurable.measurableEmbedding ?_
  intro x y he
  exact Prod.ext (mul_left_cancel₀ hc (congrArg Prod.fst he))
    (mul_left_cancel₀ (inv_ne_zero hc) (congrArg Prod.snd he))

end PMix.Zip
