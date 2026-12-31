module

public import PCoeff.JointMeasure
public import Mathlib.MeasureTheory.Group.Measure

/-! # Reciprocal scaling of lengths and suspension data -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


def dilate (t : ℝ) : Space k × Space k →ₗ[ℝ] Space k × Space k :=
  LinearMap.prodMap (t • LinearMap.id) (t⁻¹ • LinearMap.id)

theorem dilate_apply (t : ℝ) (a : Space k × Space k) :
    dilate t a = (t • a.1,t⁻¹ • a.2) := rfl

theorem cancel (ht : t ≠ 0) (a : Space k × Space k) :
    dilate t⁻¹ (dilate t a) = a := by
  simp [dilate_apply,inv_smul_smul₀ ht,smul_inv_smul₀ ht]

theorem preserve (k : ℕ) (ht : t ≠ 0) :
    MeasurePreserving (dilate (k:=k) t) volume volume := by
  have hd : LinearMap.det (dilate (k:=k) t) = 1 := by
    rw [dilate,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_smul,
      LinearMap.det_id,mul_one,mul_one,← mul_pow,mul_inv_cancel₀ ht,one_pow]
  have hm := (dilate (k:=k) t).continuous_of_finiteDimensional.measurable
  rw [Measure.volume_eq_prod]
  let _ : (volume : Measure (Space k)).IsAddHaarMeasure := inferInstance
  let _ : ((volume : Measure (Space k)).prod (volume : Measure (Space k))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.addHaar_preimage_linearMap _
    (show LinearMap.det (dilate (k:=k) t) ≠ 0 by rw [hd]; norm_num)]
  simp [hd]

end Shell
end PMix.Fixed
