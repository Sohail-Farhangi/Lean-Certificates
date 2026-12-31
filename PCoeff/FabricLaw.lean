module

public import PCoeff.FabricSum
public import PCoeff.FabricInvariant

/-! # The normalized probability measure and its invariance -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


open scoped Matrix

def mass := height B.row B.z ⬝ᵥ B.w

theorem mass_eq : B.mass = ∑ i, B.r i * B.w i := by
  simp only [mass,dotProduct,Defect.height_roof,r]

theorem mass_pos : 0 < B.mass := by
  rw [B.mass_eq]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (B.live i) (B.pos i)) ⟨B.a,Finset.mem_univ _⟩

theorem patch_area (i : Fin k) :
    volume (B.patch i univ) = ENNReal.ofReal (B.r i * B.w i) := by
  rw [show B.patch i univ = Ico 0 (B.w i) ×ˢ Ico 0 (B.r i) by simp [patch],
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,
    sub_zero,sub_zero,mul_comm (B.r i),ENNReal.ofReal_mul (B.pos i).le]

theorem total_area : B.area univ = ENNReal.ofReal B.mass := by
  rw [B.area_sum _ MeasurableSet.univ,B.mass_eq,ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ mul_nonneg (B.live i).le (B.pos i).le)]
  simp only [B.patch_area]

def law := (ENNReal.ofReal B.mass)⁻¹ • B.area

instance probability : IsProbabilityMeasure B.law := by
  constructor
  rw [law,Measure.smul_apply,smul_eq_mul,B.total_area,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr B.mass_pos).ne' ENNReal.ofReal_ne_top]

theorem rescale {f : B.Points → B.Points} (h : MeasurePreserving f B.area B.area) :
    MeasurePreserving f B.law B.law := by
  refine ⟨h.measurable,?_⟩
  ext E he
  rw [Measure.map_apply h.measurable he,law,Measure.smul_apply,Measure.smul_apply,
    h.measure_preimage he.nullMeasurableSet]

def axes : Defect.Axes B.law :=
  ⟨B.H,B.V,fun s ↦ B.rescale (B.h_area s),fun t ↦ B.rescale (B.v_area t)⟩

theorem floor : Defect.Floor B.axes B.row B.w B.z B.d B.put :=
  ⟨B.chart,B.valid,B.pos,fun a s t ↦ B.up a t s,B.inject⟩

end Sheet

end Fabric

end PMix.Fixed
