module

public import PCoeff.FabricArea

/-! # Probability preservation and invariance of the error along a route -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}

namespace Route
variable (F : Route B T c h)


include F

theorem measure : MeasurePreserving (back B T c h) T.law B.law := by
  refine ⟨measurable,?_⟩
  have hm := F.area Set.univ MeasurableSet.univ
  rw [preimage_univ,T.total_area,B.total_area] at hm
  have hp : jac c h ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero F.pos.ne'))).ne'
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero F.high.ne'))).ne'
  have hn : jac c h ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  ext E he
  rw [Measure.map_apply measurable he,Sheet.law,Sheet.law,Measure.smul_apply,
    Measure.smul_apply,smul_eq_mul,smul_eq_mul,hm,F.area E he,ENNReal.mul_inv,
    mul_comm (jac c h)⁻¹, mul_assoc,← mul_assoc (jac c h)⁻¹, ENNReal.inv_mul_cancel hp hn,
    one_mul]
  · exact .inl hp
  exact .inl hn

theorem error (s t : ℝ) :
    Defect.error T.axes s t = Defect.error B.axes (c*s) (h*t) := by
  have := B.std
  have he : back B T c h ⁻¹' Defect.miss B.axes (c*s) (h*t) = Defect.miss T.axes s t := by
    ext q
    change B.H.move (c*s) (back B T c h q) ≠ B.V.move (h*t) (back B T c h q) ↔
      T.H.move s q ≠ T.V.move t q
    rw [← F.horizontal,← F.vertical,F.inj.ne_iff]
  rw [Defect.error,Defect.error,← he,
    F.measure.measureReal_preimage (Defect.measurable _ _ _).nullMeasurableSet]

end Route

end Fabric

end PMix.Fixed
