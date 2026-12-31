module

public import PCoeff.DefectCross

/-! # Area estimates in one flat rectangle -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Box
variable {W : Axes μ} (B : Box W)


omit [IsFiniteMeasure μ]

theorem columns_bound (h : B.Lower K) (s t : ℝ) :
    volume.real (B.columns s t) ≤ K * error W s t / B.b := by
  have hc := (measureReal_mono (μ:=volume) (B.columns_lower s t)
    (measure_ne_top_of_subset inter_subset_left B.finite_pane)).trans
      (h _ (measurable W s t))
  rw [Measure.volume_eq_prod,measureReal_prod_prod,
    show volume.real (Ico 0 B.b) = B.b by
      simp [measureReal_def,Real.volume_Ico,B.hb.le]] at hc
  exact (le_div_iff₀ B.hb).mpr hc

theorem rows_bound (h : B.Lower K) (s t : ℝ) :
    volume.real (B.rows s t) ≤ K * error W s t / B.a := by
  have hc := (measureReal_mono (μ:=volume) (B.rows_lower s t)
    (measure_ne_top_of_subset inter_subset_left B.finite_pane)).trans
      (h _ (measurable W s t))
  rw [Measure.volume_eq_prod,measureReal_prod_prod,
    show volume.real (Ico 0 B.a) = B.a by
      simp [measureReal_def,Real.volume_Ico,B.ha.le],mul_comm] at hc
  exact (le_div_iff₀ B.ha).mpr hc

end Box

end Defect

end PMix.Fixed
