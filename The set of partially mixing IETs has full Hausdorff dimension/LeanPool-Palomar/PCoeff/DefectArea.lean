module

public import PCoeff.DefectWidth

/-! # The product bound in flat coordinates -/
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


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem collar_prod (s t x y : ℝ) :
    volume ((collar B.a s ∪ B.columns s t) ×ˢ (collar B.b y ∪ B.rows x y)) ≠ ∞ := by
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  refine ENNReal.mul_ne_top (measure_union_lt_top (collar_finite _ _).lt_top ?_).ne
    (measure_union_lt_top (collar_finite _ _).lt_top ?_).ne
  · exact (measure_mono (show B.columns s t ⊆ Ico 0 B.a from fun _ h ↦ h.1)).trans_lt
      (by simp [Real.volume_Ico])
  exact (measure_mono (show B.rows x y ⊆ Ico 0 B.b from fun _ h ↦ h.1)).trans_lt
    (by simp [Real.volume_Ico])

omit [IsFiniteMeasure μ] in
theorem overlap (h : B.Lower K) (s t x y : ℝ) :
    volume.real (B.pull (miss W s t ∩ miss W x y)) ≤
      (2*|s| + K * error W s t / B.b) * (2*|y| + K * error W x y / B.a) := by
  refine (measureReal_mono (B.cross s t x y) (B.collar_prod s t x y)).trans ?_
  rw [Measure.volume_eq_prod,measureReal_prod_prod]
  have h₁ := (measureReal_union_le _ _).trans
    (add_le_add (collar_bound B.a s) (B.columns_bound h s t))
  have h₂ := (measureReal_union_le _ _).trans
    (add_le_add (collar_bound B.b y) (B.rows_bound h x y))
  exact mul_le_mul h₁ h₂ measureReal_nonneg (measureReal_nonneg.trans h₁)

end Box

end Defect

end PMix.Fixed
