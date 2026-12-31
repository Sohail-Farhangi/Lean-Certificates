module

public import PCoeff.DefectWest

/-! # Short westward shifts throughout the split rectangle -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

variable (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
include Z


theorem Floor.shift_low (ha : a ∈ Icc 0 d) (hw : d ≤ x i)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (L p z i)) :
    W.H.move (-a) (P (L p x i+u) y) = P (L p x i+u-a) y := by
  rcases lt_or_ge u a with h|h
  · exact Z.west_low i ⟨hu.1.trans_lt h,ha.2⟩ (ha.2.trans hw) ⟨hu.1,h⟩ hy
  have ht : u + -a ∈ Ico 0 (x i) :=
    ⟨by linarith only [h],by linarith only [hu.2,ha.1]⟩
  rw [Z.along i _ _ _ hu ht ⟨hy.1,by rw [roof]; linarith only [hy.2,Z.below i]⟩]
  congr 1
  ring

theorem Floor.shift_high (ha : a ∈ Icc 0 d) (hw : d ≤ x i)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico (L p z i) (roof p z i)) :
    W.H.move (-a) (P (L p x i+u) y) = P (R p x i+u-a) (y-roof p z i) := by
  rcases lt_or_ge u a with h|h
  · exact Z.west_high i ⟨hu.1.trans_lt h,ha.2⟩ (ha.2.trans hw) ⟨hu.1,h⟩ hy
  have ht : u + -a ∈ Ico 0 (x i) :=
    ⟨by linarith only [h],by linarith only [hu.2,ha.1]⟩
  rw [Z.along i _ _ _ hu ht ⟨(Z.above _).trans hy.1,hy.2⟩,
    ← show roof p z i + (y - roof p z i) = y by ring,Z.over _ _ ht]
  congr 1 <;> ring

end Defect

end PMix.Fixed
