module

public import PCoeff.DefectWest

/-! # Failure of the small rectangle test inside a label requires a near edge -/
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


variable {e : ℝ}

theorem Floor.inside_box (he : 0 < e) (hb : 0 < b) (hu : u ∈ Ico 0 (x i)) (hu' : e ≤ u)
    (hy : y ∈ Ico b (roof p z i)) :
    P (L p x i + u) y ∉ clash W (-e) (-b) := by
  have hi : u + -e ∈ Ico 0 (x i) := by
    rw [← sub_eq_add_neg]
    exact ⟨sub_nonneg.mpr hu',(sub_lt_self _ he).trans hu.2⟩
  intro hn
  apply hn
  rw [Z.along _ _ _ _ hu hi ⟨hb.le.trans hy.1,hy.2⟩,Z.up,Z.up]
  exact (Z.along _ _ _ _ hu hi ⟨by linarith [hy.1],by linarith [hy.2]⟩).symm


theorem Floor.restrict_box (he : e ∈ Ioc 0 d) (hb : 0 < b) (hw : e ≤ x i)
    (hu : u ∈ Ico 0 e) (hy : y ∈ Ico b (roof p z i))
    (hc : P (L p x i+u) y ∈ clash W (-e) (-b)) :
    y ∈ Ico (L p z i) (L p z i+b) := by
  by_cases h : y < L p z i
  · exfalso
    apply hc
    rw [Z.up,Z.west_low i he hw hu ⟨hb.le.trans hy.1,h⟩,Z.up,
      Z.west_low i he hw hu ⟨by linarith only [hy.1],by linarith only [hb,h]⟩]
  refine ⟨not_lt.mp h,lt_of_not_ge fun h' ↦ hc ?_⟩
  have h₁ : y ∈ Ico (L p z i) (roof p z i) := ⟨not_lt.mp h,hy.2⟩
  have h₂ : y + -b ∈ Ico (L p z i) (roof p z i) :=
    ⟨by linarith only [h'],by linarith only [hy.2,hb]⟩
  rw [Z.up,Z.west_high i he hw hu h₁,Z.up,Z.west_high i he hw hu h₂]
  congr 1
  ring

end Defect

end PMix.Fixed
