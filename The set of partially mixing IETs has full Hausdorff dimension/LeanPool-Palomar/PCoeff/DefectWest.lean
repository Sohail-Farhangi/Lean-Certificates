module

public import PCoeff.DefectUpper
public import PCoeff.DefectLower

/-! # Crossing a west edge at an arbitrary height below the vertex -/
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


theorem Floor.west_low (j : Fin k) (ha : a ∈ Ioc 0 d) (hw : a ≤ x j)
    (hu : u ∈ Ico 0 a) (hy : y ∈ Ico 0 (L p z j)) :
    W.H.move (-a) (P (L p x j + u) y) = P (L p x j+u-a) y := by
  have h₁ : y ∈ Ico 0 (roof p z j) :=
    ⟨hy.1,hy.2.trans_le (by rw [roof]; linarith only [Z.below j])⟩
  have he := Z.along j 0 u _ ⟨le_rfl,Z.widths _⟩
    (by rw [zero_add]; exact ⟨hu.1,hu.2.trans_le hw⟩) h₁
  simp only [add_zero,zero_add] at he
  rw [← he,← W.H.add,show u + -a = -(a-u) by ring,
    Z.top j _ hy _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans ha.2⟩]
  congr 1
  ring

theorem Floor.west_high (j : Fin k) (ha : a ∈ Ioc 0 d) (hw : a ≤ x j)
    (hu : u ∈ Ico 0 a) (hy : y ∈ Ico (L p z j) (roof p z j)) :
    W.H.move (-a) (P (L p x j + u) y) = P (R p x j+u-a) (y-roof p z j) := by
  have h₁ : y-roof p z j ∈ Ico (R p z j) 0 :=
    ⟨by unfold roof; linarith only [hy.1],sub_neg.mpr hy.2⟩
  have hi : u ∈ Ico 0 (x j) := ⟨hu.1,hu.2.trans_le hw⟩
  have h₂ : y-roof p z j ∈ Ico (-roof p z j) 0 :=
    ⟨by linarith only [Z.above j,hy.1],h₁.2⟩
  have he := Z.toChart.bottom_along (i:=j) (s:=u) ⟨le_rfl,Z.widths _⟩
    (by rwa [zero_add]) h₂
  simp only [add_zero,zero_add] at he
  have ho := Z.over j u hi (y-roof p z j)
  rw [show roof p z j + (y-roof p z j) = y by ring] at ho
  rw [ho,← he,← W.H.add,show u + -a = -(a-u) by ring,
    Z.bottom j _ h₁ _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans ha.2⟩]
  congr 1
  ring

end Defect

end PMix.Fixed
