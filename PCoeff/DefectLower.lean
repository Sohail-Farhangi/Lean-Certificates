module

public import PCoeff.DefectFloor

/-! # Horizontal continuation on the lower side of a seam -/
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


theorem Floor.lower (j : Fin k) (hx : d ≤ x j) (hz : d ≤ L p z j)
    (ha : a ∈ Ioc 0 d) (hu : u ∈ Ico 0 a) (hy : y ∈ Ico (-d) 0) :
    W.H.move (-a) (P (L p x j + u) (L p z j + y)) =
      P (L p x j - (a-u)) (L p z j+y) := by
  have h₁ : L p z j+y ∈ Ico 0 (L p z j) :=
    ⟨by linarith only [hz,hy.1],by linarith only [hy.2]⟩
  have h₂ : L p z j + y ∈ Ico 0 (roof p z j) :=
    ⟨h₁.1,h₁.2.trans_le (by rw [roof]; linarith only [Z.below j])⟩
  have he := Z.along j 0 u _ ⟨le_rfl,Z.widths _⟩
    (by rw [zero_add]; exact ⟨hu.1,hu.2.trans_le (ha.2.trans hx)⟩) h₂
  simp only [add_zero,zero_add] at he
  rw [← he,← W.H.add,show u + -a = -(a-u) by ring]
  exact Z.top j _ h₁ _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans ha.2⟩

end Defect

end PMix.Fixed
