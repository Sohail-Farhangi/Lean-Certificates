module

public import PCoeff.DefectFloor

/-! # Horizontal continuation on the upper side of a seam -/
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


theorem Floor.upper (j : Fin k) (hx : d ≤ x j) (hz : d ≤ -R p z j)
    (ha : a ∈ Ioc 0 d) (hu : u ∈ Ico 0 a) (hy : y ∈ Ico 0 d) :
    W.H.move (-a) (P (L p x j + u) (L p z j + y)) =
      P (R p x j - (a-u)) (R p z j+y) := by
  have h₁ : R p z j+y ∈ Ico (R p z j) 0 :=
    ⟨le_add_of_nonneg_right hy.1,by linarith only [hz,hy.2]⟩
  have h₂ : R p z j + y ∈ Ico (-roof p z j) 0 := by
    refine ⟨?_,h₁.2⟩
    rw [roof]
    linarith only [Z.above j,h₁.1]
  have hi : u ∈ Ico 0 (x j) := ⟨hu.1,hu.2.trans_le (ha.2.trans hx)⟩
  have he := Z.toChart.bottom_along (i:=j) (s:=u) ⟨le_rfl,Z.widths _⟩
    (by rwa [zero_add]) h₂
  simp only [add_zero,zero_add] at he
  rw [show L p z j + y = roof p z j + (R p z j+y) by rw [roof]; ring,
    Z.over _ _ hi,← he,← W.H.add,show u + -a = -(a-u) by ring]
  exact Z.bottom j _ h₁ _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans ha.2⟩

end Defect

end PMix.Fixed
