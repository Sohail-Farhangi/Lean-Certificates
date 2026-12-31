module

public import PCoeff.DefectNorth
public import PCoeff.DefectSouth

/-! # One uninterrupted base neighborhood -/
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

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z


theorem trace (hy : y ∈ Ico (-(4*g)) (4*g)) : TraceLine W x P y := by
  rcases lt_or_ge y 0 with hn|hn
  · exact h.negative_line Z ⟨hy.1,hn⟩
  exact h.positive_line Z ⟨hn,hy.2⟩

theorem flat : FlatBase W x P d := by
  intro u hu v hv y hy
  exact h.positive_line Z (y:=y) ⟨hy.1,by linarith only [hy.2,h.small,h.good]⟩ u hu v hv

theorem across_base (hu : u ∈ base x) (hv : u-e ∈ base x)
    (hy : y ∈ Ico (-(4*g)) (4*g)) (hy' : y-e ∈ Ico (-(4*g)) (4*g)) :
    P u y ∉ clash W (-e) (-e) := by
  have h₁ := h.trace Z hy u hu _ hv
  have h₂ := h.trace Z hy' u hu _ hv
  rw [show u-e-u = -e by ring] at h₁ h₂
  intro hn
  apply hn
  rw [h₁,Z.up,Z.up,← sub_eq_add_neg,h₂]

end Room

end Defect

end PMix.Fixed
