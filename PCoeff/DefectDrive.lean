module

public import PCoeff.DefectLane
public import PCoeff.DefectHigh

/-! # Moving the entire corner set along an internal lane -/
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

variable {l r : Fin k} (D : Lane m x z d g l r)
include D

omit Z in
theorem lane_target (hi : i ≠ m.b) (hu : u ∈ Ico 0 d) :
    L p x i+u+spanGap p l r x ∈ base x := by
  have ho := position_nonneg p.top i (fun j ↦ h.pos.trans_le (h.wide j))
  change 0 ≤ L p x i at ho
  exact ⟨by linarith only [ho,hu.1,h.pos,D.min],
    by linarith only [h.right_margin hi,hu.2,D.last]⟩

def drive (W : Axes μ) (p : Rows (Fin k)) (l r : Fin k) (x z : Fin k → ℝ) (g : ℝ) (q : X) :=
  W.V.move (3*g + spanGap p l r z) (W.H.move (spanGap p l r x) (W.V.move (-(3*g)) q))

theorem move_lane (hi : i ≠ m.b) (hu : u ∈ Ico 0 d) (hy : y ∈ Ico 0 d) :
    drive W p l r x z g (P (L p x i+u) (L p z i+y)) =
      P (L p x i+u+spanGap p l r x) (L p z i+y+spanGap p l r z) := by
  have ht := h.lane_target D hi hu
  have ha : L p x i + u ∈ base x :=
    piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths i
      ⟨le_add_of_nonneg_right hu.1,add_lt_add_right (hu.2.trans_le (h.wide i)) _⟩
  have h₀ : L p z i + y + -(3*g) ∈ Ico (-(4*g)) (4*g) := by
    by_cases hh : i = m.a
    · rw [hh,show L p z m.a = 0 by simp [L,m.axis.2.2.1,position]]
      constructor <;> linarith only [hy.1,hy.2,h.small,h.good]
    constructor <;> linarith only [hy.1,hy.2,h.small,h.good,(h.high i hh).1,(h.high i hh).2]
  have hh := h.trace Z h₀ _ ha _ ht
  rw [add_sub_cancel_left] at hh
  rw [drive,Z.up,hh,Z.up]
  congr 1
  ring


end Room

end Defect

end PMix.Fixed
