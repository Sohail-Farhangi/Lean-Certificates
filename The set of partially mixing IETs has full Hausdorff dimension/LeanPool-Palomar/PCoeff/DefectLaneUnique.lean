module

public import PCoeff.DefectDrive

/-! # Unique return to the moved corners along a lane -/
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

theorem lane_unique (hi : i ≠ m.b) (he : e ∈ Ioc 0 d)
    (hu : u ∈ Ico 0 e) (hy : y ∈ Ico 0 e)
    (hc : drive W p l r x z g (P (L p x i+u) (L p z i+y)) ∈ clash W (-e) (-e)) :
    i = l := by
  have hu' : u ∈ Ico 0 d := ⟨hu.1,hu.2.trans_le he.2⟩
  have hy' := hy.2.trans_le he.2
  rw [h.move_lane Z D hi hu' ⟨hy.1,hy'⟩] at hc
  have ht := h.lane_target D hi hu'
  have hr := D.rise
  by_cases ha : i = m.a
  · rw [show L p z i = 0 by simp [L,ha,m.axis.2.2.1,position]] at hc
    have ho : 0 ≤ L p x i := position_nonneg _ _ Z.widths
    have ht' : L p x i + u + spanGap p l r x - e ∈ base x :=
      ⟨by linarith only [ho,hu.1,D.min,he.2],(sub_lt_self _ he.1).trans ht.2⟩
    refine (h.across_base Z ht ht' ?_ ?_ hc).elim <;>
      constructor <;> linarith only [hr.1,hr.2,hy.1,hy',h.small,h.good,he.1,he.2]
  have hy₁ : L p z i+y+spanGap p l r z ∈ Ico (3*g) (7*g) := by
    constructor <;> linarith only [(h.high _ ha).1,(h.high _ ha).2,hr.1,hr.2,hy.1,hy',h.small]
  obtain ⟨j,hj⟩ := h.locate_high Z he ht
    (by linarith only [h.left_margin ha,hu.1,D.min,h.pos]) hy₁ hc
  exact (D.unique i j (abs_lt.mpr
    ⟨by linarith only [hj.1,hu'.2],by linarith only [hj.2,hu.1,he.2]⟩)).1

end Room

end Defect

end PMix.Fixed
