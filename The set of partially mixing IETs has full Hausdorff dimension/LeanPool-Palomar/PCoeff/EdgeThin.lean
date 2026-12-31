module

public import PCoeff.EdgeSingle
public import PCoeff.EdgeShear

/-! # Clipped width cost for one step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



variable {s c d : ℝ} {v : Fin k → ℝ}


def gap (s : ℝ) (x : Fin k → ℝ) (i : Fin k) := |s| - min (x i) |s|

theorem gap_nn (s : ℝ) (x : Fin k → ℝ) (i : Fin k) : 0 ≤ gap s x i :=
  sub_nonneg.mpr (min_le_right _ _)

theorem gap_zero (h : |s| ≤ x i) : gap s x i = 0 := by
  rw [gap,min_eq_right h,sub_self]

theorem change_bound (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hz : e.matrix ℝ *ᵥ z ∈ cone p) (v : Fin k → ℝ) (s : ℝ) :
    |value p x (e.matrix ℝ *ᵥ z) (e.matrix ℝ *ᵥ v) s - value q y z v s| ≤
      |z e.winner| * (gap s y e.winner - gap s x e.winner) := by
  rw [single_change h hp hw _ _ _ hz,abs_mul,abs_abs,gap,gap,sub_sub_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (shear_bound h hp hw _ _) (abs_nonneg _)

theorem gap_rise (hw : WidthStep e x y) (s : ℝ) :
    gap s x e.winner ≤ gap s y e.winner := by
  apply sub_le_sub_left
  exact min_le_min_right _ (by linarith only [hw.2.2.1,hw.1 e.loser])

end Edge
end PMix.Fixed
