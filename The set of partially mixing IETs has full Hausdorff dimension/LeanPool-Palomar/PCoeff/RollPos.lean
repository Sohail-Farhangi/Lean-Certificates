module

public import PCoeff.Roll

/-! # The left positive factor contracts relative height ratios -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open PMix.SectionMap
variable {c d : ℝ}


theorem roll_noninc (l : List (Arrow (Fin k))) (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    (h : Close x y d) (hd : 0 ≤ d) : Close (roll l x) (roll l y) d := by
  have hh : Overlap (dual l) y 0 := fun i j ↦ by
    rw [zero_mul]
    exact dual_nn _ _ _
  simpa only [roll,sub_zero,one_mul] using h.project hd le_rfl zero_le_one hx hy
    (dual_nn l) (dual_col l) hh

theorem dual_bound (l : List (Arrow (Fin k))) (i j : Fin k) :
    dual l i j ≤ Speed.length l := by
  rw [Speed.length_eq]
  exact (single_le_sum (f:=fun t ↦ product ℝ l t i) (fun _ _ ↦ dual_nn _ _ _)
    (mem_univ j)).trans (single_le_sum (f:=fun t ↦ ∑ j, product ℝ l j t) (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ dual_nn _ _ _) (mem_univ i))

theorem roll_pos [NeZero k] (hl : ∀ i j, 0 < product ℝ l i j)
    (hx : x ∈ simplex k) (hy : y ∈ simplex k) (h : Close x y d) (hd : 0 ≤ d) :
    Close (roll l x) (roll l y) ((1-(Speed.length l)⁻¹)*d) := by
  have hp := Speed.length_pos l
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  refine h.project hd (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ (hk.trans
    (Speed.length_ge l))) hx hy (dual_nn _) (dual_col _) (overlap_of_row hy ?_)
  intro i j t
  exact ((inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact dual_bound l i t)).trans
    (one_le_product (hl _ _))

end Clock

end PMix.Fixed
