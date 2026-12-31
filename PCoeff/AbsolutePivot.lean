module

public import PCoeff.AbsoluteAlong

/-! # A common pivot joins two orthogonal directions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

open PMix.Wedge
variable {J : Square k} {u : Row k} {U : Submodule ℝ (Blade k)}


theorem pivot_sum (h : Jᵀ = -J) (hx : Along J U x) (hy : Along J U y)
    (hz : Along J U z) (h₁ : pair J z x = 1) (h₂ : pair J z y = 1) :
    Along J U (x+y) := by
  by_cases he : pair J x y = 0
  · have hh : pair J (z+x) y ≠ 0 := by
      rw [pair,add_vecMul,add_dotProduct]
      change pair J z y + pair J x y ≠ 0
      rw [h₂,he,add_zero]
      exact one_ne_zero
    have hj := (hz.plus h hx (h₁.trans_ne one_ne_zero)).plus h hy hh
    have hk : pair J z (z+x+y) ≠ 0 := by
      rw [pair,dotProduct_add,dotProduct_add]
      change pair J z z + pair J z x + pair J z y ≠ 0
      rw [pair_diag h,h₁,h₂]
      norm_num
    have hm := hz.combine h hj hk (-1)
    rwa [neg_one_smul,add_assoc z x y,add_comm z,add_neg_cancel_right] at hm
  exact hx.plus h hy he

end Absolute

end PMix.Fixed
