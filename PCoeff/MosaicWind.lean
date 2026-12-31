module

public import PCoeff.MosaicOne
public import PCoeff.MosaicSmall

/-! # Bounding the number of long steps before the small visit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


theorem wind_bound (h : Axis p o w A B) (hx : ∀ i, 0 < x i)
    {b : ℕ} (ha : a < m * period p w x)
    (ht : 0 ≤ t) (he : position p.top x i + a = t + b * period p w x) (j : Fin k) :
    b + flag o j ≤ m + flag o i := by
  have hp := (hx o).trans_le ((rail_of h).small hx h.2.1)
  have hj : flag o j ≤ 1 := by unfold flag; split <;> omega
  by_cases hi : i = o
  · subst i
    have hz : position p.top x o = 0 := by simp [h.2.2.1,position]
    have hh : b < m := by
      by_contra! hu
      linarith only [hz,ha,ht,he,mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hu) hp.le]
    omega
  have hh : b ≤ m := by
    by_contra! hu
    have hf : (m:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hu
    have hg : position p.top x i ≤ period p w x := (rail_of h).top_le hx i
    linarith only [hg,ha,ht,he,mul_le_mul_of_nonneg_right hf hp.le]
  rw [show flag o i = 1 by simp [flag,hi]]
  omega

end Mosaic

end PMix.Fixed
