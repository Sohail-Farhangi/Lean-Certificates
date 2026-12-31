module

public import PMix.Jump
public import PMix.RauzyNormalized

/-! # The Rauzy cut identities for signed suspension increments -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem position_sub (a : List (Fin k)) (x y : Fin k → ℝ) (i : Fin k) :
    position a (x-y) i = position a x i - position a y i := by
  induction a with
  | nil => simp [position]
  | cons j a ih =>
    by_cases h : i = j
    · simp [position,h]
    simp only [position,h,↓reduceIte,Pi.sub_apply,ih]
    ring

theorem cuts_sub {u w : Fin k → ℝ} (h : Cuts p q e x y) (g : Cuts p q e u w) :
    Cuts p q e (x-u) (y-w) := by
  constructor
  · intro i
    rw [position_sub,position_sub,h.win,g.win]
  · intro i he
    rw [position_sub,position_sub,h.lose _ he,g.lose _ he]
  · simp only [position_sub,Pi.sub_apply,sum_sub_distrib]
    linarith only [h.win_tail,g.win_tail]
  · simp only [position_sub,Pi.sub_apply,sum_sub_distrib,h.lose_tail,g.lose_tail]
  · simp only [position_sub,Pi.sub_apply,h.moved,g.moved]
    ring
  · simp only [Pi.sub_apply,sum_sub_distrib,h.length,g.length]
    ring

theorem signed (h : Step p e q) (hp : p.Valid) (y : Fin k → ℝ) :
    Cuts p q e (e.matrix ℝ *ᵥ y) y := by
  let w : Fin k → ℝ := fun i ↦ |y i|+1
  have hw : ∀ i, 0 < w i := fun i ↦ add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have ha : ∀ i, 0 < (y+w) i := by
    intro i
    change 0 < y i + (|y i|+1)
    linarith only [neg_le_abs (y i)]
  have hh := cuts_sub (h.cuts hp (h.width_iff.mpr ⟨ha,rfl⟩))
    (h.cuts hp (h.width_iff.mpr ⟨hw,rfl⟩))
  rwa [← Matrix.mulVec_sub,add_sub_cancel_right] at hh

end Suspend

end PMix.Fixed
