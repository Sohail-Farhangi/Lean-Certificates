module

public import PCoeff.LevelWidths

/-! # A uniform perturbation estimate for the central signed level -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}

variable (hb : Bent r) (hw : Swept r A)

open PMix.Fixed.Pencil

variable {x' y' : Space k} {e E D : ℝ}


def slope (H : Block r A J 1) :=
  2 * (k:ℝ) * (((1 + PMix.Fixed.Pencil.rate r (depth A H) : ℕ):ℝ) + 1 + fee r)
    * Speed.length (spell H)

include C hs

theorem level_shift (hx : x ∈ slice J) (hx' : x' ∈ slice J) (hy' : y' ∈ source r A)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hf : Short H f)
    (he : ‖x'-x‖ ≤ e) (he' : ‖y'-y‖ ≤ e) :
    level H u x' y' f - level H u x y f ≤ slope H * e := by
  have : NeZero k := C.ne
  have hh := residual_shift hs (scene_pos C H hx) (scene_pos C H hx')
    (short_words C hs hf) hu (scene_le C H hx) (source_base C hs hy') y
  have hL := Speed.length_pos (spell H)
  have h₁ := (scene_shift C H x' x).trans (mul_le_mul_of_nonneg_left he hL.le)
  refine hh.trans ?_
  rw [changeBound,slope]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity)) hL.le))
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity)) hL.le)))
      (Nat.cast_nonneg k)).trans_eq ?_
  ring

end Return

end PMix.Fixed
