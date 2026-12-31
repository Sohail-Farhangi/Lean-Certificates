module

public import PCoeff.LevelPaid

/-! # Outside the uncertainty band the comparison persists on nearby coordinates -/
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

variable {V : Block r A J n} {R : ℝ}


include C hs hb hw

theorem persists (hx : x ∈ slice J) (hx' : x' ∈ slice J) (hy : y ∈ source r A)
    (hy' : y' ∈ source r A) (hd : 0 < δ) (hδ : ∀ x ∈ slice J, ∀ i, δ ≤ x i)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (ht : Speed.length A * u ≤ δ^2 / 2)
    (hh : Wins H u x y f) (he : ‖x'-x‖ ≤ D*e) (he' : ‖y'-y‖ ≤ D*e)
    (hp : Pays δ D H R) (he₀ : 0 < e) (hl : R*e < -level H u x y f) :
    Above r (widthMap H x') y' f (1-u + 2*Speed.length A * e) := by
  have : NeZero k := C.ne
  have hA := Speed.length_pos A
  have h₁ := level_shift C hs hx hx' hy' hu hh.1 he he'
  have h₂ := mul_le_mul_of_nonneg_right hp.shift he₀.le
  refine raise_level C hs hx' hy' hh.1 (by positivity) ?_
    (cutoff C hs hb hw hx hx' hy hd hδ hu ht hh he ?_)
  · linarith only [h₁,h₂,hl]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hp.sway he₀.le).trans_lt hl

end Return

end PMix.Fixed
