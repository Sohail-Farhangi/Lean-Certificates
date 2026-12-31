module

public import PCoeff.LevelAlternative
public import PCoeff.GuardTarget

/-! # Strict gain when the observed level is increased -/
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

open Radial.Plant Beds
variable (Y : ℤ → Bundle (Gaps r A J)) {u' : ℝ}


include C hs in
theorem wins_up (hx : x ∈ slice J) (hy : y ∈ source r A)
    (hh : Wins H u x y f) (h : u < u') :
    Wins H u' x y f ∧ level H u' x y f < 0 := by
  have ht := (fee_pos C).trans_le (area_normal C hs (width_apply C H hx).1 hy).1
  have h₁ := mul_lt_mul_of_pos_right (sub_lt_sub_left h 1) ht
  refine ⟨⟨hh.1,hh.2.1,h₁.le.trans hh.2.2⟩,?_⟩
  rw [level_eq C hs hx hh.1]
  refine mul_neg_of_pos_of_neg (mass_pos (C.loop H).positiveColumns.col hx.2) ?_
  rw [PMix.Fixed.Pencil.residual,PMix.Fixed.Pencil.loss]
  linarith only [h₁,hh.2.2]

end Return

end PMix.Fixed
