module

public import PCoeff.TwinHeight
public import PCoeff.TwinMiss
public import PCoeff.TraverseRate

/-! # A linear miss estimate independent of the length of the prefix -/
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
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical

open Traverse.Twins


def missRate (p : Rows (Fin k)) (A : List (Arrow (Fin k))) (d : ℝ) :=
  Twins.coefficient p * Speed.length A / d

include C in
theorem rate_pos (p : Rows (Fin k)) (hd : 0 < d) :
    0 < missRate p A d :=
  div_pos (mul_pos (zero_lt_one.trans_le (coefficient_one p)) (inv_pos.mp (fee_pos C))) hd

include C hs in
theorem twins_estimate (h : Walk r l p) (hy : y ∈ slice J) (hz : z ∈ source r A)
    (hw : Widths l y x) (hh : Pair p i j) (hu : 0 ≤ u) (hd : 0 < d)
    (ht : d * total p (undo l z) ≤ height p (undo l z) i)
    (hc : ∀ o, o ≠ i → o ≠ j → x o ≤ u * x i) :
    missed r y (product ℝ l *ᵥ atom i) ≤ missRate p A d * u := by
  have hx := (h.width_iff.mp hw).1
  have hc' := hh.qualifies (h.valid hs.1) hx (mul_nonneg hu (hx i).le) hc
  refine (miss_bound h hs.1 hw (slice_normal C hy) hc').trans ?_
  have hh := (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (after_floor C hs h hz) hd.le).trans ht)
    (hx i).le).trans (after_tower C hs h hz i hy hw)
  have ha : d * Speed.length l * x i ≤ Speed.length A := by
    rw [← mul_one (Speed.length A),← inv_mul_le_iff₀ (inv_pos.mp (fee_pos C))]
    linarith only [hh]
  rw [missRate,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hu
    (zero_le_one.trans (coefficient_one p)))]

end Return
end PMix.Fixed
