module

public import PCoeff.Stationary
public import PCoeff.OriginMass

/-! # The return law is stationary on cylinder sets -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}

variable {e : Endpoints k}


include C hs hc

theorem ticket_origin (ht : t ≤ 0) (hl : 0 ≤ t+n) (w : Block r A J n) :
    (tapeLaw r A J).real (letterAt t w) = ticket w := by
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, t = -(i:ℤ) := ⟨(-t).toNat,by omega⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
  exact origin_mass C hs hc i j w

theorem tape_core : InvariantCore (tapeLaw r A J) := by
  intro l i n hl hi h₁ h₂ w
  exact (ticket_origin C hs hc hl h₁ w).trans (ticket_origin C hs hc hi h₂ w).symm

theorem shift_blocks (s t : ℤ) (E : Set (Block r A J n)) :
    (tapeLaw r A J).real (event s E) = (tapeLaw r A J).real (event t E) := by
  have := tape_one C hs hc
  exact stationary (tape_core C hs hc) s t E

end Return

end PMix.Fixed
