module

public import PCoeff.RearDisjoint
public import PCoeff.InletPos

/-! # Balancing incoming and outgoing section rectangles -/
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


def pairedMass (r : Rows (Fin k)) (U V : Set (Space k)) :=
  fullMass (breadth k) (total r) (row r) U V

include C hs in
theorem paired_balance (w : Block r A J n)
    (h : U ⊆ slice J) (hu : MeasurableSet U) (g : V ⊆ inlet r A) (hv : MeasurableSet V) :
    pairedMass r (widthMap w '' U) V = pairedMass r U (Suspend.act r (spell w) '' V) :=
  Sector.balance (breadth_patch C) (inlet_patch C hs) (return_positive C hs) C.ne.out
    (breadth_branch C w) (inlet_branch C hs w)
    (pair_dual hs.1 (C.loop w)) h hu g hv

end Return

end PMix.Fixed
