module

public import PCoeff.ReverseDiam
public import PCoeff.ReverseCost
public import PCoeff.Plane

/-! # The reverse plane of a split section -/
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


def reversePlane (hs : Standard r) (hc : Clean (A++J)) :
    Plane (gauge C M) k where
  tile := reverseTile
  D := extent A
  a := -log (ratio J)
  Z := reverseCost r A
  bound := by
    have : NeZero k := C.ne
    have h := Speed.length_pos A
    unfold extent
    positivity
  positive := neg_pos.mpr (log_neg C.ratio_mem.1 C.ratio_mem.2)
  constant := by
    have : NeZero k := C.ne
    exact (div_pos (by positivity) (constant_pos hs)).le
  diameter := reverse_diam C hs
  volume := back_volume C M hs hc

theorem backTile (w : Block r A J n) :
    (reversePlane C M hs hc).tile w = reverseTile w := rfl

end Return

end PMix.Fixed
