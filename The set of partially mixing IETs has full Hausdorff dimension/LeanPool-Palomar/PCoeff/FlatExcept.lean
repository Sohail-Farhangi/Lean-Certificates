module

public import PCoeff.FlatGuard
public import PCoeff.FromNecessary

/-! # Genus one contributes only an exceptional set of dimensions -/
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


open PMix.Fixed.Order

include C hs

theorem flat_except (h : Flat r) (hp : Reach r p) (hy : Normalized y)
    (hm : hasPM (p.iet y)) : y ∈ exceptional r A J := by
  obtain ⟨u,hu,hu',hm⟩ := hm
  by_contra he
  obtain ⟨ξ,Z,hz,hv⟩ := travel_exists C hp (normalized_to_simplex hy) he
  let w : Block r A J 0 := fun i ↦ Fin.elim0 i
  have hx := guard_exclusion C hs hp hy hm hu.le hz (hv 0) w (flat_guard C hs h ⟨hu,hu'⟩ w)
  obtain ⟨j,hj⟩ := hx.exists
  exact hj (funext fun i ↦ Fin.elim0 i)

end Return

end PMix.Fixed
