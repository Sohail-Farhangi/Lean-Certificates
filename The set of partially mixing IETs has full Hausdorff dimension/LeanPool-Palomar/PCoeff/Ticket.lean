module

public import PCoeff.ReturnLaw

/-! # Moving the cut within a finite cylinder does not change mass -/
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


include C in
theorem front_image (u : Block r A J n) (v : Block r A J m) :
    tile (Fin.append u v) = widthMap u '' tile v := by
  rw [← C.proj,← C.proj]
  change widthMap (Fin.append u v) '' slice J = widthMap u '' (widthMap v '' slice J)
  rw [Set.image_image]
  exact Set.image_congr (fun _ hx ↦ width_append C u v hx)

def ticket (w : Block r A J n) := (pairedLaw r A J).real (tile w ×ˢ inlet r A)

include C hs in
theorem ticket_split (u : Block r A J n) (v : Block r A J m) :
    ticket (Fin.append u v) = (pairedLaw r A J).real (tile v ×ˢ rear u) := by
  rw [ticket,law_mass C hs (C.contained _) (C.meas _) Set.Subset.rfl (inlet_patch C hs).meas,
    law_mass C hs (C.contained _) (C.meas _) (rear_sub C hs _) (rear_meas C hs _),
    front_image C,paired_balance C hs u (C.contained _) (C.meas _) Set.Subset.rfl
      (inlet_patch C hs).meas]
  rfl

include C in
theorem front_drop (u : Block r A J n) (v : Block r A J m) :
    tile (Fin.append u v) ⊆ tile u := by
  rw [front_image C]
  exact Set.image_subset_iff.mpr (fun _ hx ↦ (width_apply C u (C.contained v hx)).2)

end Return

end PMix.Fixed
