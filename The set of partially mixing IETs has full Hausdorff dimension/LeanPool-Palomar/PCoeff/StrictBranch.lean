module

public import PCoeff.StrictPatch

/-! # Transport within the strict section of a suspension cone -/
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


theorem strict_unit (hx : x ∈ interior (Suspend.cone r)) (h : 0 < total r x) :
    unitVec r x ∈ strictBase r :=
  ⟨inside_smul hx (inv_pos.mpr h),(unit_base (interior_subset hx) h).2⟩

theorem strict_branch (hr : r.Valid) (h : Walk r l r) :
    Sector.Branch (total r) (strictBase r) (undo l) where
  inj := Function.LeftInverse.injective (fun x ↦ cancel h x)
  vol := volume_inverse h
  ge _ hx := hx.2.ge.trans (total_mono h hr (strict_sub hx).1)
  into _ hx := strict_unit (undo_inside h hr hx.1)
    (zero_lt_one.trans_le (hx.2.ge.trans (total_mono h hr (strict_sub hx).1)))

def inlet (r : Rows (Fin k)) (A : List (Arrow (Fin k))) :=
  Suspend.act r A '' strictBase r

theorem inlet_source : inlet r A ⊆ source r A := Set.image_mono strict_sub

include C hs in
theorem inlet_patch : Patch (total r) (inlet r A) :=
  image_patch (strict_patch hs) (strict_branch hs.1 C.left) Set.Subset.rfl (strict_patch hs).meas

end Return

end PMix.Fixed
