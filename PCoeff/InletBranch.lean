module

public import PCoeff.StrictBranch

/-! # The reverse branch on the strict inlet -/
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


def rear (w : Block r A J n) := Suspend.act r (spell w) '' inlet r A

include C hs

theorem rear_image (w : Block r A J n) :
    rear w = Suspend.act r (A++spell w) '' strictBase r := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,act_append C.left (C.loop w) hs.1 (strict_sub hx)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,(act_append C.left (C.loop w) hs.1 (strict_sub hx)).symm⟩

theorem rear_sub (w : Block r A J n) : rear w ⊆ inlet r A := by
  rw [rear_image C hs]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,he⟩ := prior_skip C (List.ofFn w)
  change A ++ spell w = _ at he
  rw [he,act_append ht C.left hs.1 (strict_sub hx)]
  exact ⟨_,(strict_branch hs.1 ht).into hx,rfl⟩

theorem inlet_branch (w : Block r A J n) :
    Sector.Branch (total r) (inlet r A) (undo (spell w)) where
  inj := (strict_branch hs.1 (C.loop w)).inj
  vol := volume_inverse (C.loop w)
  ge _ hx := (source_base C hs (inlet_source hx)).2.ge.trans
    (total_mono (C.loop w) hs.1 (source_base C hs (inlet_source hx)).1)
  into _ hx := rear_sub C hs w ⟨_,hx,rfl⟩

theorem rear_meas (w : Block r A J n) : MeasurableSet (rear w) :=
  proj_image (inlet_patch C hs) (inlet_branch C hs w) Set.Subset.rfl (inlet_patch C hs).meas

end Return

end PMix.Fixed
