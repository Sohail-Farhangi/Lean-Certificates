module

public import PCoeff.TapeCore

/-! # An adjacent pair of cylinders as an endpoint rectangle -/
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


def fronts (E : Set (Block r A J n)) := ⋃ w ∈ E, tile w
def rears (E : Set (Block r A J n)) := ⋃ w ∈ E, rear w

include C in
theorem fronts_sub (E : Set (Block r A J n)) : fronts E ⊆ slice J :=
  Set.iUnion₂_subset fun w _ ↦ C.contained w

include C in
theorem fronts_meas (E : Set (Block r A J n)) : MeasurableSet (fronts E) :=
  MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦ C.meas w

include C hs in
theorem rears_sub (E : Set (Block r A J n)) : rears E ⊆ inlet r A :=
  Set.iUnion₂_subset fun w _ ↦ rear_sub C hs w

include C hs in
theorem rears_meas (E : Set (Block r A J n)) : MeasurableSet (rears E) :=
  MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦ rear_meas C hs w

theorem event_cross (s : ℤ) (E : Set (Block r A J m)) (F : Set (Block r A J n)) :
    event (s-m) E ∩ event s F =
      event (s-m) ((Fin.appendEquiv m n).symm ⁻¹' (E ×ˢ F)) := by
  ext ξ
  change _ ↔ (Fin.appendEquiv m n).symm (part ξ (s-m) (m+n)) ∈ E ×ˢ F
  rw [part_add,sub_add_cancel]
  change _ ↔ (Fin.appendEquiv m n).symm
    ((Fin.appendEquiv m n) (part ξ (s-m) m,part ξ s n)) ∈ E ×ˢ F
  rw [Equiv.symm_apply_apply]
  rfl

end Return

end PMix.Fixed
