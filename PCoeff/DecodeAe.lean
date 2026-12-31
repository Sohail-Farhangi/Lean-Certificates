module

public import PCoeff.FrontSets

/-! # Coordinates for cylinder events centered at a cut -/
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


include C in
theorem decode_front_ae (E : Set (Block r A J n)) :
    ∀ᵐ e ∂pairedLaw r A J, decode r A J e ∈ event 0 E ↔ e.1 ∈ fronts E := by
  filter_upwards [law_cover C n] with e ⟨w,hw⟩
  change part (decode r A J e) 0 n ∈ E ↔ _
  constructor
  · intro h
    rw [decode_front C w hw] at h
    exact Set.mem_iUnion₂.mpr ⟨w,h,hw⟩
  intro h
  obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp h
  rwa [decode_front C v h]

include C hs hc in
theorem decode_rear_ae (E : Set (Block r A J n)) :
    ∀ᵐ e ∂pairedLaw r A J, decode r A J e ∈ event (-(n:ℤ)) E ↔ e.2 ∈ rears E := by
  filter_upwards [law_rear C hs hc n] with e ⟨w,hw⟩
  change part (decode r A J e) (-(n:ℤ)) n ∈ E ↔ _
  constructor
  · intro h
    rw [decode_rear C hs hc w hw] at h
    exact Set.mem_iUnion₂.mpr ⟨w,h,hw⟩
  intro h
  obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp h
  rwa [decode_rear C hs hc v h]

end Return

end PMix.Fixed
