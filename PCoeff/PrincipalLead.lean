module

public import PCoeff.Observed
public import PCoeff.FixedLeading

/-! # The transition obtained from geometric hit volumes -/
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

open Rare
variable {b : ℝ} {w : Block r A J n}

variable (H : Detector r A J) {u ρ κ : ℝ}


structure GeoLead (κ : ℝ) : Prop where
  pos : 0 < κ
  single : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), markedMass H u ≤ K*scale k u
  limit : Tendsto (fun u ↦ (pairedLaw r A J).real (observed H u) / scale k u)
    (𝓝[>] 0) (𝓝 κ)

include M hc in
theorem principal_of_geo (h : GeoLead H κ) : Principal C hs H κ := by
  refine ⟨h.pos,h.single,?_⟩
  simp_rw [first_geometric C M hs hc H]
  exact h.limit

end Return

end PMix.Fixed
