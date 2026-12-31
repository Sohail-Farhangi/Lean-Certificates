module

public import PCoeff.PrincipalLead
public import PCoeff.Secondary

/-! # An elementary sandwich for the stationary hit probability -/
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



def bulk (H : Detector r A J) (u : ℝ) := (pairedLaw r A J).real (observed H u)

include C in
theorem observed_upper (u : ℝ) :
    observed H u ⊆ fronts (possibleAt H u) ×ˢ inlet r A := by
  rintro ⟨x,y⟩ ⟨hy,w,z,hz,he,hh⟩
  change widthMap w z = x at he
  subst x
  exact ⟨Set.mem_iUnion₂.mpr ⟨w,⟨z,hz,y,inlet_source hy,hh⟩,(width_apply C w hz).2⟩,hy⟩

include C

theorem observed_lower {E : Set (Block r A J 1)} (he : E ⊆ universalAt H u) :
    fronts E ×ˢ inlet r A ⊆ observed H u := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨w,hw,ht⟩ := Set.mem_iUnion₂.mp hx
  rw [← C.proj] at ht
  obtain ⟨z,hz,hv⟩ := ht
  exact ⟨hy,w,z,hz,hv,he hw z hz y (inlet_source hy)⟩

include hs

theorem bulk_le (u : ℝ) : bulk H u ≤ markedMass H u := by
  have := law_one C hs
  exact measureReal_mono (observed_upper C H u)

theorem marked_le {v : ℝ} (he : possibleAt H v ⊆ universalAt H u) :
    markedMass H v ≤ bulk H u := by
  have := law_one C hs
  exact measureReal_mono (observed_lower C H he)

end Return
end PMix.Fixed
