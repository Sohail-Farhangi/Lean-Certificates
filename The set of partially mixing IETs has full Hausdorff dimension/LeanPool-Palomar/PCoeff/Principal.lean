module

public import PCoeff.StationaryHits
public import PCoeff.RateTransition

/-! # The two frequency tests on the return domain -/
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


def possibleAt (H : Detector r A J) (u : ℝ) : Set (Block r A J 1) :=
  {w | ∃ x ∈ slice J, ∃ y ∈ source r A, H u (w 0) x y}

def markedMass (u : ℝ) :=
  (pairedLaw r A J).real (fronts (possibleAt H u) ×ˢ inlet r A)

include C hs hc in
theorem marked_cover (u : ℝ) (i : ℕ) :
    (tapeLaw r A J).real (mark (window C hs H u) 0 i) ≤ markedMass H u := by
  have := tape_one C hs hc
  rw [markedMass,← future_only C hs hc i]
  refine measureReal_mono ?_
  rintro ξ ⟨ζ,l,hr,hh⟩
  change ∃ x ∈ slice J, ∃ y ∈ source r A, H u (part ξ i 1 0) x y
  have he : ζ l = part ξ i 1 0 := by simpa [part,block,window] using hr 0
  rw [← he]
  simp only [Nat.cast_zero,add_zero] at hh
  exact ⟨_,future_base C ζ (l+1),_,past_source C hs ζ l,hh⟩

structure Principal (κ : ℝ) : Prop where
  pos : 0 < κ
  single : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), markedMass H u ≤ K*scale k u
  limit : Tendsto (fun u ↦ firstMass C hs H u / scale k u) (𝓝[>] 0) (𝓝 κ)

end Return

end PMix.Fixed
