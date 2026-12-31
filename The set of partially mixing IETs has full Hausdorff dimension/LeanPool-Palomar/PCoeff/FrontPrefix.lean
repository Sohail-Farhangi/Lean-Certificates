module

public import PCoeff.Across

/-! # Control of future coordinates inside a prescribed prefix -/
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


theorem part_surj (s : ℤ) (w : Block r A J n) :
    ∃ ξ : Tape.Path (Gaps r A J), part ξ s n = w := by
  refine ⟨fun i ↦ if h : (i-s).toNat < n then w ⟨_,h⟩ else emptyGap r A J,?_⟩
  funext i
  simp [part,i.isLt]

include C in
theorem fronts_prefix (E : Set (Block r A J m)) (w : Block r A J n)
    (h : n ≤ m) (he : event s E ⊆ letterAt s w) : fronts E ⊆ tile w := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  apply Set.iUnion₂_subset
  intro v hv
  obtain ⟨ξ,hξ⟩ := part_surj s v
  have hw : part ξ s n = w := he (show part ξ s (n+l) ∈ E from hξ.symm ▸ hv)
  rw [← hξ,part_add,hw]
  exact front_drop C _ _

end Return

end PMix.Fixed
