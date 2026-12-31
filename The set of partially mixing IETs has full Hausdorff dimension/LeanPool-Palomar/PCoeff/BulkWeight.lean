module

public import PCoeff.BulkCompare

/-! # Lower bounds for the gauge mass of all-endpoint returns -/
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



include C hs hc

theorem bulk_event {E : Set (Block r A J 1)} (he : possibleAt H u ⊆ E) :
    bulk H u ≤ (tapeLaw r A J).real (event 0 E) := by
  have := law_one C hs
  rw [future_only C hs hc]
  refine (bulk_le C hs H u).trans (measureReal_mono ?_)
  exact Set.prod_mono
    (Set.iUnion₂_subset fun w hw _ ht ↦ Set.mem_iUnion₂.mpr ⟨w,he hw,ht⟩) (Set.Subset.refl _)

include M in
theorem charge :
    ∃ c : ℝ, 0 < c ∧ ∀ {u v}, possibleAt H u ⊆ universalAt H v →
      c * bulk H u ≤ (gauge C M).mass (universalAt H v) k := by
  obtain ⟨V⟩ := volume_law C M hs hc H
  refine ⟨V.lo,V.pos,?_⟩
  intro u v he
  exact (mul_le_mul_of_nonneg_left (bulk_event C hs hc H he) V.pos.le).trans
    (V.below 0 1 0 (universalAt H v))

end Return
end PMix.Fixed
