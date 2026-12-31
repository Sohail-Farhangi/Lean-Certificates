module

public import PCoeff.LawSupport
public import PCoeff.Ticket

/-! # Every past length is available almost surely -/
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


include C hs

theorem ticket_rear (w : Block r A J n) :
    pairedLaw r A J (slice J ×ˢ rear w) = pairedLaw r A J (tile w ×ˢ inlet r A) := by
  have : IsProbabilityMeasure (pairedLaw r A J) := law_one C hs
  have he : (pairedLaw r A J).real (tile w ×ˢ inlet r A) =
      (pairedLaw r A J).real (slice J ×ˢ rear w) := by
    rw [law_mass C hs (C.contained _) (C.meas _) Set.Subset.rfl (inlet_patch C hs).meas,
      law_mass C hs Set.Subset.rfl (breadth_patch C).meas (rear_sub C hs _) (rear_meas C hs _)]
    have hh : tile w = widthMap w '' slice J := (C.proj w).symm
    rw [hh,paired_balance C hs w Set.Subset.rfl (breadth_patch C).meas
      Set.Subset.rfl (inlet_patch C hs).meas]
    rfl
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal he.symm

include hc in
theorem law_rear (n : ℕ) :
    ∀ᵐ z ∂pairedLaw r A J, ∃ w : Block r A J n, z.2 ∈ rear w := by
  have : IsProbabilityMeasure (pairedLaw r A J) := law_one C hs
  let E := fun w : Block r A J n ↦ slice J ×ˢ rear w
  let F := fun w : Block r A J n ↦ tile w ×ˢ inlet r A
  have hm (w) : MeasurableSet (E w) := (breadth_patch C).meas.prod (rear_meas C hs w)
  have hg (w) : MeasurableSet (F w) := (C.meas w).prod (inlet_patch C hs).meas
  have aevol {D : Set (Space k × Space k)} (hd : MeasurableSet D) :
      (∀ᵐ z ∂pairedLaw r A J, z ∈ D) ↔ pairedLaw r A J D = pairedLaw r A J Set.univ :=
    ae_iff_measure_eq (p:=fun x ↦ x ∈ D) hd.nullMeasurableSet
  have he : ∀ᵐ z ∂pairedLaw r A J, z ∈ ⋃ w, E w := by
    rw [aevol (MeasurableSet.iUnion hm),
      measure_iUnion _ hm]
    · simp only [E,ticket_rear C hs]
      rw [← measure_iUnion _ hg,← aevol (MeasurableSet.iUnion hg)]
      · filter_upwards [law_cover C n,law_support C hs] with z ⟨w,hw⟩ hz
        exact Set.mem_iUnion.mpr ⟨w,hw,hz.2⟩
      exact fun i j h ↦ Set.disjoint_left.mpr fun _ hw hz ↦
        Set.disjoint_left.mp (C.disjoint n h) hw.1 hz.1
    exact fun i j h ↦ Set.disjoint_left.mpr fun _ hw hz ↦
      Set.disjoint_left.mp (rear_disjoint C hs hc n h) hw.2 hz.2
  filter_upwards [he] with z hz
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hz
  exact ⟨w,hw.2⟩

end Return

end PMix.Fixed
