module

public import PCoeff.ReturnBalance
public import PCoeff.NormalizeLaw
public import PCoeff.JointTotal

/-! # The probability law on the split return domain -/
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


def rawJoint (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :=
  joint (breadth k) (total r) (row r) (slice J) (inlet r A)

def pairedLaw (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :=
  Sector.law (rawJoint r A J)

include C hs

theorem raw_pos : 0 < (rawJoint r A J).real Set.univ := by
  refine joint_pos (breadth_patch C) (inlet_patch C hs) (return_positive C hs)
    (fun _ hx _ hy ↦ (area_range C hs hx.2 (inlet_source hy)).2) ?_ (inlet_pos C hs)
  rw [width_rays (U:=slice J) (fun _ h ↦ h.2) (breadth_patch C).meas,
    Measure.restrict_apply_univ]
  exact C.base_pos

theorem law_one : IsProbabilityMeasure (pairedLaw r A J) := law_prob (raw_pos C hs)

theorem law_mass (h : U ⊆ slice J) (hu : MeasurableSet U)
    (g : V ⊆ inlet r A) (hv : MeasurableSet V) :
    (pairedLaw r A J).real (U ×ˢ V) =
      pairedMass r U V / (rawJoint r A J).real Set.univ := by
  rw [pairedLaw,law_real]
  exact congrArg (· / _) (joint_real (breadth_patch C) (inlet_patch C hs)
    (return_positive C hs) h hu g hv)

end Return

end PMix.Fixed
