module

public import PCoeff.ShellTotal
public import PCoeff.ReturnLaw

/-! # Stationary probabilities as ratios of ordinary volumes -/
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


variable {G F : Set (Space k × Space k)}


def rawLift (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (G : Set (Space k × Space k)) :=
  Shell.over (breadth k) (total r) (row r) (slice J) (inlet r A) G

include C hs

theorem raw_volume (hg : MeasurableSet G) :
    volume.real (rawLift r A J G) = (Shell.factor k).toReal * (rawJoint r A J).real G := by
  rw [measureReal_def,rawLift,Shell.area_formula (breadth_patch C) (inlet_patch C hs)
    (return_positive C hs) C.ne.out hg,ENNReal.toReal_mul]
  rfl

theorem raw_constant : 0 < volume.real (rawLift r A J univ) := by
  rw [raw_volume C hs MeasurableSet.univ]
  exact mul_pos (ENNReal.toReal_pos (Shell.factor_pos C.ne.out).ne' (Shell.factor_finite k))
    (raw_pos C hs)

theorem raw_law (hg : MeasurableSet G) :
    (pairedLaw r A J).real G =
      volume.real (rawLift r A J G) / volume.real (rawLift r A J univ) := by
  rw [pairedLaw,law_real,raw_volume C hs hg,raw_volume C hs MeasurableSet.univ,
    mul_div_mul_left _ _ (ENNReal.toReal_pos (Shell.factor_pos C.ne.out).ne'
      (Shell.factor_finite k)).ne']

end Return
end PMix.Fixed
