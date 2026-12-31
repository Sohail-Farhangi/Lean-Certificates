module

public import PCoeff.Decode

/-! # Measurability of endpoint decoding and its law -/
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


include C hs hc in
theorem decode_meas : Measurable (decode r A J) := by
  apply Measurable.of_eval
  rintro (i|i)
  · exact (measurable_pi_apply (Fin.last i)).comp
      ((Tape.select_meas (C.disjoint (i+1)) (C.meas (n:=i+1))
        (i₀:=fun _ ↦ emptyGap r A J)).comp measurable_fst)
  exact (measurable_pi_apply (0 : Fin (i+1))).comp
    ((Tape.select_meas (rear_disjoint C hs hc (i+1)) (rear_meas (n:=i+1) C hs)
      (i₀:=fun _ ↦ emptyGap r A J)).comp measurable_snd)

def tapeLaw (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :=
  (pairedLaw r A J).map (decode r A J)

include C hs hc in
theorem tape_one : IsProbabilityMeasure (tapeLaw r A J) := by
  have := law_one C hs
  constructor
  rw [tapeLaw,Measure.map_apply (decode_meas C hs hc) MeasurableSet.univ,Set.preimage_univ,
    measure_univ]

end Return

end PMix.Fixed
