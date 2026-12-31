module

public import PCoeff.DecodeAe

/-! # Moving adjacent tests to a geometric rectangle -/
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


include C hs hc

theorem across (s : ℤ) (E : Set (Block r A J m)) (F : Set (Block r A J n)) :
    (tapeLaw r A J).real (event (s-m) E ∩ event s F) =
      (pairedLaw r A J).real (fronts F ×ˢ rears E) := by
  rw [event_cross,shift_blocks C hs hc _ (0-m),← event_cross,zero_sub]
  rw [tapeLaw,measureReal_def,Measure.map_apply (decode_meas C hs hc)
    ((meas_event _ _).inter (meas_event _ _)),← measureReal_def]
  apply measureReal_congr
  filter_upwards [decode_front_ae C F,decode_rear_ae C hs hc E] with e hf he
  exact propext ((he.and hf).trans and_comm)

theorem future_only (s : ℤ) (F : Set (Block r A J n)) :
    (tapeLaw r A J).real (event s F) =
      (pairedLaw r A J).real (fronts F ×ˢ inlet r A) := by
  rw [shift_blocks C hs hc _ 0,tapeLaw,measureReal_def,
    Measure.map_apply (decode_meas C hs hc) (meas_event _ _),← measureReal_def]
  apply measureReal_congr
  filter_upwards [decode_front_ae C F,law_support C hs] with e hf he
  exact propext ⟨fun h ↦ ⟨hf.mp h,he.2⟩,fun h ↦ hf.mpr h.1⟩

end Return

end PMix.Fixed
