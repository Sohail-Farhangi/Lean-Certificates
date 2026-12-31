module

public import PCoeff.VolumeLaw

/-! # The geometric endpoints are recovered by decoding almost surely -/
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


include C M in
theorem decode_future :
    ∀ᵐ e ∂pairedLaw r A J, e.1 = future C (decode r A J e) 0 := by
  filter_upwards [ae_all_iff.mpr (law_cover C)] with e he
  let F := forwardPlane C M
  refine sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto (exp_decay F.D F.positive) (Eventually.of_forall fun n ↦ ?_)))
  obtain ⟨w,hw⟩ := he n
  have h := future_tile C (decode r A J e) 0 n
  rw [decode_front C w hw] at h
  exact F.diameter w _ hw _ h

include C hs hc in
theorem decode_past :
    ∀ᵐ e ∂pairedLaw r A J, e.2 = pastAt C hs (decode r A J e) 0 := by
  filter_upwards [ae_all_iff.mpr (law_rear C hs hc)] with e he
  apply rear_unique C hs
  intro n
  obtain ⟨w,hw⟩ := he n
  rw [rearWord,zero_sub,decode_rear C hs hc w hw,reverse_image C hs]
  exact Set.image_mono inlet_source hw

end Return

end PMix.Fixed
