module

public import PCoeff.TideAmple
public import PCoeff.BulkScale

/-! # Negligible comparisons visiting a chart with positive pair margins -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}


open PMix.Fixed.Clock Edge Traverse RankBand.Harbor
variable {a : ℝ} {p : Rows (Fin k)} {M : List (Arrow (Fin k))}

open RankBand RankBand.Tide Dock PMix.Marker Radial
variable {R : ℝ}


theorem ample_negligible (C : Channeled π) (hk : 3 ≤ k)
    (hf : Relay.Loft.Matched C.row) (hr : 0 < R)
    (hz : ∀ i, 0 < height C.row z i) :
    Tendsto (fun u ↦ (pairedLaw C.row C.L C.R).real (Ample C R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  have := law_one C.cut C.standard
  have hd := dilate (charge_pos C)
  have hm := ((broad_negligible C.cut C.standard C.clean hk hr hz).comp hd).mul
    (regular_scale k (charge_pos C))
  rw [zero_mul] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small,hd.eventually unit_small] with u hu hv
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (ample_cover (R:=R) hf hu.1.le))
  simp only [Function.comp_apply,← mul_div_assoc,div_mul_cancel₀ _ (scale_pos k hv).ne']
  exact div_le_div_of_nonneg_right he (scale_pos k hu).le

end Spot
end Peak.Channeled
end PMix.Fixed
