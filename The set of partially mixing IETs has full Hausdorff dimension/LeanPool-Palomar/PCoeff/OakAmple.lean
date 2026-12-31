module

public import PCoeff.TideLimit
public import PCoeff.OakFund
public import PCoeff.BulkScale

/-! # The positive margin estimate for every funded chart -/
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


theorem funded_ample_cover (hf : Relay.Loft.Funded C.row) (hu : 0 ≤ u) :
    Ample C R u ≤ᵐ[pairedLaw C.row C.L C.R] Broad C.row C.L C.R R (charge C * u) := by
  have : NeZero k := C.cut.ne
  filter_upwards [law_independent C.cut] with a hi ha
  obtain ⟨hx,hz,f,h,hs,q,D,ht,y,hw,hm⟩ := ha
  have hn := (slice_normal C.cut hx).1
  have hb := source_base C.cut C.standard hz
  have h₀ (i) := (fee_pos C.cut).trans_le (source_floor C.cut C.standard hz i)
  have hg := (hf C.standard hn hi h₀ hs f).1
  refine ⟨hb.1,q,D,ht,y,hw,f,_,1,fun i ↦ (height_le hb.1 i).trans_eq hb.2,
    zero_le_one,hm,hg,?_⟩
  have he := missed_upper C.cut C.standard C.bent C.swept hx hz hu h
  rw [missed_eq C.standard.1 hn rfl] at he
  have hl := (area_normal C.cut C.standard hx hz).1
  have hh := (inv_le_iff_one_le_mul₀ (Speed.length_pos C.L)).mp hl
  rw [one_mul]
  refine he.trans ?_
  unfold charge toll
  have h₁ := Speed.length_pos C.L
  have h₂ := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ Speed.length C.L * (1+Speed.length C.L) * u by positivity)
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

theorem funded_ample_negligible (C : Channeled π) (hk : 3 ≤ k)
    (hf : Relay.Loft.Funded C.row) (hr : 0 < R)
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
    (measure_mono_ae (funded_ample_cover (R:=R) hf hu.1.le))
  simp only [Function.comp_apply,← mul_div_assoc,div_mul_cancel₀ _ (scale_pos k hv).ne']
  exact div_le_div_of_nonneg_right he (scale_pos k hu).le

end Spot
end Peak.Channeled
end PMix.Fixed
