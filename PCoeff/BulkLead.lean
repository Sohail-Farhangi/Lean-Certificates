module

public import PCoeff.BulkCompare
public import PCoeff.BulkScale

/-! # A volume limit alone controls the marked mass -/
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



def Enlarges (H : Detector r A J) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
    possibleAt H u ⊆ universalAt H (K*u)

include C hs in
theorem lead_of_limit (h : Enlarges H) (hk : 0 < κ)
    (hl : Tendsto (fun u ↦ bulk H u / scale k u) (𝓝[>] 0) (𝓝 κ)) :
    GeoLead H κ := by
  obtain ⟨K,hK,hd⟩ := h
  let L := κ*K^(k-1)
  have he : Tendsto (fun u ↦ bulk H (K*u) / scale k u) (𝓝[>] 0) (𝓝 L) := by
    refine ((hl.comp (dilate hK)).mul (regular_scale k hK)).congr' ?_
    filter_upwards [(dilate hK).eventually unit_small] with u hu
    exact div_mul_div_cancel₀ (scale_pos k hu).ne'
  refine ⟨hk,⟨L+1,by unfold L; positivity,?_⟩,hl⟩
  filter_upwards [hd,unit_small,he.eventually (gt_mem_nhds (lt_add_one L))] with u hu ht he'
  exact (marked_le C hs H hu).trans ((div_lt_iff₀ (scale_pos k ht)).mp he').le

end Return
end PMix.Fixed
