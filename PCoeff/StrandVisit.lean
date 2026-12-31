module

public import PCoeff.StrandStart
public import PCoeff.StrandTarget

/-! # Assigning each small-product hit to a visit in the target -/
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

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


open Prism.Hinge Prism.Hinge.Strand


variable {δ : ℝ}
theorem target_visit (hc : Prism.Solitary C.row)
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f)
    (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f)
    (ht : t = height C.row z ⬝ᵥ f)
    (hδ : δ ≤ 1)
    (hb : bill C s t u < δ*(widthMap H x ⬝ᵥ height C.row z)) :
    ∃ q w, ∃ D : Dock.Port C.row C.L C.R q, D.block = H ∧
      (widthMap H x,z) ∈ D.event (targets q w u δ) := by
  have hp := (area_normal C.cut C.standard (width_apply C.cut H hx).1 hz).1
  rw [dotProduct_comm] at hp
  obtain ⟨q,v,y,i,j,hv,hn,hv',hi,hq,hw,he,hl,hm,ha⟩ := run_hit hc hx hz hu h hs ht
    (hb.trans_le (mul_le_of_le_one_left ((fee_pos C.cut).le.trans hp) hδ))
  have hh := target C.cut C.standard hc hq hw he hz hn hi hl hm (ha.trans hb)
  obtain ⟨D,hD,hg⟩ := port C.cut hq hv hv'
  refine ⟨q,i,D,hg,(D.tile_eq (width_apply C.cut H hx).1).mpr ?_,?_⟩
  · rw [hg]
    exact (width_apply C.cut H hx).2
  rw [Dock.shift,hD]
  exact hh

end Spot
end Peak.Channeled

end PMix.Fixed
