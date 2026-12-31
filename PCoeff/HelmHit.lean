module

public import PCoeff.StrandWide
public import PCoeff.StrandWin
public import PCoeff.HelmSolid

/-! # No loss of product for an indivisible comparison -/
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

open Prism.Hinge.Strand.Gate.Bay.Helm

theorem solid_hit (hc : Prism.Solitary C.row)
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f) (hf : Solid C.row f)
    (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f)
    (ht : t = height C.row z ⬝ᵥ f)
    (hb : bill C s t u < widthMap H x ⬝ᵥ height C.row z) :
    ∃ q v X i j, v <+: spell H ∧ Walk C.row v q ∧ Widths v (widthMap H x) X ∧
      Ends q i j ∧ s = q.jump X i ∧ t = height q (undo v z) i ∧ 2*|q.jump X i| < X i ∧ Wins H u x z (pole v i) ∧
      widthMap H x ⬝ᵥ height C.row z - X i * height q (undo v z) i < bill C s t u := by
  obtain ⟨q,v,y,i,j,_,hv,hq,hw,hi,hd,hm,_,_,_,he⟩ := dominant_hit hc hx hz hu h hs ht hb
  let A : Spot C := ⟨widthMap H x,z,(width_apply C.cut H hx).1,hz⟩
  have hT : 1 ≤ stretch C t := ht.symm ▸ (A.time_pos hu h.2).2.1
  have h₂ := (twice C hu (zero_lt_one.trans_le hT) s).trans_lt hd
  have ⟨hg,hv'⟩ := identical hq C.standard.1 hw hf hm z
  have hs' := hs.trans hg
  refine ⟨q,v,y,i,j,hv,hq,hw,hi,hs',ht.trans hv',by rwa [← hs'],?_,he⟩
  exact wins C.cut C.standard hc hq hw hi hz hm (by rw [← hs]; exact h₂) h

end Spot
end Peak.Channeled

end PMix.Fixed
