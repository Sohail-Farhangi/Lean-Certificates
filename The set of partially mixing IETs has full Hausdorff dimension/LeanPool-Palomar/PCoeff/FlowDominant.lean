module

public import PCoeff.FlowBill
public import PCoeff.BankPrimitive

/-! # Localization of every winning comparison of small product -/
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


theorem dominant_hit (hc : Prism.Solitary C.row)
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f)
    (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f)
    (ht : t = height C.row z ⬝ᵥ f)
    (hb : bill C s t u < widthMap H x ⬝ᵥ height C.row z) :
    ∃ q v X i j, ∃ m : ℕ, v <+: spell H ∧ Walk C.row v q ∧ Widths v (widthMap H x) X ∧
      Ends q i j ∧ breadth C s t u < X i ∧ Region.multiple q (undo v f) i ∧
      0 < m ∧ s = (m:ℝ)*q.jump X i ∧ t = (m:ℝ)*height q (undo v z) i ∧
      widthMap H x ⬝ᵥ height C.row z - X i * height q (undo v z) i < bill C s t u := by
  let A : Spot C := ⟨widthMap H x,z,(width_apply C.cut H hx).1,hz⟩
  have hT : 1 ≤ stretch C t := by rw [ht]; exact (A.time_pos hu h.2).2.1
  obtain ⟨hD,hX⟩ := can_pay hx hz hu h hs ht
  rw [paid hT] at hb ⊢
  obtain ⟨q,v,y,i,j,hv,hq,hw,hi,hd,_,hm,he⟩ := weighted (C.cut.loop H)
    (unscaled C.cut hx H) hc (A.entry_frame hu h.2 hs ht) hD
    (zero_lt_one.trans_le hT) hT hX hb
  obtain ⟨m,h₀,h₁,h₂⟩ := period hq C.standard.1 hw hm z
  exact ⟨q,v,y,i,j,m,hv,hq,hw,hi,hd,hm,h₀,hs.trans h₁,ht.trans h₂,he⟩


end Spot
end Peak.Channeled
end PMix.Fixed
