module

public import PCoeff.StrandInternal

/-! # The primitive return occurs at a well-defined run entrance -/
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

theorem run_hit (hc : Prism.Solitary C.row)
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f)
    (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f)
    (ht : t = height C.row z ⬝ᵥ f)
    (hb : bill C s t u < widthMap H x ⬝ᵥ height C.row z) :
    ∃ q v X i j, v <+: spell H ∧ v ≠ [] ∧ v ≠ spell H ∧
      Initial v i ∧ Walk C.row v q ∧ Widths v (widthMap H x) X ∧
      Ends q i j ∧ 2*|q.jump X i| < X i ∧ Wins H u x z (pole v i) ∧
      widthMap H x ⬝ᵥ height C.row z - X i * height q (undo v z) i < bill C s t u := by
  obtain ⟨q,v,y,i,j,hv,hq,hw,hi,hd,hm,he⟩ := primitive_hit hc hx hz hu h hs ht hb
  obtain ⟨r,M,Y,o,hM,h₁,h₂,h₃,h₄,h₅,h₆⟩ := rewind hq hw hi
  obtain ⟨hl,ha⟩ := first_charge hq C.standard.1 hw h₁ h₂ h₅ h₆
    (source_base C.cut C.standard hz).1 hd he
  rw [← h₅] at hm
  have hn := internal hx hz hu h₁ h₂ h₃ hm
  exact ⟨r,M,Y,i,o,hM.trans hv,hn.1,hn.2,h₄,h₁,h₂,h₃,hl,hm,ha⟩

end Spot
end Peak.Channeled

end PMix.Fixed
