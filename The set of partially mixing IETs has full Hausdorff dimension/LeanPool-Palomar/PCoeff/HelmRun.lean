module

public import PCoeff.StrandInternal
public import PCoeff.HelmHit

/-! # Displacement and time at the onset of the winning run -/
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

theorem solid_run (hc : Prism.Solitary C.row)
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f) (hf : Solid C.row f)
    (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f)
    (ht : t = height C.row z ⬝ᵥ f)
    (hb : bill C s t u < widthMap H x ⬝ᵥ height C.row z) :
    ∃ q v X i j, v <+: spell H ∧ v ≠ [] ∧ v ≠ spell H ∧
      Initial v i ∧ Walk C.row v q ∧ Widths v (widthMap H x) X ∧
      Ends q i j ∧ s = q.jump X i ∧ t = height q (undo v z) i ∧ 2*|q.jump X i| < X i ∧ Wins H u x z (pole v i) ∧
      widthMap H x ⬝ᵥ height C.row z - X i * height q (undo v z) i < bill C s t u := by
  obtain ⟨q,v,y,i,j,hv,hq,hw,hi,hs',ht',hd,hm,he⟩ := solid_hit hc hx hz hu h hf hs ht hb
  obtain ⟨r,M,Y,o,hM,h₁,h₂,h₃,h₄,h₅,h₆⟩ := rewind hq hw hi
  obtain ⟨hl,ha⟩ := first_charge hq C.standard.1 hw h₁ h₂ h₅ h₆
    (source_base C.cut C.standard hz).1 hd he
  rw [← h₅] at hm
  have hn := internal hx hz hu h₁ h₂ h₃ hm
  have hh := Strand.same hq C.standard.1 hw h₁ h₂ h₅ z
  exact ⟨r,M,Y,i,o,hM.trans hv,hn.1,hn.2,h₄,h₁,h₂,h₃,hs'.trans hh.1.symm,ht'.trans hh.2.symm,hl,hm,ha⟩

end Spot
end Peak.Channeled

end PMix.Fixed
