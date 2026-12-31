module

public import PCoeff.StrandWide
public import PCoeff.StrandWin

/-! # Small-product comparisons reduce to primitive columns -/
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

theorem primitive_hit (hc : Prism.Solitary C.row)
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f)
    (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f)
    (ht : t = height C.row z ⬝ᵥ f)
    (hb : bill C s t u < widthMap H x ⬝ᵥ height C.row z) :
    ∃ q v X i j, v <+: spell H ∧ Walk C.row v q ∧ Widths v (widthMap H x) X ∧
      Ends q i j ∧ 2*|q.jump X i| < X i ∧ Wins H u x z (pole v i) ∧
      widthMap H x ⬝ᵥ height C.row z - X i * height q (undo v z) i < bill C s t u := by
  obtain ⟨q,v,y,i,j,m,hv,hq,hw,hi,hd,hm,h₀,h₁,_,he⟩ := dominant_hit hc hx hz hu h hs ht hb
  let A : Spot C := ⟨widthMap H x,z,(width_apply C.cut H hx).1,hz⟩
  have hT : 1 ≤ stretch C t := ht.symm ▸ (A.time_pos hu h.2).2.1
  have h₂ := (twice C hu (zero_lt_one.trans_le hT) s).trans_lt hd
  have h₃ : |q.jump y i| ≤ |s| := by
    rw [h₁,abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (show 1 ≤ m from h₀))
  refine ⟨q,v,y,i,j,hv,hq,hw,hi,by linarith only [h₃,h₂],?_,he⟩
  exact wins C.cut C.standard hc hq hw hi hz hm (by rw [← hs]; exact h₂) h

end Spot
end Peak.Channeled

end PMix.Fixed
