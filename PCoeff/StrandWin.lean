module

public import PCoeff.StrandShort

/-! # Every successful multiple can be replaced by a successful primitive column -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

open Return
variable {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem wins (D : Cut p E J) (hs : Standard p) (hr : Solitary p)
    (h : Walk p l q) (hw : Widths l (widthMap H x) X) (he : Ends q w i)
    (hz : z ∈ source p E) (hm : multiple q (undo l v) w)
    (hl : 2*|p.jump (widthMap H x) ⬝ᵥ v| < X w) (hv : Wins H u x z v) :
    Wins H u x z (pole l w) := by
  have hc := (source_base D hs hz).1
  have ht (i) : 0 < height p z i := (fee_pos D).trans_le (source_floor D hs hz i)
  have h₀ (i) : 0 < height q (undo l z) i := (ht i).trans_le (height_mono h hs.1 hc i)
  have hst : Start p := ⟨p,z,hs,hr,reach_self _,ht⟩
  obtain ⟨ha,hb⟩ := reduce h hs.1 hst hw he h₀ hm hl
  refine ⟨short D hs h hm hv.1,?_⟩
  rw [Above,pole_jump h hs.1 hw]
  exact ⟨fun i ↦ ha.trans (hv.2.1 i),hv.2.2.trans (Rank.weight_mono hc hb)⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
