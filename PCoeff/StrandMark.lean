module

public import PCoeff.StrandOther

/-! # Recording the terminal constraint at a run entrance -/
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


theorem mark (D : Cut p E J) (hs : Standard p) (hr : Solitary p)
    (h : Walk p l q) (hw : Widths l (widthMap H x) X) (he : Ends q w i)
    (hz : z ∈ source p E) (hn : l ≠ []) (hi : Initial l w)
    (hl : 2*|q.jump X w| < X w) (hv : Wins H u x z (pole l w)) :
    Discount q w X (undo l z) u := by
  have hc := (source_base D hs hz).1
  have ht (i) : 0 < height p z i := (fee_pos D).trans_le (source_floor D hs hz i)
  have h₀ (i) : 0 < height q (undo l z) i := (ht i).trans_le (height_mono h hs.1 hc i)
  have hst : Start p := ⟨p,z,hs,hr,reach_self _,ht⟩
  have hv' := hv.2.2
  rw [pole_jump h hs.1 hw] at hv'
  obtain ⟨A,ha⟩ := cases_ends he
  have hh := onset h hs.1 hc hn hi A
  rcases ha with ha|ha
  · exact Or.inl (cheap h hs.1 hst hw ha (by rwa [cancel h]) h₀ (hh.1 ha) hl (by rwa [cancel h]))
  exact Or.inr (other_cheap h hs.1 hst hw ha (by rwa [cancel h]) h₀ (hh.2 ha) hl (by rwa [cancel h]))

end Strand

end Hinge

end Prism
end PMix.Fixed
