module

public import PCoeff.StrandMark
public import PCoeff.StrandPort

/-! # The local candidate set for an upper volume estimate -/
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


def targets (q : Rows (Fin k)) (w : Fin k) (u δ : ℝ) :=
  {a : (Fin k → ℝ) × (Fin k → ℝ) |
    Discount q w a.1 a.2 u ∧
    (1-δ)*(height q a.2 ⬝ᵥ a.1) < a.1 w * height q a.2 w}

variable {δ : ℝ}
theorem target (D : Cut p E J) (hs : Standard p) (hr : Solitary p)
    (h : Walk p l q) (hw : Widths l (widthMap H x) X) (he : Ends q w i)
    (hz : z ∈ source p E) (hn : l ≠ []) (hi : Initial l w)
    (hl : 2*|q.jump X w| < X w) (hv : Wins H u x z (pole l w))
    (ha : widthMap H x ⬝ᵥ height p z - X w * height q (undo l z) w <
      δ*(widthMap H x ⬝ᵥ height p z)) :
    (undo l (widthMap H x),undo l z) ∈ targets q w u δ := by
  have hh := mark D hs hr h hw he hz hn hi hl hv
  have hm : widthMap H x ⬝ᵥ height p z = height q (undo l z) ⬝ᵥ X := by
    rw [dotProduct_comm,(h.width_iff.mp hw).2,transport_area h hs.1]
  have hy : undo l (widthMap H x) = X := by rw [(h.width_iff.mp hw).2,cancel' h]
  rw [hy]
  rw [hm] at ha
  refine ⟨hh,?_⟩
  change (1-δ)*(height q (undo l z) ⬝ᵥ X) < X w * height q (undo l z) w
  linarith only [ha]

end Strand

end Hinge

end Prism
end PMix.Fixed
