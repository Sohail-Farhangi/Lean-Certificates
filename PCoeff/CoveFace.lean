module

public import PCoeff.CoveEdges
public import PCoeff.SeaFace

/-! # Horizontal edge charges in either orientation -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}


theorem edge_face (β : Bool) (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : z ∈ interior (cone p)) (ht : ∀ i, height p z i ≤ 1)
    (hg : RankBand.rim p x f s ≤ |s|) (hd : 0 < |s|)
    (hb : Cove.Broad y s u τ i j)
    (he : |s| + volumeLoss p x f s ≤ τ * |s|) :
    Cove.Edges (face β q) (direct β (undo l z)) i j τ := by
  cases β
  · exact Cove.edges (z:=undo l z) h hp hw (by rwa [cancel h]) (by rwa [cancel h])
      zero_le_one hg hd hb (by rwa [one_mul])
  have hr := Mirror.walk h
  have hw' := Mirror.widths h hw
  have hc : RankBand.rim (turn p) x f (-s) ≤ |-s| := by
    rw [RankBand.rim,Mirror.matched hp hw.positive,abs_neg]
    rwa [rim_both hp hw.positive] at hg
  have hh : Cove.Broad y (-s) u τ i j := by
    rcases hb with ⟨h₀,h₁,h₂,h₃,h₄⟩
    exact ⟨h₀,by simpa,by simpa,by simpa,by simpa⟩
  refine Cove.edges hr (valid_turn hp) hw' (z:= -undo l z)
    ?_ ?_ zero_le_one hc (by rwa [abs_neg]) hh ?_
  · rw [Mirror.mat,Matrix.mulVec_neg,cancel h]
    exact Tide.Back.flipped hz
  · rwa [Mirror.mat,Matrix.mulVec_neg,cancel h,Mirror.vertical]
  rwa [one_mul,abs_neg,volumeLoss,Mirror.matched hp hw.positive]

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
