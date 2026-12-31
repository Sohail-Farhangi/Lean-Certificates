module

public import PCoeff.TwinScore

/-! # Entrance conditions and exact passage from primitive score to table loss -/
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


structure Entrance (T : Shining π) (x z : Fin k → ℝ) : Prop where
  wide : x ∈ slice T.R
  tall : z ∈ source T.row T.L
  sep : Edge.Separated T.row (height T.row z)
  ind : Independent x

namespace Entrance
variable (hx : Entrance T x z)
include hx

theorem pos (i) : 0 < height T.row z i :=
  (fee_pos T.cut).trans_le (source_floor T.cut T.standard hx.tall i)

theorem ahead (h : Walk T.row l q) (i) : 0 < height q (undo l z) i :=
  (hx.pos i).trans_le (height_mono h T.standard.1 (source_base T.cut T.standard hx.tall).1 i)

theorem begins (hr : Solitary T.row) : Start T.row :=
  ⟨_,z,T.standard,hr,reach_self _,hx.pos⟩

theorem above_iff (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (h : Walk T.row l q) (hw : Widths l x X)
    (hI : End (face β q) i B C) (hz : 0 ≤ ∑ j, direct β (undo l z) j)
    (hs : 0 < spanLen C X) (hl : 2*spanLen C X < X i) (hd : spanLen C X ≤ T.eps) :
    Above T.row x z (pole l i) (1-u) ↔
      Defect.Riding.Ports.loss (face β q) X (direct β (undo l z)) i C ≤
        u * (height q (undo l z) ⬝ᵥ X) := by
  obtain ⟨g,m,hg⟩ := sym_room hk ht hr hx.wide hx.tall β
  have hv := exact_score (m:=m) h T.standard.1 (hx.begins hr) hw (z:=undo l z)
    (g:=g) (by rwa [cancel h]) (by rw [cancel h]; exact hx.sep)
    hI hz hx.ind hs hl hd (hx.ahead h)
  rw [cancel h] at hv
  have ha : height T.row z ⬝ᵥ x = height q (undo l z) ⬝ᵥ X := by
    rw [(h.width_iff.mp hw).2,transport_area h T.standard.1]
  rw [Above,pole_jump h T.standard.1 hw,hv,← face_jump β,hI.jump,
    abs_neg,abs_of_pos hs,ha,Defect.Riding.Ports.loss,face_height]
  refine ⟨fun h ↦ ?_,fun h ↦ ⟨fun j ↦ hd.trans ((ht.1 _ hx.wide).1 j),?_⟩⟩
  · linarith only [h.2]
  linarith only [h]

end Entrance

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
