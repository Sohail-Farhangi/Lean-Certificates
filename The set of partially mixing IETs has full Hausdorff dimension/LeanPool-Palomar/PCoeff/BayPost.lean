module

public import PCoeff.BayProbe
public import PCoeff.BayBoard

/-! # Constructing the auxiliary comparison after one more full lap -/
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

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}


theorem post (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hu : Gently T.toChanneled u) (hu' : 0 < u)
    (hf : Above T.row x z f (1-u)) (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hR : 0 ≤ R)
    (hb : 2*R*wallRate T*u < 1) (ht' : WindowCost q y (undo l z) |s| t R (wallRate T*u))
    (ho : Rotation (face β q) i j A B C D₁ y (direct β (undo l z)) |s| R) :
    ∃ Y v, Posted T (face β q) i j A B C D₁ y (direct β (undo l z)) Y v s R u := by
  subst s
  have hp := T.standard.1
  have hy := (h.width_iff.mp hw).1
  obtain ⟨J,h',hw',he⟩ := after_lap ho.rows (h.valid hp) ho.lap hd hy (undo l z)
  have hh : Widths (l++J) x (undo J y) := by
    apply (h.append h').width_iff.mpr
    rw [product_append,← mulVec_mulVec,← (h'.width_iff.mp hw').2]
    exact ⟨(h'.width_iff.mp hw').1,(h.width_iff.mp hw).2⟩
  have hz := undo_cone h hp (source_base T.cut T.standard hx.tall).1
  have ha := area_normal T.cut T.standard hx.wide hx.tall
  rw [(h.width_iff.mp hw).2,transport_area h hp] at ha
  have hh₁ := probe hk ht hr hx hu hf (h.append h') hh β
  have hh₂ := costs_face β (row_costs hk hr hx hu'.le hf (h.append h') hh rfl hd)
  rw [undo_append h h'] at hh₁ hh₂
  refine ⟨_,_,ho,he,face_cone β hz,face_cone β (undo_cone h' (h.valid hp) hz),hy,
    (h'.width_iff.mp hw').1,?_,?_,?_,hh₁,hh₂,⟨t,window_face β ht'⟩,hd,hR,hu',hb⟩
  · rw [face_height]; exact hx.ahead h
  · rw [face_height]; exact ha.1
  rw [face_height]; exact ha.2

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
