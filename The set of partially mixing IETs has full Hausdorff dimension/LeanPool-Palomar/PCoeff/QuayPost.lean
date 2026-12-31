module

public import PCoeff.QuayAux

/-! # A partial rotation as a continuation of the comparison -/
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


theorem aux_post (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hu : Gently T.toChanneled u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hR : 0 ≤ R)
    (ho : Break (face β q) i j A B C D₁ y (direct β (undo l z)) |s| R) :
    ∃ r Y v, Glint (face β q) r i j C y (direct β (undo l z)) Y v (margin T (levy T R)) s u := by
  subst s
  obtain ⟨r,Y,hs,hw',hi,he⟩ := once ho.rows (h.width_iff.mp hw).1 ho.gap hd
  let e : Arrow (Fin k) := ⟨.top,i,j⟩
  have hl : Walk (face β q) [e] r := .cons hs (.nil _)
  have inv (p : Rows (Fin k)) : face β (face β p) = p := by cases β <;> rfl
  have ht' := face_walk β hl
  rw [inv] at ht'
  have he' := trace_widths β hl hw'
  let J := trace β [e]
  have hh : Widths (l++J) x Y := by
    apply (h.append ht').width_iff.mpr
    rw [product_append,← mulVec_mulVec,← (ht'.width_iff.mp he').2]
    exact ⟨(ht'.width_iff.mp he').1,(h.width_iff.mp hw).2⟩
  have hy := congrArg (direct β) (cancel ht' (undo l z))
  rw [trace_matrix,← direct_mul,trace_matrix,product,List.map_singleton,List.prod_singleton] at hy
  have hp := probe hk ht hr hx hu hf (h.append ht') hh β
  rw [inv,undo_append h ht'] at hp
  have hz := undo_cone h T.standard.1 (source_base T.cut T.standard hx.tall).1
  exact ⟨r,Y,_,glint ho (face_cone β hz) hd hR hs hi he hy hp T⟩

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
