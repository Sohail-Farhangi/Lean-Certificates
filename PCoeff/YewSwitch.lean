module

public import PCoeff.YewStable

/-! # Preserving width at a change of winner -/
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


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Yew
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm


namespace Tip
variable (P₀ : Tip T H x z f d R u wn q M y i)
include P₀

theorem switch (h : Walk q l q) (hw : Widths l y Y) (hit : i ∈ itinerary l j)
    (hj : Pier.lit (height q (undo l (undo M z))) j d R)
    (hy : prior wn (level q y (height q (undo M z)) i d R)*d ≤ Y j)
    (he : Ends q i j) (hn : i ≠ j) (hk : Y i < Y j+d) :
    Y i < Y j := by
  have hi := widths_independent (P₀.path.append h) (widen P₀.path P₀.widths h hw)
    P₀.survey.entrance.ind
  rcases lt_or_gt_of_ne (apart hi hn) with hl|hl
  · exact hl
  obtain ⟨e,r,hs,h₁,h₂⟩ := he.move P₀.valid hn
  rw [← h₂,← h₁] at hl
  obtain ⟨X,hX,h₃⟩ := advance hs (h.width_iff.mp hw).1 hl
  have h' : Walk q [e] r := .cons hs (.nil _)
  have ht := height_mono h' P₀.valid (undo_cone h P₀.valid P₀.cone)
  rw [h₂] at h₃
  have hj' := brighter P₀.survey.pos.le P₀.survey.large (ht _) hj
  rw [← undo_append h h'] at hj'
  have hb := P₀.remains (h.append h') (widen h hw h' hX) (by simp) (Bend.persist hit _) hj' (by rwa [h₃])
  obtain ⟨_,ha,_,rfl⟩ := hX
  have hh := ha.2.2.1
  rw [h₁,h₂] at hh
  linarith only [hk,hh,hb,P₀.survey.pos]

end Tip

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
