module

public import PCoeff.DikeInitial
public import PCoeff.AlderTurn
public import PCoeff.BendBridge

/-! # After reflection the exterior bound has identical constants -/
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
namespace Alder
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike


theorem bottom (hk₀ : 4 ≤ k) (ht₀ : Peak.Symmetric T) (hr : Solitary T.row)
    (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd' : d ≤ T.eps) (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hb : continued q y b) (h₀ : Riding.Fennel.Setting (Shape.turn q) y i d)
    (hc : Riding.Dike.Close q y i m (d/16)) (hn : i ≠ m) (hi : i ≠ j) (hj : m ≠ j)
    (ht : Riding.Fennel.rate b*(height T.row z ⬝ᵥ widthMap H x)*u <
      d*height q (undo M z) i) (hw' : 16*d ≤ y j) :
    y j*height q (undo M z) j < 32*(height T.row z ⬝ᵥ widthMap H x)*u := by
  obtain ⟨g,o,hR⟩ := sym_room hk₀ ht₀ hr he.wide he.tall true
  change Marks (Shape.turn T.row) at o
  change Room o (widthMap H x) (-z) T.eps g at hR
  have hA := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  have h₁ : |(Shape.turn T.row).jump (widthMap H x) ⬝ᵥ f| = d := by
    rw [Bend.jump,neg_dotProduct,abs_neg,hs]
  have hx := (slice_normal T.cut he.wide).1
  have hp := (by linarith only [h₀.lower,h₀.positive] : 0 < |(Shape.turn q).jump y i|)
  have hh := Riding.Dike.initial hR (by rw [Mirror.vertical]; exact hA)
    (by rw [h₁]; exact hd') (Bend.paid T.standard.1 hx hf.2)
    (Mirror.walk h) (Mirror.widths h hw) (Alder.reflect hb)
    (Beech.faces h₀.valid (Alder.ends h₀.valid h₀.last) hp)
    (widths_independent h hw he.ind) (by rw [h₁]; exact h₀)
    (by rw [h₁]; exact turn_close hc) hn hi hj
    (by rw [h₁,Mirror.vertical,Bend.high]; exact ht) (by rw [h₁]; exact hw')
  rwa [Mirror.vertical,Bend.high] at hh

end Alder

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
