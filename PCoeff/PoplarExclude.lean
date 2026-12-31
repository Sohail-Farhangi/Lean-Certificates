module

public import PCoeff.PoplarPrice
public import PCoeff.PoplarShift

/-! # A terminal sweep excludes all other substantial wide columns up to the exit -/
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
namespace Poplar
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


theorem exclude (he : Entrance T (widthMap H x) z) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (hf : Wins H u x z f) (hu : 0 ≤ u)
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd' : d ≤ T.eps)
    (hc : Riding.Ria.uniform (product ℝ T.R) b)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (he₀ : Ends q i o) (ht : |q.jump y i| = Bank.tails D q y)
    (hg : |q.jump y i| ≤ N₀*d) (hb : Poplar.fare k N₀*d ≤ y i)
    (ha : toll k N₀ b*u ≤ y i*height q (undo M z) i)
    (hl : Walk q l r) (hw' : Widths l y Y) (hl' : M++l <+: spell H)
    (hn : i ≠ j) (hd : D < Y j) (hb' : Poplar.fare k N₀*d ≤ Y j) :
    Y j*height r (undo (M++l) z) j < toll k N₀ b*u := by
  by_contra! ha'
  have h' := h.append hl
  have hw₀ := widen h hw hl hw'
  have hp := h.valid T.standard.1
  have hi := widths_independent h hw he.ind
  have hj := widths_independent h' hw₀ he.ind
  have hp₁ := shifted hp hi (he.ahead h i)
  have hp₂ := shifted (h'.valid T.standard.1) hj (he.ahead h' j)
  have hn' := Bank.Trove.avoid hp he₀ ht hl hw' hn hd
  have hs' := Bower.free hp (hr _ ⟨M,h⟩) hi (he.ahead h) he₀ hl hw'
    (by rw [← undo_append h hl]; exact he.ahead h' j) hn
  obtain ⟨_,hR,_⟩ := T.toChanneled.room he.wide he.tall
  have h₀ := T.toChanneled.bounds he.wide he.tall
  have hA := T.small.trans_le h₀.2.2.1
  obtain ⟨hB,hC⟩ := price h₀.2.2.2 hu k N₀ b
  subst d
  unfold Poplar.fare at hb hb'
  rw [mul_assoc] at hb hb'
  exact Riding.Dune.initial hR hA hd' hf.2 h hw hl hw' hn' (more hx h' hw₀ hl' hc)
    (Beech.faces hp ⟨o,he₀⟩ hp₁) hi hj hp₁ hp₂ hs' hg hb hb' (hB.trans ha) (hC.trans ha')

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
