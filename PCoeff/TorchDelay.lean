module

public import PCoeff.TorchTiming

/-! # A wide terminal column precedes the pin by enough turns -/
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
namespace Torch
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


theorem delay (he : Entrance T (widthMap H x) z)
    (hp : Pin H x z f δ) (hδ : 0 < δ)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : End (face β q) i B C) (hn : C ≠ [])
    (hd : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (ht : 0 ≤ height T.row z ⬝ᵥ f)
    (hg : g = spanLen C y) (h₁ : g ≤ d)
    (h₂ : 8*d ≤ y i) (h₃ : 4*d ≤ δ*y i)
    (hs : 8*((k:ℝ)+1)*missed T.row (widthMap H x) f < height q (undo M z) i * y i) :
    (d/g+1)*height q (undo M z) i < height T.row z ⬝ᵥ f := by
  subst g
  subst d
  have hy := (h.width_iff.mp hw).1
  have hh := he.ahead h i
  have h₀ : 0 ≤ missed T.row (widthMap H x) f := measureReal_nonneg
  have hu : ¬ Signed q (undo M f) := by
    refine unsigned he hp (half_pos (hy i)).le (i:=i) ?_ h hw ?_
    · rw [← mul_div_assoc,div_le_iff₀ hδ]
      linarith only [h₃]
    linarith only [hs,h₀,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h₀]
  obtain ⟨σ,A,hq⟩ := Spark.oriented hl
  exact timing (Order.span_pos hy hn) h₁ h₂ hh.le hs (Deck.delay he h hw hu ht hq hn)

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
