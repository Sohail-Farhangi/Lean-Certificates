module

public import PCoeff.FlareDistant
public import PCoeff.CapeUnsigned

/-! # The unsigned comparison on any earlier column of sufficient area -/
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


theorem unsigned (he : Entrance T (widthMap H x) z)
    (hp : Pin H x z f δ) (hd : 0 ≤ D)
    (hD : 2*(|T.row.jump (widthMap H x) ⬝ᵥ f|/δ) ≤ D)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hh : k*(2*missed T.row (widthMap H x) f) < (y i-D)*height q (undo M z) i) :
    ¬ Signed q (undo M f) := by
  have h₀ : 0 ≤ missed T.row (widthMap H x) f := measureReal_nonneg
  obtain ⟨r,N,L,Y,_,_,h',_,hw',_,_,hg,_,hn⟩ := hp
  have hu := stock_upper (he.ahead h') hD (mul_nonneg zero_le_two h₀) hg
  rw [mul_comm (y i-D)] at hh
  obtain ⟨l,heq,hl⟩ := prior he hd h hw h' hw'
    (hu.trans_lt (hh.trans_le (single_le (he.ahead h) i)))
  rw [heq] at hn
  exact Flint.Shale.earlier h hl T.standard.1 hn

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
