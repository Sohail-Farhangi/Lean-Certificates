module

public import PCoeff.ElmFacing

/-! # A small surcharge over the width of a terminal opponent -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}


theorem surcharge (hc : Survey T H x z f d R u) (hb : 16*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (he : Ends q i j) (hn : i ≠ j)
    (hj : d ≤ y j) (ha : |q.jump y i| + 4*d ≤ y i) :
    |q.jump y i| - y j < d/16 := by
  have hp := h.valid T.standard.1
  obtain ⟨σ,A,B,W,ht,hj'⟩ := Elm.facing hp he hn
  rw [Helm.gap hp ht (h.width_iff.mp hw).1] at ha ⊢
  have h₁ := Tall.rest hc h hw hi ht hj' hj (by linarith only [ha,hc.pos])
  apply lt_of_mul_lt_mul_left _ (hc.entrance.ahead h i).le
  have h₂ := hc.large
  apply lt_of_mul_lt_mul_left _ h₂
  unfold Pier.lit at hi
  linarith only [hb,hi,mul_le_mul_of_nonneg_left h₁ h₂]

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
