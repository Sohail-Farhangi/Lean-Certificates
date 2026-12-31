module

public import PCoeff.QuayObstruction
public import PCoeff.QuayScale

/-! # Evaluating the obstruction at a single-step continuation -/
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

namespace Board
variable (h : Board T p i j A B C D₁ x z R s u)
include h


theorem glint_window (hu : u ∈ Ioc (0:ℝ) 1) (hp : ¬ Order.split p) (ha : A ≠ [] ∨ C ≠ [])
    (he : Glint p q i j C x z y v (margin T R) s u) :
    Loch.Window p i j x z (grade p i j C.toFinset x z (margin T R)) (Loch.Point.cost (margin T R)) u := by
  have hs := h.sloped hu.1.le
  refine hs.window hu h.rows.valid hp h.cone h.rows.left.1 h.rows.right.1 (h.rows.distinct hp ha)
    (.inl h.rows.home) ?_ ?_ (h.rows.glint_obstruction he hs h.cone h.frame hu.1)
  · rw [Loch.Point.small,h.rows.home.sum h.rows.valid.1]
    exact h.payable hu.1.le h.left
  rw [Loch.Point.small,h.rows.away.sum h.rows.valid.2.1]
  exact h.payable hu.1.le h.right

end Board

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
