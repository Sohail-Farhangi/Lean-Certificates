module

public import PCoeff.PierSingle

/-! # Paying excess widths outside a terminal single-column comparison -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


theorem exterior (hr : Solitary T.row) (he : Entrance T x z)
    (h : Walk T.row M q) (hw : Widths M x y)
    (ht : Terminal q.top i ∨ Terminal q.bottom i) (hg : 0 < |q.jump y i|)
    (hne : i ≠ j) :
    height q (undo M z) j * (y j - |q.jump y i|) ≤ missed T.row x (pole M i) := by
  by_contra! hl
  have hx := slice_normal T.cut he.wide
  have hz := source_base T.cut T.standard he.tall
  rw [← pole_jump h T.standard.1 hw,missed_eq T.standard.1 hx.1 rfl] at hl
  exact hne (same h T.standard.1 hw (hr q ⟨M,h⟩) hg
    (Flint.lock h T.standard.1 hw hx (fun m ↦ (height_le hz.1 m).trans_eq hz.2)
      (he.ahead h j).le hl (sign h T.standard.1 ht)))

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
