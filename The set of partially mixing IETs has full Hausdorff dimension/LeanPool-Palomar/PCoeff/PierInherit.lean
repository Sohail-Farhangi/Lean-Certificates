module

public import PCoeff.PierSplit

/-! # A swept interval inherits the height of the winning one -/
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


open Gate.Deck

theorem inherit_height (h : Walk q (arrows σ i W.reverse) r) (hq : q.Valid)
    (hv : v ∈ cone q) (hj : j ∈ W) :
    height q v i ≤ height r (undo (arrows σ i W.reverse) v) j := by
  have hg := Deck.record h hq (z:=undo (arrows σ i W.reverse) v) (by rwa [cancel h])
  rw [cancel h] at hg
  rw [parts σ r (undo (arrows σ i W.reverse) v) j]
  exact (show height q v i ≤ wing σ r (undo (arrows σ i W.reverse) v) j from
    hg.2 ⟨σ,i,j⟩ (List.mem_map.mpr ⟨j,List.mem_reverse.mpr hj,rfl⟩)).trans
      (le_add_of_nonneg_right (wing_nn (undo_cone h hq hv) _ _))

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
