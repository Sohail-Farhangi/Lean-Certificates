module

public import PCoeff.SeaFace
public import PCoeff.DockEnter
public import PCoeff.BackPair
public import PCoeff.CoilLimit
public import PCoeff.TwinPass

/-! # Interior suspension coordinates at the inlet and at any oriented cut -/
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


theorem inlet_inside (hz : z ∈ inlet T.row T.L) : z ∈ interior (cone T.row) := by
  have he := (source_base T.cut T.standard (inlet_source hz)).2
  have hi : unitVec T.row z ∈ inlet T.row T.L := by simpa [unitVec,he] using hz
  exact Tide.Back.interior_walk T.cut.left T.standard.1
    (Dock.leave T.cut T.standard hi (by rw [he]; exact zero_lt_one))

theorem face_inside (β : Bool) (h : Walk p l q) (hp : p.Valid)
    (hz : z ∈ interior (cone p)) : direct β (undo l z) ∈ cone (face β q) := by
  have hh := Tide.Back.interior_walk (z:=undo l z) h hp (by rwa [cancel h])
  cases β
  · exact interior_subset hh
  exact interior_subset (Tide.Back.flipped hh)

theorem face_solo (β : Bool) (h : Walk p l q) (hs : Solitary p) : Solitary (face β q) := by
  have hu := hs.forward ⟨l,h⟩
  cases β
  · exact hu
  exact Mirror.solitary hu

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
