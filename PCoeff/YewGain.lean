module

public import PCoeff.FirMeet
public import PCoeff.BendPersist

/-! # Recording the original winner along the descent -/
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

theorem hits (he : e ∈ l) : e.winner ∈ itinerary l e.loser := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem he
  rw [itinerary_append]
  refine List.mem_flatMap.mpr ⟨e.winner,?_,Bend.self U _⟩
  refine List.mem_flatMap.mpr ⟨e.loser,Bend.self V _,?_⟩
  obtain ⟨σ,i,j⟩ := e
  cases σ <;> simp [Arrow.word,Arrow.height,Arrow.label,Arrow.entry,Arrow.exit,
    show List.range 2 = [0,1] from rfl]

theorem gets (hj : j ∈ W) : i ∈ itinerary (arrows σ i W.reverse) j :=
  hits (e:=⟨σ,i,j⟩) (List.mem_map.mpr ⟨j,List.mem_reverse.mpr hj,rfl⟩)

def Gain (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d R : ℝ) :=
  ∃ r l Y j, Walk q l r ∧ Widths l y Y ∧ l ≠ [] ∧
    level r Y (height r (undo l v)) j d R < level q y (height q v) i d R ∧
    y i ≤ 4*Y j ∧ Pier.lit (height r (undo l v)) j d R ∧ i ∈ itinerary l j

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
