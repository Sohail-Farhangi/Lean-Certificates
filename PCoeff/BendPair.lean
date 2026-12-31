module

public import PCoeff.BendShare

/-! # Two area-carrying labels at an arbitrary later cut -/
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
namespace Bend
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


def PairAt (r : Rows (Fin k)) (v z : Space k) (A B b : ℝ) (o w : Fin k) :=
  A ≤ k*(v o*height r z o) ∧ B ≤ k*(v w*height r z w) ∧
    (o = w → v o ≤ b) ∧ volume.real (Traverse.cross r v o w) ≤ b ∧
    volume.real (Traverse.cross r v w o) ≤ b

theorem pair (hp : p.Valid) (h : Walk p l r) (hw : Widths l x y)
    (hz : ∀ i, 0 < height p z i) (hz' : ∀ i, 0 < height r (undo l z) i)
    (h' : Walk r N r₁) (hw' : Widths N y v)
    (ht : SplitAt l N i j r₁ v b) :
    ∃ o w, i ∈ itinerary (l++N) o ∧ j ∈ itinerary N w ∧
      PairAt r₁ v (undo (l++N) z) (x i*height p z i)
        (y j*height r (undo l z) j) b o w := by
  obtain ⟨o,ho,h₀⟩ := largest (h.append h') hp (Cliff.widen h hw h' hw') hz i
  obtain ⟨w,hw₁,h₁⟩ := largest h' (h.valid hp) hw' hz' j
  rw [← undo_append h h'] at h₁
  exact ⟨o,w,ho,hw₁,h₀,h₁,ht o w ho hw₁⟩

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
