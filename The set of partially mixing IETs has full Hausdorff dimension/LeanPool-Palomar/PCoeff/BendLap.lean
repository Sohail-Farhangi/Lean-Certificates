module

public import PCoeff.BendCurtain
public import PCoeff.BendPersist
public import PCoeff.CairnObstacle

/-! # The losing suffix of a disjoint sweep -/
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


theorem Curtain.suffix (ht : Curtain l i j r Y b) (hp : r.Valid)
    (hy : ∀ m, 0 < Y m) (hq : r = orient σ (A++[j]) (B++j::W))
    (hl : spanLen W Y < Y j) (ho : i ∈ itinerary l o) (hw : o ∈ W) :
    Y o ≤ b := by
  obtain ⟨hn,hi,J,hg⟩ := laps hp hq 1
  obtain ⟨h,_,hs⟩ := sizes hg hi hy (by simpa using hl)
  have he := (ht hg.1 h o o (persist ho _) (Cairn.touched hg hn hw)).1 rfl
  rwa [hs _ hw] at he

theorem Curtain.ends (ht : Curtain l i j r Y b) (hp : r.Valid)
    (h : Walk r N r₁) (hw : Widths N Y v) (he : Ends r₁ o w)
    (ho : i ∈ itinerary (l++N) o) (hw' : j ∈ itinerary N w) :
    min (v o) (v w) ≤ b := by
  obtain ⟨_,hm,hn⟩ := ht h hw o w ho hw'
  have hx := (h.width_iff.mp hw).1
  have hp' := h.valid hp
  obtain ⟨σ,A,B,hq⟩ := he
  cases σ
  · rw [min_comm,← Riding.Glen.terminal hp' hx (i:=w) (j:=o)
      (by rw [hq]; exact ⟨B,rfl⟩) (by rw [hq]; exact ⟨A,rfl⟩)]
    exact hn
  rw [← Riding.Glen.terminal hp' hx (i:=o) (j:=w)
    (by rw [hq]; exact ⟨A,rfl⟩) (by rw [hq]; exact ⟨B,rfl⟩)]
  exact hm

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
