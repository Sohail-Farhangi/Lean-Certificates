module

public import PCoeff.BendTraffic
public import PCoeff.BendSwitch

/-! # Separation of the two classes of descendants -/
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


def SplitAt (l N : List (Arrow (Fin k))) (i j : Fin k)
    (r₁ : Rows (Fin k)) (v : Space k) (b : ℝ) :=
  ∀ o w, i ∈ itinerary (l++N) o → j ∈ itinerary N w →
    (o = w → v o ≤ b) ∧
    volume.real (Traverse.cross r₁ v o w) ≤ b ∧
    volume.real (Traverse.cross r₁ v w o) ≤ b

theorem divide (hk₀ : 4 ≤ k) (ht₀ : Peak.Symmetric T) (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (h₁ : Column T (widthMap H x) z d a u N₀ q M y i)
    (h₂ : Column T (widthMap H x) z d a u N₀ r (M++l) Y j)
    (h : Walk q l r) (hw : Widths l y Y) (hi : i ∉ itinerary l j)
    (h' : Walk r N r₁) (hw' : Widths N Y v) :
    SplitAt l N i j r₁ v (Riding.Glen.levy (height T.row z ⬝ᵥ widthMap H x) N₀ u (q.jump y i)
      (y i*height q (undo M z) i) +
      Riding.Glen.levy (height T.row z ⬝ᵥ widthMap H x) N₀ u (r.jump Y j)
        (Y j*height r (undo (M++l) z) j)) := by
  intro o w ho hw₁
  refine ⟨?_,Bower.traffic hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw' ho hw₁,
    Bend.traffic hk₀ ht₀ hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw' ho hw₁⟩
  rintro rfl
  rw [itinerary_append] at ho
  rcases both ho hw₁ hi with h₃|h₃
  · exact Bower.switch hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw' h₃
  exact switched hk₀ ht₀ hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw' h₃

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
