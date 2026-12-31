module

public import PCoeff.BowerMeet
public import PCoeff.BowerSwitch
public import PCoeff.BowerCheaper

/-! # A scale at which ordered switches are forbidden -/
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
namespace Bower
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


variable {r₁ : Rows (Fin k)}

open Riding.Glen

def BarrierAt (l N : List (Arrow (Fin k))) (i j : Fin k)
    (r₁ : Rows (Fin k)) (v : Space k) (b : ℝ) :=
  (∀ o, b ≤ v o → ¬ Switch l i j (itinerary N o)) ∧
  (∀ o w, i ∈ itinerary (l++N) o → j ∈ itinerary N w →
    volume.real (Traverse.cross r₁ v o w) < b ∧
      (Terminal r₁.bottom o → Terminal r₁.top w → min (v o) (v w) < b))

theorem barrier (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (h₁ : Column T (widthMap H x) z d a u N₀ q M y i)
    (h₂ : Column T (widthMap H x) z d a u N₀ r (M++l) Y j)
    (h : Walk q l r) (hw : Widths l y Y) (hi : i ∉ itinerary l j)
    (h' : Walk r N r₁) (hw' : Widths N Y v)
    (hu : 0 ≤ u) (hε : 0 < ε)
    (ha : premium N₀ ε*u < y i*height q (undo M z) i)
    (hb : premium N₀ ε*u < Y j*height r (undo (M++l) z) j) :
    BarrierAt l N i j r₁ v (ε*d) := by
  have hc := add_lt_add (cheaper he hu hd hε h₁ ha) (cheaper he hu hd hε h₂ hb)
  rw [add_halves] at hc
  constructor
  · intro o ho ht
    exact ho.not_gt ((switch hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw' ht).trans_lt hc)
  intro o w ht ht'
  exact ⟨(traffic hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw' ht ht').trans_lt hc,
    fun h₀ h₃ ↦ (meet hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw' ht ht' h₀ h₃).trans_lt hc⟩

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
