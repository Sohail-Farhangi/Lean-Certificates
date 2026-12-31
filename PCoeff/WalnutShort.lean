module

public import PCoeff.WalnutClipped

/-! # The terminal gain is bounded when all other widths are below the barrier -/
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
namespace Walnut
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

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}

open Pine
variable {p₁ : Rows (Fin k)} {v₁ : Space k} {H₀ : ℝ}


open Juniper

open Acorn Hazel Maple
variable {P₀ : ℝ} {A₃ E₃ H₃ S₃ : ℝ}

theorem short_cost (hc : Survey T H x z f d R u)
    (hd : d ≤ T.eps) (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y) (hp : M++l <+: spell H)
    (he : Ends q m o) (hi : m ∉ PMix.Rauzy.itinerary l j)
    (hg : |q.jump y m| ≤ N₀*d)
    (ho : tax k b N₀*d ≤ Y j)
    (ha : tax k b N₀*u ≤ Y j*height r (undo (M++l) z) j)
    (hj : d + |r.jump Y j| ≤ Y j) (hs : points σ (r.jump Y j))
    (hs' : points σ (q.jump y m))
    (hD : 0 < D) (hD' : D ≤ d)
    (ht : wallRate T*u < height r (undo (M++l) z) j*D)
    (hm : D ≤ y m - |q.jump y m|) :
    height q (undo M z) m*(y m - |q.jump y m|) ≤ tax k b N₀*(wallRate T*u) := by
  have h₁ := Acorn.charges hc h hw hl hY hi hj hs
  have h₂ := clipped h₁ hs' hD hD' (hc.entrance.ahead (h.append hl) j) ht hm
  have h₃ : u ≤ wallRate T*u :=
    le_mul_of_one_le_left hc.rate (one_le_two.trans (wallRate_large T).le)
  rcases le_total (y m - |q.jump y m|) d with hy|hy
  · rw [min_eq_left hy] at h₂
    exact h₂.trans (le_mul_of_one_le_left (hc.rate.trans h₃) (taxes ..).1)
  rw [min_eq_right hy] at h₂
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _))
    (hc.entrance.ahead h m).le).trans (omitted hc hd hb h hw hl hY hp he hi hg ho ha h₂ h₃)

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
