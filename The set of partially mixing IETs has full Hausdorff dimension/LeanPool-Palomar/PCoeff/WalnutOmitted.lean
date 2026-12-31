module

public import PCoeff.WalnutTax

/-! # Area bound for an omitted sweep with positive clearance -/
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

theorem omitted (hc : Survey T H x z f d R u)
    (hd : d ≤ T.eps) (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y) (hp : M++l <+: spell H)
    (he : Ends q m o) (hi : m ∉ PMix.Rauzy.itinerary l j)
    (hg : |q.jump y m| ≤ N₀*d)
    (ho : tax k b N₀*d ≤ Y j)
    (ha : tax k b N₀*u ≤ Y j*height r (undo (M++l) z) j)
    (hs : height q (undo M z) m*d ≤ E₀) (hE : u ≤ E₀) :
    y m*height q (undo M z) m ≤ tax k b N₀*E₀ := by
  obtain ⟨h₁,h₂,h₃⟩ := taxes k b N₀
  rcases le_or_gt (y m) (tax k b N₀*d) with hy|hy
  · have h₄ := mul_le_mul_of_nonneg_right hy (hc.entrance.ahead h m).le
    rw [mul_assoc,mul_comm d] at h₄
    exact h₄.trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans h₁))
  by_contra! hh
  have h₄ := mul_le_mul_of_nonneg_right h₂ hc.pos.le
  have h₅ := mul_le_mul_of_nonneg_right h₃ hc.rate
  have hn : m ≠ j := by rintro rfl; exact hi (Bend.self ..)
  exact (h₅.trans ha).not_gt (Fir.absent hc.entrance hc.solitary hc.exit hc.win hc.rate hc.shift
    hd hb h hw he hg (h₄.trans hy.le) (h₅.trans ((mul_le_mul_of_nonneg_left hE
      (zero_le_one.trans h₁)).trans hh.le)) hl hY hp hn hi (h₄.trans ho))

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
