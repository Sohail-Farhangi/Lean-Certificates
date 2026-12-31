module

public import PCoeff.WalnutTax

/-! # A single large short-gap tower controls heights over a coarser cutoff -/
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

theorem above (hc : Survey T H x z f d R u)
    (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1) (h₀ : 16*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y) (hp : M <+: spell H)
    (he : Ends q i o) (hg : |q.jump y i| ≤ N₀*d)
    (hl : Pier.lit (height q (undo M z)) i d R)
    (ho : barrier k b N₀*d ≤ y i) (ha : k*(32*u) < y i*height q (undo M z) i) :
    Bank.Trove.Guard (barrier k b N₀*d) (height q (undo M z) i)
      T.row M (widthMap H x) z := by
  have hv := zero_le_two.trans (show (2:ℝ) ≤ 16 by norm_num)
  have h₁ := Rowan.mass hc h hl (hv.trans (barrier_large ..)) ho
  refine Chestnut.guard (L:=tax k b N₀) hc hd ht hb hr h₀ h hw hp ho ha h₁ hl ?_
  intro j hj
  by_contra! hh
  obtain ⟨ht',hf,he'⟩ := taxes k b N₀
  have h₂ := Chestnut.floor k b (tax k b N₀) (12*k+3)
  have h₃ := mul_le_mul_of_nonneg_right hf hc.pos.le
  have hj' : Pier.lit (height q (undo M z)) j d R := hl.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh.le hc.pos.le) hc.large)
  have h₄ := Rowan.mass hc h hj' (zero_le_one.trans ht') hj
  exact (Pine.alone hc hd hb h hw hp he hg
    ((mul_le_mul_of_nonneg_right (hf.trans h₂) hc.pos.le).trans ho)
    ((mul_le_mul_of_nonneg_right (he'.trans h₂) hc.rate).trans h₁)
    (by rintro rfl; exact (lt_irrefl _ hh))
    ((mul_le_mul_of_nonneg_right he' hc.rate).trans h₄)).not_ge (h₃.trans hj)

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
