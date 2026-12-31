module

public import PCoeff.BellHigh
public import PCoeff.CairnHides

/-! # A fixed bound for the width of a column with small remnant -/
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
namespace Bell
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


open Cairn

def reach (T : Shining π) (δ : ℝ) := 2 * Speed.length T.L * beam δ

theorem narrow (hh : High T (widthMap H x) z δ u D)
    (he : Entrance T (widthMap H x) z)
    (hx : x ∈ slice T.R) (hf : Wins H u x z f) (hp : Pin H x z f δ)
    (hb : δ ≤ |T.row.jump (widthMap H x) ⬝ᵥ f| * (height T.row z ⬝ᵥ f))
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hg : Encounter T H x z |q.jump y i| (D*u)) :
    y i < reach T δ * |T.row.jump (widthMap H x) ⬝ᵥ f| := by
  have h₀ := he.ahead h i
  have hv := vertical h T.standard.1 z i
  have hh' := hh rfl hx he hf hp hb (v:=pole M i)
    (by rw [pole_jump h T.standard.1 hw]; exact hg) (pole_grid ..)
    (by rw [hv]; exact h₀)
  rw [hv] at hh'
  have ht := after_tower T.cut T.standard h he.tall i he.wide hw
  have hL := inv_pos.mp (fee_pos T.cut)
  have h₁ := (inv_lt_iff_one_lt_mul₀ hL).mp hh'
  apply lt_of_mul_lt_mul_left _ h₀.le
  unfold reach
  linarith only [h₁,ht]

end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
