module

public import PCoeff.PineSmall

/-! # The short-gap alternative supplies a sweeping column -/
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
namespace Pine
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


theorem column (P₀ : Pivot T H x z f d R u (Rowan.steps (bar T δ a b L)) q M y i)
    (ha : 0 < a)
    (hg : |q.jump y i| ≤ (4*Elm.prior (Rowan.steps (bar T δ a b L))
      (level q y (height q (undo M z)) i d R)+1)*d) :
    let n := level q y (height q (undo M z)) i d R
    let w := Rowan.steps (bar T δ a b L)
    let N := turns T δ (Elm.prior w n)
    Column T (widthMap H x) z d a u N q M y i ∧ L*d ≤ y i ∧
      Poplar.fare k N*d ≤ y i ∧ Poplar.toll k N b*u ≤ y i*height q (undo M z) i := by
  let n := level q y (height q (undo M z)) i d R
  let w := Rowan.steps (bar T δ a b L)
  have hc := P₀.survey
  have hd := hc.pos
  obtain ⟨hL,h₁,h₂,h₃,h₄⟩ := bar_bounds T δ a b L n
  have hy {c : ℝ} (h : c ≤ w n) : c*d ≤ y i :=
    (mul_le_mul_of_nonneg_right h hd.le).trans P₀.active.2
  have hn := hg.trans (mul_le_mul_of_nonneg_right (turn_bounds T δ (Elm.prior w n)).1 hd.le)
  obtain ⟨j,hj,hij,_⟩ := P₀.opening.2.1
  have hp := (P₀.pos j).trans_le (gap_le P₀.valid P₀.pos hj hij)
  have h₅ := small ha hd (hc.entrance.ahead P₀.path i) hn (hy h₂)
    (area hc.entrance P₀.path P₀.widths i)
  have h₆ := hc.room P₀.path P₀.active.1 (y:=y) (by linarith only [P₀.wide,hd])
  have h₇ := Rowan.mass hc P₀.path P₀.active.1 (P₀.ladder.nonneg n) P₀.active.2
  exact ⟨⟨P₀.path,P₀.widths,⟨j,hj⟩,hp,hn,hy h₁,h₅,h₆⟩,hy hL,hy h₃,
    (mul_le_mul_of_nonneg_right h₄ hc.rate).trans h₇⟩

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
