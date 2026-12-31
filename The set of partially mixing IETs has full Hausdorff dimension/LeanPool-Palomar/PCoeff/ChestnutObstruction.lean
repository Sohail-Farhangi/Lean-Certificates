module

public import PCoeff.ChestnutShort

/-! # Excluding an ancestor without a sufficiently wide descendant -/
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
namespace Chestnut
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

open Yew
variable {B₀ : ℝ} {p₁ : Rows (Fin k)} {v₁ : Space k}


open Rowan

theorem obstruction (P₀ : Tip T H x z f d R u (Rowan.steps (Chestnut.bill k b L)) q M y i)
    (h : Walk q l r) (hw : Widths l y Y)
    (he : Beyond r Y (undo (M++l) z) o l i d R L) (hp : M++l <+: spell H)
    (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1) (h₀ : 16*R*(wallRate T*u) < 1)
    (ho : Chestnut.cost k b L*d ≤ Y o) (ha : k*(32*u) < Y o*height r (undo (M++l) z) o)
    (ha' : Chestnut.cost k b L*u ≤ Y o*height r (undo (M++l) z) o) : False := by
  have hc := P₀.survey
  have hy := hc.pos.le
  let φ := Chestnut.bill k b L
  let n := level q y (height q (undo M z)) i d R
  let N := Rowan.laps (prior (Rowan.steps φ) n)
  have hs : 16*d ≤ Y o := (mul_le_mul_of_nonneg_right (Rowan.step_low φ _) hy).trans ho
  have hg : |q.jump y i| ≤ N*d := (Chestnut.short P₀ h hw he (Chestnut.floor k b L 0) hd ht hb hr h₀ hs ha).trans
    (mul_le_mul_of_nonneg_right (Rowan.laps_ge _) hy)
  obtain ⟨h₁,h₂,h₃⟩ := Chestnut.costs k b L n (ceiling ..)
  obtain ⟨m,hm,_,_⟩ := P₀.opening.2.1
  have hn : i ≠ o := by rintro rfl; exact he.1 (Bend.self ..)
  have h₄ := Rowan.mass hc P₀.path P₀.active.1 (P₀.ladder.nonneg n) P₀.active.2
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_right (h₂.trans h₃) hc.rate).trans ha')
    (Fir.absent hc.entrance hc.solitary hc.exit hc.win hc.rate hc.shift hd hb P₀.path
      P₀.widths hm hg ((mul_le_mul_of_nonneg_right h₁ hy).trans P₀.active.2)
      ((mul_le_mul_of_nonneg_right h₂ hc.rate).trans h₄) h hw hp hn he.1
      ((mul_le_mul_of_nonneg_right (h₁.trans h₃) hy).trans ho))

end Chestnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
