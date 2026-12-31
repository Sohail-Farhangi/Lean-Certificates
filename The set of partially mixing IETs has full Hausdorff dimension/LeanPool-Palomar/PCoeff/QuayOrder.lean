module

public import PCoeff.QuayMove
public import PCoeff.QuayGlint

/-! # Exact row order after one win -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}


theorem order_after (hwf : Wharf p i j A B C D₁) (hs : Step p ⟨.top,i,j⟩ q) :
    q.top = p.top ∧ q.bottom = C++i::j::D₁ := by
  have hi : i ∉ D₁ := by
    intro hi
    have hh := (hwf.reverse.gap hi).1
    simp [Basin.outer] at hh
  have ht : Step p ⟨.top,i,j⟩ ⟨p.top,C++i::j::D₁⟩ := by
    refine ⟨hwf.different,A++j::B,C,D₁,hwf.right.2.2.2.2,hi,?_,?_⟩
    · have hb := hwf.bot
      have hu := hwf.top
      cases p with | mk U V =>
      change U = _ at hu
      change V = _ at hb
      subst U V; simp [orient]
    simp [hwf.top,orient]
  rw [(hs.unique ht rfl).2]
  exact ⟨rfl,rfl⟩

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
