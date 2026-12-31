module

public import PCoeff.SwellLaunch

/-! # Any sufficiently broad column of a bounded comparison must be low -/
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
namespace Swell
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


theorem reserve_ge (k : ℕ) (R : ℝ) : R ≤ reserve k R := le_max_left _ _

theorem Clear.budget (hc : Clear T a (reserve k R) u x z) :
    2*R*(wallRate T*u) < 1 := by
  have hp := mul_nonneg (zero_lt_two.trans (wallRate_large T)).le hc.unit.1.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (reserve_ge k R) zero_le_two) hp) hc.wall

theorem Clear.broad (hc : Clear T a (reserve k R) u (widthMap H x) z) (hg : Gauge T a K)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hR : 1 ≤ R) (ht : (height T.row z ⬝ᵥ f)*d ≤ R)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Pier.breadth k K*d ≤ y i) :
    R * (height q (undo M z) i*d) < 1 :=
  lt_of_not_ge fun hh ↦ hc.outlier
    ((hc.cruise hg hx hz he hf hs hR ht).broad hc.budget h hw hh hl)

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
