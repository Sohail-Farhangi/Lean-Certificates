module

public import PCoeff.PierBroad

/-! # A height test without a time cap -/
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
namespace Ash
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

structure Survey (T : Shining π) (H : Block T.row T.L T.R 1)
    (x z f : Space k) (d R u : ℝ) : Prop where
  size : 4 ≤ k
  solitary : Solitary T.row
  exit : x ∈ slice T.R
  win : Wins H u x z f
  entrance : Entrance T (widthMap H x) z
  shift : d = |T.row.jump (widthMap H x) ⬝ᵥ f|
  pos : 0 < d
  large : 0 ≤ R
  rate : 0 ≤ u
  budget : 2*R*(wallRate T*u) < 1

namespace Survey
variable (c₀ : Survey T H x z f d R u)
include c₀

theorem pay (hi : 1 ≤ R * (b*d)) : wallRate T*u < b*d := by
  apply lt_of_mul_lt_mul_left _ c₀.large
  have ht : 0 ≤ wallRate T := zero_le_two.trans (wallRate_large T).le
  linarith only [hi,c₀.budget,mul_nonneg c₀.large (mul_nonneg ht c₀.rate)]

theorem room (h : Walk T.row M q)
    (hi : Pier.lit (height q (undo M z)) i d R) (hl : 2*d ≤ y i) :
    wallRate T*u < height q (undo M z) i * (y i - d) :=
  (c₀.pay hi).trans_le (mul_le_mul_of_nonneg_left (by linarith only [hl])
    (c₀.entrance.ahead h _).le)

theorem toll (h : Walk T.row M q)
    (hi : Pier.lit (height q (undo M z)) i d R) (hl : 2*d ≤ y i) :
    missed T.row (widthMap H x) f < height q (undo M z) i * (y i - d) := by
  have hh := rate_bound c₀.entrance c₀.rate c₀.win.2 rfl
  unfold volumeLoss at hh
  rw [← missed_eq T.standard.1 (slice_normal T.cut c₀.entrance.wide).1 rfl] at hh
  exact ((le_add_of_nonneg_left (abs_nonneg _)).trans hh).trans_lt (c₀.room h hi hl)

end Survey

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
