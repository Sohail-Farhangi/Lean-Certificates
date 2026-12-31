module

public import PCoeff.AshOpens

/-! # A weighted last-cut criterion for a broad active label -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

def cost (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d R : ℝ)
    (wn : ℕ → ℝ) := wn (level q y (height q v) i d R)

def Active (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d R : ℝ)
    (wn : ℕ → ℝ) :=
  Pier.lit (height q v) i d R ∧ cost q y v i d R wn*d ≤ y i

structure Scale (wn : ℕ → ℝ) : Prop where
  base : ∀ n, 12 ≤ wn n
  grows : ∀ n m, n < m → 4 * wn n ≤ wn m

theorem Scale.nonneg (h : Scale wn) (n : ℕ) : 0 ≤ wn n := by
  linarith only [h.base n]

theorem Scale.mono (h : Scale wn) : Monotone wn := by
  intro n m hnm
  rcases hnm.eq_or_lt with he|he
  · subst m; exact le_rfl
  linarith only [h.grows _ _ he,h.nonneg n]

theorem Active.width (h : Active q y v i d R wn) (hw : Scale wn) (hd : 0 ≤ d) :
    12*d ≤ y i :=
  (mul_le_mul_of_nonneg_right (hw.base _) hd).trans h.2

structure Pivot (T : Shining π) (H : Block T.row T.L T.R 1) (x z f : Space k)
    (d R u : ℝ) (wn : ℕ → ℝ) (q : Rows (Fin k)) (M : List (Arrow (Fin k)))
    (y : Space k) (i : Fin k) : Prop where
  survey : Survey T H x z f d R u
  ladder : Scale wn
  path : Walk T.row M q
  widths : Widths M (widthMap H x) y
  active : Active q y (undo M z) i d R wn
  last : ∀ {r l Y j}, Walk q l r → Widths l y Y → l ≠ [] →
    ¬ Active r Y (undo l (undo M z)) j d R wn

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
