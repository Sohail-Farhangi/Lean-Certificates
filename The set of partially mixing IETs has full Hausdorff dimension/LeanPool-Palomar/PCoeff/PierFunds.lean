module

public import PCoeff.PierExterior

/-! # The stock budget from one broad terminal label -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


theorem funds (hr : Solitary T.row) (he : Entrance T x z)
    (h : Walk T.row M q) (hw : Widths M x y)
    (ht : Terminal q.top i ∨ Terminal q.bottom i) (hg : 0 < |q.jump y i|)
    (hy : y i ≤ R*d) (hg' : |q.jump y i| ≤ R*d)
    (hu : 0 ≤ u) (hf : Above T.row x z (pole M i) (1-u)) :
    stock (R*d) y (height q (undo M z)) ≤ k*(wallRate T*u) := by
  have hv := (le_add_of_nonneg_left (abs_nonneg _)).trans (rate_bound he hu hf rfl)
  rw [volumeLoss,← missed_eq T.standard.1 (slice_normal T.cut he.wide).1 rfl] at hv
  have hh := he.ahead h
  have h₀ := measureReal_nonneg.trans hv
  apply stock_upper hh le_rfl h₀
  intro j
  rcases eq_or_ne i j with h'|hne
  · rw [← h']
    exact (mul_nonpos_of_nonneg_of_nonpos (hh _).le (sub_nonpos.mpr hy)).trans h₀
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hg' _) (hh j).le).trans
    ((exterior hr he h hw ht hg hne).trans hv)

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
