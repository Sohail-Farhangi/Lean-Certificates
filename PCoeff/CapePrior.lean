module

public import PCoeff.CapePin

/-! # Positions with appreciable width excess precede the pinned cut -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}


theorem later (h : Walk p M q) (hw : Widths M x y)
    (h' : Walk q N r) (hw' : Widths (M++N) x Y) : Widths N y Y := by
  refine h'.width_iff.mpr ⟨((h.append h').width_iff.mp hw').1,?_⟩
  have he := ((h.append h').width_iff.mp hw').2
  rw [product_append,← mulVec_mulVec] at he
  have hh := congrArg (undo M) ((h.width_iff.mp hw).2.symm.trans he)
  rwa [cancel' h,cancel' h] at hh

theorem prior (he : Entrance T x z) (hD : 0 ≤ D)
    (h : Walk T.row M q) (hw : Widths M x y)
    (h' : Walk T.row N r) (hw' : Widths N x Y)
    (hh : stock D Y (height r (undo N z)) < stock D y (height q (undo M z))) :
    ∃ l, N = M++l ∧ Walk q l r := by
  rcases le_total M.length N.length with hl|hl
  · exact h.rest h' hw hw' hl
  obtain ⟨l,rfl,hl'⟩ := h'.rest h hw' hw hl
  have ht := stock_le hD hl' (h'.valid T.standard.1) (later h' hw' hl' hw) (he.ahead h')
  rw [undo_append h' hl'] at hh
  exact (hh.not_ge ht).elim

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
