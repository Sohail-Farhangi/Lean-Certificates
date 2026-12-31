module

public import PCoeff.SprayReduce

/-! # A primitive winning column at a cut with bounded return gaps -/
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


open Riding.Keel Riding.Wake
variable {J₀ D₀ n₁ : ℕ}

theorem spray_win (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hE : Ends q i j)
    (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd : d ≤ T.eps)
    (hl : missed T.row (widthMap H x) f < height q (undo M z) i * (y i-d))
    (B₀ r : ℝ) (hD : Riding.Spray.Thin q y (undo M z) i r
      ((height T.row z ⬝ᵥ widthMap H x)*(B₀*u)))
    (hm : Fit k J₀ D₀ n₁ (y i) (q.jump y i) (height q (undo M z) i) d
      r τ) (hn : 0 < n₁)
    (hd' : |n₁*q.jump y i| ≤ T.eps) (hb : 2*|n₁*q.jump y i| < y i) :
    Wins H (Riding.Spray.budget B₀ J₀ D₀*u) x z (pole M i) := by
  subst d
  have hx := slice_normal T.cut he.wide
  have hc := source_base T.cut T.standard he.tall
  have hm' (j) := (height_le hc.1 j).trans_eq hc.2
  have hh := he.ahead h i
  rw [missed_eq T.standard.1 hx.1 rfl] at hl
  obtain ⟨a,b,ha,_,hw'⟩ := Flint.wide h T.standard.1 hw hx hm' hh.le hl
  obtain ⟨_,hR,_⟩ := T.toChanneled.room he.wide he.tall
  have hA := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  have hst : Start T.row := ⟨T.row,z,T.standard,hr,reach_self _,
    fun j ↦ (fee_pos T.cut).trans_le (source_floor T.cut T.standard he.tall j)⟩
  exact ⟨short_label h hw ha hw' hf.1,
    Riding.Spray.reduce hR hA he.sep hd hf.2 h hw hc.1 hst hE (he.ahead h) hm B₀ hD hn hd' hb⟩

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
