module

public import PCoeff.AshSurvey

/-! # A broad active label lies before the terminal cut -/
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


namespace Survey
variable (c₀ : Survey T H x z f d R u)
include c₀

theorem needs (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : 2*d ≤ y i) :
    M <+: spell H ∧ M.length < (spell H).length ∧ ∃ e r Y, Step q e r ∧ WidthStep e y Y := by
  have he := c₀.entrance
  have hz := source_base T.cut T.standard he.tall
  have ht := Flint.time h T.standard.1 hw (slice_normal T.cut he.wide)
    (fun m ↦ (height_le hz.1 m).trans_eq hz.2) (he.ahead h) c₀.shift.ge
    (c₀.toll h hi hl)
  obtain ⟨N,h₁,h₂,h₃⟩ := Helm.extend c₀.exit he.tall c₀.win.1 h hw ht
  have hn : pole M i ≠ pole (M++N) i := by
    intro heq
    rw [← Strand.vertical h T.standard.1,heq,h₃,
      Strand.vertical (T.cut.loop H) T.standard.1] at ht
    exact (c₀.win.1 z he.tall i).not_ge ht
  cases N with
  | nil => exact (hn (by simp)).elim
  | cons e N =>
    have hlen := congrArg List.length h₃
    rw [List.length_append,List.length_cons] at hlen
    cases h₁ with
    | cons hs _ =>
      obtain ⟨Y,hY,_⟩ := h₂
      exact ⟨⟨_,h₃⟩,by omega,e,_,Y,hs,hY⟩

end Survey

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
