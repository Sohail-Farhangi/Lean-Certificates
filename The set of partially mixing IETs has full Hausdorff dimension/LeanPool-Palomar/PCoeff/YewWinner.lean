module

public import PCoeff.YewTip

/-! # The tracked descendant wins the terminal contest -/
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
namespace Yew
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


namespace Tip
variable (P₀ : Tip T H x z f d R u wn q M y i)
include P₀

theorem winner (h : Step q e r) (hw : WidthStep e y Y) : i = e.winner := by
  by_contra hne
  have h' : Walk q [e] r := .cons h (.nil _)
  have hh := height_mono h' P₀.valid P₀.cone
  have hg : height q (undo M z) e.winner ≤ height r (undo [e] (undo M z)) e.loser := by
    rw [rise h P₀.valid]
    exact le_add_of_nonneg_left (height_nn P₀.cone _)
  have hd := P₀.survey.pos.le
  have hR := P₀.survey.large
  have he := P₀.budget h' (Y:=Y) ⟨_,hw,(h.width_iff.mp hw).1,rfl⟩ (by simp) (Bend.self ..)
    (brighter hd hR (hh i) P₀.active.1) (plays h hw hne hh hg hd hR)
  rw [hw.2.2.2 _ hne] at he
  exact he.not_ge P₀.active.2

theorem opening : M <+: spell H ∧ (∃ j, Ends q i j ∧ i ≠ j ∧ y j < y i) ∧
    |q.jump y i| + 4*d ≤ y i := by
  have hc := P₀.survey
  have hp := P₀.path
  have hw := P₀.widths
  have hi := P₀.active.1
  have h₁ := P₀.wide
  obtain ⟨hM,_,e,r,Y,hs,hY⟩ := hc.needs hp hw hi (by linarith only [h₁,hc.pos])
  have he := P₀.winner hs hY
  subst i
  refine ⟨hM,⟨_,hs.ends,hs.1,hY.2.1⟩,?_⟩
  exact (Yew.winning hc hc.budget hp hw hi h₁ hs.ends hs.1 hY.2.1).resolve_right P₀.saved

end Tip

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
