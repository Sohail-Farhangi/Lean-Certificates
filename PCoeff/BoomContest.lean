module

public import PCoeff.BoomTurnover

/-! # Strict rank decrease in a two-label contest after the preliminary sweep -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}


theorem contest (h : Walk q l r) (hw : Widths l y Y) (hr : r.Valid)
    (hv : v ∈ cone r) (hy : Independent Y)
    (he : Ends r i j) (hne : i ≠ j) (hi : d ≤ y i) (hj : d ≤ y j)
    (hl : b ≤ Y i) (ht : b ≤ Y j) (hp : Y i < Y j + d)
    (hn : Y i < Y j → ¬ rival q i d y) :
    ∃ e p X, Walk r [e] p ∧ Widths [e] Y X ∧ b ≤ X e.loser ∧
      fuel p e.loser d X < fuel q i d y ∧ height r v i ≤ height p (undo [e] v) e.loser := by
  have hy' := (h.width_iff.mp hw).1
  rcases lt_or_gt_of_ne (apart hy hne) with ha|ha
  · have hb := hn ha
    obtain ⟨e,p,h₁,h₂,h₃⟩ := he.swap.move hr hne.symm
    rw [← h₃,← h₂] at ha
    obtain ⟨X,hX,h₄,_,h₅⟩ := advance_at h₁ hr hy' ha v
    refine ⟨e,p,X,.cons h₁ (.nil _),hX,?_,?_,?_⟩
    · rwa [h₄,h₃]
    · obtain ⟨_,hw',_,rfl⟩ := hX
      exact turnover h hw h₁ hw' hb (by rwa [h₂])
    rw [h₅,h₃]
    exact le_add_of_nonneg_right (height_nn hv _)
  obtain ⟨e,p,h₁,h₂,h₃⟩ := he.move hr hne
  rw [← h₃,← h₂] at ha
  obtain ⟨X,hX,h₄,_,h₅⟩ := advance_at h₁ hr hy' ha v
  have h' : Walk r [e] p := .cons h₁ (.nil _)
  refine ⟨e,p,X,h',hX,?_,?_,?_⟩
  · rwa [h₄,h₃]
  · apply spent (widen h hw h' hX) hi
    obtain ⟨_,hw',_,rfl⟩ := hX
    rw [← h₂,hw'.2.2.1,h₂,h₃]
    linarith only [hp]
  rw [h₅,h₂]
  exact le_add_of_nonneg_left (height_nn hv _)

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
