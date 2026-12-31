module

public import PCoeff.CapeClipped

/-! # Two possible distributions of the return width -/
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


def Layout (W : List (Fin k)) (y : Space k) (d t b : ℝ) :=
  ((∀ m ∈ W, y m < d) ∧ t*(spanLen W y-d) ≤ b) ∨
    ∃ j ∈ W, d ≤ y j ∧ t*(spanLen W y-y j) ≤ b

theorem distribution (hw : W.Nodup) (hy : ∀ m, 0 < y m) (hd : 0 < d) (ht : 0 < t)
    (hb : b < t*d) (hh : t*(Deck.sumClip W.toFinset y d-d) ≤ b) : Layout W y d t b := by
  by_cases he : ∃ j ∈ W, d ≤ y j
  · obtain ⟨j,hj,hj'⟩ := he
    have hj'' := List.mem_toFinset.mpr hj
    have hv := Deck.isolate hd hy ht hh hb hj'' hj'
    refine .inr ⟨j,hj,hj',?_⟩
    rw [spanLen,← List.sum_toFinset _ hw,
      ← Finset.sum_erase_add _ y hj'',add_sub_cancel_right]
    exact hv
  push Not at he
  have hl : Deck.sumClip W.toFinset y d = spanLen W y := by
    rw [spanLen,← List.sum_toFinset _ hw]
    exact Finset.sum_congr rfl fun m hm ↦ min_eq_left (he _ (List.mem_toFinset.mp hm)).le
  rw [hl] at hh
  exact .inl ⟨he,hh⟩

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
