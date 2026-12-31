module

public import PCoeff.SwellBroad

/-! # Raising a wide column within the final comparison -/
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


theorem tall (he : Entrance T x z) (h : Cape.Run T x z f D t d R L u q M y i W)
    (hD : 0 < D) (hv : height q (undo M z) i ≤ t) :
    ∃ J Y j, Walk T.row J q ∧ Widths J x Y ∧ |q.jump y i| ≤ k*Y j ∧
      t ≤ height q (undo J z) j := by
  obtain ⟨σ,A,B,hq⟩ := h.rows
  have hp := h.path.valid T.standard.1
  have hy := (h.path.width_iff.mp h.widths).1
  have hh := he.ahead h.path i
  obtain ⟨n,hn,hl⟩ := Cape.rounds hD hh hv h.span h.area
  obtain ⟨hW,hi,J,hJ⟩ := Deck.laps hp hq n
  obtain ⟨hw,_,hw'⟩ := Deck.sizes hJ hi hy (hl.trans_le (sub_le_self _ hD.le))
  have he' := Cape.nonempty hp hq hh
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image W.toFinset y (by simpa using he')
  have hj' := List.mem_toFinset.mp hj
  refine ⟨M++J,undo J y,j,h.path.append hJ.1,widen h.path h.widths hJ.1 hw,?_,?_⟩
  · rw [hw' _ hj',Helm.gap hp hq hy,spanLen,← List.sum_toFinset _ hW]
    exact (Finset.sum_le_card_nsmul _ _ _ hmax).trans (by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show W.toFinset.card ≤ k by simpa using Finset.card_le_univ W.toFinset)) (hy _).le)
  rw [undo_append h.path hJ.1,Deck.lap_rise hp hJ hW hj']
  exact hn.trans (le_add_of_nonneg_left (he.ahead h.path j).le)

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
