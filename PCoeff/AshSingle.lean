module

public import PCoeff.AshBroad
public import PCoeff.DeckIsolate

/-! # Only one substantial rival in a tall winner's full sweep -/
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

theorem single (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (ht : q = orient σ (A++[i]) (B++i::W))
    (ha : 2*d ≤ spanLen W y) (hb : spanLen W y < y i) :
    ∃ j ∈ W, i ≠ j ∧ d ≤ y j ∧
      height q (undo M z) i * (spanLen W y - y j) ≤ wallRate T*u := by
  have hn := ((h.valid T.standard.1).losing σ).1
  rw [ht,losing_orient] at hn
  have hW := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
  have hv : ∃ j ∈ W, d ≤ y j := by
    by_contra! hh
    have h₀ := Cliff.thin_bill c₀.size c₀.solitary c₀.entrance c₀.rate c₀.win.2 h hw
      c₀.shift c₀.pos (C:=[]) (W:=W) ht (fun m hm ↦ (hh _ hm).le) hb
    exact (c₀.pay hi).not_ge ((mul_le_mul_of_nonneg_left (by linarith only [ha])
      (c₀.entrance.ahead h i).le).trans h₀)
  obtain ⟨j,hj,hj'⟩ := hv
  have h₀ := Deck.suffix c₀.size c₀.solitary c₀.entrance c₀.rate c₀.win.2 h hw rfl
    (c₀.shift ▸ c₀.pos) (C:=[]) (W:=W) ht hb
  rw [← c₀.shift] at h₀
  refine ⟨j,hj,by rintro rfl; exact hW.1 hj,hj',?_⟩
  have h₁ := List.mem_toFinset.mpr hj
  rw [spanLen,← List.sum_toFinset _ hW.2,← Finset.sum_erase_add _ y h₁,add_sub_cancel_right]
  exact Deck.isolate c₀.pos (h.width_iff.mp hw).1 (c₀.entrance.ahead h i) h₀ (c₀.pay hi) h₁ hj'

end Survey

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
