module

public import PCoeff.ShaleNarrow

/-! # Any realized path retaining one low tower ends strictly before exit -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem inside (hx : x ∈ slice T.R) (hz : z ∈ source T.row T.L)
    (hf : Short H f) (h : Walk T.row l q) (hw : Widths l (widthMap H x) y)
    (hi : height q (undo l z) i ≤ height T.row z ⬝ᵥ f) :
    ∃ D : Port T.row T.L T.R q, D.start = l ∧
      widthMap H x ∈ raw (marked T.L T.R D.gap.val) := by
  have hg := T.cut.loop H
  have hv := unscaled T.cut hx H
  have hn : l.length < (spell H).length := by
    by_contra! hle
    obtain ⟨M,he,hm⟩ := hg.rest h hv hw hle
    rw [he,undo_append hg hm] at hi
    exact (hf z hz i).not_ge ((height_mono hm T.standard.1
      (undo_cone hg T.standard.1 (source_base T.cut T.standard hz).1) i).trans hi)
  obtain ⟨M,he,hm⟩ := h.rest hg hw hv hn.le
  obtain ⟨D,hD,hb⟩ := port T.cut h (H:=H) ⟨M,he.symm⟩
    (fun e ↦ hn.ne (congrArg List.length e))
  refine ⟨D,hD,(D.tile_eq (width_apply T.cut H hx).1).mpr ?_⟩
  rw [hb]
  exact (width_apply T.cut H hx).2

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
