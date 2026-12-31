module

public import PCoeff.ShalePiece

/-! # A direct two-column charge against any member of an affordable suffix -/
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


open Gate.Deck

theorem due (hk : 4 ≤ k) (hr : Solitary T.row) (hx : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d)
    (ht : q = orient σ (A++[i]) (B++i::(C++W)))
    (hl : spanLen W y + d ≤ y i) (hj : j ∈ W) :
    wing σ q (undo l z) i * min (y j) d ≤ wallRate T*u := by
  have hy := (h.width_iff.mp hw).1
  obtain ⟨hi,Y,h',hw',hi',hY⟩ := steer (h.valid T.standard.1) hy ht
    (by linarith only [hd,hl])
  have hh := widen h hw h' hw'
  have hc := undo_cone h T.standard.1 (source_base T.cut T.standard hx.tall).1
  have hg := record h' (h.valid T.standard.1) (z:=undo (arrows σ i W.reverse) (undo l z)) (by rwa [cancel h'])
  rw [cancel h'] at hg
  have he : height q (undo l z) i ≤ wing σ (orient σ (A++[i]) (B++i::(W++C))) (undo (arrows σ i W.reverse) (undo l z)) j :=
    hg.2 ⟨σ,i,j⟩ (List.mem_map.mpr ⟨j,List.mem_reverse.mpr hj,rfl⟩)

  have hij : i ≠ j := by rintro rfl; contradiction
  have hh' : RowCosts (orient σ (A++[i]) (B++i::(W++C))) Y (undo (l++arrows σ i W.reverse) z) d (wallRate T*u) := by
    rw [hs] at hd ⊢
    exact row_costs hk hr hx hu hf (h.append h') hh rfl hd
  have hcost := by_piece hh' hij (show d ≤ Y i by linarith only [hi',hl]) σ
  rw [hY j hij.symm,undo_append h h'] at hcost
  have hv : wing σ q (undo l z) i ≤ height q (undo l z) i := by
    rw [parts σ]; exact le_add_of_nonneg_right (wing_nn hc _ _)
  exact (mul_le_mul_of_nonneg_right (le_min (hg.1 σ i) (hv.trans he))
    (le_min (hy j).le hd.le)).trans hcost

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
