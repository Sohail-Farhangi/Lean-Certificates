module

public import PCoeff.HelmSolid
public import PCoeff.FlintTime

/-! # An actual column return transfers shortness uniformly in the suspension -/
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
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


theorem short_label (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (ha : a ∈ piece q.top y i) (hm : Match q y (undo M f) a b)
    (hf : Short H f) : Short H (pole M i) := by
  obtain ⟨U,hU,hg,hv⟩ := hm
  intro z hz j
  refine lt_of_le_of_lt ?_ (hf z hz j)
  have ht (o) : 0 < height q (undo M z) o :=
    (fee_pos T.cut).trans_le ((source_floor T.cut T.standard hz o).trans
      (height_mono h T.standard.1 (source_base T.cut T.standard hz).1 o))
  have he := transport_area h T.standard.1 (undo M f) z
  rw [cancel h,← roof_eq (h.valid T.standard.1) hv] at he
  rw [Strand.vertical h T.standard.1,he]
  cases U with
  | nil => contradiction
  | cons m U =>
    rw [follows] at hg
    have hq := h.valid T.standard.1
    obtain rfl := piece_unique (h.width_iff.mp hw).1 ha hg.1 (hq.2.2 i).1 (hq.2.2 m).1
    change _ ≤ Edge.cost _ _
    rw [show i::U = [i]++U from rfl,Edge.cost_add,Edge.cost_one]
    exact le_add_of_nonneg_right (Edge.cost_nn ht _)

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
