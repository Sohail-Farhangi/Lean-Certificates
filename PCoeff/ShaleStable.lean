module

public import PCoeff.ShaleInside

/-! # Unchanged columns along a partial rotation -/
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


theorem still (hi : i ∉ W) (hm : m ∉ W) :
    pole (l++arrows σ i W.reverse) m = pole l m := by
  have hz : spanLen W.reverse (Pi.single m 1 : Space k) = 0 := (Ink.blank (fun j hj ↦ by
    have hjm : j ≠ m := by rintro rfl; exact hm (List.mem_reverse.mp hj)
    simp [hjm])).1
  rw [pole,pole,product_append,← mulVec_mulVec,run_apply σ (by simpa using hi : i ∉ W.reverse),
    hz,zero_smul,add_zero]

theorem stable (hp : p.Valid) (h : Walk p l q) (hi : i ∉ W) (hm : m ∉ W)
    (h' : Walk q (arrows σ i W.reverse) r) (z : Space k) :
    height r (undo (l++arrows σ i W.reverse) z) m = height q (undo l z) m := by
  rw [← vertical (h.append h') hp,still hi hm,vertical h hp]

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
