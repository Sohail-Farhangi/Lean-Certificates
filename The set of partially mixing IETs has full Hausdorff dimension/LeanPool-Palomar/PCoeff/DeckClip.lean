module

public import PCoeff.DeckWing

/-! # Aggregate clipped widths above an arbitrary row level -/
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

namespace Deck
open RankBand Tide


def sumClip (S : Finset (Fin k)) (y : Space k) (d : ℝ) :=
  ∑ m ∈ S, min (y m) d

theorem bill (hy : ∀ m, 0 < y m) (hz : ∀ m, 0 ≤ z m) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hS : ∀ m ∈ S, a ≤ z m) :
    a * sumClip S y d ≤ billRow y (RankBand.clipped z a) d := by
  rw [sumClip,Finset.mul_sum]
  unfold billRow RankBand.clipped
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_)
  · exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (le_min (hS m hm) le_rfl)
      (le_min (hy m).le hd)
  exact fun m _ _ ↦ mul_nonneg (le_min (hz m) ha) (le_min (hy m).le hd)

theorem sub_width (h : ∀ m ∈ S, y m = X m) (d : ℝ) : sumClip S y d = sumClip S X d :=
  Finset.sum_congr rfl fun m hm ↦ by rw [h _ hm]

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
