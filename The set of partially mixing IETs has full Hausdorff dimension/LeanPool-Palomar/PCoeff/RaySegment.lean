module

public import PCoeff.RayBetween

/-! # Bounding a subwalk by the entire positive matrix -/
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
open Mosaic Thread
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

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}


open Speed

theorem suffix_le (hl : Walk p l q) (M : List (Arrow (Fin k))) :
    Speed.length l ≤ Speed.length (M++l) := by
  unfold Speed.length
  rw [final_append]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show final l 1 j = ∑ i, product ℝ l i j by simp [final,vecMul,dotProduct]]
  exact Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_left
    (hl.positiveColumns.nonneg i j) (final_tall (tall_one _) M i)

theorem segment_le (g : Anchor p) (D : Port p E J h.chart.val)
    (P : Port p E J g.chart.val) (he : P.start = D.start ++ l) :
    Speed.length l ≤ Speed.length (spell P.block) := by
  rw [P.form]
  apply le_trans _ (length_mono _ _)
  have hl := Port.walk_across he
  rw [he]
  exact suffix_le hl _

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
