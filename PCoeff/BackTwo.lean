module

public import PCoeff.BackWitness

/-! # Two tower bands in the sweep of the right ends -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back

theorem two_strips (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hi : m < (itinerary l i).length) (hj : n < (itinerary l j).length)
    (ha : Signal p q x y i |s| m) (hb : Signal p q x y j |s| n)
    (hij : i ≠ j) (f : Fin k → ℝ) (N : ℕ) :
    (min (m+1) N : ℕ) * min (y i) |s| + (min (n+1) N : ℕ) * min (y j) |s| ≤
      (|s|+volumeLoss p x f s) + N * rim p x f s := by
  have h₁ := shelf_mass h hp hw (Nat.succ_le_of_lt hi) (abs_nonneg s) (m+1-N)
  have h₂ := shelf_mass h hp hw (Nat.succ_le_of_lt hj) (abs_nonneg s) (n+1-N)
  have hl := measureReal_mono (union_subset (ha.inside h hp hw N)
    (hb.inside h hp hw N)) (measure_ne_top_of_subset (sweep_sub ..) (finite_base x))
  have hd := shelf_disjoint h hp hw (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj)
    hij |s| (m+1-N) (n+1-N)
  rw [measureReal_union hd h₂.1
    (measure_ne_top_of_subset (shelf_base h hp hw ..) (finite_base x))
    (measure_ne_top_of_subset (shelf_base h hp hw ..) (finite_base x)),
    h₁.2,h₂.2] at hl
  have ht (v : ℕ) : v.succ - (v+1-N) = min (v+1) N := by omega
  rw [ht m,ht n] at hl
  exact hl.trans (right_sweep hp hw.positive s f N)


end Back

end Tide
end RankBand
end PMix.Fixed
