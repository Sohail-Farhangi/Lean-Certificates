module

public import PCoeff.TideDuel

/-! # A single boundary budget shared by a collection of towers -/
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


theorem collection (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (g : Fin k → ℕ) (hm : ∀ i, g i < (itinerary l i).length)
    (ha : ∀ i, Signal p q x y i |s| (g i)) (f : Fin k → ℝ)
    (I : Finset (Fin k)) (N : ℕ) :
    ∑ i ∈ I, (min (g i+1) N : ℕ) * min (y i) |s| ≤
      volumeLoss p x f s + N * rim p x f s := by
  let B (i) := shelf p q x y i |s| (g i+1-N) (g i+1)
  have he (i) := shelf_mass h hp hw (Nat.succ_le_of_lt (hm i)) (abs_nonneg s) (g i+1-N)
  have hf (i) : volume (B i) ≠ ∞ :=
    measure_ne_top_of_subset (shelf_base h hp hw ..) (finite_base x)
  have hu : (⋃ i ∈ I, B i) ⊆ sweep (p.iet x) (base x) (near p x |s|) N :=
    iUnion₂_subset (fun i _ ↦ (ha i).inside h hp hw N)
  have hl := (measureReal_mono hu (measure_ne_top_of_subset (sweep_sub ..)
    (finite_base x))).trans (rim_sweep hp hw.positive s f N)
  have hd : (I : Set (Fin k)).PairwiseDisjoint B :=
    fun i _ j _ hij ↦ shelf_disjoint h hp hw (Nat.succ_le_of_lt (hm i))
      (Nat.succ_le_of_lt (hm j)) hij _ _ _
  rw [measureReal_biUnion_finset hd (fun i _ ↦ (he i).1) (fun i _ ↦ hf i)] at hl
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ ↦ ?_))) hl
  change _ = volume.real (shelf p q x y i |s| (g i+1-N) (g i+1))
  rw [(he i).2,show (g i).succ-(g i+1-N) = min (g i+1) N by omega]

end Tide
end RankBand
end PMix.Fixed
