module

public import PCoeff.CircuitReserve
public import PCoeff.TideCollection

/-! # Reserving a repeated strip alongside a family of towers -/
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


namespace Circuit
open Prism Tide Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


theorem group (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (g : Fin k → ℕ) (hm : ∀ i, g i < (itinerary l i).length)
    (ha : ∀ i, Signal p q x y i |s| (g i)) (f : Fin k → ℝ)
    (I : Finset (Fin k)) (hi : i ∉ I) (hN : N ≤ (itinerary l i).length) :
    N*volume.real (overlap q y i |s|) + ∑ j ∈ I, (min (g j+1) N : ℕ) * min (y j) |s| ≤
      volumeLoss p x f s + N * rim p x f s := by
  let B (i) := shelf p q x y i |s| (g i+1-N) (g i+1)
  have he (i) := shelf_mass h hp hw (Nat.succ_le_of_lt (hm i)) (abs_nonneg s) (g i+1-N)
  have hf (i) : volume (B i) ≠ ∞ :=
    measure_ne_top_of_subset (shelf_base h hp hw ..) (finite_base x)
  have hu : (⋃ i ∈ I, B i) ⊆ sweep (p.iet x) (base x) (near p x |s|) N :=
    iUnion₂_subset (fun i _ ↦ (ha i).inside h hp hw N)
  have hv := inside h hp hw (hm i) (ha i) hN
  have hf' := measure_ne_top_of_subset (sweep_sub (T:=p.iet x) (A:=base x)
    (B:=near p x |s|) (n:=N)) (finite_base x)
  have hl := (measureReal_mono (union_subset hv hu) hf').trans (rim_sweep hp hw.positive s f N)
  have hs : Disjoint (ringSet p q l x y i |s| (g i) N) (⋃ j ∈ I, B j) := by
    rw [Set.disjoint_iUnion_right]
    intro j
    rw [Set.disjoint_iUnion_right]
    exact fun hj ↦ separate h hp hw (hm i) hN (Nat.succ_le_of_lt (hm j))
      (by rintro rfl; contradiction) _ _
  rw [measureReal_union hs (I.measurableSet_biUnion fun i _ ↦ (he i).1)
    (ne_top_of_le_ne_top hf' (measure_mono hv)) (ne_top_of_le_ne_top hf' (measure_mono hu)),
    (mass h hp hw (hm i) hN |s|).2] at hl
  have hd : (I : Set (Fin k)).PairwiseDisjoint B :=
    fun i _ j _ hij ↦ shelf_disjoint h hp hw (Nat.succ_le_of_lt (hm i))
      (Nat.succ_le_of_lt (hm j)) hij _ _ _
  rw [measureReal_biUnion_finset hd (fun i _ ↦ (he i).1) (fun i _ ↦ hf i)] at hl
  refine le_trans (le_of_eq (congrArg (_ + ·) (Finset.sum_congr rfl (fun j hj ↦ ?_)))) hl
  change _ = volume.real (shelf p q x y j |s| (g j+1-N) (g j+1))
  rw [(he j).2,show (g j).succ - (g j+1-N) = min (g j+1) N by omega]

end Circuit
end RankBand
end PMix.Fixed
