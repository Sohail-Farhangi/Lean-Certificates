module

public import PCoeff.IvyAncestry

/-! # Counting disjoint head strips at different cuts -/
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


namespace Ivy
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Tide
variable {J L : List (Arrow (Fin k))} {Y : Fin k → ℝ}


theorem strips (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y)
    (hn : n ≤ (itinerary l i).length) (hN : N ≤ (itinerary (l++J) j).length)
    (hi : i ∉ itinerary J j) (d : ℝ) (m M : ℕ) :
    Disjoint (shelf p q x y i d m n) (shelf p r x Y j d M N) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  obtain ⟨o,ho,ht⟩ := mem_iUnion₂.mp ha
  obtain ⟨b,hb,hu⟩ := mem_iUnion₂.mp hb
  have hd := separate h hp hw hl hY ((Finset.mem_Ico.mp ho).2.trans_le hn)
    ((Finset.mem_Ico.mp hb).2.trans_le hN) hi
  exact Set.disjoint_left.mp hd (Set.image_mono inter_subset_left ht)
    (Set.image_mono inter_subset_left hu)

theorem both (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hi : m < (itinerary l i).length) (hj : n < (itinerary (l++J) j).length)
    (ha : Signal p q x y i |s| m) (hb : Signal p r x Y j |s| n)
    (hij : i ∉ itinerary J j) (f : Fin k → ℝ) (N : ℕ) :
    (min (m+1) N : ℕ) * min (y i) |s| + (min (n+1) N : ℕ) * min (Y j) |s| ≤
      volumeLoss p x f s + N * rim p x f s := by
  have h' := h.append hl
  have h₁ := shelf_mass h hp hw (Nat.succ_le_of_lt hi) (abs_nonneg s) (m+1-N)
  have h₂ := shelf_mass h' hp hw' (Nat.succ_le_of_lt hj) (abs_nonneg s) (n+1-N)
  have h₇ := measureReal_mono (union_subset (ha.inside h hp hw N)
    (hb.inside h' hp hw' N)) (measure_ne_top_of_subset (sweep_sub ..) (finite_base x))
  have hd := strips h hp hw hl hY (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj)
    hij |s| (m+1-N) (n+1-N)
  rw [measureReal_union hd h₂.1
    (measure_ne_top_of_subset (shelf_base h hp hw ..) (finite_base x))
    (measure_ne_top_of_subset (shelf_base h' hp hw' ..) (finite_base x)),
    h₁.2,h₂.2] at h₇
  have ht (v : ℕ) : v.succ - (v+1-N) = min (v+1) N := by omega
  rw [ht m,ht n] at h₇
  exact h₇.trans (rim_sweep hp hw.positive s f N)

end Ivy
end RankBand
end PMix.Fixed
