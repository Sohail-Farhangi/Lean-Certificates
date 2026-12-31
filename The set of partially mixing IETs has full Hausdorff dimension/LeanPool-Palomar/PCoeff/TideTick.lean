module

public import PCoeff.TideShelf
public import PCoeff.TraversePair

/-! # The length and height of a tower under the last arrow -/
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


theorem ticks (l : List (Arrow (Fin k))) (e : Arrow (Fin k)) (i : Fin k) :
    (itinerary (l++[e]) i).length = (itinerary l i).length +
      if i = e.loser then (itinerary l e.winner).length else 0 := by
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_add,← tick_eq,← tick_eq,tick,product_append,← Matrix.vecMul_vecMul,
    show product ℝ [e] = e.matrix ℝ by simp [product],Pairs.apply_row,Pairs.move]
  by_cases he : i = e.loser <;> simp only [he,↓reduceIte,Nat.cast_zero,
    add_zero,← tick_eq,tick]

theorem scale_height (h : Walk p l q) (hp : p.Valid)
    (hz : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K) (j : Fin k) :
    height q z j ≤ (itinerary l j).length * K := by
  have hb (U : List (Fin k)) :
      Edge.cost (height p (product ℝ l *ᵥ z)) U ≤ U.length * K := by
    induction U with
    | nil => simp [Edge.cost,vector,dotProduct,Rauzy.visits]
    | cons i U ih =>
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,show i::U = [i]++U from rfl,
        Edge.cost_add,cost_one,add_mul,one_mul,add_comm]
      exact add_le_add ih (hz i)
  have hl := hb (itinerary l j)
  rwa [cost_label h hp,cancel' h] at hl

end Tide
end RankBand
end PMix.Fixed
