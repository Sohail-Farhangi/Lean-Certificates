module

public import PCoeff.ArcPair

/-! # An absolute gap on the positive orthant has one orientation -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem orientation (hh : ∀ z : Fin k → ℝ, (∀ j, 0 < z j) → z i ≤ |g ⬝ᵥ z|)
    (hx : ∀ j, 0 < x j) (hs : 0 < g ⬝ᵥ x)
    (hy : ∀ j, 0 < y j) : y i ≤ g ⬝ᵥ y := by
  rcases le_or_gt 0 (g ⬝ᵥ y) with h|h
  · simpa only [abs_of_nonneg h] using hh y hy
  let z := (g ⬝ᵥ x) • y + (-(g ⬝ᵥ y)) • x
  have hz (j) : 0 < z j := add_pos (mul_pos hs (hy j)) (mul_pos (neg_pos.mpr h) (hx j))
  have he : g ⬝ᵥ z = 0 := by
    unfold z
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]; ring
  have ht := hh z hz
  rw [he,abs_zero] at ht
  exact ((hz i).not_ge ht).elim

end Flint
end Harbor
end RankBand
end PMix.Fixed
