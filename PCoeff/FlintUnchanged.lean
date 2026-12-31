module

public import PCoeff.StrandMove

/-! # Pole invariance until the label first loses -/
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


theorem unchanged (he : e.loser ≠ i) (M : List (Arrow (Fin k))) :
    pole M i = pole (M++[e]) i := by
  have hh : e.matrix ℝ *ᵥ Pi.single i (1:ℝ) = Pi.single i 1 := by
    funext j
    rcases eq_or_ne j e.winner with rfl|hj
    · rw [Arrow.mul_winner,Pi.single_eq_of_ne he,add_zero]
    rw [Arrow.mul_other _ _ hj]
  rw [pole,pole,product_append,← mulVec_mulVec,
    show product ℝ [e] = e.matrix ℝ by simp [product],hh]

end Flint
end Harbor
end RankBand
end PMix.Fixed
