module

public import PCoeff.TideRows

/-! # Counting backward cyclically from a boundary hit -/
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


def back (L m j : ℕ) := if j ≤ m then m-j else L+m-j

theorem back_lt (hm : m < M) (hj : n < M) : back M m n < M := by
  unfold back
  split <;> omega

theorem different {a₁ b₁ : ℕ} (_hm : m < M) (ha : a₁ < M) (hb : b₁ < M) (hne : a₁ ≠ b₁) :
    back M m a₁ ≠ back M m b₁ := by
  unfold back
  split_ifs <;> omega

end Circuit
end RankBand
end PMix.Fixed
