module

public import PCoeff.TideBoth
public import PCoeff.LoftCrossing

/-! # A pair criterion for uniformly sized widths that may cross the displacement scale -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


def MarginPairs (y : Fin k → ℝ) (d R : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ o, y o ≤ R * (min (y i) d + min (y j) d - d)

theorem MarginPairs.ratio (hm : MarginPairs y d R) (hy : ∀ o, 0 < y o)
    (hk : 2 ≤ k) (hr : 0 < R) (o i : Fin k) :
    y o ≤ 2 * R * y i := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j,hj⟩ := exists_ne i
  refine (hm i j hj.symm o).trans ?_
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [min_le_left (y i) d, min_le_right (y j) d,hy i]) hr.le

end Tide
end RankBand
end PMix.Fixed
