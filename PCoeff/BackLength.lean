module

public import PCoeff.BackSafe

/-! # Lengths of intervals at a right edge -/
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


theorem strip_meas (A : List (Fin k)) (y : Fin k → ℝ) (i : Fin k) (d : ℝ) :
    MeasurableSet (strip A y i d) := measurableSet_Ico.inter measurableSet_Ici

theorem strip_volume (hx : 0 ≤ y i) (hd : 0 ≤ d) (A : List (Fin k)) :
    volume.real (strip A y i d) = min (y i) d := by
  have he : strip A y i d = Ico (position A y i + y i - min (y i) d)
      (position A y i + y i) := by
    ext a
    simp only [strip,piece,mem_inter_iff,mem_Ico,mem_Ici]
    rcases le_total (y i) d with hl|hl
    · rw [min_eq_left hl]; grind
    rw [min_eq_right hl]; grind
  rw [he,Real.volume_real_Ico,sub_sub_cancel,max_eq_left (le_min hx hd)]

end Back

end Tide
end RankBand
end PMix.Fixed
