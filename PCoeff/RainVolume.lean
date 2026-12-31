module

public import PCoeff.RainWin
public import PCoeff.BankFloor
public import PCoeff.EdgeInset

/-! # Area loss under confinement to one horizontal strip -/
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

namespace Rain
variable {F G : Set ℝ}


open PMix.Rauzy PMix.Fixed.Clock

theorem gap_volume (a b t d : ℝ) (hd : 0 ≤ d) :
    b - a - d ≤ volume.real (Ico a b \ Ico t (t+d)) := by
  have he : Ico a b ⊆ (Ico a b \ Ico t (t+d)) ∪ Ico t (t+d) :=
    fun _ h ↦ or_iff_not_imp_right.mpr fun h' ↦ ⟨h,h'⟩
  have hf : volume (Ico a b \ Ico t (t+d)) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_Ico_lt_top.ne
  have hh := (measureReal_mono he (measure_union_ne_top hf measure_Ico_lt_top.ne)).trans
    (measureReal_union_le _ _)
  rw [Real.volume_real_Ico,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hd] at hh
  exact sub_le_iff_le_add.mpr ((le_max_left _ _).trans hh)

end Rain
end Harbor
end RankBand
end PMix.Fixed
