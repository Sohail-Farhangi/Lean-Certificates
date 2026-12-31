module

public import PCoeff.LoftTriangle

/-! # Small integral alternatives for the rank correction -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


theorem Whole.large (hv : Whole t) (hn : t ≠ 0) : 1 ≤ |t| := by
  obtain ⟨m,rfl⟩ := hv
  have hm : m ≠ 0 := by exact_mod_cast hn
  exact_mod_cast (show (1:ℤ) ≤ |m| from abs_pos.mpr hm)

theorem Whole.one_or_two (hv : Whole t) (hn : t ≠ 0) : |t| = 1 ∨ 2 ≤ |t| := by
  have hl := hv.large hn
  obtain ⟨m,rfl⟩ := hv
  have hm : (1:ℤ) ≤ |m| := by exact_mod_cast hl
  rcases eq_or_lt_of_le hm with he|he
  · left; exact_mod_cast he.symm
  right
  exact_mod_cast (show (2:ℤ) ≤ |m| by omega)

theorem pay_whole (T : ℝ → ℝ) (a d y : ℝ) (n : ℕ) : Whole (pay T a d y n) := by
  rw [pay,← Fin.sum_univ_eq_sum_range]
  have he (u t) : Whole (probe t u) := by
    unfold probe
    split
    · exact ⟨1,by simp⟩
    exact ⟨0,by simp⟩
  exact whole_sum _ fun _ ↦ (he _ _).sub (he _ _)

theorem run_grid (h : Run p x f n d a) : Grid f := by
  obtain ⟨U,_,_,rfl⟩ := h
  exact vector_grid U

end Loft
end Relay
end RankBand
end PMix.Fixed
