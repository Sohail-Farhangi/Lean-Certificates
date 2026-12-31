module

public import PCoeff.RowBridge
public import PCoeff.LoftStatic

/-! # Integer gap for the two-sided corrected charge -/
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

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}


theorem combine_bridge {c v s : ℝ} (h₀ : Floor c v) (h₁ : Floor (c+s) v)
    (hi : Whole v) (hh : Whole (2*c+s+v))
    (ht : |v| = 1 → 2*c+s+v ≠ 1) : 2 ≤ 2*c+s+v := by
  by_cases hv : v = 0
  · exact combine h₀ h₁ fun h ↦ (h hv).elim
  rcases hi.one_or_two hv with he|he
  · have hp : 1 ≤ 2*c+s+v := by
      rcases le_total 0 v with hl|hl
      · rw [abs_of_nonneg hl] at he
        linarith only [h₀.1,h₁.1,he]
      rw [abs_of_nonpos hl] at he
      linarith only [h₀.2.1,h₁.2.1,he]
    have hl := (lt_of_le_of_ne hp (Ne.symm (ht he)))
    obtain ⟨z,hz⟩ := hh
    rw [hz] at hl ⊢
    have : (1:ℤ) < z := by exact_mod_cast hl
    exact_mod_cast (show (2:ℤ) ≤ z by omega)
  exact combine h₀ h₁ fun _ ↦ he.trans (le_add_of_nonneg_right (abs_nonneg _))

end Loft
end Relay
end RankBand
end PMix.Fixed
