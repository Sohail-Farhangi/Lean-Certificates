module

public import PMix.StampRank

/-! # The consecutive floors selected by a half-open height interval -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

namespace Strip
variable {S α β : ℝ} {r : ℕ} {n : ℕ}


def levels (S α β : ℝ) := Finset.Ico ⌈α*S⌉₊ ⌈β*S⌉₊

theorem levels_iff (hS : 0 < S) :
    r ∈ levels S α β ↔ (r:ℝ)/S ∈ Ico α β := by
  rw [levels,Finset.mem_Ico,Nat.ceil_le,← not_le, Nat.ceil_le,not_le,
    mem_Ico,le_div_iff₀ hS,div_lt_iff₀ hS]

theorem many_levels (hS : 0 < S) (ha : 0 ≤ α) (hl : 2 ≤ (β-α)*S) :
    (β-α)/2 * S ≤ ((levels S α β).card : ℝ) := by
  have hg := Nat.ceil_lt_add_one (mul_nonneg ha hS.le)
  have ht := Nat.le_ceil (β*S)
  have he : (⌈β*S⌉₊:ℝ) ≤ ((levels S α β).card:ℝ) + ⌈α*S⌉₊ := by
    rw [levels,Nat.card_Ico]
    exact_mod_cast (show ⌈β*S⌉₊ ≤ ⌈β*S⌉₊ - ⌈α*S⌉₊ + ⌈α*S⌉₊ by omega)
  linarith

end Strip
end PMix.Reversal
